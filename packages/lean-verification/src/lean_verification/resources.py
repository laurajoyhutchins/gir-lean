"""Advisory replay resource estimates; never an input to qualification validity."""
from dataclasses import dataclass
import math
import os
import shutil
import sys
from pathlib import Path

MIB = 1024 * 1024
# Standard public GitHub-hosted Ubuntu x64 allocation (not larger runners).
# https://docs.github.com/en/actions/reference/runners/github-hosted-runners
PUBLIC_RUNNER_CPUS = 4
PUBLIC_RUNNER_MEMORY_MIB = 16 * 1000**3 // MIB  # conservative GB to MiB conversion


def public_hosted_runner(environ=None):
    environ = os.environ if environ is None else environ
    # Older runner images may not expose RUNNER_ENVIRONMENT; hosted is the
    # conservative default for this repository's GitHub Actions workflows.
    return (environ.get("GITHUB_ACTIONS") == "true"
            and environ.get("RUNNER_ENVIRONMENT", "github-hosted") == "github-hosted")


def bounded_memory(available, environ=None):
    if available is not None and public_hosted_runner(environ):
        return min(available, PUBLIC_RUNNER_MEMORY_MIB)
    return available


def read_text(path):
    try:
        return path.read_text().strip()
    except OSError:
        return ""


def cgroup_paths(proc=Path("/proc"), root=Path("/sys/fs/cgroup")):
    """Visible cgroup v2 ancestors, including the mount root."""
    relative = next((line[3:] for line in read_text(proc / "self/cgroup").splitlines()
                     if line.startswith("0::")), "/")
    parts = Path(relative).parts
    if not relative.startswith("/") or ".." in parts:
        return [root]
    paths = [root]
    for part in parts[1:]:
        paths.append(paths[-1] / part)
    return paths


def cpu_capacity(proc=Path("/proc"), cgroup=Path("/sys/fs/cgroup")):
    count = os.cpu_count() or 1
    try:
        count = min(count, len(os.sched_getaffinity(0)))
    except (AttributeError, OSError):
        pass
    for path in cgroup_paths(proc, cgroup):
        quota = read_text(path / "cpu.max").split()
        if len(quota) == 2 and quota[0] != "max":
            try:
                q, period = map(int, quota)
                if q > 0 and period > 0:
                    count = min(count, max(1, q // period))
            except ValueError:
                pass
    return max(1, count)


def effective_cpu_capacity(environ=None, detected=None):
    detected = cpu_capacity() if detected is None else detected
    capacity = max(1, detected)
    return min(capacity, PUBLIC_RUNNER_CPUS) if public_hosted_runner(environ) else capacity


def lean_command(*args, threads=None, lake_env=False):
    """Explicit task-manager budget; replay workers each request one thread."""
    capacity = effective_cpu_capacity()
    count = capacity if threads is None else threads
    if type(count) is not int or not 1 <= count <= capacity:
        raise ValueError("Lean thread request exceeds effective CPU capacity")
    if any(arg.startswith(("-j", "--threads")) for arg in args):
        raise ValueError("Lean thread allocation must use the threads argument")
    return (["lake", "env"] if lake_env else []) + ["lean", f"-j{count}", *args]


def lake_command(*args):
    """Constrain CPU affinity of Lake and its children on hosted Linux.

    Lake has no documented jobs flag in the pinned release. Affinity is a
    CPU capacity constraint, not a bound on the number of child processes.
    """
    command = ["lake", *args]
    if public_hosted_runner() and sys.platform.startswith("linux"):
        tool = shutil.which("taskset")
        if tool and hasattr(os, "sched_getaffinity"):
            cpus = sorted(os.sched_getaffinity(0))[:effective_cpu_capacity()]
            if cpus:
                return [tool, "-c", ",".join(map(str, cpus)), *command]
    return command


def available_memory_mib(proc=Path("/proc"), cgroup=Path("/sys/fs/cgroup")):
    """Minimum visible host availability and cgroup v2 remaining allocation."""
    limits = []
    for line in read_text(proc / "meminfo").splitlines():
        if line.startswith("MemAvailable:"):
            try:
                limits.append(int(line.split()[1]) * 1024)
            except (ValueError, IndexError):
                pass
    for path in cgroup_paths(proc, cgroup):
        try:
            maximum = int(read_text(path / "memory.max"))
            current = int(read_text(path / "memory.current"))
            if maximum > 0 and current >= 0:
                limits.append(max(0, maximum - current))
        except ValueError:
            pass
    return min(limits) // MIB if limits else None


def memory_budget(available, reserve):
    # No detected memory: serial admission with a sentinel budget, not an
    # invented RAM estimate. The oversized-single-module rule still applies.
    return 1 if available is None else max(1, available - reserve)


def initial_worker_memory(budget, jobs):
    """Divide the detected, bounded budget across available worker slots."""
    if jobs < 1 or budget < 1:
        raise ValueError("invalid replay resource budget")
    return max(1, budget // jobs)


@dataclass(frozen=True)
class Cost:
    seconds: float
    memory_mib: int | None = None



class ResourcePlan:
    def __init__(self, budget, initial, costs=(), cached=()):
        self.budget = budget
        self.initial = initial
        self.costs = dict(costs)
        self.measurements = {}
        self.cached = set(cached)
        self.max_rss = max((c.memory_mib or 0 for c in self.costs.values()), default=0)

    def estimate(self, name):
        if name in self.cached:
            return 1
        known = self.costs.get(name)
        if known is not None and known.memory_mib is not None:
            return max(1, math.ceil(known.memory_mib * 1.25))
        # Do not infer memory from elapsed time; use observed RSS plus headroom.
        return max(self.initial, math.ceil(self.max_rss * 1.25))

    def record(self, name, cost):
        if isinstance(cost, Cost):
            self.measurements[name] = cost
            previous = self.costs.get(name)
            memory = max(cost.memory_mib or 0, (previous.memory_mib or 0) if previous else 0) or None
            self.max_rss = max(self.max_rss, memory or 0)
            self.costs[name] = Cost(cost.seconds, memory)
