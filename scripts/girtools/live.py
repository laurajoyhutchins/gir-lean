"""Continuous local qualification of isolated source snapshots.

The watch service is a scheduler, not another kernel verifier. It never
issues hosted qualification receipts or writes the user's working sources.
"""
import argparse
from contextlib import contextmanager
from dataclasses import dataclass
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import time

from .project import ROOT


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def text_git(root, *args):
    return git(root, *args).decode().strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


@dataclass(frozen=True)
class Snapshot:
    head: str
    environment: dict
    files: dict

    @property
    def manifest(self):
        return {name: {"sha256": digest(data), "mode": mode}
                for name, (mode, data) in self.files.items()}

    @property
    def key(self):
        return digest(canonical({"head": self.head, "environment": self.environment,
                                 "files": self.manifest}))


def toolchain(root):
    return {"lean": subprocess.check_output(["lean", "--version"], cwd=root,
                                            text=True).strip(),
            "environment": {k: v for k, v in os.environ.items()
                            if k.startswith(("LEAN_", "ELAN_")) or k == "PATH"}}


def capture(root, environment=None):
    """Read tracked/staged regular files, including unstaged byte changes."""
    root = Path(root).resolve()
    if git(root, "ls-files", "--others", "--exclude-standard", "-z"):
        raise ValueError("stage new files or remove untracked files before live verification")
    head = text_git(root, "rev-parse", "HEAD")
    files = {}
    for entry in git(root, "ls-files", "--stage", "-z").split(b"\0"):
        if not entry:
            continue
        meta, raw = entry.split(b"\t", 1)
        mode, _, stage = meta.split()
        rel = os.fsdecode(raw)
        if stage != b"0" or mode not in {b"100644", b"100755"}:
            raise ValueError("unsupported index entry: " + rel)
        path = root / rel
        if path.is_symlink() or path.resolve() != path:
            raise ValueError("symlink in tracked snapshot: " + rel)
        try:
            with path.open("rb") as stream:
                before = os.fstat(stream.fileno())
                if not stat.S_ISREG(before.st_mode):
                    raise ValueError("nonregular tracked file: " + rel)
                data = stream.read()
                after = os.fstat(stream.fileno())
            if (before.st_size, before.st_mtime_ns, before.st_ctime_ns) != (
                    after.st_size, after.st_mtime_ns, after.st_ctime_ns):
                raise ValueError("file changed during capture: " + rel)
        except FileNotFoundError:
            continue  # unstaged tracked deletion
        executable = bool(after.st_mode & stat.S_IXUSR)
        files[rel] = ("100755" if executable else "100644", data)
    if text_git(root, "rev-parse", "HEAD") != head:
        raise ValueError("HEAD changed during capture")
    return Snapshot(head, toolchain(root) if environment is None else environment, files)


def stable_capture(root, environment=None):
    first = capture(root, environment)
    second = capture(root, environment)
    if first.key != second.key:
        raise ValueError("source changed during capture")
    return second


def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".status-", mode="w",
                                     encoding="utf-8", delete=False) as stream:
        temporary = Path(stream.name)
        json.dump(value, stream, sort_keys=True, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    try:
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def read_state(path):
    try:
        data = json.loads(path.read_text())
        if data.get("schema") != 1:
            raise ValueError("unsupported live state schema")
        return data
    except FileNotFoundError:
        return {"schema": 1, "phase": "idle", "last_success": None}


@contextmanager
def exclusive(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a+") as stream:
        try:
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise RuntimeError("another live verifier owns this worktree") from exc
        yield


class LiveVerifier:
    def __init__(self, root=ROOT, environment=None, runner=None, evidence_from=()):
        self.root = Path(root).resolve()
        self.directory = self.root / ".lake/gir-live"
        self.workspace = self.directory / "worktree"
        self.state_path = self.directory / "status.json"
        self.bank = self.directory / "evidence"
        self.environment = environment
        self.runner = runner or self.run_verifier
        self.require_external = runner is None
        self.evidence_from = tuple(Path(p).resolve() for p in evidence_from)

    def capture(self):
        return stable_capture(self.root, self.environment)

    def prepare(self, snapshot):
        self.directory.mkdir(parents=True, exist_ok=True)
        if not self.workspace.exists():
            git(self.root, "worktree", "add", "--detach", str(self.workspace), snapshot.head)
        # Refuse to reset any directory other than our private detached worktree.
        common = lambda root: text_git(root, "rev-parse", "--path-format=absolute",
                                       "--git-common-dir")
        if (text_git(self.workspace, "rev-parse", "--show-toplevel") != str(self.workspace)
                or common(self.workspace) != common(self.root)
                or text_git(self.workspace, "rev-parse", "--abbrev-ref", "HEAD") != "HEAD"):
            raise ValueError("live verification workspace identity mismatch")
        git(self.workspace, "reset", "--hard", snapshot.head)
        git(self.workspace, "clean", "-fd")
        for raw in git(self.workspace, "ls-files", "-z").split(b"\0"):
            if raw and os.fsdecode(raw) not in snapshot.files:
                (self.workspace / os.fsdecode(raw)).unlink()
        for name, (mode, data) in snapshot.files.items():
            path = self.workspace / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            path.chmod(0o755 if mode == "100755" else 0o644)
        git(self.workspace, "add", "-A")
        changed = git(self.workspace, "diff", "--cached", "--name-only", "-z")
        if changed:
            git(self.workspace, "-c", "user.name=GIR local verifier",
                "-c", "user.email=verification@example.invalid",
                "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
                "commit", "-qm", "Local verification snapshot " + snapshot.key)
        # Check the exact captured bytes, not just the index or commit identity.
        checked = capture(self.workspace, snapshot.environment)
        if checked.manifest != snapshot.manifest:
            raise ValueError("private snapshot differs from captured sources")
        return text_git(self.workspace, "rev-parse", "HEAD")

    def prepare_dependencies(self):
        """One private dependency copy per lockfile; never mutate source packages."""
        manifest = self.workspace / "lake-manifest.json"
        identity = digest(manifest.read_bytes())
        destination = self.workspace / ".lake/packages"
        marker = self.directory / "dependency-lock"
        if destination.is_dir() and marker.is_file() and marker.read_text() == identity:
            return
        source = self.root / ".lake/packages"
        if not source.is_dir():
            raise ValueError("prepare the pinned Lake dependencies in the working repository first")
        destination.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=destination.parent, prefix="packages-") as temp:
            copied = Path(temp) / "packages"
            # Preserve independent package Git checkouts and compiled artifacts.
            shutil.copytree(source, copied, symlinks=True)
            if destination.exists():
                shutil.rmtree(destination)
            copied.rename(destination)
        marker.write_text(identity)

    def run_verifier(self, snapshot, revision, output, log):
        self.prepare_dependencies()
        # Use the existing checked replay and complexity-report pipeline.
        if toolchain(self.workspace) != snapshot.environment:
            raise ValueError("toolchain changed after snapshot capture")
        command = [sys.executable, "scripts/verify.py", "incremental",
                   "--cache", str(self.bank),
                   "--evidence-from", str(self.root / ".lake/gir-replay-cache"),
                   "--complexity-out", str(output)]
        for bank in self.evidence_from:
            command.extend(["--evidence-from", str(bank)])
        env = dict(os.environ)
        env.pop("PYTHONPATH", None)
        with log.open("w", encoding="utf-8") as stream:
            subprocess.run(command, cwd=self.workspace, env=env, stdout=stream,
                           stderr=subprocess.STDOUT, check=True)
        profile = json.loads(output.read_text())
        if profile.get("revision") != revision:
            raise ValueError("complexity output does not bind the verified snapshot")
        checked = capture(self.workspace, snapshot.environment)
        if checked.manifest != snapshot.manifest:
            raise ValueError("private verification sources changed")
        return profile.get("verification", {})

    def evidence_current(self, state):
        if state.get("phase") != "qualified":
            return False
        try:
            profile = self.directory / "snapshots" / state["snapshot"] / "complexity.json"
            if (profile.is_symlink() or str(profile) != state["profile"]
                    or digest(profile.read_bytes()) != state["profile_hash"]):
                return False
            if self.require_external:
                from .external import qualified_environment
                if qualified_environment(self.workspace) != state["external_environment"]:
                    return False
            return True
        except (OSError, KeyError, ValueError, RuntimeError,
                SystemExit, subprocess.SubprocessError):
            return False

    def status(self):
        state = read_state(self.state_path)
        try:
            current = self.capture()
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            return {**state, "current_status": "blocked", "reason": str(exc)}
        phase = state.get("phase", "idle")
        if state.get("snapshot") != current.key:
            phase = "pending"
        elif phase == "qualified" and not self.evidence_current(state):
            phase = "pending"
            state["reason"] = "qualification evidence missing or changed"
        elif phase == "checking":
            try:
                with exclusive(self.directory / "watch.lock"):
                    phase = "interrupted"
            except RuntimeError:
                pass
        return {**state, "current_snapshot": current.key, "current_status": phase}

    def explain(self):
        current = self.capture()
        previous = read_state(self.state_path).get("last_success")
        if previous is None:
            return {"reason": "no qualified snapshot", "changed_files": sorted(current.files)}
        before, after = previous["files"], current.manifest
        return {"previous": previous["snapshot"], "current": current.key,
                "changed_files": sorted(p for p in before.keys() | after.keys()
                                        if before.get(p) != after.get(p)),
                "head_changed": previous["source_head"] != current.head,
                "environment_changed": previous["environment"] != current.environment}

    def qualify(self, snapshot, retry=False):
        old = read_state(self.state_path)
        if old.get("snapshot") == snapshot.key and not retry:
            if old.get("phase") == "failed" or self.evidence_current(old):
                return old
        state = {"schema": 1, "phase": "checking", "snapshot": snapshot.key,
                 "source_head": snapshot.head, "last_success": old.get("last_success")}
        atomic_json(self.state_path, state)
        folder = self.directory / "snapshots" / snapshot.key
        folder.mkdir(parents=True, exist_ok=True)
        log, profile = folder / "verification.log", folder / "complexity.json"
        profile.unlink(missing_ok=True)
        try:
            revision = self.prepare(snapshot)
            state["snapshot_commit"] = revision
            state["log"] = str(log)
            counts = self.runner(snapshot, revision, profile, log)
            if not profile.is_file():
                raise ValueError("missing verified complexity report")
            state["profile_hash"] = digest(profile.read_bytes())
            if self.require_external:
                from .external import qualified_environment
                state["external_environment"] = qualified_environment(self.workspace)
            state["phase"] = "qualified"
            state["verification"] = counts
            state["profile"] = str(profile)
            state["last_success"] = {"snapshot": snapshot.key, "source_head": snapshot.head,
                                     "snapshot_commit": revision, "files": snapshot.manifest,
                                     "environment": snapshot.environment}
        except KeyboardInterrupt:
            state["phase"] = "interrupted"
            atomic_json(self.state_path, state)
            raise
        except (OSError, ValueError, RuntimeError, SystemExit, subprocess.SubprocessError) as exc:
            state["phase"], state["reason"] = "failed", str(exc)
        atomic_json(self.state_path, state)
        return state

    def watch(self, once=False, interval=1.0, retry=False):
        if interval <= 0:
            raise ValueError("poll interval must be positive")
        with exclusive(self.directory / "watch.lock"):
            last = None
            last_probe = 0.0
            while True:
                try:
                    snapshot = self.capture()
                except (OSError, ValueError, subprocess.SubprocessError) as exc:
                    if once:
                        raise
                    if str(exc) != last:
                        print("Live verification blocked: " + str(exc), flush=True)
                        last = str(exc)
                    time.sleep(interval)
                    continue
                # The private dependency copy is not a shared mutable build
                # tree. Probe it periodically even without a source edit.
                # An explicit status/one-shot request always checks evidence.
                probe = time.monotonic() - last_probe >= 30.0
                if snapshot.key != last or probe:
                    result = self.qualify(snapshot, retry=retry)
                    last_probe = time.monotonic()
                    if snapshot.key != last or result.get("phase") != "qualified":
                        print(f"{result['phase']}: {snapshot.key}", flush=True)
                        if result.get("log"):
                            print(result["log"], flush=True)
                    last = snapshot.key
                    retry = False
                if once:
                    return 0 if result["phase"] == "qualified" and self.capture().key == snapshot.key else 1
                time.sleep(interval)


def main(command, argv):
    parser = argparse.ArgumentParser(prog="verify.py " + command, description=__doc__)
    if command == "watch":
        parser.add_argument("--once", action="store_true")
        parser.add_argument("--retry", action="store_true", help="retry the initial snapshot")
        parser.add_argument("--interval", type=float, default=1.0)
        parser.add_argument("--evidence-from", type=Path, action="append", default=[],
                            help="read-only evidence bank from another trusted worktree")
    args = parser.parse_args(argv)
    service = LiveVerifier(evidence_from=getattr(args, "evidence_from", ()))
    if command == "watch":
        try:
            return service.watch(args.once, args.interval, args.retry)
        except KeyboardInterrupt:
            return 130
    result = service.status() if command == "status" else service.explain()
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0
