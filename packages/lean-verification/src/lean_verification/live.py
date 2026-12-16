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

from functools import cached_property
from .replay_cache import atomic_json, native_executable, native_call, file_hash
from .certificates import decode_json, SCHEMA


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

    @cached_property
    def manifest(self):
        return {name: {"sha256": digest(data), "mode": mode}
                for name, (mode, data) in self.files.items()}

    @cached_property
    def key(self):
        value = {"head": self.head, "environment": self.environment, "files": self.manifest}
        native = native_executable()
        if native is not None:
            return native_call(native, dict(operation="identity", value=value))
        return digest(canonical(value))


def toolchain(root):
    observed = {"lean": subprocess.check_output(["lean", "--version"], cwd=root,
                                               text=True).strip(),
                "environment": {k: v for k, v in os.environ.items()
                                if k.startswith(("LEAN_", "ELAN_")) or k == "PATH"}}
    native = native_executable()
    if native is not None:
        observed["native_executable"] = file_hash(native)
    return observed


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
    native = native_executable()
    if native is not None:
        root = Path(root).resolve()
        environment = toolchain(root) if environment is None else environment
        with tempfile.TemporaryDirectory(prefix="lean-live-capture-") as tmp:
            stage = Path(tmp).resolve()
            try:
                observed = native_call(native, dict(operation="live-capture", root=str(root),
                    environment=environment, stage=str(stage)))
            except subprocess.CalledProcessError as exc:
                raise ValueError("native source capture failed") from exc
            manifest = observed["manifest"]
            files = {name: (record["mode"], (stage / name).read_bytes())
                     for name, record in manifest["files"].items()}
            snapshot = Snapshot(manifest["head"], environment, files)
            if snapshot.manifest != manifest["files"] or snapshot.key != observed["key"]:
                raise ValueError("native capture identity mismatch")
            return snapshot
    first = capture(root, environment)
    second = capture(root, environment)
    if first.key != second.key:
        raise ValueError("source changed during capture")
    return second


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


def decision(action, fallback, **inputs):
    native = native_executable()
    if native is not None:
        return native_call(native, dict(operation="live-decision", action=action, **inputs))
    return fallback()


def write_state(path, state):
    native = native_executable()
    if native is not None:
        native_call(native, dict(operation="live-state", path=str(path), data=state))
    else:
        atomic_json(path, state)


class LiveVerifier:
    def __init__(self, root, environment=None, runner=None, evidence_from=(), *,
                 directory=".lake/lean-verification/live",
                 source_bank=".lake/lean-verification/evidence", profile_name="qualification.json",
                 command=None, probe_interval=30.0, profile_kind="verification-report"):
        self.root = Path(root).resolve()
        self.directory = self.root / directory
        self.source_bank = self.root / source_bank
        self.profile_name = profile_name
        self.profile_kind = profile_kind
        self.command = command
        if probe_interval <= 0:
            raise ValueError("evidence probe interval must be positive")
        self.probe_interval = probe_interval
        self.workspace = self.directory / "worktree"
        self.state_path = self.directory / "status.json"
        self.bank = self.directory / "evidence"
        self.environment = environment
        self.runner = runner or self.run_verifier
        self.require_external = runner is None
        self.native_loop = runner is None
        self.evidence_from = tuple(Path(p).resolve() for p in evidence_from)

    def capture(self):
        return stable_capture(self.root, self.environment)

    def prepare(self, snapshot):
        native = native_executable()
        if native is not None:
            # Stage the exact captured bytes outside both Git worktrees.
            with tempfile.TemporaryDirectory(prefix="lean-live-snapshot-") as tmp:
                stage = Path(tmp).resolve()
                for name, (_, data) in snapshot.files.items():
                    path = stage / name
                    if not path.is_relative_to(stage) or ".." in Path(name).parts:
                        raise ValueError("invalid live snapshot path")
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(data)
                revision = native_call(native, dict(operation="live-prepare", root=str(self.root),
                    directory=self.directory.relative_to(self.root).as_posix(),
                    stage=str(stage), head=snapshot.head, snapshot=snapshot.key,
                    files=snapshot.manifest))
            checked = capture(self.workspace, snapshot.environment)
            if checked.manifest != snapshot.manifest or checked.head != revision:
                raise ValueError("private snapshot differs from captured sources")
            return revision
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
            git(self.workspace, "-c", "user.name=Lean local verifier",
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
        native = native_executable()
        if native is not None:
            native_call(native, dict(operation="live-dependencies", root=str(self.root),
                directory=self.directory.relative_to(self.root).as_posix()))
            return
        manifest = self.workspace / "lake-manifest.json"
        identity = digest(manifest.read_bytes())
        destination = self.workspace / ".lake/packages"
        marker = self.directory / "dependency-lock"
        if destination.is_dir() and marker.is_file() and marker.read_text() == identity:
            return
        source = self.root / ".lake/packages"
        if not source.is_dir():
            if json.loads(manifest.read_text())["packages"]:
                raise ValueError("prepare the pinned Lake dependencies in the working repository first")
            destination.mkdir(parents=True, exist_ok=True)
            marker.write_text(identity)
            return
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
        command = list(self.command or [sys.executable, "-m", "lean_verification",
                                         "--root", str(self.workspace), "incremental"])
        command.extend(["--cache", str(self.bank), "--evidence-from", str(self.source_bank),
                        "--report", str(output)])
        for bank in self.evidence_from:
            command.extend(["--evidence-from", str(bank)])
        env = dict(os.environ)
        env.pop("PYTHONPATH", None)
        if self.command is None:
            # Support both an installed package and the explicit checkout entry point.
            env["PYTHONPATH"] = str(Path(__file__).resolve().parent.parent)
        with log.open("w", encoding="utf-8") as stream:
            subprocess.run(command, cwd=self.workspace, env=env, stdout=stream,
                           stderr=subprocess.STDOUT, check=True)
        profile = decode_json(output.read_bytes())
        if (not isinstance(profile, dict)
                or set(profile) != {"schema", "kind", "subject", "evidence"}
                or type(profile["schema"]) is not int or profile["schema"] != SCHEMA
                or profile["kind"] != self.profile_kind
                or not isinstance(profile["subject"], dict)
                or profile["subject"].get("revision") != revision
                or not isinstance(profile["evidence"], dict)
                or not isinstance(profile["evidence"].get("verification"), dict)):
            raise ValueError("report does not bind the verified snapshot")
        checked = capture(self.workspace, snapshot.environment)
        if checked.manifest != snapshot.manifest:
            raise ValueError("private verification sources changed")
        return profile["evidence"]["verification"]

    def evidence_current(self, state):
        if state.get("phase") != "qualified":
            return False
        try:
            profile = self.directory / "snapshots" / state["snapshot"] / self.profile_name
            if (profile.is_symlink() or str(profile) != state["profile"]
                    or digest(profile.read_bytes()) != state["profile_hash"]):
                return False
            if self.require_external:
                from lean_verification.external import qualified_environment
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
        same = state.get("snapshot") == current.key
        evidence = same and phase == "qualified" and self.evidence_current(state)
        phase = decision("status", lambda: "pending" if not same or
                         (phase == "qualified" and not evidence) else phase,
                         same=same, evidence=evidence, phase=phase)
        if same and state.get("phase") == "qualified" and not evidence:
            state["reason"] = "qualification evidence missing or changed"
        if phase == "checking":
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
        same = old.get("snapshot") == snapshot.key
        phase = old.get("phase", "idle")
        evidence = same and not retry and phase != "failed" and self.evidence_current(old)
        if decision("skip", lambda: same and not retry and (phase == "failed" or evidence),
                    same=same, retry=retry, evidence=evidence, phase=phase):
            return old
        state = {"schema": 1, "phase": "checking", "snapshot": snapshot.key,
                 "source_head": snapshot.head, "last_success": old.get("last_success")}
        write_state(self.state_path, state)
        folder = self.directory / "snapshots" / snapshot.key
        folder.mkdir(parents=True, exist_ok=True)
        log, profile = folder / "verification.log", folder / self.profile_name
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
                from lean_verification.external import qualified_environment
                state["external_environment"] = qualified_environment(self.workspace)
            state["phase"] = "qualified"
            state["verification"] = counts
            state["profile"] = str(profile)
            state["last_success"] = {"snapshot": snapshot.key, "source_head": snapshot.head,
                                     "snapshot_commit": revision, "files": snapshot.manifest,
                                     "environment": snapshot.environment}
        except KeyboardInterrupt:
            state["phase"] = "interrupted"
            write_state(self.state_path, state)
            raise
        except (OSError, ValueError, RuntimeError, SystemExit, subprocess.SubprocessError) as exc:
            state["phase"], state["reason"] = "failed", str(exc)
        write_state(self.state_path, state)
        return state

    def watch_native(self, once=False, interval=1.0, retry=False):
        if interval <= 0:
            raise ValueError("poll interval must be positive")
        # flock holds the same kernel lock used by the reference service.
        # --no-fork keeps it held across exec for the native loop lifetime.
        self.directory.mkdir(parents=True, exist_ok=True)
        lock = self.directory / "watch.lock"
        if self.directory.resolve() != self.directory or lock.is_symlink():
            raise ValueError("redirected live writer lock")
        native = native_executable()
        observed = toolchain(self.root) if self.environment is None else self.environment
        config = dict(root=str(self.root), directory=str(self.directory.relative_to(self.root)),
                      source_bank=str(self.source_bank.relative_to(self.root)),
                      profile_name=self.profile_name, profile_kind=self.profile_kind,
                      command=self.command,
                      evidence_from=list(map(str, self.evidence_from)))
        request = dict(operation="live-watch", root=str(self.root), environment=observed,
                       callback=sys.executable, args=["-m", "lean_verification.live", "--tick"],
                       config=config, once=once, retry=retry,
                       interval_ms=max(1, int(interval*1000)),
                       probe_ms=max(1, int(self.probe_interval*1000)))
        env = dict(os.environ, PYTHONPATH=str(Path(__file__).resolve().parent.parent))
        result = subprocess.run(["flock", "-n", "-E", "73", "--no-fork", str(lock), str(native)],
                                input=json.dumps(request)+"\n", text=True, stdout=subprocess.PIPE,
                                env=env, cwd=self.root)
        if result.returncode == 73:
            raise RuntimeError("another live verifier owns this worktree")
        result.check_returncode()
        code = json.loads(result.stdout)
        # Reobserve the actual toolchain, not merely the environment passed
        # to the native supervisor at startup.
        if once and code == 0 and self.status()["current_status"] != "qualified":
            return 1
        return code

    def watch(self, once=False, interval=1.0, retry=False):
        if native_executable() is not None and self.native_loop:
            return self.watch_native(once, interval, retry)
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
                elapsed = time.monotonic() - last_probe
                changed = snapshot.key != last
                if decision("poll", lambda: changed or elapsed >= self.probe_interval,
                            changed=changed, elapsed_ms=int(elapsed * 1000),
                            probe_ms=max(1, int(self.probe_interval * 1000))):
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


def main(command, argv, *, root, service_factory=LiveVerifier):
    parser = argparse.ArgumentParser(prog="lean-verify " + command, description=__doc__)
    if command == "watch":
        parser.add_argument("--once", action="store_true")
        parser.add_argument("--retry", action="store_true", help="retry the initial snapshot")
        parser.add_argument("--interval", type=float, default=1.0)
        parser.add_argument("--evidence-from", type=Path, action="append", default=[],
                            help="read-only evidence bank from another trusted worktree")
    args = parser.parse_args(argv)
    service = service_factory(root, evidence_from=getattr(args, "evidence_from", ()))
    if command == "watch":
        try:
            return service.watch(args.once, args.interval, args.retry)
        except KeyboardInterrupt:
            return 130
    result = service.status() if command == "status" else service.explain()
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


def tick():
    """Internal adapter callback; the native supervisor already holds flock."""
    from contextlib import redirect_stdout
    request = json.load(sys.stdin)
    service = LiveVerifier(**request["config"])
    with redirect_stdout(sys.stderr):
        try:
            snapshot = service.capture()
            if snapshot.environment != request["environment"] or snapshot.key != request["expected"]:
                result = {"phase": "pending", "snapshot": snapshot.key}
            else:
                result = service.qualify(snapshot, retry=request["retry"])
        except (OSError, ValueError, RuntimeError, SystemExit, subprocess.SubprocessError) as exc:
            result = {"phase": "blocked", "snapshot": "", "reason": str(exc)}
    print(json.dumps(result))


if __name__ == "__main__":
    if sys.argv[1:] != ["--tick"]:
        raise SystemExit("internal live adapter command")
    tick()
