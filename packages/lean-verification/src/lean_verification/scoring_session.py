"""One bounded-lifetime native scorer process per contiguous module group."""
import json
import os
from pathlib import Path
import queue
import signal
import subprocess
import tempfile
import threading

from .resources import lean_command
from .structural import SOURCE


class ScoringSession:
    """Reuse imports only within one preview round and module.

    Lean itself rejects a different import header. Compiled candidates are
    isolated elsewhere. A failed request destroys the worker before reuse.
    """
    def __init__(self, root, search_path, *, timeout=120):
        self.root = Path(root).resolve()
        self.env = dict(os.environ, LEAN_PATH=search_path)
        self.timeout = timeout
        self.process = None
        self.module = None

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    @staticmethod
    def _kill(process):
        if os.name == "posix":
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        elif process.poll() is None:
            process.kill()

    def close(self):
        process = self.process
        self.process = self.module = None
        if process is not None:
            try:
                process.stdin.close()
            except OSError:
                pass
            try:
                process.wait(timeout=2)
            except subprocess.TimeoutExpired:
                self._kill(process)
                process.wait()
            process.stdout.close()

    def _start(self, module):
        self.close()
        self.process = subprocess.Popen(
            lean_command("--run", str(SOURCE), "--session", threads=1),
            cwd=self.root, env=self.env, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=None, start_new_session=os.name == "posix")
        self.module = module

    def request(self, module, *args):
        if self.process is None or self.module != module or self.process.poll() is not None:
            self._start(module)
        process = self.process
        reply = queue.Queue(maxsize=1)
        # A reader permits a timeout without POSIX-only pipe polling.
        def read():
            try:
                reply.put(process.stdout.readline(64 * 1024 * 1024 + 1))
            except Exception as exc:
                reply.put(exc)
        reader = threading.Thread(target=read, daemon=True)
        try:
            payload = (json.dumps(list(args), ensure_ascii=False) + "\n").encode("utf-8")
            process.stdin.write(payload)
            process.stdin.flush()
            reader.start()
            try:
                line = reply.get(timeout=self.timeout)
            except queue.Empty:
                raise subprocess.TimeoutExpired(process.args, self.timeout) from None
            if isinstance(line, Exception):
                raise ValueError("scorer read failed") from line
            if not line or len(line) > 64 * 1024 * 1024 or not line.endswith(b"\n"):
                raise ValueError("missing or oversized scorer response")
            row = json.loads(line)
            if not isinstance(row, dict) or set(row) != {"result"} or not isinstance(row["result"], dict):
                raise ValueError(str(row.get("error", "invalid scorer response")) if isinstance(row, dict)
                                 else "invalid scorer response")
            return row["result"]
        except (OSError, ValueError, subprocess.TimeoutExpired):
            self._kill(process)
            if reader.ident is not None:
                reader.join(timeout=2)
            self.close()
            raise
        finally:
            if reader.ident is not None:
                reader.join(timeout=2)


def score_reply(reply):
    """Deliver a request failure at its original candidate validation boundary."""
    if isinstance(reply, Exception):
        raise reply
    return reply


class PreviewReplies(list):
    """Ordered scorer replies with the round's private baseline pool."""
    def __init__(self, replies, baselines):
        super().__init__(replies)
        self.baselines = baselines


def evaluate_jobs(root, search_path, jobs, *, session=None):
    """Score all selected jobs in module order, then qualify in input order.

    Each job yields its complete list of (module, args) requests once and
    returns its candidate report when resumed with the corresponding replies.
    Jobs may return early without issuing requests. Their private source
    files stay alive until the continuation completes. No imported scorer
    environment survives into isolated candidate compilation.
    """
    jobs = list(jobs)
    rows = [None] * len(jobs)
    replies = {}
    requests = []
    worker = session if session is not None else ScoringSession(root, search_path)
    try:
        try:
            for index, job in enumerate(jobs):
                try:
                    parts = list(next(job))
                except StopIteration as done:
                    rows[index] = done.value
                    continue
                replies[index] = [None] * len(parts)
                for part, (module, args) in enumerate(parts):
                    requests.append((module, index, part, args))
            for module, index, part, args in sorted(requests, key=lambda r: r[:3]):
                try:
                    reply = worker.request(module, *args)
                except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
                    reply = exc
                replies[index][part] = reply
        finally:
            worker.close()
        from .baseline_pool import BaselinePool
        with tempfile.TemporaryDirectory(prefix="lean-preview-baselines-") as directory:
            pool = BaselinePool(directory, root, search_path)
            for index, job in enumerate(jobs):
                if index not in replies:
                    continue
                try:
                    job.send(PreviewReplies(replies.pop(index), pool))
                except StopIteration as done:
                    rows[index] = done.value
                else:
                    raise RuntimeError("preview job requested scoring after the scoring phase")
        return rows
    finally:
        for job in jobs:
            job.close()
