"""Fail-closed result gate shared by CI and routing regression tests."""
import sys


def accepted(mode, scope, full, incremental, event):
    if scope != "success":
        return False
    expected = {
        "static": ("skipped", "skipped"),
        "full": ("success", "skipped"),
        "focused": ("skipped", "success"),
    }
    if mode == "reused":
        return event == "push" and (full, incremental) == ("skipped", "skipped")
    if mode == "reused-pr":
        return event == "pull_request" and (full, incremental) == ("skipped", "skipped")
    return mode in expected and (full, incremental) == expected[mode]


def main():
    if len(sys.argv) != 6:
        raise SystemExit("expected mode, scope, full, incremental, event")
    mode, scope, full, incremental, event = sys.argv[1:]
    if not accepted(mode, scope, full, incremental, event):
        raise SystemExit(f"Qualification rejected: {mode=} {scope=} {full=} {incremental=} {event=}")
    print(f"GIR verification accepted: {mode}")


if __name__ == "__main__":
    main()
