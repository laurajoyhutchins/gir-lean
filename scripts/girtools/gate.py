"""Fail-closed result gate shared by CI and routing regression tests."""
import sys


def accepted(mode, scope, full, incremental, event, base='', targeted='skipped'):
    if scope != "success":
        return False
    if mode == "targeted":
        return (event == "pull_request" and bool(base) and base != "main"
                and targeted == "success" and (full, incremental) == ("skipped", "skipped"))
    if targeted != "skipped":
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
    if len(sys.argv) not in (6, 8):
        raise SystemExit("expected mode, scope, full, incremental, event [base targeted]")
    mode, scope, full, incremental, event = sys.argv[1:6]
    if not accepted(mode, scope, full, incremental, event, *sys.argv[6:]):
        raise SystemExit(f"Qualification rejected: {mode=} {scope=} {full=} {incremental=} {event=}")
    print(f"GIR verification accepted: {mode}")


if __name__ == "__main__":
    main()
