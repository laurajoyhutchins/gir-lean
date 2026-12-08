"""Independent signed-subset oracle for the closed retrieval coefficient.

Run with python3 scripts/test_retrieval_coefficient.py.
This checks the mathematical identity, not the Lean kernel or compiled code.
"""
from itertools import product
from math import comb


def reference(s, t, d):
    r = sum(a and not b for a, b in zip(s, t))
    if r <= d:
        return 0
    return sum(
        (-1) ** sum(u)
        for u in product((0, 1), repeat=len(s))
        if all(not a or b for a, b in zip(u, s))
        and all(not (a and b) for a, b in zip(u, t))
        and sum(u) > d
    )


def closed(s, t, d):
    r = sum(a and not b for a, b in zip(s, t))
    return 0 if r <= d else (-1) ** (d + 1) * comb(r - 1, d)


def main():
    cases = 0
    for n in range(7):
        masks = list(product((0, 1), repeat=n))
        for s in masks:
            for t in masks:
                for d in range(n + 1):
                    assert reference(s, t, d) == closed(s, t, d), (s, t, d)
                    cases += 1
    assert cases == 36409
    print(f"{cases} exact differential comparisons passed")


if __name__ == "__main__":
    main()
