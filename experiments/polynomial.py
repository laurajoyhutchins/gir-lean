"""Exact sparse integer polynomial operations for independent finite checks."""
from collections import Counter


def add(a, b):
    c = Counter(a)
    c.update(b)
    return {e: v for e, v in c.items() if v}


def neg(a):
    return {e: -v for e, v in a.items()}


def mul(a, b):
    c = Counter()
    for e, v in a.items():
        for f, w in b.items():
            assert len(e) == len(f)
            c[tuple(x + y for x, y in zip(e, f))] += v * w
    return {e: v for e, v in c.items() if v}


def prod(ps, u):
    a = {(0,) * u: 1}
    for p in ps:
        a = mul(a, p)
    return a
