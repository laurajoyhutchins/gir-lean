"""Independent exact-integer regression for signed clause expansion.

The dictionary convolution oracle is not used by the counting engine.
Checks both the binary branch expansion and the actual selected scalar/
remote-factor separation, including duplicate terms and cancellations.
"""
from collections import Counter
from itertools import product as choices
from random import Random


def add(a, b):
    c = Counter(a)
    c.update(b)
    return {k: v for k, v in c.items() if v}


def neg(a):
    return {k: -v for k, v in a.items()}


def mul(a, b):
    c = Counter()
    for e, v in a.items():
        for f, w in b.items():
            assert len(e) == len(f)
            c[tuple(x + y for x, y in zip(e, f))] += v * w
    return {k: v for k, v in c.items() if v}


def prod(ps, u):
    a = {(0,) * u: 1}
    for p in ps:
        a = mul(a, p)
    return a


def main():
    rng = Random(607)
    cases = masks = empty = 0
    for _ in range(5000):
        u = rng.randrange(1, 5)
        axis = rng.randrange(u)
        n = rng.randrange(7)
        one = {(0,) * u: 1}
        ps, full, raw = [], [], []
        for _ in range(n):
            l, r = {}, {}
            pos = rng.choice([False, True])
            for _ in range(rng.randrange(7)):
                e = tuple(rng.randrange(2) for _ in range(u))
                c = rng.randrange(-4, 5)
                if e[axis]:
                    r = add(r, {e: c})
                else:
                    l = add(l, {e: c})
            raw.append((pos, l, r))
            d = add(l, r)
            full.append(add(one, neg(d)) if pos else d)
            ps.append((add(one, neg(l)), neg(r)) if pos else (l, r))
        reference = add(one, neg(prod(full, u)))
        out = {}
        for bs in choices([False, True], repeat=n):
            expected = neg(prod([p[b] for p, b in zip(ps, bs)], u))
            expected = expected if any(bs) else add(one, expected)
            local = neg(prod([
                ({(0,) * u: -1 if pos else 1} if b else
                 add(one, neg(l)) if pos else l)
                for (pos, l, r), b in zip(raw, bs)
            ], u))
            local = local if any(bs) else add(one, local)
            actual = mul(local, prod([r for (pos, l, r), b in zip(raw, bs) if b], u))
            assert actual == expected, (raw, bs, actual, expected)
            out = add(out, expected)
            masks += 1
        assert out == reference, (raw, out, reference)
        cases += 1
        empty += n == 0
    print(f"{cases} clauses, {masks} selected masks, {empty} empty clauses passed")


if __name__ == "__main__":
    main()
