"""Independent exact-coefficient oracle for full selection and cluster grouping.

Tests algebra and occurrence preservation, not decoder correctness or complexity.
"""
from collections import Counter
from itertools import product as masks
from random import Random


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


def main():
    rng = Random(60728)
    counts = Counter()
    for _ in range(2000):
        u, g = rng.randrange(1, 4), rng.randrange(1, 5)
        axis = rng.randrange(u)
        nr, nv = rng.randrange(5), rng.randrange(1, 5)
        rows = [tuple(rng.randrange(g) for _ in range(u)) for _ in range(nr)]
        vs = [tuple(rng.randrange(g) for _ in range(u)) for _ in range(nv)]
        one = {(0,) * u: 1}
        incidences = []
        for _ in range(rng.randrange(8) if nr else 0):
            if incidences and rng.randrange(4) == 0:
                incidences.append(rng.choice(incidences))
                continue
            r, j, pos = rng.randrange(nr), rng.randrange(nv), bool(rng.randrange(2))
            local, remote = {}, {}
            for _ in range(rng.randrange(4)):
                degree = tuple(int(a != b) for a, b in zip(rows[r], vs[j]))
                term = {degree: rng.randrange(-3, 4)}
                if degree[axis]:
                    remote = add(remote, term)
                else:
                    local = add(local, term)
            local = add(local, {(0,) * u: rng.randrange(-2, 3)})
            incidences.append((r, j, pos, local, remote))
        rng.shuffle(incidences)
        ref_rows = []
        for r in range(nr):
            unsat = []
            for rr, j, pos, l, q in incidences:
                if r == rr:
                    d = add(l, q)
                    unsat.append(add(one, neg(d)) if pos else d)
            ref_rows.append(add(one, neg(prod(unsat, u))))
        reference = prod(ref_rows, u)
        total = {}
        for bs in masks((False, True), repeat=len(incidences)):
            local_rows = []
            for r in range(nr):
                factors, any_selected = [], False
                for (rr, j, pos, l, q), b in zip(incidences, bs):
                    if rr != r:
                        continue
                    any_selected |= b
                    factors.append({(0,) * u: -1 if pos else 1} if b else
                                   add(one, neg(l)) if pos else l)
                p = neg(prod(factors, u))
                local_rows.append(p if any_selected else add(one, p))
            cluster = []
            for c in range(g):
                factors = [p for addr, p in zip(rows, local_rows) if addr[axis] == c]
                factors += [q for (r, j, pos, l, q), b in zip(incidences, bs)
                            if b and vs[j][axis] == c]
                cluster.append(prod(factors, u))
            total = add(total, prod(cluster, u))
            counts['masks'] += 1
        assert total == reference, (rows, vs, axis, incidences, total, reference)
        counts['formulas'] += 1
        counts['empty_rows'] += any(not any(i[0] == r for i in incidences) for r in range(nr))
        counts['empty_clusters'] += any(not any(a[axis] == c for a in rows + vs) for c in range(g))
        counts['repeated_incidences'] += any(incidences[i] in incidences[:i] for i in range(len(incidences)))
        counts['empty_inputs'] += nr == 0
    print(dict(counts))


if __name__ == '__main__':
    main()
