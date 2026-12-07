"""Independent tiny-fixture audit of the written GIR identities, not Lean replay."""
from itertools import product, combinations
from math import comb
from random import Random


def audit_rir():
    checks = 0
    for k in range(1, 6):
        slots = [sum(1 << i for i in s) for s in combinations(range(2*k), k)]
        for r in range(k):
            for s in slots:
                for t in slots:
                    m = (s & ~t).bit_count()
                    direct = sum((-1)**j * comb(m,j) for j in range(r+1,m+1))
                    closed = 0 if m <= r else (-1)**(r+1)*comb(m-1,r)
                    advice = sum((-1)**j * comb(m,j) for j in range(min(m,r)+1))
                    assert direct == closed and advice + direct == int(s == t)
                    checks += 1
    return checks


def audit_contraction():
    rng = Random(20261207)
    u=4; zero=(0,)*u
    def add(p,q):
        z=p.copy()
        for e,c in q.items():
            z[e]=z.get(e,0)+c
            if not z[e]: del z[e]
        return z
    def mul(p,q):
        z={}
        for e,c in p.items():
            for f,d in q.items():
                z=add(z,{tuple(a+b for a,b in zip(e,f)):c*d})
        return z
    def scalar(c): return {zero:c} if c else {}
    def prod(ps):
        z=scalar(1)
        for p in ps: z=mul(z,p)
        return z
    def neg(p): return {e:-c for e,c in p.items()}
    count=owned_later=negative=equal_label=0
    for case in range(80):
        # Each two-slot block uses the two addresses 1100 and 1010,
        # r=0. The decoder is x_j = eta - x_other. Swapping the
        # endpoint labels establishes the two-local support property.
        n=2; masks=[(1,1,0,0),(1,0,1,0)]
        left=tuple(rng.randrange(2) for _ in range(u))
        right=tuple(rng.randrange(2) for _ in range(u))
        vs=[tuple(right[a] if s[a] else left[a] for a in range(u)) for s in masks]
        ps=[tuple(left[a] if s[a] else right[a] for a in range(u)) for s in masks]
        # Two unary clauses, with either distinct variables or an aliased
        # slot when their full addresses coincide. One unused variable is kept.
        alias=vs[0]==vs[1] and case%2==0
        ids=[0,0 if alias else 1]
        signs=[rng.choice([False,True]) for _ in range(2)]
        marks=[tuple(int(a!=b) for a,b in zip(ps[i],vs[1-i])) for i in range(2)]
        xs=list(product(range(2),repeat=n))
        refcount=sum(all(x[j]==s for j,s in zip(ids,signs)) for x in xs)
        if any(left[a]==right[a] for a in range(u)): equal_label+=1
        total=0
        for eta in range(3):
            reference={}
            for x in xs:
                if sum(x[j] for j in ids)!=eta: continue
                zs=[add(scalar(eta),{marks[i]:-x[ids[1-i]]} if x[ids[1-i]] else {}) for i in range(2)]
                reference=add(reference,prod(z if sign else add(scalar(1),neg(z)) for z,sign in zip(zs,signs)))
            # cap=1 gives owner existence: total degree <=4 < 8.
            cap=1; reconstructed={}
            for a in range(u):
                trunc={}
                for gamma in range(3):
                    for mask in product(range(2),repeat=2):
                        if sum(mask)>cap: continue
                        factors=[]
                        for color in range(2):
                            variables=[j for j in range(n) if vs[j][a]==color]
                            local={}
                            for bits in product(range(2),repeat=len(variables)):
                                x=dict(zip(variables,bits))
                                lv=sum(x.get(ids[i],0) for i,s in enumerate(masks) if not s[a])
                                rv=sum(x.get(ids[i],0) for i,s in enumerate(masks) if s[a])
                                if color==left[a] and lv!=gamma: continue
                                if color==right[a] and gamma+rv!=eta: continue
                                fs=[]
                                for i in range(2):
                                    remote=bool(marks[i][a]); z=scalar(eta)
                                    if not remote and x.get(ids[1-i],0): z=add(z,{marks[i]:-1})
                                    if ps[i][a]==color:
                                        fs.append(scalar(1 if signs[i] else -1) if mask[i] else (z if signs[i] else add(scalar(1),neg(z))))
                                    if mask[i] and vs[i][a]==color:
                                        fs.append({marks[i]:-1} if remote and x.get(ids[1-i],0) else {})
                                local=add(local,prod(fs))
                            factors.append(local)
                        trunc=add(trunc,prod(factors))
                expected={e:c for e,c in reference.items() if e[a]<=cap}
                assert trunc==expected,(case,eta,a,trunc,expected)
                count+=1
                for e,c in trunc.items():
                    owner=next(i for i,v in enumerate(e) if v<=cap)
                    if owner==a:
                        reconstructed=add(reconstructed,{e:c})
                        owned_later+=int(a>0); negative+=int(c<0)
            assert reconstructed==reference
            total+=sum(reconstructed.values())
        assert total==refcount,(case,total,refcount)
    assert owned_later and negative and equal_label
    return count,owned_later,negative,equal_label


if __name__=='__main__':
    print('RIR coefficient cases:',audit_rir())
    print('axis/fibre comparisons, non-first ownership, negative owned coefficients, equal-label fixtures:',audit_contraction())
