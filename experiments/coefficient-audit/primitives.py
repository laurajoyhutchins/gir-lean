"""Shared exact operations for the two finite coefficient audit protocols."""
from collections import Counter
from itertools import product

def words(n): return product((0,1),repeat=n)
def add(a,b):
    c=Counter(a); c.update(b); return {e:v for e,v in c.items() if v}
def scale(a,v): return {e:c*v for e,c in a.items() if c*v}
def mul(a,b):
    c=Counter()
    for e,v in a.items():
        for f,w in b.items(): c[tuple(x+y for x,y in zip(e,f))]+=v*w
    return {e:v for e,v in c.items() if v}
def prod(ps,z):
    a={z:1}
    for p in ps: a=mul(a,p)
    return a

def swap(s,l,r): return tuple(y if b else x for b,x,y in zip(s,l,r)),tuple(x if b else y for b,x,y in zip(s,l,r))
def disj(s,t): return not any(a and b for a,b in zip(s,t))
def signed(s,f): return sum((-1)**sum(w)*f(w) for w in words(len(s)) if all(a<=b for a,b in zip(w,s)))
def coeff(s,t,d): return signed(s,lambda w: int(sum(w)>d and disj(w,t) and sum(a and not b for a,b in zip(s,t))>d))
