"""Sufficient exact group-theoretic conditions on squarefree local cycle types."""
from sympy import divisors, isprime

def summary(d, entries):
    poss=(1<<(d+1))-1
    blocks=[int(a) for a in divisors(d) if 1<a<d]
    pcs=[]
    odd=[]
    for ell,ds in entries:
        assert all(a>0 for a in ds) and sum(ds)==d
        local=1
        for a in ds:local|=local<<a
        poss &= local
        # A j-cycle over a block orbit of length t projects onto those t
        # blocks, visiting j/t points of each.
        blocks=[b for b in blocks if all(
            any(t<=d//b and j//t<=b for t in divisors(j))
            for j in ds)]
        pcs.extend((ell,p) for p in ds if p<=d-3 and isprime(p)
                   and sum((a%p==0) for a in ds)==1)
        if (d-len(ds))%2: odd.append(ell)
    return poss,blocks,pcs,odd

def certified(d, entries):
    poss,blocks,pcs,odd=summary(d,entries)
    return poss.bit_count()==2 and not blocks and bool(pcs) and bool(odd)
