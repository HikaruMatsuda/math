#!/usr/bin/env python3
"""Exact arithmetic for the lowest T_2 factor; Python 3 standard library only.

Run: python3 verify_simple_root.py
Independently builds q-series, triangularizes columns, and evaluates principal
minors. All computations use integers; the proof extending finite differences
to infinitely many weights is in maeda-simple-root.tex.
"""
from fractions import Fraction
from itertools import combinations
from math import comb
from functools import lru_cache

def check(x, data):
    if not x:
        raise ArithmeticError(data)

def v(n):
    n = abs(n)
    return (n & (-n)).bit_length() - 1 if n else float("inf")

N = 16
one = [1]+[0]*N

def mul(f,g):
    return [sum(f[i]*g[t-i] for i in range(t+1)) for t in range(N+1)]

def series(a,w):
    return [1] + [a*sum(i**w for i in range(1,t+1) if not t%i) for t in range(1,N+1)]

E4,E6 = series(240,3),series(-504,5)
delta = []
for t,u in zip(mul(mul(E4,E4),E4),mul(E6,E6)):
    check((t-u)%1728 == 0,(t,u))
    delta.append((t-u)//1728)
check(delta[0:3]==[0,1,-24],delta)

@lru_cache(None)
def pow4(n):
    check(n>=0,n)
    return one if not n else mul(E4,pow4(n-1))

def matrix(A,b,d,full):
    D=one
    basis=[]
    for j in range(1,d+1):
        D=mul(D,delta)
        basis.append(mul(mul(D,pow4(A-3*j)),E6 if b else one))
    cols=[]
    for j,F in enumerate(basis,1):
        check(F[:j+1]==[0]*j+[1],(A,b,j))
        out=[]
        for i in range(1,d+1):
            x=F[2*i]
            if full and i%2==0:
                x += (1 << (4*A+6*b-1))*F[i//2]
            x -= sum(c*G[i] for c,G in zip(out,basis))
            out.append(x)
        cols.append(out)
    return cols  # transpose; principal determinants unchanged

def det(M):
    if not M: return 1
    return sum((-1)**i*a*det([row[:i]+row[i+1:] for row in M[1:]])
               for i,a in enumerate(M[0]) if a)

def coeff(M,j,maxsum=None):
    return sum(det([[M[u][w] for w in I] for u in I])
               for I in combinations(range(len(M)),j)
               if maxsum is None or sum(I)+j<=maxsum)

# b,j,L, binomial-basis coefficients mod 2^L. N_j controls degree.
certs=[
    (0,1,7,[24,-16]),
    (0,2,13,[1024,3072]),
    (0,3,22,[0,2**21,2**21]),
    (0,4,37,[]),
    (1,1,9,[288,240,256]),
    (1,2,15,[8192,0,20480,24576]),
    (1,3,26,[0]+[2**25]*4),
    (1,4,41,[0]*5+[2**40]*2),
]

def rhs(A,c):
    return sum(x*comb(A,j) for j,x in enumerate(c))

def universal():
    for b,j,L,c in certs:
        bound=(L-1+j)//3
        check(len(c)<=bound+1,(b,j,L))
        check(bound-j*(j-1)//2<=8,(j,L))
        diffs=[]
        for A in range(24,25+bound):
            U=matrix(A,b,8,False)
            target=rhs(A,c)
            val=coeff(U,j,bound)
            check((val-target)%(2**L)==0,(A,b,j,L,val,target))
            diffs.append(val-target)
        n=0
        while diffs:
            check(diffs[0]%(2**L)==0,(b,j,L,n))
            diffs=[t-s for s,t in zip(diffs,diffs[1:])]
            n+=1
        print(f'b={b}, j={j}: mod 2^{L}, degree <= {bound}; {n} consecutive values verified')

def classify(A,t,e):
    # Unramified residual extension when the scaled trace is odd.
    check(A%4==2,A)
    if A%8==6:
        check(t%128==64 and e%8192==4096,(A,t,e))
        return "unramified (residual)"
    check(t%128==0 and e%4096==0,(A,t,e))
    D=((t//128)**2-e//4096)%8
    check(D=={2:1,10:6,18:5,26:6}[A%32],(A,t,e,D))
    return {1:"split",5:"unramified",6:"ramified"}[D]

def exact_small_weights():
    count=0
    for A in range(6,24):
        for b in (0,1):
            d=A//3; k=4*A+6*b
            M=matrix(A,b,d,True)
            e=[coeff(M,i) for i in range(d+1)]
            lo=min(Fraction(v(e[j]),j) for j in range(1,d+1) if e[j])
            h=max(j for j in range(1,d+1) if v(e[j])==j*lo)
            expected=(3,1) if not b else (4,1) if A%2 else (5,1) if A%4==0 else (6,2)
            check((lo,h)==expected,(k,lo,h))
            tag="simple"
            if h==2:
                check(all(v(e[j])>=12+9*(j-2) for j in range(3,d+1)),(k,e))
                tag=classify(A,e[1],e[2])
            count+=1
            print(f'k={k:2}, d={d}: lowest {lo}, multiplicity {h}; {tag}')
    check(count==36,count)

if __name__=="__main__":
    universal()
    for A in range(2,32,4):
        print(f'A={A} mod 32: {classify(A,rhs(A,certs[4][-1]),rhs(A,certs[5][-1]))}')
    exact_small_weights()
    print("All certificates passed.")
