#!/usr/bin/env python3
"""Compute modular T2 characteristic polynomials and exact group witnesses.
Requires Python 3, SymPy, python-flint. No known rational factorization assumed.
"""
import argparse
from collections import Counter
import time
from flint import nmod_poly, nmod_mat
from sympy import isprime, primerange
from group_logic import certified

def charpoly_T2(k,l):
    assert k%2==0 and k>=24 and l>=5 and isprime(l)
    d=k//12-int(k%12==2)
    N=2*d+1
    e4s=[1]+[0]*(N-1)
    e6s=[1]+[0]*(N-1)
    for a in range(1,N):
        u=240*pow(a,3,l)%l
        v=-504*pow(a,5,l)%l
        for j in range(a,N,a):
            e4s[j]=(e4s[j]+u)%l
            e6s[j]=(e6s[j]+v)%l
    e4,e6=nmod_poly(e4s,l),nmod_poly(e6s,l)
    e4cube=e4.pow_trunc(3,N)
    delta=(e4cube-e6.pow_trunc(2,N))*pow(1728,-1,l)
    b=int(k%4==2)
    a=(k-6*b)//4
    H=e4.pow_trunc(a,N).mul_low(e6.pow_trunc(b,N),N)
    y=delta.right_shift(1).mul_low(e4cube.inverse_series_trunc(N-1),N-1)
    cols0,cols1=[],[]
    w=pow(2,k-1,l)
    for j in range(1,d+1):
        H=H.mul_low(y,N-j)
        jet=[0]*j+[int(x) for x in H.coeffs()]
        jet.extend([0]*(N-len(jet)))
        cols0.append(jet[1:d+1])
        cols1.append([(jet[2*i]+(w*jet[i//2] if i%2==0 else 0))%l for i in range(1,d+1)])
    M0=nmod_mat(cols0,l).transpose()
    M1=nmod_mat(cols1,l).transpose()
    return M0.solve(M1).charpoly()

def run(k,span,start):
    d=k//12-int(k%12==2)
    possible=(1<<(d+1))-1
    long,odd=None,None
    entries=[]
    for p in list(primerange(start,start+span)):
        t=time.monotonic()
        f=charpoly_T2(k,p)
        if not f.gcd(f.derivative()).is_one():
            print(f"{p}: repeated; {time.monotonic()-t:.2f}s",flush=True)
            continue
        factors=f.factor()[1]
        ds=sorted(g.degree() for g,e in factors)
        assert sum(ds)==d and all(e==1 for g,e in factors)
        bits=1
        for j in ds: bits|=bits<<j
        possible &= bits
        pc=[j for j in ds if d/2<j<=d-3 and isprime(j)]
        if pc and long is None: long=(p,pc[0])
        if (d-len(ds))%2 and odd is None: odd=p
        print(f"{p}: {ds}; common proper degrees={possible.bit_count()-2}; long={long}; odd={odd}; {time.monotonic()-t:.2f}s",flush=True)
        entries.append((p,ds))
        if certified(d,entries):
            print("CERTIFIED irreducible and S_d",flush=True)
            break

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("weight",type=int)
    ap.add_argument("--span",type=int,default=600)
    ap.add_argument("--start",type=int)
    a=ap.parse_args()
    run(a.weight,a.span,a.start or a.weight+70)
