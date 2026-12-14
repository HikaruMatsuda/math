#!/usr/bin/env python3
"""Exact T2 auxiliary-prime window census. Requires python-flint >=0.9.0.
For even t=4,...,ell+3 (once per t mod ell+1) compute F_{2,t+ell-1}/F_{2,t}.
Includes multiplicities; the factor-degree profile is periodic with period ell+1.
"""
import argparse
import math
import sys
from collections import Counter
from flint import nmod_mat, nmod_poly

def dim(k):
    return k//12 - int(k%12==2)

def eisenstein(n, power, coefficient):
    a = [1]+[0]*n
    for d in range(1, n+1):
        x = coefficient*d**power
        for j in range(d,n+1,d):
            a[j] += x
    return a

def system(ell):
    n = 2*dim(2*ell+2)+4
    e4 = nmod_poly(eisenstein(n,3,240),ell)
    e6 = nmod_poly(eisenstein(n,5,-504),ell)
    e43 = e4.pow_trunc(3,n+1)
    delta = (e43-e6.pow_trunc(2,n+1))*pow(1728,-1,ell)
    ratio = delta.mul_low(e43.inverse_series_trunc(n+1),n+1)
    def charpoly(k):
        d=dim(k)
        if d==0: return nmod_poly([1],ell)
        b=int(k%4==2)
        row=e4.pow_trunc((k-6*b)//4,2*d+1)
        if b: row=row.mul_low(e6,2*d+1)
        p2=pow(2,k-1,ell)
        A=[]; B=[]
        for _ in range(d):
            row=row.mul_low(ratio,2*d+1)
            a=[int(row[i]) for i in range(1,d+1)]
            y=[int(row[2*i])+(p2*a[i//2-1] if i%2==0 else 0) for i in range(1,d+1)]
            A.extend(a)
            B.extend(y)
        # row convention B = M A, M is transpose of column convention.
        return (nmod_mat(d,d,B,ell) * nmod_mat(d,d,A,ell).inv()).charpoly()
    return charpoly

def census(ell):
    assert ell>=5 and all(ell%i for i in range(2, math.isqrt(ell)+1))
    f=system(ell)
    total=Counter()
    for k in range(4,ell+4,2):
        a=f(k)
        b=f(k+ell-1)
        q,r=divmod(b,a)
        assert r.is_zero()
        assert q.degree()==dim(k+ell-1)-dim(k)
        factors=q.factor()[1]
        assert sum(g.degree()*e for g,e in factors)==q.degree()
        row=Counter()
        for g,e in factors: row[g.degree()]+=e
        total.update(row)
        yield k,row
    assert sum(i*c for i,c in total.items())==(ell**2-1)//24
    return total


def bounds(ell, Dlist, K=14002):
    rows=[c for t,c in census(ell)]
    a=(ell+1)//2
    assert len(rows)==a
    h=ell-1
    L=a*h
    C=L//12
    allt=Counter()
    for c in rows: allt.update(c)
    print(f"ell={ell}: all {sum(i*c for i,c in allt.items())},max={max(allt)} LCM {math.lcm(*allt)}",flush=True)
    # For k>=K we certify a count using only complete filtration blocks.
    for D in Dlist:
        mass=[sum(i*c for i,c in row.items() if i>=D) for row in rows]
        total=sum(mass)
        if not total: continue
        m,n=total,C
        opt=None
        for pos in range(a-1):
            s=4+2*pos
            j0=max(0,(K-s+h-1)//h)
            x=sum(mass[(pos-j)%a] for j in range(j0))
            for j in range(j0,j0+a):
                k=s+j*h
                d=dim(k)
                if x*n<m*d:
                    m,n,opt=x,d,k
                x+=mass[(pos-j)%a]
        print(f"D={D:3d} asymptotic={total:6d}/{C}={total/C:.6f} min={m}/{n}={m/n:.6f} at k={opt}",flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("ell",nargs="*",type=int,default=[1009])
    ap.add_argument("--threshold",type=int,default=14002,help="minimum target even weight")
    ap.add_argument("--degrees",nargs="+",type=int,default=[2,5,10,15,20,25,30,40,50,60,75,100,120])
    args=ap.parse_args()
    assert args.threshold>=24 and args.threshold%2==0
    for ell in args.ell: bounds(ell,args.degrees,args.threshold)

