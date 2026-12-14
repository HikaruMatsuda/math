#!/usr/bin/env python3
"""Exact T2 auxiliary-prime window census. Requires python-flint >=0.9.0.
Alternate calculation of block profiles using the lower-weight reflection identity.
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


def count_all(ell):
    f=system(ell)
    low={}
    for u in range(4,ell+2,2):
        p=f(u); row=Counter()
        for g,e in p.factor()[1]: row[g.degree()]+=e
        assert sum(i*c for i,c in row.items())==dim(u)
        low[u]=row
    blocks=[]
    tot=Counter()
    for t in range(4,ell+4,2):
        if t==ell+3: row=low[ell+1]+Counter({1:1})
        elif t==4 or t==ell+1: row=low[ell-1]
        else: row=low[t-2]+low[ell+3-t]+Counter({1:1})
        assert sum(i*c for i,c in row.items())==dim(t+ell-1)-dim(t)
        blocks.append(row)
        tot.update(row)
    print("ell",ell,"total",sum(i*c for i,c in tot.items()),"max",max(tot),"LCM",math.lcm(*tot),flush=True)
    return low,blocks

def count_status(ell,Ds):
    low,blocks=count_all(ell)
    C=(ell**2-1)//24
    a=(ell+1)//2; h=ell-1
    for D in Ds:
        mass=[sum(i*c for i,c in ctr.items() if i>=D) for ctr in blocks]
        tot=sum(mass)
        if not tot: continue
        lm,ln,lk=tot,C,None
        om,on,ok=tot,C,None
        for p in range(a-1):
            s=4+2*p
            j0=(14002-s+h-1)//h
            x=sum(mass[(p-i)%a] for i in range(j0))
            y=sum(i*c for i,c in low[s].items() if i>=D)
            for j in range(j0,j0+a):
                k=s+j*h
                d=dim(k)
                if x*ln<lm*d: lm,ln,lk=x,d,k
                if (x+y)*on<om*d: om,on,ok=x+y,d,k
                x+=mass[(p-j)%a]
        print(f"{D} {tot}/{C}={tot/C:.5f} old={lm}/{ln} at {lk}, new={om}/{on}={om/on:.5f} at {ok}",flush=True)
for ell in map(int,sys.argv[1:] or [2003]): count_status(ell,[2,10,15,20,30,50,60,100,150])

