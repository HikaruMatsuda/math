#!/usr/bin/env python3
"""Replay the selected large-weight certificates, using an independent Delta
recurrence and a matrix minimal polynomial instead of the search charpoly."""
import argparse
import json
from collections import Counter
from functools import lru_cache
from flint import nmod_mat,nmod_poly
from sympy import isprime
from group_logic import certified

@lru_cache(None)
def sigma(N,power,l):
    s=[0]*N
    for a in range(1,N):
        u=pow(a,power,l)
        for m in range(a,N,a):
            s[m]=(s[m]+u)%l
    return s

def alternate(k,l):
    d=k//12-int(k%12==2)
    N=2*d+1
    s1=sigma(N,1,l)
    s3=sigma(N,3,l)
    s5=sigma(N,5,l)
    e4=nmod_poly([1]+[(240*s3[i])%l for i in range(1,N)],l)
    e6=nmod_poly([1]+[(-504*s5[i])%l for i in range(1,N)],l)
    DD=[0,1]+[0]*(N-2)
    # q d Delta/dq = E_2 Delta, a consequence of the product formula.
    for n in range(2,N):
        assert n-1<l
        DD[n]=(-24*sum(s1[a]*DD[n-a] for a in range(1,n))*pow(n-1,-1,l))%l
    D=nmod_poly(DD,l)
    dpow=nmod_poly([1],l)
    before,after=[],[]
    b=int(k%4==2)
    for j in range(1,d+1):
        dpow=dpow.mul_low(D,N)
        E=e4.pow_trunc((k-6*b-12*j)//4,N)
        if b: E=E.mul_low(e6,N)
        jet=dpow.mul_low(E,N)
        before.append([int(jet[i]) for i in range(1,d+1)])
        after.append([(int(jet[2*i])+pow(2,k-1,l)*int(jet[i//2])*(i%2==0))%l for i in range(1,d+1)])
    A=nmod_mat(before,l).transpose().solve(nmod_mat(after,l).transpose())
    F=A.minpoly()
    assert F.degree()==d and F.leading_coefficient()==1
    assert F.gcd(F.derivative()).is_one()
    x=nmod_poly([0,1],l)
    # Independently find all factor degrees with Frobenius gcds, without factor().
    # Each expected degree d_i is checked using the irreducibility of its d_i-part
    # and no leftover via factor-degree counting.
    return F,x

def check_types(F,x,l,expected):
    remain=F
    factors=Counter(expected)
    # If factors of degrees j not in the list exist, they cannot survive the
    # complete-degree check below; remove expected degrees in increasing order.
    for j,freq in sorted(factors.items()):
        exp=l**j
        G=remain.gcd(x.pow_mod(exp,remain)-x)
        assert G.degree()==j*freq,(j,freq,G.degree())
        # Any proper divisor of j divides j/p for some prime p|j.
        for p in range(2,j+1):
            if j%p==0 and isprime(p):
                assert G.gcd(x.pow_mod(l**(j//p),G)-x).is_one()
        remain, rem=divmod(remain,G)
        assert rem.is_zero()
    assert remain.degree()==0

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("weights",nargs="*",type=int)
    a.add_argument("--factor",action="store_true",help="use exact FLINT factor() for the second run rather than the more expensive separate gcd method")
    a.add_argument("--data",default="maeda-large-certificates.json")
    args=a.parse_args()
    data=json.load(open(args.data))
    for row in data:
        k,d=row["weight"],row["dimension"]
        if args.weights and k not in args.weights: continue
        possible=(1<<(d+1))-1
        long,odd=False,False
        for l,expected in row["types"]:
            assert isprime(l) and len(expected)>0 and sum(expected)==d
            F,x=alternate(k,l)
            if args.factor:
                factors=F.factor()[1]
                assert all(e==1 for f,e in factors) and sorted(f.degree() for f,e in factors)==expected
            else:
                check_types(F,x,l,expected)
            bits=1
            for a in expected: bits|=bits<<a
            possible&=bits
            long|=any(d/2<a<=d-3 and isprime(a) for a in expected)
            odd|=bool((d-len(expected))%2)
            print(f"k={k}, ell={l}: OK",flush=True)
        assert certified(d,row["types"])
        print(f"k={k}, dimension={d}: INDEPENDENTLY VERIFIED",flush=True)
if __name__=="__main__":main()
