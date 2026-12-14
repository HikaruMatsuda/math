#!/usr/bin/env python3
"""Exact certificates for two distinct low 2-adic slopes.

Put next to verify_maeda.py. Run Python 3 without -O. The interpolation
samples below are matrix calculations, not checks of all higher weights.
For the proof of interpolation and truncation see maeda-two-slopes.tex.
"""
from fractions import Fraction
from math import comb
from verify_maeda import matrix, X
from sympy import Matrix

def v2(x):
    x=abs(int(x))
    return (x & -x).bit_length()-1 if x else float("inf")

def slopes(poly):
    vals = [v2(x) for x in poly.all_coeffs()]
    # Lower hull of (j, v(e_j)), j increasing from 0.
    out, first = [], 0
    while first < len(vals)-1:
        slope, last = min((Fraction(vals[j]-vals[first], j-first), j)
                          for j in range(first+1,len(vals)) if vals[j]!=float("inf"))
        out.extend([slope]*(last-first))
        first = last
    return out

def small():
    count=0
    for k in range(24,102,2):
        d=k//12-int(k%12==2)
        if not (2<=d<=7): continue
        count+=1
        ss=slopes(matrix(k).charpoly(X).as_poly())
        ts=sorted(set(ss))
        assert ts[0]<=6
        if k==30: assert ss==[6,6]
        else:
            assert len(ts)>=2 and ts[0]+3<=ts[1]<=14 and ts[1]*2<k-1, (k,ss)
        print(f"k={k}: " + ",".join(map(str,ss)))
    print(f"Exact small weights: {count}")

# Truncate the U-part to its first eight rows and columns, computing
# directly in q (no use of the level-2 parameter or moment recurrences).
N=16
def mul(f,g):
    return [sum(f[j]*g[n-j] for j in range(n+1)) for n in range(N+1)]

one=[1]+[0]*N
E4=[1]+[240*sum(j**3 for j in range(1,n+1) if n%j==0) for n in range(1,N+1)]
E6=[1]+[-504*sum(j**5 for j in range(1,n+1) if n%j==0) for n in range(1,N+1)]
Delta=[0,1]+[0]*(N-1)
for n in range(1,N):
    Delta=mul(Delta,[(-1)**(i//n)*comb(24,i//n) if i%n==0 else 0 for i in range(N+1)])
powers=[one]
for _ in range(240): powers.append(mul(E4,powers[-1]))
ds=[one]
for _ in range(8): ds.append(mul(Delta,ds[-1]))

def e(A,b):
    basis=[mul(mul(ds[j],powers[A-3*j]),E6 if b else one) for j in range(1,9)]
    cols=[]
    for f in basis:
        v=[]
        for m in range(1,9):
            v.append(f[2*m]-sum(v[j]*basis[j][m] for j in range(m-1)))
        cols.append(v)
    p=Matrix(cols).charpoly(X).all_coeffs()  # transpose is immaterial
    return [(-1)**j*int(p[j]) for j in range(5)]

def interpolation():
    # For each residue class A modulo 8 and fixed b, degree <=26
    # suffices for all four polynomial congruences after truncation.
    for b in (0,1):
        for c in range(8):
            if b==0:
                if c%4==0: j,w=2,10
                elif c%4==3: j,w=2,11
                else: j,w=3,21
            elif c==0: j,w=2,13
            elif c==7: j,w=2,12
            elif c<=4: j,w=3,25
            else: j,w=4,40
            for n in range(27):
                A=24+c+8*n
                es=e(A,b)
                assert v2(es[2]) >= (12 if b else 10), (A,b,es)
                assert v2(es[3]) >= (25 if b else 21), (A,b,es)
                assert v2(es[4]) >= (40 if b else 37), (A,b,es)
                if b and c%4==0: assert v2(es[2])>=13
                assert v2(es[j]) == w, (A,b,j,w,es)
                assert es[1]%128==(24+8*b-16*A)%128
            print(f"b={b}, A={c} mod 8: v(e_{j})={w}; 27 samples pass")
    print("All 432 interpolation samples pass.")

if __name__=="__main__":
    small()
    interpolation()

