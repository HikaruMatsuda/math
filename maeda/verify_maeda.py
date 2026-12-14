#!/usr/bin/env python3
"""Exact level-one T_2 witnesses. Requires Python 3 and SymPy."""
import argparse
import csv
import sys
from functools import reduce
import sympy as S

X = S.Symbol("x")

def matrix(k, p=2):
    d = k//12 - int(k % 12 == 2)
    if d < 1 or k % 2:
        raise ValueError("expected even weight with positive cusp dimension")
    n = p*d
    one = [1] + [0]*n

    def mul(f,g):
        return [sum(f[j]*g[i-j] for j in range(i+1)) for i in range(n+1)]

    def pw(f,j):
        return reduce(mul,[f]*j,one)

    e4 = [1] + [240*sum(t**3 for t in S.divisors(i)) for i in range(1,n+1)]
    # Use the product for Delta, independently of the E4/E6 identity.
    delta = [0,1]+[0]*(n-1)
    for t in range(1,n):
        u = [0]*(n+1)
        for j in range(min(24,n//t)+1):
            u[j*t] = (-1)**j*int(S.binomial(24,j))
        delta = mul(delta,u)
    e6 = [1] + [-504*sum(t**5 for t in S.divisors(i)) for i in range(1,n+1)]
    forms = []
    for j in range(1,d+1):
        w = k-12*j
        b = int(w % 4 == 2)
        a = (w-6*b)//4
        assert a >= 0
        forms.append(mul(mul(pw(delta,j),pw(e4,a)),pw(e6,b)))
    cols = []
    for f in forms:
        y = [f[p*i]+(p**(k-1)*f[i//p] if i%p==0 else 0) for i in range(1,d+1)]
        coeff = []
        for i in range(d):
            coeff.append(y[i]-sum(coeff[j]*forms[j][i+1] for j in range(i)))
        cols.append(coeff)
    return S.Matrix(d,d,lambda i,j:cols[j][i])

def witnesses(poly):
    d=poly.degree()
    cert={}
    for ell in S.primerange(2,3000):
        f=S.Poly(poly.as_expr(), X, modulus=ell)
        # Determine squarefree factor degrees by gcds with x^(ell^i)-x.
        if S.gcd(f,f.diff()).degree() != 0:
            continue
        x=S.Poly(X,X,modulus=ell).rem(f)
        h=x
        degs=[]
        def modpow(b,e):
            acc=S.Poly(1,X,modulus=ell)
            while e:
                if e&1: acc=(acc*b).rem(f)
                b=(b*b).rem(f)
                e//=2
            return acc
        for i in range(1,d+1):
            h=modpow(h,ell)
            s=S.gcd(f,h-x).degree()
            r=s-sum(t for t in degs if i%t==0)
            assert r>=0 and r%i==0
            degs.extend([i]*(r//i))
        assert sum(degs)==d
        if degs==[d]: cert.setdefault("irreducible",(ell,degs))
        if degs==[1,d-1]: cert.setdefault("long",(ell,degs))
        if degs.count(2)==1 and all(t==2 or t%2 for t in degs):
            cert.setdefault("transposition",(ell,degs))
        if "irreducible" in cert and (d<=2 or len(cert)==3):
            return cert
    raise RuntimeError(f"missing witness at degree {d}: {cert}")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--max-weight",type=int,default=120)
    ap.add_argument("--weight",type=int)
    a=ap.parse_args()
    if a.weight:
        A=matrix(a.weight)
        print("T2 matrix =", A)
        f=A.charpoly(X).as_poly()
        print("Characteristic polynomial =", f.as_expr())
        print("Discriminant =", f.discriminant())
        if f.degree()>1: print("Witnesses =", witnesses(f))
        return
    w=csv.writer(sys.stdout,lineterminator="\n")
    w.writerow(["weight","dimension","irreducible_prime","long_cycle_prime","transposition_prime","transposition_factor_degrees"])
    for k in range(24,a.max_weight+1,2):
        if k//12-int(k%12==2)<2: continue
        f=matrix(k).charpoly(X).as_poly()
        c=witnesses(f)
        q,ds=c.get("transposition",("na",[]))
        w.writerow([k,f.degree(),c["irreducible"][0],c.get("long",("na",))[0],q,"+".join(map(str,ds))])

if __name__=="__main__": main()
