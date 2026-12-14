#!/usr/bin/env python3
"""Check the finite arithmetic behind the uniform 2-adic slope bound."""
from math import comb, isqrt
from verify_maeda import matrix, X

N = 6  # g needs exponents at most 2*i, i <= 3.
one = [1] + [0]*N
def mul(a,b,n=N):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(n+1)]

def binom(a,j):
    return comb(a,j) if a>=0 else (-1)**j*comb(j-a-1,j)

def linpow(z,a):
    return [binom(a,j)*z**j for j in range(N+1)]

def moments():
    S = [one,[0,24,2048]+[0]*(N-2)]
    for _ in range(2,N+1):
        a=mul([0,48,4096]+[0]*(N-2),S[-1])
        S.append([a[i]+(S[-2][i-1] if i else 0) for i in range(N+1)])
    return S

def entry(A,b,i,j,S):
    g=mul(linpow(256,A-3*j),linpow(16,-A))
    g=mul(mul(g,linpow(-512,b)),linpow(-8,-b))
    # f=x(1+256 f)^3; Lagrange inversion gives the change of variable.
    return sum(
        sum(g[l-j]*S[l][u] for l in range(j,2*u+1))
        * (u*comb(3*i,i-u)*256**(i-u)//i)
        for u in range(1,i+1)
    )

def uniform_congruences():
    S=moments()
    for b in [0,1]:
        for A in range(5):
            m={(i,j):entry(A,b,i,j,S) for i in range(1,4) for j in range(1,4)}
            tr=(m[1,1]+m[2,2])%128
            e2=sum(m[1,1]*m[j,j]-m[1,j]*m[j,1] for j in (2,3))%8192
            assert tr == (24+8*b-16*A)%128
            assert e2 == (4096*comb(A,2) if b else 1024+3072*A)%8192
            print(f"b={b}, A={A}: tr mod128={tr}, e2 mod8192={e2}")

def small_slopes():
    def v2(x):
        n=abs(int(x))
        return (n&-n).bit_length()-1 if n else float("inf")
    for k in range(24,48,2):
        d=k//12-int(k%12==2)
        if d<2: continue
        f=matrix(k).charpoly(X).as_poly()
        vs=list(map(v2,f.all_coeffs()))
        diverse=any(v*d < i*vs[-1] for i,v in enumerate(vs) if 0<i<d)
        low=any(2*v<i*(k-1) for i,v in enumerate(vs) if i)
        assert low and diverse==(k!=30)
        print(f"k={k}: {vs}; {'two slopes or more' if diverse else 'one slope'}")


def weight30_certificate():
    assert matrix(30).charpoly(X).as_poly().all_coeffs() == [1,-8640,-454569984]
    P,Q=1179649,2**17
    assert P-1==36*32768
    assert all(P%i for i in range(2,isqrt(P)+1))
    a,b=790082,389702
    assert (a+b-135)%P==(a*b+110979)%P==0 and a!=b
    f,g,h,i=1042034,927697,668608,900743
    assert (f+g-a)%P==(f*g-Q)%P==(h+i-b)%P==(h*i-Q)%P==0
    assert f!=g and h!=i and all(0<u<P for u in (f,g,h,i))
    assert 135**2+110979==4*32301
    for t in range(3,36,6):
        e=32768*t+1
        u=(pow(f,e,P)-pow(g,e,P))*pow(f-g,-1,P)%P
        v=(pow(h,e,P)-pow(i,e,P))*pow(h-i,-1,P)%P
        assert u!=v
        print(f"k=30, t={t}: {u}, {v}")

if __name__=="__main__":
    uniform_congruences()
    small_slopes()
    weight30_certificate()
