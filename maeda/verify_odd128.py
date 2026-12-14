#!/usr/bin/env python3
"""Weight representatives for the odd-index modulo-128 congruence.
All coefficients through the level-4 bound K/2 are checked in integers.
No third-party packages required.
"""
from math import comb

def mul(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]

def sigma(n,k):
    return sum(j**k for j in range(1,n+1) if n%j==0)

def run():
    N=23
    E4=[1]+[240*sigma(n,3) for n in range(1,N+1)]
    E6=[1]+[-504*sigma(n,5) for n in range(1,N+1)]
    D=[0,1]+[0]*(N-1)
    for i in range(1,N):
        D=mul(D,[(-1)**(j//i)*comb(24,j//i) if j%i==0 else 0 for j in range(N+1)])
    assert all(D[n]%8==0 for n in range(0,N+1,2))
    passed=0
    for b in (0,1):
        f=D if b==0 else mul(D,E6)
        for a in range(8):
            K=12+4*a+6*b
            for n in range(1,K//2+1,2):
                assert (f[n]-sigma(n,K-1))%128==0,(a,b,K,n)
                passed+=1
            print(f"a={a}, b={b}, K={K}: all odd n <= {K//2} pass")
            f=mul(f,E4)
    print(f"All 16 weight representatives pass ({passed} odd coefficients).")

if __name__=="__main__":
    run()

