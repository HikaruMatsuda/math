"""Finite cross-checks for the parity notes (Python 3; no dependencies).

Not a proof of the modular-form prerequisites or any asymptotic statement.
"""
from math import gcd, isqrt


def generalized_pentagonal(limit):
    k = 1
    while k * (3 * k - 1) // 2 <= limit:
        yield k * (3 * k - 1) // 2
        j = k * (3 * k + 1) // 2
        if j <= limit:
            yield j
        k += 1


def partition_parity(limit):
    exponents = tuple(generalized_pentagonal(limit))
    out = [1] + [0] * limit
    for n in range(1, limit + 1):
        for e in exponents:
            if e > n:
                break
            out[n] ^= out[n - e]
    return exponents, out


def check_b9():
    exponents, unrestricted = partition_parity(50_001)
    count = 0
    for n in range(1, 50_002, 2):
        via_product = unrestricted[n]
        for e in exponents:
            if 9 * e > n:
                break
            via_product ^= unrestricted[n - 9 * e]
        m = (3 * n + 1) // 2
        ok = True
        for p in range(2, isqrt(m) + 1):
            if m % p:
                continue
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            if p % 9 in (1, 8):
                ok &= e % 2 == 0
            else:
                ok &= e % 3 != 2
        if m > 1 and m % 9 in (1, 8):
            ok = False
        assert via_product == ok, n
        count += 1
    print(f"b9: {count:,} odd indices through 50,001 agree")


def check_p2():
    counts = {}
    for t in range(1, 32, 2):
        coeff = [1] + [0] * 31
        for d in range(1, 32):
            for _ in range(t):
                for n in range(31, d - 1, -1):
                    coeff[n] ^= coeff[n - d]
        counts[t] = tuple(next(n for n in range(4 + j, 32, 4) if coeff[n])
                          for j in range(4))
    print(f"p=2: all {len(counts)} odd classes of exponents have four witnesses")


def check_tau():
    isprime = lambda n: n > 1 and all(n % d for d in range(2, isqrt(n) + 1))
    assert isprime(691) and isprime(6911) and 6911 % 691 == 1
    for ell, p in ((2, 1381), (3, 4583), (5, 89), (23, 271)):
        assert isprime(ell) and isprime(p)
        assert pow(p, ell, 691) == 1 and p % 691 != 1 and gcd(11, ell) == 1
    print("tau: all residue and prime-order witnesses agree")


if __name__ == "__main__":
    check_b9()
    check_p2()
    check_tau()
