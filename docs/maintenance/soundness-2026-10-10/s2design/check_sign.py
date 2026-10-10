"""Which oracle sign does the program's outcome predicate ehGoodPair(d*j + 2^m*k) fit?

Exact two-register Fourier distribution of sum_{a<2^(l+m), b<2^l} |a,b>|g^(a + s*d*b) mod N>,
for s = +1 (the program computes g^x * h^y, the witness has h = g^d) and s = -1 (Ekera-Hastad's
label g^(a - d*b), the form of FormalRV.Shor.EkeraHastad.ModularFourier.modular_fourier_sum_eq_ehProb).
"""
import cmath
from collections import defaultdict


def bmod_abs(u, n):
    u %= n
    return u if u < (n + 1) // 2 else n - u


def good(m, l, d, j, k):
    return bmod_abs(d * j + 2 ** m * k, 2 ** (l + m)) <= 2 ** (m - 2)


def mass(N, g, d, l, m, sign):
    A, B = 2 ** (l + m), 2 ** l
    fib = defaultdict(list)
    for a in range(A):
        for b in range(B):
            fib[pow(g, a + sign * d * b, N) if a + sign * d * b >= 0 else
                pow(pow(g, -1, N), -(a + sign * d * b), N)].append((a, b))
    tot = 0.0
    for j in range(A):
        for k in range(B):
            if j == 0 or not good(m, l, d, j, k):
                continue
            p = 0.0
            for pts in fib.values():
                s = sum(cmath.exp(2j * cmath.pi * (a * j / A + b * k / B)) for a, b in pts)
                p += abs(s) ** 2
            tot += p / (A * B) ** 2
    return tot


if __name__ == "__main__":
    # N = 11 * 23, g = 2 (order 110), small EH-shaped instance with d < 2^m
    N, g, l, m = 1009 * 1013, 3, 2, 4
    for d in (5, 9):
        print(f"d={d}: P[good, j!=0] with label g^(a+db): {mass(N, g, d, l, m, +1):.4f}; "
              f"with label g^(a-db): {mass(N, g, d, l, m, -1):.4f}")
