"""Compute idealMass (TopRow3.lean:44) = sum over EH good pairs with j != 0 of ehProb,
and the mass a uniformly random readout puts on the same event, for small (l, m, d).
ehProb: FormalRV/Shor/EkeraHastad/EkeraEndToEnd.lean:22; ehE/ehBe: Shor/CFS/EkeraLemma7.lean:193-199;
EHGoodPair: Shor/EkeraHastad/EkeraHastad.lean:16 (cresid = Int.bmod)."""
import cmath, math, sys

def bmod(u, n):
    r = u % n
    return r - n if r >= (n + 1) // 2 else r

def eh_prob(l, m, d, j, k):
    M = 2 ** (l + m)
    c = bmod(d * j + 2 ** m * k, M)
    tot = 0.0
    for e in range(-M + 1, M):
        s = 0j
        for b in range(2 ** l):
            a = e + b * d
            if 0 <= a < M:
                s += cmath.exp(2j * math.pi / M * (b - 2 ** (l - 1)) * c)
        tot += abs(s) ** 2
    return tot / 2 ** (2 * (2 * l + m))

def good(m, l, d, j, k):
    return abs(bmod(d * j + 2 ** m * k, 2 ** (l + m))) <= 2 ** (m - 2)

def masses(l, m, d):
    total = ideal = 0.0
    cnt = 0
    for j in range(2 ** (l + m)):
        for k in range(2 ** l):
            p = eh_prob(l, m, d, j, k)
            total += p
            if good(m, l, d, j, k) and j != 0:
                ideal += p
                cnt += 1
    uniform = cnt / 2 ** (l + m + l)
    return total, ideal, uniform

if __name__ == "__main__":
    for (l, m, d) in [(1, 2, 3), (1, 2, 1), (2, 2, 3), (1, 3, 5), (2, 3, 5)]:
        tot, ideal, uni = masses(l, m, d)
        print(f"l={l} m={m} d={d}: sum ehProb={tot:.6f} idealMass={ideal:.6f} "
              f"(3/4)*ideal={0.75*ideal:.6f} uniform-readout mass={uni:.6f}")
