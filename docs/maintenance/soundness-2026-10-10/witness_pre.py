"""Evaluate the accumulator word eA = s + pre(y) (TopStart.lean:113) at the TopNonvacuous witness
(TopNonvacuous.lean:28-36, WitnessPoint.lean:59-74), transcribing:
  pre            Primes/Coherent/PrimesLoop1.lean:46
  residuePrefix  Primes/HoareContributionValues.lean:335
  residueValue   Primes/HoareContributionValues.lean:290
  weightedWindows Primes/HoareDlogTelescoping.lean:12
  dAtN/dPrevN    Primes/HoareDlogValues.lean:17-21
  contributionValue/windowContribution/crtCoefficient/srcMod  HoareContributionValues.lean
Then compute the exponent register's reduced state under the uniform mask s < 2^maskBits and the
probability that the first readout is 0, and the good-event mass if the state is fully decohered."""
import itertools

P, m, mx, my, D, w1, W1, w4, W4 = 2, 4, 3, 1, 21, 2, 2, 2, 9
maskBits = 1
modN, shT = 765770679491, 20
pAtN = lambda i: [35597, 44071, 46103, 53719, 55819, 65171][i % 6]
gpAtN = lambda i: [2, 3, 10, 6, 2, 2][i % 6]
def dgW(n): return {0: 1, 1: 2, 2: 4, 3: 12540, 4: 25080, 5: 6090}.get(n, 0)
def dhW(n): return {0: 1526, 1: 15482}.get(n, 0)

def srcMod(x, mm): return 0 if mm == 0 else x % mm
def dAtN(p, i, k):
    if p <= i: return 0
    return dgW(i * mx + k) if k < mx else dhW(i * my + (k - mx))
def dPrevN(p, i, k): return 0 if i == 0 else dAtN(p, i - 1, k)
def weightedWindows(j, w, y, table):
    return sum(table(a * w + b) for a in range(j) for b in range(w)
               if ((y >> (a * w)) % (1 << w)) >> b & 1)
def residueValue(i, y):
    p = pAtN(i)
    if not 1 < p: return 0
    e = weightedWindows(W1, w1, y, lambda k: dPrevN(P, i + 1, k)) % (1 << D)
    return pow(gpAtN(i), e, p)
L = 1
for k in range(P): L *= pAtN(k)
def crtCoefficient(l, p): return (l // p) * (pow(l // p, p - 2, p))
def windowContribution(i, j, addr):
    c = crtCoefficient(L, pAtN(i))
    return srcMod(srcMod(srcMod(c * 2 ** (j * w4) * addr, L), modN) // 2 ** shT, modN // 2 ** shT)
def contributionValue(i, r):
    return sum(windowContribution(i, j, (r >> (j * w4)) % (1 << w4)) for j in range(W4))
def pre(y): return sum(contributionValue(i, residueValue(i, y)) for i in range(P))

pres = [pre(y) for y in range(2 ** m)]
print("Mtrunc =", modN // 2 ** shT, " L =", L, " L < modN:", L < modN)
print("pre(y):", pres)
W = 2 ** maskBits
def overlap(a, b): return max(0, W - abs(a - b)) / W
mind = min(abs(a - b) for a, b in itertools.combinations(pres, 2))
print("min pairwise |pre(y)-pre(y')| =", mind, " (mask width", W, ")")
# probability first readout (mx bits) is 0 = average overlap over y1,y1' with common y2
tot = 0.0
for y2 in range(2 ** my):
    for y1 in range(2 ** mx):
        for y1b in range(2 ** mx):
            tot += overlap(pres[y1 + (y2 << mx)], pres[y1b + (y2 << mx)])
print("Pr[first readout = 0] =", tot / (2 ** my * 4 ** mx))
