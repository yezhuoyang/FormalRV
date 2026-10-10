import math, re, sys
from pathlib import Path
root = Path(sys.argv[1]); wit = root / "FormalRV/Shor/Witness"
rsa = (wit / "RSA2048.lean").read_text(encoding="utf-8")
def lst(name):
    m = re.search(r"def " + name + r" : List ℕ := \[(.*?)\]", rsa, re.S); return [int(x) for x in re.findall(r"\d+", m.group(1))]
N = (math.prod(lst("pFactors")) + 1) * (math.prod(lst("qFactors")) + 1)
P = []
for c in sorted((wit / "RSA2048Residue").glob("Chunk*.lean")):
    P += [int(a) for a in re.findall(r"^\s*\((\d+), \d+, \[", c.read_text(encoding="utf-8"), re.M)]
P.sort(); print("min/max prime", P[0], P[-1], "count", len(P))
L = math.prod(P); target = N ** 214
def isp(n):
    if n % 2 == 0: return False
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True
x, extra = P[-1] + 2, 0
while L < target:
    if isp(x): L *= x; extra += 1
    x += 2
print("extra primes for L >= N^214 (ascending):", extra, "->", len(P) + extra)
print("N>>2015 =", N >> 2015, "popcount", bin(N >> 2015).count("1"), " N mod 2^2015 / 2^2015 =", (N % 2**2015) / 2**2015)
T = N >> 2015
for A in (21640*5, (len(P)+extra)*5):
    d = A*(1 + (T+1)/2**33) + 1   # tight bound of DESIGN.md (floor and N-wrap errors cancel)
    print(f"A={A}: delta_T <= {d:.0f}; 2*delta/T = {2*d/T:.4e}")
