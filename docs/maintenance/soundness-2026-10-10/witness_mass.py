"""progMass at the TopNonvacuous witness from the overlap matrix (pre values from witness_pre.py),
assuming the first readout is an orthonormal Fourier-basis measurement (exact for gradBits=4 >= mx=3)."""
import cmath, math
pres = [1495, 1495, 1495, 1495, 1495, 1496, 1496, 1495, 7622, 7770, 9565, 10157, 5361, 4745, 9491, 7020]
W = 2
O = lambda a, b: max(0, W - abs(a - b)) / W
B0 = [[O(pres[a], pres[b]) for b in range(8)] for a in range(8)]
def b(r):
    s = 0
    for y in range(8):
        for z in range(8):
            s += B0[y][z] * cmath.exp(2j * math.pi * r * (y - z) / 8)
    return (s / 8).real
bs = [b(r) for r in range(8)]
print("b_r =", [round(x, 4) for x in bs], "trace check", round(sum(bs), 6))
def bmod(u, n):
    r = u % n
    return r - n if r >= (n + 1) // 2 else r
good = [(j, k) for j in range(8) for k in range(2) if j != 0 and abs(bmod(3 * j + 4 * k, 8)) <= 1]
rev = lambda j: int(format(j, '03b')[::-1], 2)
for name, mp in [("r=j", lambda j: j), ("r=bitrev(j)", rev)]:
    pm = sum((bs[mp(j)] + 1) / 32 for (j, k) in good)
    print(name, "progMass =", round(pm, 5))
print("good pairs:", good, " need >= 0.75*idealMass = 0.346536")
