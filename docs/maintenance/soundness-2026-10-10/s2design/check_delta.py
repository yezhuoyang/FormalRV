"""Check the deviation bound used in DESIGN.md on the toy (repaired arithmetic):
   cdist_T(approxResidue(y) mod T, floor(f(y)/2^t) mod T) <= A + 1 + A*bmodAbs(L,N)/2^t."""
import sys
sys.path.insert(0, '.')
from check_item2 import Toy
for seed in (1, 2, 3):
    T = Toy(seed)
    Tm, t, N = T.Mtrunc, T.shT, T.modN
    A = T.P * T.W4
    Lp = min(T.L % N, N - T.L % N)
    bound = A + 1 + A * Lp / 2 ** t
    worst = 0
    for y in range(2 ** T.m):
        v = T.approxResidue(y, T.lookup1W) % Tm
        w = (T.truth(y) >> t) % Tm
        d = (v - w) % Tm
        worst = max(worst, min(d, Tm - d))
    print(f"seed {seed}: T={Tm} A={A} |L mod N|={Lp}: max cdist = {worst}, bound = {bound:.1f}, ok={worst <= bound}")
