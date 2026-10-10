"""Provable per-shot bound (sqrt-triangle Born transfer):
   progMass >= ( sqrt((1-S) * I) - sqrt(2*delta/W) - eta )^2,  W = 2^maskBits, S = W/T,
   delta = A*(1 + (T+1)*2^-dbits) + 1  (cyclic distance in Z_T; Delta_N(L) < 2^-dbits),
   eta = 2*pi*mx*2^-gradBits (readout, if derived), A = |P|*W4."""
import math
T33 = 4753864465; A = 21698 * 5; mx, grad = 1152, 32
eta = 2 * math.pi * mx / 2 ** grad
for f in (33, 34):
    T = T33 * 2 ** (f - 33)
    for dbits in (f, f + 3):
        delta = A * (1 + (T + 1) / 2 ** dbits) + 1
        for I in (1 / 6, 0.2):
            row = []
            for mb in range(25, 31):
                W = 2 ** mb
                if W >= T: continue
                v = max(0.0, math.sqrt((1 - W / T) * I) - math.sqrt(2 * delta / W) - eta) ** 2
                row.append(f"{mb}:{v:.4f}")
            print(f"f={f} Delta<2^-{dbits} I>={I:.3f} delta={delta:.0f}  " + " ".join(row))
print("eta =", eta)
