"""Statevector validation of the GE2021 semi-classical QFT correction angle.

Standing rule (`diagonal-phases-are-decidable`): a phase ladder is validated NUMERICALLY
before it is transcribed.  This is that validation for the 2026-07-31 angle repair.

Result (w = 3,4,5 x four phases, bit-reversed readout):
    reference  angle -(pi/2^d)      : max deviation 1.3e-15   <- EXACT
    old program angle -(pi/2^(d+1)) : max deviation 5.2e-01   <- half the angle, grossly wrong
so the discriminating negative control is built in: the wrong convention is not close.
"""
import numpy as np, itertools

def coherent(w, phi):
    x = np.arange(2**w); psi = np.exp(2j*np.pi*phi*x)/np.sqrt(2**w); y = np.arange(2**w)
    return np.abs((np.exp(-2j*np.pi*np.outer(y, x)/2**w) @ psi)/np.sqrt(2**w))**2

def rev(v, w): return sum(((v >> j) & 1) << (w-1-j) for j in range(w))

def semiclassical(w, phi, expo):
    """expo(d): exponent e in the correction angle -(pi/2^e) from a measured bit at distance d."""
    N = 2**w; x = np.arange(N); psi0 = np.exp(2j*np.pi*phi*x)/np.sqrt(N); out = np.zeros(N)
    for oc in itertools.product([0, 1], repeat=w):
        st = psi0.copy(); m = {}
        for j in range(w-1, -1, -1):
            corr = sum(-np.pi/(2**expo(k-j)) for k in range(j+1, w) if m.get(k, 0) == 1)
            bit = (x >> j) & 1
            st = st * np.exp(1j*corr*bit)
            lo = np.where(bit == 0)[0]; hi = np.where(bit == 1)[0]
            a, b = st[lo].copy(), st[hi].copy()
            st[lo] = (a+b)/np.sqrt(2); st[hi] = (a-b)/np.sqrt(2)
            m[j] = oc[j]; st = np.where(((x >> j) & 1) == oc[j], st, 0.0)
        out[rev(sum(b << j for j, b in enumerate(oc)), w)] = np.linalg.norm(st)**2
    return out

if __name__ == "__main__":
    worst_ref = worst_prog = 0.0
    for w in (3, 4, 5):
        for phi in (0.375, 0.1, 0.8125, 0.6):
            c = coherent(w, phi)
            worst_ref = max(worst_ref, np.abs(c - semiclassical(w, phi, lambda d: d)).max())
            worst_prog = max(worst_prog, np.abs(c - semiclassical(w, phi, lambda d: d+1)).max())
    print(f"reference -(pi/2^d)      worst deviation: {worst_ref:.2e}")
    print(f"retired   -(pi/2^(d+1))  worst deviation: {worst_prog:.2e}")
    assert worst_ref < 1e-9,  "reference convention should be EXACT"
    assert worst_prog > 1e-2, "negative control must be discriminating"
    print("OK: angle -(pi/2^d) validated; the retired +1 is discriminatingly wrong.")
