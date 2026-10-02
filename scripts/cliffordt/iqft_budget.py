"""How tight is the printed bound of the windowed readout?

The paper artifacts (GE2021, CainXu2026) print

    ensures  A  within ||Tr_anc(.)||_1 <= E,   E = sum over the readout's synthesis requests of synthEps[depth],

and the Lean theorem (PrintedSpec.artifact_meets_printed_spec) holds whenever synthEps[d] is at
least ctDepthEps d, the certified error of a depth-d request of either sign.  Every synthesis error of either
program is in its windowed readout: for each window m < nm and bit i < we, target t = m*we + i,
and every earlier bit u of the current nA-aligned block, the controlled rotation of order
k = t - u is three Pauli rotations of depth d = k + 2:
    ppmrot(-pi/2^d) Z_u,  ppmrot(-pi/2^d) Z_t,  ppmrot(+pi/2^d) Z_u Z_t,
followed by H on the target.  ppmrot(theta) P = exp(-i theta P).

For each parameter point this prints five numbers, each an upper bound on the next:
  E_unif   the printed E with the uniform synthEps = 2e-9 (the earlier binding, ctEps_le)
  E_print  the printed E with synthEps[d] = ctDepthEps d (the binding the theorem now takes):
           0 at depth <= 3, the larger of the two signs' word certificates at depths 4..32,
           2x(x + 1) above, x = pi/2^d
  E_cert   the sum of the certified per-request errors, which the pass chain proves (ctEps):
           0 at depth <= 3 (exact), the word certificate at depths 4..32, and
           2|sin a|(|sin a| + |cos a|), a = pi/2^d, above (truncEps)
  E_exact  the sum of the exact per-request errors: 2 sin(D/2) of each word, 2 sin(pi/2^d) of each
           dropped rotation
  true     (small points only) the exact worst-case error of the whole readout built from the
           policy's actual words: 2 sin(D/2), D the eigenphase spread of U_ideal^H U_compiled.
           This is the diamond distance of the two unitary channels, the worst case of
           ||Tr_anc(rho' - sigma)||_1 over every input, entangled inputs included.

Usage: iqft_budget.py CliffordTCerts.lean
"""
import re, sys
import numpy as np
import mpmath as mp

mp.mp.dps = 50
src = open(sys.argv[1], encoding='utf-8').read()

# ---- the certificates: word unitaries (as axis sequences) and certified eps -------------------
def frac(s):
    s = s.strip().strip('()').split(':')[0].strip()
    if '/' in s:
        a, b = s.split('/')
        return mp.mpf(int(a)) / mp.mpf(int(b))
    return mp.mpf(int(s))

I2 = np.eye(2, dtype=complex)
PZ = np.array([[1, 0], [0, -1]], dtype=complex)
PX = np.array([[0, 1], [1, 0]], dtype=complex)
PY = 1j * PX @ PZ

words = {}      # (e, neg) -> (items [(axis, theta)], certified eps, exact error)
for m in re.finditer(r'def (w\d+[pn]) : WordCert where(.*?)(?=\ndef |\Z)', src, re.S):
    body = m.group(2)
    e = int(re.search(r'e := (\d+)', body).group(1))
    neg = re.search(r'neg := (\w+)', body).group(1) == 'true'
    codes = [int(x) for x in re.search(r'codes := \[([^\]]*)\]', body).group(1).split(',')]
    eta = frac(re.search(r'eta := (\([^)]*\))', body).group(1))
    t = frac(re.search(r't := (\([^)]*\))', body).group(1))
    eps = float(2 * eta + t * eta + 1 / t)
    items = []
    U = mp.eye(2)
    Zm, Xm = mp.matrix([[1, 0], [0, -1]]), mp.matrix([[0, 1], [1, 0]])
    Ym = mp.mpc(0, 1) * Xm * Zm
    for c in codes:
        ax = {0: 'p', 1: 'q'}.get(c // 8, 'y')
        k = (c % 8) // 2
        th = -mp.pi / 2 ** k if c % 2 == 1 else mp.pi / 2 ** k
        items.append((ax, float(th)))
        M = {'p': Zm, 'q': Xm, 'y': Ym}[ax]
        U = (mp.cos(th) * mp.eye(2) - mp.mpc(0, 1) * mp.sin(th) * M) * U
    thT = -mp.pi / 2 ** e if neg else mp.pi / 2 ** e
    V = mp.cos(thT) * mp.eye(2) - mp.mpc(0, 1) * mp.sin(thT) * Zm
    ev = mp.eig(V.H * U)[0]
    D = abs(mp.arg(ev[0]) - mp.arg(ev[1]))
    D = min(D, 2 * mp.pi - D)
    words[(e, neg)] = (items, eps, float(2 * mp.sin(D / 2)))

def cert_eps(d, neg):
    if d <= 3:
        return 0.0
    if d <= 32:
        return words[(d, neg)][1]
    a = mp.pi / 2 ** d
    return float(2 * abs(mp.sin(a)) * (abs(mp.sin(a)) + abs(mp.cos(a))))

def depth_eps(d):
    """ctDepthEps d, as CliffordTDepth.lean defines it."""
    if d <= 3:
        return 0.0
    if d <= 32:
        return max(words[(d, False)][1], words[(d, True)][1])
    x = mp.pi / 2 ** d
    return float(2 * x * (x + 1))

def exact_eps(d, neg):
    if d <= 3:
        return 0.0
    if d <= 32:
        return words[(d, neg)][2]
    return float(2 * mp.sin(mp.pi / 2 ** d))

# ---- the readout's requests ------------------------------------------------------------------
def requests(we, nm, nA):
    """(target, u, depth) for every controlled rotation of the windowed readout."""
    for m in range(nm):
        lo = nA * ((m * we) // nA)
        for i in range(we):
            t = m * we + i
            for u in range(lo, t):
                yield t, u, t - u + 2

def budgets(we, nm, nA):
    """E_unif, E_print, E_cert, E_exact and the request count, by depth multiplicity."""
    count = {}
    for m in range(nm):
        lo = nA * ((m * we) // nA)
        for i in range(we):
            t = m * we + i
            for k in range(1, t - lo + 1):
                count[k + 2] = count.get(k + 2, 0) + 1
    N = 3 * sum(count.values())
    Eu = 2e-9 * N
    Ep = sum(c * 3 * depth_eps(d) for d, c in count.items())
    Ec = sum(c * (2 * cert_eps(d, True) + cert_eps(d, False)) for d, c in count.items())
    Ee = sum(c * (2 * exact_eps(d, True) + exact_eps(d, False)) for d, c in count.items())
    return N, Eu, Ep, Ec, Ee, count

# ---- the exact worst case of the whole readout, on ne = nm*we qubits -------------------------
def pauli_apply(U, n, paulis):
    """(P U) for the Pauli string `paulis` {qubit: 'X'|'Y'|'Z'} (qubit 0 most significant)."""
    dim = U.shape[0]
    r = np.arange(dim)
    mask = 0
    ph = np.ones(dim, dtype=complex)
    for q, k in paulis.items():
        bit = (r >> (n - 1 - q)) & 1
        if k == 'X':
            mask |= 1 << (n - 1 - q)
        elif k == 'Y':
            mask |= 1 << (n - 1 - q)
            ph *= np.where(bit == 0, -1j, 1j)
        else:
            ph *= np.where(bit == 0, 1, -1)
    return ph[:, None] * U[r ^ mask, :]

def rot_apply(U, n, theta, paulis):
    """exp(-i theta P) U."""
    return np.cos(theta) * U - 1j * np.sin(theta) * pauli_apply(U, n, paulis)

def h_apply(U, n, q):
    dim = U.shape[0]
    V = U.reshape(2 ** q, 2, 2 ** (n - q - 1), dim)
    a, b = V[:, 0], V[:, 1]
    return np.stack([(a + b), (a - b)], axis=1).reshape(dim, dim) / np.sqrt(2)

def true_error(we, nm, nA):
    n = nm * we
    dim = 2 ** n
    Uid = np.eye(dim, dtype=complex)
    Uc = np.eye(dim, dtype=complex)
    for m in range(nm):
        lo = nA * ((m * we) // nA)
        for i in range(we):
            t = m * we + i
            for u in range(lo, t):
                d = t - u + 2
                th = np.pi / 2 ** d
                # the three requests: (neg, first factor qubit, rest factors)
                for neg, first, rest in ((True, u, []), (True, t, []), (False, u, [t])):
                    theta = -th if neg else th
                    P = {first: 'Z', **{x: 'Z' for x in rest}}
                    Uid = rot_apply(Uid, n, theta, P)
                    if d <= 3:
                        Uc = rot_apply(Uc, n, theta, P)
                    elif d <= 32:
                        Q = {first: 'X'}
                        Y = {first: 'Y', **{x: 'Z' for x in rest}}
                        for ax, a in words[(d, neg)][0]:
                            Uc = rot_apply(Uc, n, a, {'p': P, 'q': Q, 'y': Y}[ax])
                    # depth > 32: the rotation is dropped
            Uid = h_apply(Uid, n, t)
            Uc = h_apply(Uc, n, t)
    W = Uid.conj().T @ Uc
    ph = np.sort(np.mod(np.angle(np.linalg.eigvals(W)), 2 * np.pi))
    gaps = np.diff(np.concatenate([ph, [ph[0] + 2 * np.pi]]))
    D = 2 * np.pi - gaps.max()
    return 2 * np.sin(min(D, np.pi) / 2)

print(f"{len(words)} word certificates read (depths 4..32, both signs)")
print()
print(f"{'we':>3} {'nm':>4} {'nA':>5} {'ne':>5} {'requests':>10} {'E_unif':>11} {'E_print':>11} "
      f"{'E_cert':>11} {'E_exact':>11} {'true':>11}  {'E_unif/true':>11} {'E_print/true':>12} "
      f"{'E_cert/true':>11}")

def row(we, nm, nA, simulate):
    N, Eu, Ep, Ec, Ee, _ = budgets(we, nm, nA)
    tr = true_error(we, nm, nA) if simulate else None
    trs = f"{tr:11.3e}" if tr is not None else f"{'-':>11}"
    r0 = f"{Eu / tr:11.1f}" if tr else f"{'-':>11}"
    r1 = f"{Ep / tr:12.2f}" if tr else f"{'-':>12}"
    r2 = f"{Ec / tr:11.2f}" if tr else f"{'-':>11}"
    print(f"{we:>3} {nm:>4} {nA:>5} {nm * we:>5} {N:>10} {Eu:11.3e} {Ep:11.3e} {Ec:11.3e} {Ee:11.3e} "
          f"{trs}  {r0} {r1} {r2}")

# small points: nA % we = 0 and 0 < nm*we - nA <= nA, as the rows require
for we, nm, nA in [(1, 6, 4), (1, 7, 4), (1, 8, 5), (2, 4, 4), (1, 9, 6), (1, 10, 6),
                   (2, 5, 6)]:
    row(we, nm, nA, simulate=True)
print()
# paper-sized points (illustrative): 3n/2 exponent bits, nA ~ n
for we, nm, nA in [(4, 384, 1024), (4, 768, 2048), (5, 615, 2050)]:
    row(we, nm, nA, simulate=False)
