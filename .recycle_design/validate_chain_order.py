"""Independent check of RotCompose.compose_step_gen / chain_forgets -- THE ORDER CONVENTION.

⚠ WHY THIS EXISTS SEPARATELY FROM validate_hgadget_is_H.py.  That validator runs `Z ; X ; Z`,
whose product `S * sqrtX * S` is SYMMETRIC UNDER REVERSAL.  So it passes whether the composition
rule multiplies later-on-the-left or later-on-the-right, and cannot see a transposed convention.
`chainU` folds `U k * a`, i.e. later on the LEFT.  A two-rotation `Z ; X` chain distinguishes:

    correct   (X applied second)   ->  sqrtX * S
    reversed                       ->  S * sqrtX          -- a DIFFERENT channel

Also checks the chain at 1, 2 and 3 same-axis rotations against S, S^2 = Z, S^3 = S-dagger.
"""
import numpy as np

D = 12
Q, A, M = 0, 1, 2
R = [(3, 4, 5), (6, 7, 8), (9, 10, 11)]          # (Rr, R0, R1) per trip

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
S = np.array([[1, 0], [0, 1j]], dtype=complex)
SQX = 0.5 * np.array([[1 + 1j, 1 - 1j], [1 - 1j, 1 + 1j]], dtype=complex)
TOL = 1e-12


def apply1(psi, U, w):
    psi = np.moveaxis(psi, w, 0)
    sh = psi.shape
    return np.moveaxis((U @ psi.reshape(2, -1)).reshape(sh), 0, w)


def applyCX(psi, c, t):
    psi = np.moveaxis(psi, [c, t], [0, 1]).copy()
    psi[1] = psi[1][::-1]
    return np.moveaxis(psi, [0, 1], [c, t])


def project(psi, w, b):
    psi = np.moveaxis(psi, w, 0).copy()
    psi[1 - b] = 0
    return np.moveaxis(psi, 0, w)


uni = lambda U, w: (lambda bs: [apply1(p, U, w) for p in bs])
cx = lambda c, t: (lambda bs: [applyCX(p, c, t) for p in bs])


def meas(w, on1):
    def go(bs):
        out = []
        for p in bs:
            p1 = project(p, w, 1)
            if np.linalg.norm(p1) > TOL:
                out.extend(on1([p1]))
            p0 = project(p, w, 0)
            if np.linalg.norm(p0) > TOL:
                out.append(p0)
        return out
    return go


def seq(*fs):
    def go(bs):
        for f in fs:
            bs = f(bs)
        return bs
    return go


def rotZ(q, a, m, rr, r0, r1):
    return seq(seq(meas(a, uni(X, rr)), meas(rr, uni(X, a))),
               seq(uni(H, a), uni(Z, a), uni(S.conj().T, a)),
               seq(cx(q, m), cx(a, m), meas(m, uni(X, r0)), cx(a, m), cx(q, m)),
               seq(uni(H, a), cx(a, m), meas(m, uni(X, r1)), cx(a, m), uni(H, a)),
               meas(r0, uni(Z, q)), meas(r1, uni(Z, q)))


def rotX(q, a, m, rr, r0, r1):
    return seq(uni(H, q), rotZ(q, a, m, rr, r0, r1), uni(H, q))


def chain(kinds):
    return seq(*[(rotZ if k == 'Z' else rotX)(Q, A, M, *R[i]) for i, k in enumerate(kinds)])


def start(v):
    psi = np.zeros((2,) * D, dtype=complex)
    psi[(0,) * D] = 1.0
    return [apply1(psi, np.array([[v[0], -np.conj(v[1])], [v[1], np.conj(v[0])]]), Q)]


def reduced(bs, w):
    out = np.zeros((2, 2), dtype=complex)
    for p in bs:
        m = np.moveaxis(p, w, 0).reshape(2, -1)
        out += m @ m.conj().T
    return out


rng = np.random.default_rng(20260827)


def dev(kinds, ideal, nsamp=4):
    chan, worst = chain(kinds), 0.0
    for _ in range(nsamp):
        v = rng.normal(size=2) + 1j * rng.normal(size=2)
        v /= np.linalg.norm(v)
        got = reduced(chan(start(v)), Q)
        rho = np.outer(v, v.conj())
        worst = max(worst, np.abs(got - ideal @ rho @ ideal.conj().T).max())
    return worst


print("=" * 76)
print("  compose_step_gen / chain_forgets  --  THE ORDER CONVENTION")
print("=" * 76)
print("  `chainU` folds `U k * a`: the LATER cell's unitary goes on the LEFT.")
print("-" * 76)

d_ok = dev(['Z', 'X'], SQX @ S)
d_rev = dev(['Z', 'X'], S @ SQX)
print(f"  Z ; X   vs   sqrtX * S   (later on the LEFT)   {d_ok:.3e}   "
      f"{'PASS' if d_ok < 1e-9 else 'FAIL'}")
print(f"  Z ; X   vs   S * sqrtX   (reversed)            {d_rev:.3e}   "
      f"{'ok-fails' if d_rev > 1e-3 else 'CONTROL BROKEN -- order is untested!'}")

print("-" * 76)
print("  same-axis chains (length is what varies):")
for n, ideal, name in [(1, S, 'S'), (2, Z, 'S^2 = Z'), (3, S.conj().T, 'S^3 = S-dagger')]:
    d = dev(['Z'] * n, ideal)
    print(f"  {n} Z-rotation(s)  vs  {name:<16} {d:.3e}   {'PASS' if d < 1e-9 else 'FAIL'}")

d_bad = dev(['Z'] * 2, S)
print(f"  control: 2 rotations vs S (wrong power)        {d_bad:.3e}   "
      f"{'ok-fails' if d_bad > 1e-3 else 'CONTROL BROKEN'}")

print("-" * 76)
v = np.array([0.6, 0.8], dtype=complex)
for n in (1, 2, 3):
    bs = chain(['Z'] * n)(start(v))
    mM, mA = reduced(bs, M), reduced(bs, A)
    print(f"  after {n} rotation(s):  M excited = {abs(mM[1,1]):.3e}   "
          f"A excited = {abs(mA[1,1]):.3e}")
print("  (M must stay 0 -- the shared parity ancilla; A is expected dirty from trip 1 on)")
print("=" * 76)
