"""Independent check of RotCompose.hGadgetCom_is_H  --  and of the ONE thing still owed.

Builds the EMITTED 12-wire circuit for `10_DJ.qppm`'s H-loop body -- three quarter rotations
(Z ; X ; Z) on one data wire, sharing the resource ancilla `A` and the parity ancilla `M`, with a
fresh record triple per rotation -- as an explicit branch decomposition, and compares its action
on the data wire against the ideal H.

★ WHY BRANCHES AND NOT A 4096x4096 CHANNEL: 12 wires means dense superoperators would be ~270MB
per temporary.  Instead each measurement splits the (unnormalised) state vector in two and
zero-norm branches are pruned; the data wire's reduced density matrix is summed over survivors.
That is the same channel, computed the cheap way.

CONTROLS -- a validator with no failing controls proves nothing:
  (a) target S instead of H            -> must FAIL
  (b) drop one conditional frame       -> must FAIL
  (c) drop rotation 2's opening reset  -> must FAIL (dirty ancilla must actually be cleaned)
  (d) only two rotations               -> must FAIL
  (e) EMITTED X form vs DEFINED X form -> must PASS  <-- this is the OWED frame half
  (f) parity ancilla M ends clean      -> must PASS  (the shared-ancilla claim, §3)
"""
import numpy as np

D = 12
Q, A, M = 0, 1, 2
Rr0, Ra0, Rb0 = 3, 4, 5
Rr1, Ra1, Rb1 = 6, 7, 8
Rr2, Ra2, Rb2 = 9, 10, 11
JUNK = [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, A, Rr2]

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
S = np.array([[1, 0], [0, 1j]], dtype=complex)
TOL = 1e-12


def apply1(psi, U, w):
    """single-qubit U on wire w; axis w of the (2,)*D tensor."""
    psi = np.moveaxis(psi, w, 0)
    sh = psi.shape
    psi = (U @ psi.reshape(2, -1)).reshape(sh)
    return np.moveaxis(psi, 0, w)


def applyCX(psi, c, t):
    psi = np.moveaxis(psi, [c, t], [0, 1]).copy()
    psi[1] = psi[1][::-1]                      # flip target where control = 1
    return np.moveaxis(psi, [0, 1], [c, t])


def project(psi, w, b):
    psi = np.moveaxis(psi, w, 0).copy()
    psi[1 - b] = 0
    return np.moveaxis(psi, 0, w)


# ---- channel combinators over LISTS of unnormalised branches -------------------------------
def uni(U, w):
    return lambda bs: [apply1(p, U, w) for p in bs]


def cx(c, t):
    return lambda bs: [applyCX(p, c, t) for p in bs]


def meas(w, on1):
    """`Com.meas w c1 cskip`: branch 1 continues through c1, branch 0 through skip."""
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


skip = lambda bs: bs

# ---- the emitted pieces, matching the Lean definitions exactly ------------------------------
def resetCom(a, r):
    return seq(meas(a, uni(X, r)), meas(r, uni(X, a)))


def prepCom(a):
    # prepCom = H ; Rz(-pi/2^0) ; Rz(-pi/2^1)  =  H ; Z ; S-dagger   (up to global phase)
    return seq(uni(H, a), uni(Z, a), uni(S.conj().T, a))


def measP2Com(q, a, m, r):
    return seq(cx(q, m), cx(a, m), meas(m, uni(X, r)), cx(a, m), cx(q, m))


def measP2XCom(q, a, m, r):
    """the X-axis measurement: the Z circuit with H_q in the two basis-change slots."""
    return seq(uni(H, q), measP2Com(q, a, m, r), uni(H, q))


def measP1Com(a, m, r):
    return seq(uni(H, a), cx(a, m), meas(m, uni(X, r)), cx(a, m), uni(H, a))


def frame(P, q):
    return uni(P, q)


def quarterRotZ(q, a, m, rr, r0, r1, corr=Z, reset=True, drop_r1=False):
    steps = []
    if reset:
        steps.append(resetCom(a, rr))
    steps += [prepCom(a), measP2Com(q, a, m, r0), measP1Com(a, m, r1),
              meas(r0, frame(corr, q))]
    if not drop_r1:
        steps.append(meas(r1, frame(corr, q)))
    return seq(*steps)


def quarterRotX_defined(q, a, m, rr, r0, r1):
    """`quarterRotXCom` AS DEFINED IN LEAN: H_q ; Zrot ; H_q."""
    return seq(uni(H, q), quarterRotZ(q, a, m, rr, r0, r1), uni(H, q))


def quarterRotX_emitted(q, a, m, rr, r0, r1):
    """what the COMPILER emits: X-basis measurement + `frame X q` directly."""
    return seq(resetCom(a, rr), prepCom(a), measP2XCom(q, a, m, r0), measP1Com(a, m, r1),
               meas(r0, frame(X, q)), meas(r1, frame(X, q)))


def hGadget(xform=quarterRotX_defined, reset2=True, drop_r1=False, rots=3):
    steps = [quarterRotZ(Q, A, M, Rr0, Ra0, Rb0, drop_r1=drop_r1)]
    if rots >= 2:
        steps.append(xform(Q, A, M, Rr1, Ra1, Rb1))
    if rots >= 3:
        steps.append(quarterRotZ(Q, A, M, Rr2, Ra2, Rb2, reset=reset2))
    return seq(*steps)


# ---- run -----------------------------------------------------------------------------------
def start(psiQ):
    psi = np.zeros((2,) * D, dtype=complex)
    psi[(0,) * D] = 1.0
    return [apply1(psi, np.array([[psiQ[0], -np.conj(psiQ[1])],
                                 [psiQ[1], np.conj(psiQ[0])]], dtype=complex), Q)]


def reduced(bs, w):
    """sum of per-branch reduced density matrices on wire w."""
    out = np.zeros((2, 2), dtype=complex)
    for p in bs:
        v = np.moveaxis(p, w, 0).reshape(2, -1)
        out += v @ v.conj().T
    return out


rng = np.random.default_rng(20260827)


def run(chan, nsamp=4):
    """max deviation of the channel's action on Q from the ideal, over random pure inputs."""
    def dev(ideal):
        worst = 0.0
        for _ in range(nsamp):
            v = rng.normal(size=2) + 1j * rng.normal(size=2)
            v /= np.linalg.norm(v)
            got = reduced(chan(start(v)), Q)
            rho = np.outer(v, v.conj())
            want = ideal @ rho @ ideal.conj().T
            worst = max(worst, np.abs(got - want).max())
        return worst
    return dev


print("=" * 74)
print("  hGadgetCom_is_H  --  independent numerical check (12 wires, DJ H-loop body)")
print("=" * 74)

main = run(hGadget())
d_H = main(H)
print(f"  THEOREM   Z;X;Z  vs  H                        {d_H:.3e}   "
      f"{'PASS' if d_H < 1e-9 else 'FAIL'}")

print("-" * 74)
print("  negative controls (each MUST fail):")
d_S = main(S)
print(f"  (a) target S instead of H                     {d_S:.3e}   "
      f"{'ok-fails' if d_S > 1e-3 else 'CONTROL BROKEN'}")

d_b = run(hGadget(drop_r1=True))(H)
print(f"  (b) one conditional frame dropped             {d_b:.3e}   "
      f"{'ok-fails' if d_b > 1e-3 else 'CONTROL BROKEN'}")

d_c = run(hGadget(reset2=False))(H)
print(f"  (c) rotation 2's opening reset dropped        {d_c:.3e}   "
      f"{'ok-fails' if d_c > 1e-3 else 'CONTROL BROKEN'}")

d_d = run(hGadget(rots=2))(H)
print(f"  (d) only two rotations                        {d_d:.3e}   "
      f"{'ok-fails' if d_d > 1e-3 else 'CONTROL BROKEN'}")

print("-" * 74)
print("  THE OWED FRAME HALF  (must PASS):")
d_e = run(hGadget(xform=quarterRotX_emitted))(H)
print(f"  (e) EMITTED X form (measP2X + `frame X q`)    {d_e:.3e}   "
      f"{'PASS' if d_e < 1e-9 else 'FAIL'}")

print("-" * 74)
print("  the shared-ancilla claim (RotCompose section 3):")
v = np.array([0.6, 0.8], dtype=complex)
mM = reduced(hGadget()(start(v)), M)
clean = abs(mM[1, 1]) < 1e-12
print(f"  (f) parity ancilla M ends clean               |<1|rho_M|1>| = {abs(mM[1,1]):.3e}   "
      f"{'PASS' if clean else 'FAIL'}")
mA = reduced(hGadget()(start(v)), A)
print(f"      (resource ancilla A, for contrast)        |<1|rho_A|1>| = {abs(mA[1,1]):.3e}   "
      f"{'dirty, as expected' if abs(mA[1,1]) > 1e-6 else 'unexpectedly clean'}")
print("=" * 74)
