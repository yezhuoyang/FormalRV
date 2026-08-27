"""Independent check of QuarterRotAssembly.quarterRotZCom_is_S.

Builds the EMITTED circuit (reset; prepare; measP2 ladder; measP1 ladder; two conditional
frames) as an explicit Kraus channel on 6 qubits and compares it, after forgetting the two
record wires and the resource ancilla, against the ideal S gate on the data wire.

Controls:
  (a) drop the reset            -> must FAIL on a dirty ancilla
  (b) drop one correction        -> must FAIL
  (c) compare against T gate     -> must FAIL (the target really is S, not any phase gate)
"""
import numpy as np

D = 6                      # wires: Q=0 A=1 M=2 Rr=3 R0=4 R1=5
Q, A, M, Rr, R0, R1 = 0, 1, 2, 3, 4, 5
N = 2 ** D

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
S = np.array([[1, 0], [0, 1j]], dtype=complex)
Tg = np.array([[1, 0], [0, np.exp(1j * np.pi / 4)]], dtype=complex)
P0 = np.array([[1, 0], [0, 0]], dtype=complex)
P1 = np.array([[0, 0], [0, 1]], dtype=complex)


def pad(op, w):
    """single-qubit op on wire w, wire 0 most significant (matches pad_u)."""
    out = np.array([[1]], dtype=complex)
    for i in range(D):
        out = np.kron(out, op if i == w else I2)
    return out


def cnot(c, t):
    return pad(P0, c) + pad(P1, c) @ pad(X, t)


def meas(w, branch1):
    """rho |-> branch1(P1 rho P1) + P0 rho P0 -- `Com.meas w c1 cskip`."""
    p1, p0 = pad(P1, w), pad(P0, w)
    return lambda r: branch1(p1 @ r @ p1) + p0 @ r @ p0


def uni(U):
    return lambda r: U @ r @ U.conj().T


def seq(*fs):
    def go(r):
        for f in fs:
            r = f(r)
        return r
    return go


reset = seq(meas(A, uni(pad(X, Rr))), meas(Rr, uni(pad(X, A))))
prep = seq(uni(pad(H, A)), uni(pad(Z, A)), uni(pad(S.conj().T, A)))
measP2 = seq(uni(cnot(Q, M)), uni(cnot(A, M)), meas(M, uni(pad(X, R0))),
             uni(cnot(A, M)), uni(cnot(Q, M)))
measP1 = seq(uni(pad(H, A)), uni(cnot(A, M)), meas(M, uni(pad(X, R1))),
             uni(cnot(A, M)), uni(pad(H, A)))
corr0 = meas(R0, uni(pad(Z, Q)))
corr1 = meas(R1, uni(pad(Z, Q)))

gadget = seq(reset, prep, measP2, measP1, corr0, corr1)
gadget_noreset = seq(prep, measP2, measP1, corr0, corr1)
gadget_nocorr1 = seq(reset, prep, measP2, measP1, corr0)


def forget(r, wires):
    for w in wires:
        r = meas(w, uni(pad(X, w)))(r)
    return r


def clean_random_state(rng, dirty_ancilla=False):
    """random Hermitian PSD state on Q, with the five scratch wires at |0> (or A dirty)."""
    g = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    rq = g @ g.conj().T
    rq /= np.trace(rq).real
    blocks = []
    for w in range(D):
        if w == Q:
            blocks.append(rq)
        elif w == A and dirty_ancilla:
            blocks.append(np.array([[0.3, 0.2 + 0.1j], [0.2 - 0.1j, 0.7]], dtype=complex))
        else:
            blocks.append(P0)
    out = np.array([[1]], dtype=complex)
    for b in blocks:
        out = np.kron(out, b)
    return out


def err(ch, ideal2, dirty=False, trials=6, seed=0):
    rng = np.random.default_rng(seed)
    worst = 0.0
    for _ in range(trials):
        r = clean_random_state(rng, dirty_ancilla=dirty)
        lhs = forget(ch(r), [R0, R1, A])
        U = pad(ideal2, Q)
        rhs = forget(U @ r @ U.conj().T, [R0, R1, A])
        worst = max(worst, np.abs(lhs - rhs).max())
    return worst


print("=== quarterRotZCom_is_S, checked numerically on 6 wires ===")
print(f"  emitted vs S, clean ancilla      : {err(gadget, S):.2e}   <- theorem")
print(f"  emitted vs S, DIRTY ancilla      : {err(gadget, S, dirty=True):.2e}   <- reset must absorb it")
print("--- negative controls (each MUST be large) ---")
print(f"  (a) reset removed, dirty ancilla : {err(gadget_noreset, S, dirty=True):.2e}")
print(f"  (b) one correction removed       : {err(gadget_nocorr1, S):.2e}")
print(f"  (c) compared against T not S     : {err(gadget, Tg):.2e}")
