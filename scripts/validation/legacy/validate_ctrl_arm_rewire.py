#!/usr/bin/env python3
"""validate_ctrl_arm_rewire.py — numerical validation of the `.ctrl` arm rewire of
`Circ.toBaseCom` (GateLangLower.lean) through the BaseUCom control compiler.

THE DESIGN DECISION BEING VALIDATED (a task-premise correction):

  The proposed arm was  "lower the body to BaseCom, extract the unitary via `comUnitary`,
  apply `BaseUCom.control`, re-embed".  That WHOLE-BODY route is defective, because
  `comUnitary Com.cskip = some SKIP` and `SKIP = ID 0` is a GATE AT WIRE 0
  (Core/QuantumGate.lean:138).  Every unrolled loop lowers with a `cskip` seed
  (elab_forRange seeds with `.skip`), so the extracted body unitary of any loop carries a
  phantom wire-0 gate — and `control 0 SKIP = controlled_R 0 0 0 0 0` contains the
  degenerate `CNOT 0 0`, whose matrix `P0 + P1 X` at a repeated wire is the NON-UNITARY
  [[1,0],[1,0]].  J1's cell at exponent bit 0 is EXACTLY `ctrl (wire 0) (loop body)`.

  The implemented arm is therefore the HOMOMORPHIC (per-leaf) compile

      Com.control? c : BaseCom -> Option BaseCom
        cskip     |-> some cskip                      -- controlled nothing is nothing
        embedU u  |-> if c in support(u) then none    -- the adequacy guard, made syntactic
                      else some (embedU (control c u))
        useq a b  |-> useq <$> control? c a <*> control? c b
        meas ..   |-> none                            -- controlled measurement refused

  which still consumes `BaseUCom.control` on every leaf, has the same semantics as the
  projector spec, and accepts control wire 0 over loop bodies (no phantom).

CHECKS
  P1  random Com trees (with cskip nodes), fresh control:
        extract(control? c C)  ==  P0_c + P1_c * extract(C)          [the adequacy]
  P2  the J1 cell shape (control wire 0, body = unrolled loop with cskip seed, gates on
      wires >= 1): per-leaf compile passes P1's identity.
  P3  ctrl-of-Toffoli: body = embedU(15-gate CCX tree on wires 1,2,3), control 0:
        per-leaf compile == P0 + P1 * CCX  (the J1 Toffoli case the old route refused).
  P4  the frozen ctrl-of-Rz arm's 5-gate term == control q (Rz lam t) semantically
      (the ctrl_rz_arm_agrees obligation: ONE convention).
  N1  ATTRIBUTABLE NEGATIVE — the whole-body route on P2's body:
        * at control 0 (phantom collision): produces a NON-UNITARY matrix that differs
          from the projector spec, while the per-leaf route is correct;
        * at a fresh control >= 1: whole-body and per-leaf AGREE.
      => the defect is exactly {control = 0} x {cskip in body}, nothing else.
  N2  GUARD LOAD-BEARING — control on a leaf-support wire: the UNGUARDED per-leaf
      compile differs from the projector spec (so `none` is the only honest output).

Exit 0 iff every P passes and every N fails exactly where predicted.
"""

import numpy as np
import sys
import random

TOL = 1e-11


def rotation(th, ph, lam):
    return np.array(
        [[np.cos(th / 2), -np.exp(1j * lam) * np.sin(th / 2)],
         [np.exp(1j * ph) * np.sin(th / 2),
          np.exp(1j * (ph + lam)) * np.cos(th / 2)]], dtype=complex)


I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
P0 = np.array([[1, 0], [0, 0]], dtype=complex)
P1 = np.array([[0, 0], [0, 1]], dtype=complex)


def pad1(n, wire, M):
    return np.kron(np.kron(np.eye(2 ** wire), M), np.eye(2 ** (n - wire - 1)))


def cnot_mat(n, c, t):
    # pad_ctrl with NO distinctness guard — degenerate at c == t, exactly like the repo.
    return pad1(n, c, P0) + pad1(n, c, P1) @ pad1(n, t, X)


# ── UCom: ('app1', (th,ph,lam), t) | ('app2', c, t) | ('seq', a, b) ─────────────────

def u_support(u):
    if u[0] == 'app1':
        return {u[2]}
    if u[0] == 'app2':
        return {u[1], u[2]}
    return u_support(u[1]) | u_support(u[2])


def uc_eval(u, n):
    if u[0] == 'app1':
        return pad1(n, u[2], rotation(*u[1]))
    if u[0] == 'app2':
        return cnot_mat(n, u[1], u[2])
    return uc_eval(u[2], n) @ uc_eval(u[1], n)      # seq a b = eval b * eval a


def ccx_gates(a, b, c):
    """The shipped 15-gate CCX tree as a UCom seq (applied order), QuantumGate.lean:189."""
    H = ('app1', (np.pi / 2, 0.0, np.pi), c)
    T = lambda w: ('app1', (0.0, 0.0, np.pi / 4), w)
    Td = lambda w: ('app1', (0.0, 0.0, -np.pi / 4), w)
    seq = [H, ('app2', b, c), Td(c), ('app2', a, c),
           T(c), ('app2', b, c), Td(c), ('app2', a, c),
           ('app2', a, b), Td(b), ('app2', a, b),
           T(a), T(b), T(c), ('app1', (np.pi / 2, 0.0, np.pi), c)]
    u = seq[0]
    for g in seq[1:]:
        u = ('seq', u, g)
    return u


def control_u(q, u):
    """BaseUCom.control, per Core/UnitaryOps.lean:991."""
    if u[0] == 'seq':
        return ('seq', control_u(q, u[1]), control_u(q, u[2]))
    if u[0] == 'app1':
        th, ph, lam = u[1]
        t = u[2]
        alpha = (ph + lam) / 2
        seq = [('app1', (0.0, 0.0, alpha), q),                    # P(alpha) on control
               ('app1', (0.0, 0.0, (lam - ph) / 2), t),           # C
               ('app2', q, t),
               ('app1', (-th / 2, 0.0, -(ph + lam) / 2), t),      # B
               ('app2', q, t),
               ('app1', (th / 2, ph, 0.0), t)]                    # A
        v = seq[0]
        for g in seq[1:]:
            v = ('seq', v, g)
        return v
    if u[0] == 'app2':
        return ccx_gates(q, u[1], u[2])                            # ctrl-CNOT = CCX tree
    raise ValueError(u)


SKIP = ('app1', (0.0, 0.0, 0.0), 0)   # BaseUCom.SKIP = ID 0 — A GATE AT WIRE 0


# ── Com: ('cskip',) | ('embedU', u) | ('useq', a, b) ────────────────────────────────

def com_extract(C):
    """comUnitary (SignedCircBridge.lean:46): cskip |-> SKIP (the phantom!)."""
    if C[0] == 'cskip':
        return SKIP
    if C[0] == 'embedU':
        return C[1]
    return ('seq', com_extract(C[1]), com_extract(C[2]))


def com_eval(C, n):
    return uc_eval(com_extract(C), n)


def com_leaf_wires(C):
    if C[0] == 'cskip':
        return set()
    if C[0] == 'embedU':
        return u_support(C[1])
    return com_leaf_wires(C[1]) | com_leaf_wires(C[2])


def com_control(c, C, guarded=True):
    """Com.control?: per-leaf.  Returns None iff a leaf guard fires (guarded mode)."""
    if C[0] == 'cskip':
        return C
    if C[0] == 'embedU':
        if guarded and c in u_support(C[1]):
            return None
        return ('embedU', control_u(c, C[1]))
    a = com_control(c, C[1], guarded)
    b = com_control(c, C[2], guarded)
    if a is None or b is None:
        return None
    return ('useq', a, b)


def whole_body_control(c, C):
    """The task's proposed route: extract, control the WHOLE unitary, re-embed."""
    return ('embedU', control_u(c, com_extract(C)))


def proj_spec(c, C, n):
    return pad1(n, c, P0) + pad1(n, c, P1) @ com_eval(C, n)


def rand_angles(rng):
    return tuple(rng.uniform(-2 * np.pi, 2 * np.pi, 3))


def rand_com(rng, wires, depth):
    """Random Com tree over the given wires; inserts cskip nodes deliberately."""
    r = rng.random()
    if depth == 0 or r < 0.2:
        if r < 0.07:
            return ('cskip',)
        if len(wires) >= 2 and rng.random() < 0.4:
            c, t = rng.choice(list(wires), size=2, replace=False)
            return ('embedU', ('app2', int(c), int(t)))
        return ('embedU', ('app1', rand_angles(rng), int(rng.choice(list(wires)))))
    return ('useq', rand_com(rng, wires, depth - 1), rand_com(rng, wires, depth - 1))


def close(A, B):
    return np.max(np.abs(A - B)) < TOL


def is_unitary(M):
    return close(M.conj().T @ M, np.eye(M.shape[0]))


fails = []


def check(name, ok):
    print(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        fails.append(name)


rng = np.random.default_rng(20260813)

# P1: random trees, fresh control
n = 4
p1_ok = True
trials = 0
while trials < 60:
    ctrl = int(rng.integers(0, n))
    body_wires = [w for w in range(n) if w != ctrl]
    C = rand_com(rng, body_wires, 3)
    got = com_control(ctrl, C)
    if got is None:            # cannot happen: control is fresh by construction
        p1_ok = False
        break
    trials += 1
    if not close(com_eval(got, n), proj_spec(ctrl, C, n)):
        p1_ok = False
        break
check("P1  per-leaf control? == P0 + P1*U on 60 random fresh-control trees (n=4)", p1_ok)

# P2: the J1 cell shape — control wire 0, unrolled-loop body with cskip seed
n = 4
loop_body = ('useq', ('useq', ('cskip',),
                      ('embedU', ('app1', rand_angles(rng), 1))),
             ('embedU', ('app2', 2, 3)))
got = com_control(0, loop_body)
check("P2  J1 shape: control 0 over cskip-seeded loop body ACCEPTED and correct",
      got is not None and close(com_eval(got, n), proj_spec(0, loop_body, n)))

# P3: ctrl of a Toffoli payload (the case the old Gate.ctrlBy route refused)
n = 4
tof_body = ('embedU', ccx_gates(1, 2, 3))
got = com_control(0, tof_body)
check("P3  control 0 over the 15-gate CCX payload == P0 + P1*CCX",
      got is not None and close(com_eval(got, n), proj_spec(0, tof_body, n)))

# P4: the frozen ctrl-of-Rz arm's emitted 5-gate term vs control q (Rz lam t)
p4_ok = True
for _ in range(10):
    lam = float(rng.uniform(-2 * np.pi, 2 * np.pi))
    q, t = 0, 1
    five = [('app1', (0.0, 0.0, lam / 2), q), ('app2', q, t),
            ('app1', (0.0, 0.0, -lam / 2), t), ('app2', q, t),
            ('app1', (0.0, 0.0, lam / 2), t)]
    u5 = five[0]
    for g in five[1:]:
        u5 = ('seq', u5, g)
    ucomp = control_u(q, ('app1', (0.0, 0.0, lam), t))
    if not close(uc_eval(u5, 2), uc_eval(ucomp, 2)):
        p4_ok = False
check("P4  frozen ctrl-Rz arm == compiled control q (Rz lam t)  (10 random angles)", p4_ok)

# N1: the whole-body route on P2's body
n = 4
wb0 = whole_body_control(0, loop_body)               # phantom collision at wire 0
M0 = com_eval(wb0, n)
n1a = (not close(M0, proj_spec(0, loop_body, n))) and (not is_unitary(M0))
wb2_ok = True
for c in [1, 2, 3]:
    body = ('useq', ('useq', ('cskip',),
                     ('embedU', ('app1', rand_angles(rng), (c % 3) + 1 if (c % 3) + 1 != c else 0))),
            ('embedU', ('app1', rand_angles(rng), (c + 1) % n if (c + 1) % n != c else (c + 2) % n)))
    # build a body guaranteed fresh of c
    bw = [w for w in range(1, n) if w != c]
    body = ('useq', ('cskip',), ('embedU', ('app1', rand_angles(rng), bw[0])))
    if c == 0:
        continue
    wb = whole_body_control(c, body)
    pl = com_control(c, body)
    if not close(com_eval(wb, n), com_eval(pl, n)):
        wb2_ok = False
check("N1a whole-body route at control 0: NON-UNITARY and != projector spec", n1a)
check("N1b whole-body route at fresh control >= 1: agrees with per-leaf", wb2_ok)

# N2: unguarded per-leaf compile with control ON a support wire fails the spec
n = 2
bad_body = ('embedU', ('app1', (np.pi, 0.0, np.pi), 1))       # X on wire 1
un = com_control(1, bad_body, guarded=False)                   # control ALSO wire 1
n2 = not close(com_eval(un, n), proj_spec(1, bad_body, n))
check("N2  unguarded compile at control-in-support != projector spec (guard load-bearing)",
      n2)
# and the guarded arm refuses
check("N2' guarded control? refuses control-in-support (returns none)",
      com_control(1, bad_body) is None)

print()
if fails:
    print("FAILURES:", fails)
    sys.exit(1)
print("ALL CHECKS PASS — per-leaf Com.control? is the correct arm; the whole-body")
print("extract-then-control route is refuted at control wire 0 by the cskip phantom.")
sys.exit(0)
