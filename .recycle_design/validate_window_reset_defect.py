#!/usr/bin/env python3
"""
Does `windowRecyclePerBit`'s MISSING MEASUREMENT GUARD actually change anything?

`FormalRV/Audit/GidneyEkera2021/Recycled/Interleaved/WindowResetDefect.lean` proves SYNTACTICALLY
that the GE2021 recycler applies

    recordResetBody ctrl rec = CNOT ctrl rec ; X ctrl

BARE, while the prototype `recycledStageRec` wraps it as `Com.meas ctrl (recordResetBody) cskip`.
Nothing there evaluates `c_eval`, so the SEMANTIC consequence was unproven.  This settles it by
simulation before any further Lean work is invested.

⚠ VALIDATE THE VALIDATOR FIRST.  §0 checks the simulator against facts whose answers are known
independently (CNOT truth table, measurement kills coherences and preserves trace, H then measure is
50/50, and a guarded reset really does return a |1> control to |0>).  Without that, a "MISMATCH"
below would be evidence about the simulator, not about the circuit.

Convention is fixed and used identically for BOTH circuits, so every comparison below is
convention-independent.
"""

import numpy as np

# ─────────────────────────────────────────────────────────────────────────────
# density-matrix machinery
# ─────────────────────────────────────────────────────────────────────────────

def kron_all(ops):
    out = np.array([[1.0 + 0j]])
    for o in ops:
        out = np.kron(out, o)
    return out

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
P0 = np.array([[1, 0], [0, 0]], dtype=complex)
P1 = np.array([[0, 0], [0, 1]], dtype=complex)


def op1(n, q, M):
    """single-qubit op M on wire q of n wires (wire 0 = most significant)."""
    return kron_all([M if i == q else I2 for i in range(n)])


def proj(n, q, b):
    return op1(n, q, P1 if b else P0)


def cnot(n, c, t):
    """CNOT with control c, target t."""
    return proj(n, c, 0) + proj(n, c, 1) @ op1(n, t, X)


def apply_u(rho, U):
    return U @ rho @ U.conj().T


def measure_channel(rho, n, q):
    """rho -> P1 rho P1 + P0 rho P0 (measure-and-forget)."""
    a, b = proj(n, q, 1), proj(n, q, 0)
    return a @ rho @ a.conj().T + b @ rho @ b.conj().T


def basis_rho(n, bits):
    v = np.zeros((2 ** n, 1), dtype=complex)
    idx = 0
    for b in bits:
        idx = idx * 2 + b
    v[idx, 0] = 1.0
    return v @ v.conj().T


def prob_wire(rho, n, q, b):
    return float(np.real(np.trace(proj(n, q, b) @ rho)))


# ─────────────────────────────────────────────────────────────────────────────
# the two reset forms
# ─────────────────────────────────────────────────────────────────────────────

def reset_bare(rho, n, ctrl, rec):
    """recordResetBody applied UNCONDITIONALLY — what windowRecyclePerBit does."""
    U = op1(n, ctrl, X) @ cnot(n, ctrl, rec)      # CNOT first, then X  (useq order)
    return apply_u(rho, U)


def reset_guarded(rho, n, ctrl, rec):
    """Com.meas ctrl (recordResetBody ctrl rec) cskip — what recycledStageRec does."""
    a, b = proj(n, ctrl, 1), proj(n, ctrl, 0)
    branch1 = a @ rho @ a.conj().T
    branch0 = b @ rho @ b.conj().T
    U = op1(n, ctrl, X) @ cnot(n, ctrl, rec)
    return apply_u(branch1, U) + branch0


# ─────────────────────────────────────────────────────────────────────────────
# §0  VALIDATE THE VALIDATOR
# ─────────────────────────────────────────────────────────────────────────────

def sanity():
    print("=" * 78)
    print("SANITY (validate the validator)")
    ok = True

    # CNOT truth table on 2 wires
    for c in (0, 1):
        for t in (0, 1):
            rho = basis_rho(2, [c, t])
            out = apply_u(rho, cnot(2, 0, 1))
            want = basis_rho(2, [c, t ^ c])
            d = np.max(np.abs(out - want))
            ok &= d < 1e-12
            print(f"  CNOT |{c}{t}> -> |{c}{t ^ c}> : max|diff| = {d:.2e}")

    # measurement kills coherences, preserves trace
    v = np.zeros((4, 1), dtype=complex); v[0, 0] = v[3, 0] = 1 / np.sqrt(2)
    bell = v @ v.conj().T
    m = measure_channel(bell, 2, 0)
    off = abs(m[0, 3])
    tr = float(np.real(np.trace(m)))
    ok &= off < 1e-12 and abs(tr - 1) < 1e-12
    print(f"  measure kills coherence: |rho_03| = {off:.2e}, trace = {tr:.12f}")

    # H then measure is 50/50
    r = apply_u(basis_rho(1, [0]), H)
    r = measure_channel(r, 1, 0)
    p0, p1 = prob_wire(r, 1, 0, 0), prob_wire(r, 1, 0, 1)
    ok &= abs(p0 - 0.5) < 1e-12 and abs(p1 - 0.5) < 1e-12
    print(f"  H then measure: p0 = {p0:.6f}, p1 = {p1:.6f}")

    # the GUARDED reset returns a |1> control to |0> and records onto rec
    r = reset_guarded(basis_rho(2, [1, 0]), 2, 0, 1)
    pc = prob_wire(r, 2, 0, 0)     # ctrl should be |0>
    pr = prob_wire(r, 2, 1, 1)     # rec should be |1>
    ok &= abs(pc - 1) < 1e-12 and abs(pr - 1) < 1e-12
    print(f"  guarded reset on |ctrl=1>: P(ctrl=0) = {pc:.6f}, P(rec=1) = {pr:.6f}")

    print("  simulator OK" if ok else "  *** SIMULATOR BROKEN — stop ***")
    return ok


# ─────────────────────────────────────────────────────────────────────────────
# §1  the single-stage comparison
# ─────────────────────────────────────────────────────────────────────────────

def single_stage():
    print()
    print("=" * 78)
    print("§1  ONE RESET STAGE — bare vs guarded, on each control input")
    print("     wires: 0 = ctrl (the reused window wire), 1 = rec")
    print()
    print("  ctrl in | P(ctrl=0) bare | P(ctrl=0) guarded | P(rec=1) bare | P(rec=1) guarded")
    rows = []
    for name, rho in [("|0>", basis_rho(2, [0, 0])),
                      ("|1>", basis_rho(2, [1, 0])),
                      ("|+>", apply_u(basis_rho(2, [0, 0]), op1(2, 0, H)))]:
        rb, rg = reset_bare(rho, 2, 0, 1), reset_guarded(rho, 2, 0, 1)
        cb, cg = prob_wire(rb, 2, 0, 0), prob_wire(rg, 2, 0, 0)
        eb, eg = prob_wire(rb, 2, 1, 1), prob_wire(rg, 2, 1, 1)
        rows.append((name, cb, cg, eb, eg))
        print(f"    {name:4s} | {cb:14.6f} | {cg:17.6f} | {eb:13.6f} | {eg:16.6f}")
    return rows


# ─────────────────────────────────────────────────────────────────────────────
# §2  the multi-window comparison — does it corrupt the RECORDS?
# ─────────────────────────────────────────────────────────────────────────────

def multi_window(nwin=3):
    """Reuse ONE window wire across `nwin` windows, recording each onto its own wire.

    Per window: H on the window wire (the |+> prep), then the reset stage.
    This is the recycling skeleton: what matters is whether the record-wire
    distribution differs between the bare and guarded resets.
    """
    print()
    print("=" * 78)
    print(f"§2  {nwin} WINDOWS reusing ONE window wire — record-band distribution")
    n = 1 + nwin          # wire 0 = window, wires 1..nwin = records

    def run(reset):
        rho = basis_rho(n, [0] * n)
        for j in range(nwin):
            rho = apply_u(rho, op1(n, 0, H))       # prep |+> on the reused wire
            rho = reset(rho, n, 0, 1 + j)          # record + reset
        return rho

    rb, rg = run(reset_bare), run(reset_guarded)

    # full joint distribution over the nwin record wires
    def joint(rho):
        out = {}
        for k in range(2 ** nwin):
            bits = [(k >> (nwin - 1 - i)) & 1 for i in range(nwin)]
            P = np.eye(2 ** n, dtype=complex)
            for i, b in enumerate(bits):
                P = P @ proj(n, 1 + i, b)
            out[tuple(bits)] = float(np.real(np.trace(P @ rho)))
        return out

    jb, jg = joint(rb), joint(rg)
    print("   records | bare      | guarded")
    worst = 0.0
    for k in sorted(jb):
        d = abs(jb[k] - jg[k]); worst = max(worst, d)
        print(f"    {''.join(map(str,k))}    | {jb[k]:.6f}  | {jg[k]:.6f}")
    print(f"\n  max |bare - guarded| over record outcomes = {worst:.3e}")
    print(f"  P(window wire = |0>) at the end:  bare = {prob_wire(rb,n,0,0):.6f}"
          f"   guarded = {prob_wire(rg,n,0,0):.6f}")
    return worst


# ─────────────────────────────────────────────────────────────────────────────
# §3  the PHASE-SENSITIVE stage — what §2 could not see
# ─────────────────────────────────────────────────────────────────────────────

def rz(theta):
    return np.array([[1, 0], [0, np.exp(1j * theta)]], dtype=complex)


def phase_sensitive(nwin=3, theta=np.pi / 3):
    """§2's skeleton had NO phase and NO closing H, so a |+> vs |-> sign was invisible.

    The real per-window body ends in a SEMICLASSICAL IQFT: conditional phases, then H, then a
    Z-basis read.  That sequence IS phase sensitive — H|0> = |+> but H|1> = |->, and after Rz(theta)
    and a closing H those give MIRRORED outcome probabilities.  So a window wire left at |1> by the
    missing guard flips the recorded bit's distribution.
    """
    print()
    print("=" * 78)
    print(f"§3  PHASE-SENSITIVE window body (prep H, Rz({theta:.4f}), H, record+reset), "
          f"{nwin} windows")
    n = 1 + nwin

    def run(reset):
        rho = basis_rho(n, [0] * n)
        for j in range(nwin):
            rho = apply_u(rho, op1(n, 0, H))          # prep
            rho = apply_u(rho, op1(n, 0, rz(theta)))  # the window's phase
            rho = apply_u(rho, op1(n, 0, H))          # closing H of the semiclassical read
            rho = reset(rho, n, 0, 1 + j)             # record + reset
        return rho

    rb, rg = run(reset_bare), run(reset_guarded)

    def marginals(rho):
        return [prob_wire(rho, n, 1 + j, 1) for j in range(nwin)]

    mb, mg = marginals(rb), marginals(rg)
    print("   window | P(record=1) bare | P(record=1) guarded")
    worst = 0.0
    for j in range(nwin):
        d = abs(mb[j] - mg[j]); worst = max(worst, d)
        print(f"     {j}     | {mb[j]:16.6f} | {mg[j]:19.6f}")
    print()
    print(f"  max |bare - guarded| over per-window record marginals = {worst:.3e}")
    # ANALYTIC CROSS-CHECK: one round of (H, Rz(theta), H) then a Z read is textbook
    # single-qubit phase estimation, P(1) = sin^2(theta/2) — but ONLY if the wire really
    # started at |0>.  The guarded form should hit it at EVERY window; the bare form cannot.
    want = np.sin(theta / 2) ** 2
    print(f"  analytic P(record=1) for a correctly reset wire = sin^2(theta/2) = {want:.6f}")
    eg = max(abs(mg[j] - want) for j in range(nwin))
    eb = max(abs(mb[j] - want) for j in range(nwin))
    print(f"    guarded: max deviation from analytic = {eg:.3e}   <- should be ~0")
    print(f"    bare   : max deviation from analytic = {eb:.3e}")
    print(f"  P(window wire = |0>) at the end:  bare = {prob_wire(rb,n,0,0):.6f}"
          f"   guarded = {prob_wire(rg,n,0,0):.6f}")
    return worst


if __name__ == "__main__":
    if not sanity():
        raise SystemExit(1)
    single_stage()
    worst2 = multi_window(3)
    worst3 = phase_sensitive(3)
    worst = max(worst2, worst3)
    print()
    print("=" * 78)
    print(f"  §2 (no phase, no closing H) : max diff = {worst2:.3e}")
    print(f"  §3 (phase-sensitive read)   : max diff = {worst3:.3e}")
    if worst > 1e-9:
        print(f"VERDICT: the missing guard CHANGES THE RECORD DISTRIBUTION (max diff {worst:.3e}).")
        print("         The defect is SEMANTIC, not cosmetic.")
    else:
        print(f"VERDICT: record distributions AGREE (max diff {worst:.3e}).")
        print("         The missing guard does NOT change the record statistics here.")
    print("=" * 78)
