# Coherent TRUNCATED SELECT modexp oracle: QASM <-> Lean T-count cross-check (certified instance)
# ------------------------------------------------------------------------------------------------
# Third-party (Qiskit) confirmation on a CERTIFIED CONCRETE INSTANCE of the coherent truncated
# select oracle (`selectTruncModexp`, FormalRV.Shor.CFS.CoherentTruncSelectModexp).
#
# LIMITATION (explicit, honest): `selectTruncModexp P ainvss ...` is NONCOMPUTABLE (its branch bodies
# use the symbolic CRT step list `truncSteps` -- product of primes / crtBasisNat -- which Lean cannot
# `#eval`).  So `scripts/emitters/EmitCoherentTruncSelectQASM.lean` emits the IDENTICAL structure -- the real
# `selectGate` (guardOn/controlGate lowering) over the real `gidney25ApproxModexp` branch bodies (real
# `residueFold` + `loop4Routed`) -- with ONLY the noncomputable CRT `truncSteps` replaced by an
# explicit literal step list.  This exercises the full coherent-select resource machinery on a genuine
# circuit; it is NOT a demo combinator with an arbitrary body.
#
# For each emitted circuit, Qiskit INDEPENDENTLY loads the .qasm, counts native `ccx` gates, and
# confirms `7 * #ccx == tcount` (`tcount_eq_seven_numCCX`) -- the `7 * #ccx == Gate.tcount C`
# cross-check for the coherent truncated-select oracle, on the actual concrete Gate IR object.
#
# Run (after the emit script): python scripts/validation/coherent_trunc_select_qiskit_validation.py
import sys
from qiskit import qasm2

# (name, Lean-emitted numCCX, Lean-emitted tcount) -- from EmitCoherentTruncSelectQASM.lean output.
CASES = [
    ("coh_trunc_body_e0", 80, 560),    # one real truncated modexp branch body
    ("coh_selectTrunc_m1", 788, 5516), # the certified concrete selectTruncModexp instance
]

FAIL = []

def check(name, ok, detail):
    print(("PASS  " if ok else "FAIL  ") + name + "   " + detail)
    if not ok:
        FAIL.append(name)

for name, lean_numCCX, lean_tcount in CASES:
    path = f"PyCircuits/qasm/{name}.qasm"
    qc = qasm2.load(path)
    ops = qc.count_ops()
    qiskit_ccx = ops.get("ccx", 0)
    stray = {g: c for g, c in ops.items() if g not in ("x", "cx", "ccx")}
    ok = (qiskit_ccx == lean_numCCX
          and 7 * qiskit_ccx == lean_tcount
          and not stray)
    check(name, ok,
          f"qiskit #ccx={qiskit_ccx} (lean numCCX={lean_numCCX}); "
          f"7*#ccx={7 * qiskit_ccx} (lean tcount={lean_tcount}); ops={dict(ops)}")

print()
if FAIL:
    print(f"{len(FAIL)} FAILURES")
    sys.exit(1)
print("ALL COHERENT TRUNCATED-SELECT QASM CROSS-CHECKS PASSED "
      "(7 * #ccx == tcount on the certified concrete instance)")
