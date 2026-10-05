# Coherent-select combinators: QASM <-> Lean T-count cross-check
# --------------------------------------------------------------
# Third-party (Qiskit) confirmation of the FormalRV coherent-select oracle machinery
# (`controlGate` / `guardOn` / `selectGate`, from FormalRV.Shor.CFS.CoherentSelect, the same
# combinators `selectModexp` is built from).  For each circuit emitted by
# `scripts/emitters/EmitCoherentSelectQASM.lean`, Qiskit INDEPENDENTLY loads the .qasm, counts the native
# `ccx` gates, and confirms:
#     #ccx(QASM as loaded by Qiskit)  ==  numCCX  (the Lean-emitted Toffoli count)
#     7 * #ccx                        ==  tcount  (the Lean-proved T-count; tcount_eq_seven_numCCX)
# This is the `7 * #ccx == Gate.tcount C` cross-check requested for the coherent-select oracle,
# on the identical Gate IR object, validated by a tool outside Lean.
#
# Run (after the emit script): python scripts/validation/coherent_select_qiskit_validation.py
import sys
from qiskit import qasm2

# (name, Lean-emitted numCCX, Lean-emitted tcount) -- from EmitCoherentSelectQASM.lean output.
CASES = [
    ("coh_controlGate_ccx", 3, 21),
    ("coh_guardOn_e2", 9, 63),
    ("coh_selectGate_m2", 36, 252),
    ("coh_selectGate_m3", 224, 1568),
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
    # only x / cx / ccx should appear (the Clifford+Toffoli IR); nothing else.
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
print("ALL COHERENT-SELECT QASM CROSS-CHECKS PASSED (7 * #ccx == tcount on every circuit)")
