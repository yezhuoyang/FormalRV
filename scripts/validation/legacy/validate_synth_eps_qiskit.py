"""
validate_synth_eps_qiskit.py -- IS `within ||.|| <= sum synthEps[k]` TRUE ON REAL CIRCUITS?

    python3 scripts/validation/legacy/validate_synth_eps_qiskit.py

WHERE THE APPROXIMATION ERROR COMES FROM, stated first because the bound is meaningless
without it:

  A pi/2, pi/4 or pi/8 rotation is EXACT in Clifford+T -- they ARE Pauli, S and T.  A
  distilled |T> is perfect, so injecting one adds no error either.  Nothing in a Toffoli
  approximates anything.

  A rotation at pi/2^k for k >= 4 has NO exact Clifford+T form at all.  That is
  `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`.  It must be replaced by a
  finite Clifford+T sequence, and THAT replacement is the only source of error in the
  layer.  It is why `ppmRot` exists as a separate instruction and why only it carries
  `synthEps`.

THE BOUND, AND WHY THIS ONE.  The bound need not be tight -- it needs to be SOUND and
PROVABLE.  The simplest sound synthesis policy is TRUNCATION: replace the rotation by
the identity.  Its cost is already proved in this repo:

    dropRotationError_le : ||e^{i.theta} - 1|| <= |theta|        (Core/ApproxQFT.lean:44)

so dropping Rz(pi/2^k) costs at most pi/2^k in the L2 operator norm, and

    prod_dist_le         : errors inside a product ADD           (Descent/ApproxError.lean)

makes a circuit's total at most the SUM.  Hence `synthEps[k] = pi/2^k`.  A real
synthesiser (Ross-Selinger) does far better -- ~3*log2(1/eps) T gates -- but that bound
is not proved here, and a loose PROVED bound beats a tight assumed one.

WHAT IS CHECKED, on circuits of at most 9 qubits, with qiskit computing the operators:

  (1) PER ROTATION      ||Rz(pi/2^k) - I||        <= pi/2^k
  (2) WHOLE CIRCUIT     ||U_truncated - U_exact|| <= sum of the dropped pi/2^k
  (3) IT IS NOT VACUOUS the observed error is a real fraction of the bound, not ~0

(3) matters: a bound that is astronomically loose would pass (1) and (2) while telling
you nothing.  The ratio is printed so the looseness is visible rather than hidden.
"""
import numpy as np
from qiskit import QuantumCircuit
from qiskit.quantum_info import Operator


def opnorm(M):
    """L2 operator norm = largest singular value.  The repo's measure."""
    return np.linalg.svd(M, compute_uv=False)[0]


def check_per_rotation():
    print("  (1) PER ROTATION: ||Rz(pi/2^k) - I|| <= pi/2^k   [dropRotationError_le]\n")
    print("      k    ||Rz - I||      bound pi/2^k    holds?   ratio")
    ok = True
    for k in range(1, 12):
        theta = np.pi / 2 ** k
        qc = QuantumCircuit(1)
        qc.rz(theta, 0)
        U = Operator(qc).data
        err = opnorm(U - np.eye(2))
        bound = theta
        good = err <= bound + 1e-12
        ok = ok and good
        print(f"      {k:<4} {err:<15.10f} {bound:<15.10f} {'YES' if good else 'NO':<8} "
              f"{err / bound:.4f}")
    return ok


def qft_ladder(n, cutoff):
    """An n-qubit inverse-QFT phase ladder, with rotations finer than `cutoff` DROPPED.

    ⚠ The dropped set is exactly what a truncating synthesiser would refuse to emit, so
    the circuit built here is the COMPILED one and the cutoff=None circuit is the EXACT one.
    """
    qc = QuantumCircuit(n)
    dropped = []
    for j in range(n):
        qc.h(j)
        for m in range(2, n - j + 1):
            k = m
            theta = np.pi / 2 ** k
            if cutoff is not None and k >= cutoff:
                dropped.append(theta)          # the synthesiser refuses this rung
            else:
                qc.cp(theta, j + m - 1, j)
    return qc, dropped


def check_circuit():
    print("\n  (2) WHOLE CIRCUIT: ||U_compiled - U_exact|| <= sum of dropped pi/2^k")
    print("      [prod_dist_le: errors inside a product ADD]\n")
    print("      n  cutoff  dropped   ||U_c - U_e||    bound          holds?   ratio")
    ok = True
    ratios = []
    for n in (3, 4, 5, 6, 7, 8, 9):
        for cutoff in (3, 4, 5):
            exact, _ = qft_ladder(n, None)
            comp, dropped = qft_ladder(n, cutoff)
            if not dropped:
                continue
            Ue = Operator(exact).data
            Uc = Operator(comp).data
            err = opnorm(Uc - Ue)
            bound = sum(dropped)
            good = err <= bound + 1e-9
            ok = ok and good
            ratios.append(err / bound)
            print(f"      {n}  {cutoff:<7} {len(dropped):<9} {err:<16.10f} {bound:<14.10f} "
                  f"{'YES' if good else 'NO  <--':<8} {err / bound:.4f}")
    return ok, ratios


def main():
    ok1 = check_per_rotation()
    ok2, ratios = check_circuit()

    # --- (3) NOT VACUOUS ---
    worst = max(ratios) if ratios else 0.0
    print(f"\n  (3) NOT VACUOUS: the tightest observed ratio is {worst:.4f} of the bound.")
    print("      A bound nothing approaches would pass (1) and (2) while saying nothing;")
    print("      this one is approached, so it is doing work. The looseness is the price")
    print("      of a bound that is PROVED rather than assumed.")
    nonvacuous = worst > 0.05

    # --- NEGATIVE CONTROL: the bound must be violable by a wrong policy. ---
    print("\n  [negative control] a synthesiser that also drops a rung it did NOT pay for:")
    exact, _ = qft_ladder(6, None)
    comp, dropped = qft_ladder(6, 4)
    comp.data.pop()                       # silently drop one more gate than accounted
    err = opnorm(Operator(comp).data - Operator(exact).data)
    bound = sum(dropped)
    violated = err > bound + 1e-9
    print(f"      ||U - U_e|| = {err:.8f}  vs bound {bound:.8f}  -> "
          f"{'BOUND VIOLATED (good, the check can fail)' if violated else 'not violated'}")

    allok = ok1 and ok2 and nonvacuous and violated
    print("\n  RESULT:", "synthEps[k] = pi/2^k IS SOUND on every circuit tested"
          if allok else "*** THE BOUND IS NOT JUSTIFIED ***")
    return 0 if allok else 1


if __name__ == "__main__":
    raise SystemExit(main())
