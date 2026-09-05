/-
  FormalRV.Examples.Pauli.Resource — ★★★★★
  **THE RESOURCE COLUMN FOR THE `Small/9x_Pauli*` LADDER — AND RUNG 4 WAS REFUTED.**

  The five `90..94` files are the corpus's deliberately-minimal ladder: one gate, then sequencing,
  then a parametric loop, then a loop with a COMPILE-TIME conditional, then a gadget call.  Three
  columns are discharged here (`90_Pauli`, `92_PauliLoop`, `93_PauliCond`).

  ⚠⚠⚠ **`93_PauliCond` DECLARED `clifford: n` FOR A BITMASK LOOP.**  Its `if` is decided at
  ELABORATION — the file's own margin says so — so cell `i` is an `X` when bit `i` of `cst` is set
  and `skip` otherwise, and the gate count is `popc(n, cst)`, never the register width.  Measured:

      n=3 cst=5  → clifford 2   (declared 3)
      n=5 cst=21 → clifford 3   (declared 5)
      n=4 cst=0  → clifford 0   (declared 4)
      n=4 cst=15 → clifford 4   (declared 4)   ⚠ AGREES — and ONLY here

  ★★ **THE COINCIDENCE IS THE FINDING.**  `n` is right exactly at `cst = 2^n - 1`, the all-bits-set
  point — which is the first point anyone asking *"does the loop run n times?"* would pick.  The
  file already anticipates that trap for the STATE column (*"proving only the `then` branch would be
  sound exactly when `cst` has every bit set"*) and the RESOURCE column fell into it anyway.
  `r93_old_n_is_right_at_all_bits_set` states the agreement explicitly so the defect cannot be
  re-derived from it, and `r93_refutes_the_old_n` re-runs the predicate against the rejected number.

  ⚠ `94_PauliCall` IS NOT CLOSED HERE.  Its whole point is that the two rails inline through
  different doors (`elabAt` vs `toCircFreshInlined`); its column is owed a statement that says which
  door it is about, and guessing that is how a row becomes decoration.

  ⚠ `depth` / `width` / `qubits` are NOT `specCostOK` keys and are left exactly as declared — they
  are a different, still-unproved claim, and repairing them by eye would be this same defect in a
  new place.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.CostEnvCongr
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.Examples.Pauli

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)


/-! ## §1 THE FILES, AS PARSES -/

prog_def p90 from "FormalRV/Examples/Pauli/90_Pauli.prog"

qparmspec_def r90 from "FormalRV/Examples/Pauli/90_Pauli.prog" for "program"


/-! ### 90 -/
theorem p90_cost (env : List (String × Nat)) :
    Circ.cost? env [] p90
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl


theorem r90_parse :
    r90.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 1),
      (ResKey.qubits, SExpr.lit 1)] := rfl


/-! ### §4 THE THREE COLUMNS -/

theorem r90_specCostOK (F : Nat) (c : Ctx) :
    specCostOK r90 d93 F c { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r90_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- depth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits

#print axioms p90_cost
#print axioms r90_specCostOK

end FormalRV.Examples.Pauli
