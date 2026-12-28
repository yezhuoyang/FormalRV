import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro

/-!
# Resource column of `Pauli.prog`

This module reads the program and spec of `FormalRV/Examples/Pauli/Pauli.prog` as parses (`p90`,
`r90`), computes the cost of the one-gate program (`p90_cost`), pins the parsed resource row
(`r90_parse`), and proves that the declared resource line holds (`r90_specCostOK`). The `depth`,
`width`, `ops` and `qubits` entries are not `specCostOK` keys: they are a separate claim, left
exactly as declared and not proved here.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.Examples.Pauli

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra
  (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)


/-! ## §1 The files, as parses -/

prog_def p90 from "FormalRV/Examples/Pauli/Pauli.prog"

qparmspec_def r90 from "FormalRV/Examples/Pauli/Pauli.prog" for "program"


/-! ### 90 -/
theorem p90_cost (env : List (String × Nat)) :
    Circ.cost? env [] p90
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl


theorem r90_parse :
    r90.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 1),
      (ResKey.qubits, SExpr.lit 1)] := rfl


/-! ### §4 The three columns -/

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
