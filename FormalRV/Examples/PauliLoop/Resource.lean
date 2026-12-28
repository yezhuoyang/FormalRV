import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro

/-!
# Resource column of `PauliLoop.prog`

This module reads the program and spec of `FormalRV/Examples/PauliLoop/PauliLoop.prog` as parses
(`p92`, `r92`), pins the parsed resource row (`r92_parse`), computes the cost of the `n`-trip loop
(`p92_cost`), and proves that the declared resource line holds at every `n` (`r92_specCostOK`). The
negative controls `r92_refutes_a_wrong_clifford` and `r92_refutes_three_at_four` show that a wrong
Clifford count is rejected. Only the five `Cost` keys are checked by `specCostOK`; the declared
`depth`, `width`, `ops` and `qubits` are not proved here.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.Examples.PauliLoop

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra
  (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)

prog_def p92 from "FormalRV/Examples/PauliLoop/PauliLoop.prog"

qparmspec_def r92 from "FormalRV/Examples/PauliLoop/PauliLoop.prog" for "program"


/-! ### 92 -/
theorem r92_parse :
    r92.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.var "n"), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.var "n"), (ResKey.ops, SExpr.var "n"),
      (ResKey.qubits, SExpr.var "n")] := rfl


theorem p92_cost (N F : Nat) (env : List (String × Nat)) :
    Circ.cost? (("n", N) :: env) [] (FormalRV.QParam.elabAt [] [] (F+2) (("n", N) :: env) p92)
      = some { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt [] [] (F+1) (("i", 0+k) :: ("n", N) :: env)
            (Circ.X (GExpr.var "i"))) (N - 0)).costN? 0 (("n", N) :: env) [] = _
  rw [cost_unrollAsc_const (("n", N) :: env) [] 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (N - 0)]
  simp


theorem r92_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK r92 d93 F c { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r92_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial


/-! ### §5 The negative controls -/

theorem r92_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ N) :
    ¬ specCostOK r92 d93 F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.var "n") ∈ r92.resource := by rw [r92_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF d93 F c (SExpr.var "n")) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)] at h2
  exact hk (by exact_mod_cast h2)


theorem r92_refutes_three_at_four (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK r92 d93 F c { cliff := 3 } :=
  r92_refutes_a_wrong_clifford F c 4 hn { cliff := 3 } (by decide)

#print axioms p92_cost
#print axioms r92_refutes_a_wrong_clifford
#print axioms r92_specCostOK

end FormalRV.Examples.PauliLoop
