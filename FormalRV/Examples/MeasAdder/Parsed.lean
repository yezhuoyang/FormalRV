import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamLayering
import FormalRV.Examples.MeasAdder.Resource
import FormalRV.Examples.MeasAdder.Depth

/-!
# Parsed count and depth columns of the measured adder

This module proves the measured adder's parsed `resource` block, `measReq.resource`, against the elaborated
program `elabProg env`: `ma_R_count_parsed_holds` gives a priced cost `maCost`
(`t = 7n`, `toff = n`, `cliff = 14n − 6`, `rot = 0`, `meas = n`) satisfying `specCostOK`, and
`ma_R_depth_parsed_holds` gives `specLayeringOK` from `measAdder_R_depth_holds`, both at every
`measAdder_W`-admitted environment through the context `maCtx`. The two columns are about one circuit by the
weld `measAdder_R_same_object_holds` of `MeasAdder.Resource`. As a negative control,
`ma_resource_refutes_a_wrong_clifford` and `measAdder_corpus_clifford_is_refuted` show the block rejects any
clifford count other than `14n − 6`, including the corpus value `12n − 6`.

The obligations are not defined in Lean: `measReq` is the parse of the `.prog` source's spec block, so with an
empty `resource` line `specCostOK` would hold of every cost. The weld matters because the two underlying
theorems price different terms: `measAdder_R_holds` costs `Circ.pevalAt` with loops left symbolic, while
`measAdder_R_depth_holds` schedules `elabProg env` with loops unrolled; `measAdder_R_same_object_holds` equates
their costs at every `W`-admitted environment, so both columns are stated about `elabProg env`.
-/

open FormalRV.QParamSpec
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.MeasAdder.Parsed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.MeasAdder.Spec

/-! ## §1 THE CONTEXT — MeasAdder has ONE `params` entry -/

noncomputable def maCtx (dim n : Nat) : Ctx := ctxOf measReq dim [("n", n)]

theorem maCtx_vars (dim n : Nat) :
    (maCtx dim n).vars = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ))] := rfl

theorem maLookup_n (dim n : Nat) : (maCtx dim n).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, maCtx_vars]

/-- …and the record base is `MeasAdderLegacy.prog`'s own `program[q: 3·n, c: n]`, i.e. `3n` — the same
    expression `MeasAdder.lean`'s `cbOf` is, which is what makes `measAdder_W_eq` an `Iff.rfl`. -/
theorem ma_qWidth_is_the_declaration :
    measReq.qWidth = some (SExpr.mul (.lit 3) (.var "n")) := rfl

/-! ## §2 THE `resource` LINE **IS** THE PARSE -/

theorem ma_resource_is_the_parse :
    measReq.resource =
      [ (ResKey.toffoli, .var "n")
      , (ResKey.t,       .mul (.lit 7) (.var "n"))
      , (ResKey.clifford, .sub (.mul (.lit 14) (.var "n")) (.lit 6))
      , (ResKey.rot,  .lit 0)
      , (ResKey.meas, .var "n")
      , (ResKey.depth, .sub (.mul (.lit 12) (.var "n")) (.lit 5)) ] := rfl

theorem ma_resource_is_not_empty : measReq.resource ≠ [] := by
  rw [ma_resource_is_the_parse]; simp

theorem ma_resource_is_fully_meant : resourceIsFullyMeant measReq := by
  intro k v hk
  rw [ma_resource_is_the_parse] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl

/-! ## §3 THE TWO COLUMNS, PROVED AS PARSES -/

/-- The `Cost` MeasAdder's parsed block names. -/
def maCost (n : Nat) : Cost :=
  { t := 7 * n, toff := n, cliff := 14 * n - 6, rot := 0, meas := n }

private theorem c14 (n : Nat) (hn : 2 ≤ n) :
    ((14 : ℕ) : ℂ) * ((n : ℕ) : ℂ) - ((6 : ℕ) : ℂ) = (((14 * n - 6 : ℕ) : ℕ) : ℂ) := by
  rw [Nat.cast_sub (by omega : 6 ≤ 14 * n)]; push_cast; ring

private theorem c12 (n : Nat) (hn : 2 ≤ n) :
    ((12 : ℕ) : ℂ) * ((n : ℕ) : ℂ) - ((5 : ℕ) : ℂ) = (((12 * n - 5 : ℕ) : ℕ) : ℂ) := by
  rw [Nat.cast_sub (by omega : 5 ≤ 12 * n)]; push_cast; ring

/-- **MEASADDER'S `R_count` COLUMN, AS THE PARSED OBLIGATION, HOLDS.**

THE `∃ cost, … = some cost` IS LOAD-BEARING — `Circ.cost?` is `none` on any un-inlined `call`,
so a `∀`-shaped wrapper is satisfied by a program that REFUSES TO PRICE.

AND IT IS STATED ABOUT `elabProg env`, the object the DEPTH column is also about — the weld
`measAdder_R_same_object_holds` is what makes that legitimate rather than a convenient choice. -/
theorem ma_R_count_parsed_holds (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    ∃ cost : Cost,
      Circ.cost? env [] (elabProg env) = some cost
        ∧ specCostOK measReq measDefs 64 (maCtx dim (nOf env)) cost := by
  have hn : 2 ≤ nOf env := ((measAdder_W_eq dim env).mp hw).1
  refine ⟨maCost (nOf env), measAdder_elab_costN env hn, ?_⟩
  · intro key val hmem
    rw [ma_resource_is_the_parse] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact toI_of_natCast_eq (m := (maCost (nOf env)).toff)
        (by simp only [evalF_var', maLookup_n, maCost])
    · refine toI_of_natCast_eq (m := (maCost (nOf env)).t) ?_
      simp only [evalF_mul', evalF_var', evalF_lit', maLookup_n, maCost]
      push_cast; ring
    · refine toI_of_natCast_eq (m := (maCost (nOf env)).cliff) ?_
      simp only [evalF_sub', evalF_mul', evalF_var', evalF_lit', maLookup_n, c14 _ hn, maCost]
    · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', maCost])
    · exact toI_of_natCast_eq (m := (maCost (nOf env)).meas)
        (by simp only [evalF_var', maLookup_n, maCost])
    · trivial          -- `depth` is `specLayeringOK`'s key

/-- **MEASADDER'S `R_depth` COLUMN, AS THE PARSED OBLIGATION, HOLDS** — from
`measAdder_R_depth_holds`, about the SAME `elabProg env`. -/
theorem ma_R_depth_parsed_holds (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    specLayeringOK measReq measDefs 64 (maCtx dim (nOf env)) env [] (elabProg env) := by
  have hn : 2 ≤ nOf env := ((measAdder_W_eq dim env).mp hw).1
  intro key val hmem
  rw [ma_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · -- depth : 12*n - 5, against `ExH.circDepth`
    show ((FormalRV.QParam.ExH.circDepth env [] (elabProg env) : ℕ) : ℤ) = toI _
    rw [(measAdder_R_depth_holds dim env hw).2.1]
    refine toI_of_natCast_eq (m := 12 * nOf env - 5) ?_
    simp only [evalF_sub', evalF_mul', evalF_var', evalF_lit', maLookup_n, c12 _ hn]

/-! ## §4 THE NEGATIVE CONTROL — the corpus's `clifford` IS REFUTED

A CONTROL THAT CANNOT DISCRIMINATE PROVES NOTHING.  Everything above shows the column is
SATISFIED; this shows it can REFUSE. -/

theorem ma_resource_refutes_a_wrong_clifford (dim n : Nat) (hn : 2 ≤ n) (c : Cost)
    (hc : c.cliff ≠ 14 * n - 6) :
    ¬ specCostOK measReq measDefs 64 (maCtx dim n) c := by
  intro h
  have hmem : (ResKey.clifford, (SExpr.sub (.mul (.lit 14) (.var "n")) (.lit 6)))
      ∈ measReq.resource := by rw [ma_resource_is_the_parse]; simp
  have hEq := h _ _ hmem
  rw [show SExpr.evalF measDefs 64 (maCtx dim n) (.sub (.mul (.lit 14) (.var "n")) (.lit 6))
        = (((14 * n - 6 : ℕ) : ℕ) : ℂ) by
      simp only [evalF_sub', evalF_mul', evalF_var', evalF_lit', maLookup_n, c14 n hn],
    toI_natCast] at hEq
  exact hc (by exact_mod_cast hEq)

/-- **AND THE DESIGN CORPUS'S OWN NUMBER IS ONE OF THE REFUSED ONES.**
`FormalRV/Examples/MeasAdder/MeasAdder.prog:50` writes `clifford: 12*n - 6`.  At `n = 2` that is `18` against the
proved `22`.  The gap is `2*n`, so it GROWS — this is a per-cell miscount, not Grover's
per-`CZ` misprice. -/
theorem measAdder_corpus_clifford_is_refuted :
    ¬ specCostOK measReq measDefs 64 (maCtx 8 2) { maCost 2 with cliff := 12 * 2 - 6 } := by
  refine ma_resource_refutes_a_wrong_clifford 8 2 (by norm_num) _ ?_
  norm_num

end FormalRV.Examples.MeasAdder.Parsed

#print axioms FormalRV.Examples.MeasAdder.Parsed.ma_R_count_parsed_holds
#print axioms FormalRV.Examples.MeasAdder.Parsed.ma_R_depth_parsed_holds
#print axioms FormalRV.Examples.MeasAdder.Parsed.measAdder_corpus_clifford_is_refuted
