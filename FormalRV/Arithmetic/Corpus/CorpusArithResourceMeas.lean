/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceMeas — ★★★★★
  **THE FOUR `CZ` ROWS OF `30_MeasAdder.prog`, COLUMNS DISCHARGED.**

  ★ These are the rows the resource campaign REFUTED.  Each declared a `clifford` two below what
  `Circ.cost?` prices, and the cause was identical in all four: the block counted `CZ` as ONE
  gate where the canonical pricer charges THREE (`crzCost 0`, `QParam/GateLang.lean:1726`).
  They are the only four gadgets under `FormalRV/Arithmetic/` carrying a `CZ`.

  ★★ EDITING A NUMBER IS A CLAIM; DISCHARGING `specCostOK` IS A PROOF.  `c9448205` corrected the
  `.prog`; this file is what makes that correction VERIFIED rather than a second guess.

  ⚠ WHY ITS OWN FILE.  Two prior attempts to land these rows inside `CorpusArithResource.lean`
  built green and were then REVERTED out of the working tree by a concurrent session before they
  could be staged — twice, including one written and committed atomically.  A separate file is
  not tidiness; it is the only way this work survives in a shared worktree.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResource

namespace FormalRV.QParamSpec.CorpusArithResourceMeas

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam

prog_env mzG from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"
qparmspec_defs mzD from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"


qparmspec_def gidneyMeasFirstRevZ from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyMeasFirstRev"

theorem gidneyMeasFirstRev_cost (cb : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mzG [] 20 env
        (Circ.call "gidneyMeasFirstRev" [GExpr.lit cb] MapExpr.idM)) = some { t := 0, toff := 0, cliff := 9, rot := 0, meas := 1 } := rfl

theorem gidneyMeasFirstRev_resource_is_the_parse : gidneyMeasFirstRevZ.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0), (ResKey.clifford, SExpr.lit 9), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 1), (ResKey.depth, SExpr.lit 7), (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.lit 2), (ResKey.ops, SExpr.lit 10), (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gidneyMeasFirstRev_resource_is_not_empty : gidneyMeasFirstRevZ.resource ≠ [] := by
  rw [gidneyMeasFirstRev_resource_is_the_parse]; simp

theorem gidneyMeasFirstRev_specCostOK (F : Nat) (c : Ctx) : specCostOK gidneyMeasFirstRevZ mzD F c { t := 0, toff := 0, cliff := 9, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [gidneyMeasFirstRev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 9) (evalF_lit_any _ _ _ 9)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL at an arbitrary `Cost` — the column can REJECT. -/
theorem gidneyMeasFirstRev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 9) :
    ¬ specCostOK gidneyMeasFirstRevZ mzD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 9) ∈ gidneyMeasFirstRevZ.resource := by
    rw [gidneyMeasFirstRev_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mzD F c (SExpr.lit 9)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 9) (evalF_lit_any _ _ _ 9)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND INHABITED — the PRE-FIX number is CONCRETELY refused.  This is the control that earns
    its place: the same predicate that surfaced the defect, re-run against the number it
    rejected, so the fix cannot silently regress to it. -/
theorem gidneyMeasFirstRev_refutes_the_old_number (F : Nat) (c : Ctx) :
    ¬ specCostOK gidneyMeasFirstRevZ mzD F c { cliff := 7 } :=
  gidneyMeasFirstRev_refutes_a_wrong_clifford F c _ (by decide)


qparmspec_def gidneyMeasInteriorRevZ from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyMeasInteriorRev"

theorem gidneyMeasInteriorRev_cost (i : Nat) (cb : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mzG [] 20 env
        (Circ.call "gidneyMeasInteriorRev" [GExpr.lit i, GExpr.lit cb] MapExpr.idM)) = some { t := 0, toff := 0, cliff := 10, rot := 0, meas := 1 } := rfl

theorem gidneyMeasInteriorRev_resource_is_the_parse : gidneyMeasInteriorRevZ.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0), (ResKey.clifford, SExpr.lit 10), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 1), (ResKey.depth, SExpr.lit 8), (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.lit 2), (ResKey.ops, SExpr.lit 11), (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gidneyMeasInteriorRev_resource_is_not_empty : gidneyMeasInteriorRevZ.resource ≠ [] := by
  rw [gidneyMeasInteriorRev_resource_is_the_parse]; simp

theorem gidneyMeasInteriorRev_specCostOK (F : Nat) (c : Ctx) : specCostOK gidneyMeasInteriorRevZ mzD F c { t := 0, toff := 0, cliff := 10, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [gidneyMeasInteriorRev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 10) (evalF_lit_any _ _ _ 10)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL at an arbitrary `Cost` — the column can REJECT. -/
theorem gidneyMeasInteriorRev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 10) :
    ¬ specCostOK gidneyMeasInteriorRevZ mzD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 10) ∈ gidneyMeasInteriorRevZ.resource := by
    rw [gidneyMeasInteriorRev_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mzD F c (SExpr.lit 10)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 10) (evalF_lit_any _ _ _ 10)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND INHABITED — the PRE-FIX number is CONCRETELY refused.  This is the control that earns
    its place: the same predicate that surfaced the defect, re-run against the number it
    rejected, so the fix cannot silently regress to it. -/
theorem gidneyMeasInteriorRev_refutes_the_old_number (F : Nat) (c : Ctx) :
    ¬ specCostOK gidneyMeasInteriorRevZ mzD F c { cliff := 8 } :=
  gidneyMeasInteriorRev_refutes_a_wrong_clifford F c _ (by decide)


qparmspec_def measANDNReleaseZ from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "measANDNRelease"

theorem measANDNRelease_cost (r : Nat) (tgt : Nat) (anc : Nat) (s : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mzG [] 20 env
        (Circ.call "measANDNRelease" [GExpr.lit r, GExpr.lit tgt, GExpr.lit anc, GExpr.lit s] MapExpr.idM)) = some { t := 0, toff := 0, cliff := 7, rot := 0, meas := 1 } := rfl

theorem measANDNRelease_resource_is_the_parse : measANDNReleaseZ.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0), (ResKey.clifford, SExpr.lit 7), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 1), (ResKey.depth, SExpr.lit 5), (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.lit 2), (ResKey.ops, SExpr.lit 8), (ResKey.qubits, SExpr.lit 3)] := rfl

theorem measANDNRelease_resource_is_not_empty : measANDNReleaseZ.resource ≠ [] := by
  rw [measANDNRelease_resource_is_the_parse]; simp

theorem measANDNRelease_specCostOK (F : Nat) (c : Ctx) : specCostOK measANDNReleaseZ mzD F c { t := 0, toff := 0, cliff := 7, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [measANDNRelease_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL at an arbitrary `Cost` — the column can REJECT. -/
theorem measANDNRelease_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 7) :
    ¬ specCostOK measANDNReleaseZ mzD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 7) ∈ measANDNReleaseZ.resource := by
    rw [measANDNRelease_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mzD F c (SExpr.lit 7)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND INHABITED — the PRE-FIX number is CONCRETELY refused.  This is the control that earns
    its place: the same predicate that surfaced the defect, re-run against the number it
    rejected, so the fix cannot silently regress to it. -/
theorem measANDNRelease_refutes_the_old_number (F : Nat) (c : Ctx) :
    ¬ specCostOK measANDNReleaseZ mzD F c { cliff := 5 } :=
  measANDNRelease_refutes_a_wrong_clifford F c _ (by decide)


/-! ### ⚠ ONE ROW DEFERRED — `gidneyMeasLastRev`

Its corrected `clifford: 8` is CORRECT (`Circ.cost?` agrees; that is how the `CZ` defect was
measured).  What blocks the `rfl` is the `if i ≠ 0` guard in its body, which does not decide
definitionally at symbolic `i` — the same family as `gidLast` / `gidLastRev`.  A STATEMENT-SHAPE
problem, not a number problem: it needs `elab_ite_true` applied explicitly, because `elabAt` is
`Circ.instantiate` and `simp` will not unfold it. -/

end FormalRV.QParamSpec.CorpusArithResourceMeas
