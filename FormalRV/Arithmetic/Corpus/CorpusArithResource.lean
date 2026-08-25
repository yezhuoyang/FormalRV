/-
  FormalRV.Arithmetic.Corpus.CorpusArithResource — ★★★★★
  **THE RESOURCE COLUMN, FOR THE ALL-LITERAL ROWS OF EVERY `FormalRV/Arithmetic/` FILE.**

  ★ WHY A SEPARATE FILE.  These rows span six `.prog` files whose Corpus binders are owned by
  different lanes and are being edited concurrently.  Declaring this file's own `prog_env` /
  `qparmspec_def` keeps the resource campaign from colliding with them, and costs nothing: a
  `prog_env` is a re-read of the same text, not a second source.

  ★ WHY THESE ROWS ARE CHEAP.  A gadget whose `resource` block is ALL LITERALS has a body that is
  a fixed list of primitives, so `elabAt` yields a closed term and `Circ.cost?` folds it to a
  numeral.  The cost proof is `rfl`; the column is five literal comparisons.

  ⚠ THE FUEL MUST BE A NUMERAL — `elabAt … (F+4) …` does not reduce, and the `rfl` then fails
  with a metavariable mismatch that READS LIKE A WRONG COST.  Literal fuel, `env` quantified.

  ⚠ THE KEY ORDER IS PER-FILE.  `30_MeasAdder.prog` writes `depth`/`toffdepth`/`width` between
  `meas` and `ops`; `gidney.prog` does not.  Each `_resource_is_the_parse` follows ITS OWN parse,
  which is the whole point of pinning by `rfl` rather than by a shared template.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `ops`, `qubits`,
  `depth`, `toffdepth`, `width` dispatch to `True`.  The `trivial`s below are one per line so
  that stays visible: those keys are DECORATION, not claims.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Grover
import FormalRV.QParamSpec.Corpus.Rail

namespace FormalRV.QParamSpec.CorpusArithResource

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam


/-! ### Cuccaro/cuccaro.prog -/
prog_env cucG from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"
qparmspec_defs cucGD from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"

qparmspec_def ccMAJR from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccMAJ"

theorem ccMAJ_resource_is_the_parse : ccMAJR.resource = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7), (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 3), (ResKey.toffdepth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 3)] := rfl

theorem ccMAJ_resource_is_not_empty : ccMAJR.resource ≠ [] := by
  rw [ccMAJ_resource_is_the_parse]; simp

theorem ccMAJ_cost (a : Nat) (b : Nat) (cw : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt cucG [] 16 env
        (Circ.call "ccMAJ" [GExpr.lit a, GExpr.lit b, GExpr.lit cw] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem ccMAJ_specCostOK (F : Nat) (c : Ctx) : specCostOK ccMAJR cucGD F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccMAJ_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem ccMAJ_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK ccMAJR cucGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ ccMAJR.resource := by
    rw [ccMAJ_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF cucGD F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def ccUMAR from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccUMA"

theorem ccUMA_resource_is_the_parse : ccUMAR.resource = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7), (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 3), (ResKey.toffdepth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 3)] := rfl

theorem ccUMA_resource_is_not_empty : ccUMAR.resource ≠ [] := by
  rw [ccUMA_resource_is_the_parse]; simp

theorem ccUMA_cost (a : Nat) (b : Nat) (cw : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt cucG [] 16 env
        (Circ.call "ccUMA" [GExpr.lit a, GExpr.lit b, GExpr.lit cw] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem ccUMA_specCostOK (F : Nat) (c : Ctx) : specCostOK ccUMAR cucGD F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccUMA_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem ccUMA_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK ccUMAR cucGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ ccUMAR.resource := by
    rw [ccUMA_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF cucGD F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def ccMAJinvR from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccMAJinv"

theorem ccMAJinv_resource_is_the_parse : ccMAJinvR.resource = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7), (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 3), (ResKey.toffdepth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 3)] := rfl

theorem ccMAJinv_resource_is_not_empty : ccMAJinvR.resource ≠ [] := by
  rw [ccMAJinv_resource_is_the_parse]; simp

theorem ccMAJinv_cost (a : Nat) (b : Nat) (cw : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt cucG [] 16 env
        (Circ.call "ccMAJinv" [GExpr.lit a, GExpr.lit b, GExpr.lit cw] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem ccMAJinv_specCostOK (F : Nat) (c : Ctx) : specCostOK ccMAJinvR cucGD F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccMAJinv_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem ccMAJinv_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK ccMAJinvR cucGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ ccMAJinvR.resource := by
    rw [ccMAJinv_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF cucGD F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)


/-! ### MeasuredAdder/30_MeasAdder.prog -/
prog_env maddG from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"
qparmspec_defs maddGD from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"

qparmspec_def gidneyInteriorR from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyInterior"

theorem gidneyInterior_resource_is_the_parse : gidneyInteriorR.resource = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7), (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 4), (ResKey.toffdepth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 4), (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gidneyInterior_resource_is_not_empty : gidneyInteriorR.resource ≠ [] := by
  rw [gidneyInterior_resource_is_the_parse]; simp

theorem gidneyInterior_cost (i : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maddG [] 16 env
        (Circ.call "gidneyInterior" [GExpr.lit i] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gidneyInterior_specCostOK (F : Nat) (c : Ctx) : specCostOK gidneyInteriorR maddGD F c { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gidneyInterior_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gidneyInterior_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK gidneyInteriorR maddGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ gidneyInteriorR.resource := by
    rw [gidneyInterior_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maddGD F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def gidneyFirstR from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyFirst"

theorem gidneyFirst_resource_is_the_parse : gidneyFirstR.resource = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7), (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 3), (ResKey.toffdepth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 3), (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gidneyFirst_resource_is_not_empty : gidneyFirstR.resource ≠ [] := by
  rw [gidneyFirst_resource_is_the_parse]; simp

theorem gidneyFirst_cost  (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maddG [] 16 env
        (Circ.call "gidneyFirst" [] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem gidneyFirst_specCostOK (F : Nat) (c : Ctx) : specCostOK gidneyFirstR maddGD F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gidneyFirst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gidneyFirst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK gidneyFirstR maddGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ gidneyFirstR.resource := by
    rw [gidneyFirst_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maddGD F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def gidneyLastR from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyLast"

theorem gidneyLast_resource_is_the_parse : gidneyLastR.resource = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7), (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 2), (ResKey.toffdepth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 2), (ResKey.qubits, SExpr.lit 4)] := rfl

theorem gidneyLast_resource_is_not_empty : gidneyLastR.resource ≠ [] := by
  rw [gidneyLast_resource_is_the_parse]; simp

theorem gidneyLast_cost (m : Nat)  (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maddG [] 16 env
        (Circ.call "gidneyLast" [GExpr.lit (m+1)] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 1, rot := 0, meas := 0 } := rfl

theorem gidneyLast_specCostOK (F : Nat) (c : Ctx) : specCostOK gidneyLastR maddGD F c { t := 7, toff := 1, cliff := 1, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gidneyLast_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gidneyLast_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 1) :
    ¬ specCostOK gidneyLastR maddGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 1) ∈ gidneyLastR.resource := by
    rw [gidneyLast_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maddGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)

