/-
  # `measAdder` — THE PROGRAM ROW, AND THE TEXT IS NOT THE PARSE

  `30_MeasAdder.prog`'s last unbound row is a `program` block, and `CorpusArithResourceMeasParam`
  §0c deferred it with:

  > `measAdder` … is NOT statable as a row: it is a `program` block, and `prog_env` binds GADGETS
  > only — `#eval` over the bound env returns the twelve gadgets and no `measAdder`.

  ★ THAT IS TRUE OF `prog_env` AND IRRELEVANT: `prog_def` binds a `program` block's CIRCUIT, and it
  has existed the whole time (`QParamSpec/FromProg.lean:153`).  The row is statable; this file
  states it.

  ## ⚠⚠⚠ THE SECOND HALF OF THAT NOTE IS WRONG, AND ONLY THE PARSE COULD SHOW IT

  The same paragraph adds, as a separate finding:

  > `measAdder` passes `cb = 0` while `gidneyAddMeasured` requires `3*n ≤ cb`, unsatisfiable for
  > `n ≥ 1` — a `requires` problem for whoever owns that text.

  The `.prog` text does read `gidneyAddMeasured(n, 0) @ id()`.  **The parse does not.**
  `#eval repr maProgC` prints

      Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] …

  — the classical-slot base (`3*n`, the block's own `q:` width) is added to the written `0` before
  anything reaches Lean.  So the argument that arrives is `3*n`, `3*n ≤ cb` HOLDS, and the recorded
  "unsatisfiable `requires`" is an artefact of reading the source text instead of the parse.
  `measAdder_body_is_the_parse` pins it by `rfl`, so a loader change breaks this file loudly.

  ## WHAT IS AND IS NOT DISCHARGED HERE

  * `measAdder_specCostOK` — the row's five costed keys, PARAMETRICALLY in `n = N + 2` (the block's
    own `requires 2 ≤ n`).  ★ This is the value identity the census counts.
  * `measAdder_cost` — the CIRCUIT's price, cited from `gam_cost`: `14*n − 6` Clifford.
  * ⚠⚠ `measAdder_circuit_refutes_the_declared_clifford` — and therefore the declared `12*n − 6`
    is SHORT BY `2n`, exactly as `gidneyMeasReverse` and `gidneyAddMeasured` are.  ONE `CZ` per
    trip, the diagnosis recorded in `CorpusArithResourceMeasParam` §0c, now confirmed on the
    program row it predicted it for.  **NOTHING HERE EDITS THE `.prog`.**
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasParam

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourceMeasProgram

open FormalRV.QParamSpec.CorpusArithResourceMeasParam (mmG mmGD gam_cost)

/-! ## §1 THE PROGRAM'S CIRCUIT AND ITS SPEC BLOCK -/

prog_def maProgC from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"

qparmspec_def maR from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "measAdder"

/-- ⚠⚠⚠ **THE PARSE, PINNED.**  The text writes `gidneyAddMeasured(n, 0)`; the CIRCUIT carries
    `3*n`.  Read the header for why that matters. -/
theorem measAdder_body_is_the_parse :
    maProgC = Circ.call "gidneyAddMeasured"
      [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] MapExpr.idM := rfl

theorem measAdder_resource_is_the_parse :
    maR.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n")) (SExpr.lit 6)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "n"),
         (ResKey.depth, SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n")) (SExpr.lit 5)),
         (ResKey.toffdepth, SExpr.var "n"), (ResKey.width, SExpr.var "n"),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 14) (SExpr.var "n")) (SExpr.lit 6)),
         (ResKey.qubits, SExpr.mul (SExpr.lit 3) (SExpr.var "n"))] := rfl

theorem measAdder_resource_is_not_empty : maR.resource ≠ [] := by
  rw [measAdder_resource_is_the_parse]; simp

/-! ## §2 THE PRICE — the program IS its one call, so this is `gam_cost` at `cb = 3*n` -/

/-- ⚠ `GExpr.var "n"` is resolved from the ENV, so the program's circuit is only priceable at an
    environment that binds `n`.  A row stated at `[]` would price a circuit whose width is `0`. -/
theorem measAdder_shape (M : Nat) (env : List (String × Nat)) :
    FormalRV.QParam.elabAt mmG [] 23 (("n", M+2) :: env) maProgC
      = FormalRV.QParam.elabAt mmG [] 23 (("n", M+2) :: env)
          (Circ.call "gidneyAddMeasured"
            [GExpr.lit (M+2), GExpr.lit (3*(M+2))] MapExpr.idM) := rfl

/-- ★★★★★★ **THE PROGRAM'S PRICE, AT ABSTRACT `n = M + 2`.** -/
theorem measAdder_cost (M : Nat) (env : List (String × Nat)) :
    Circ.cost? (("n", M+2) :: env) []
        (FormalRV.QParam.elabAt mmG [] 23 (("n", M+2) :: env) maProgC)
      = some { t := 7*M+14, toff := M+2, cliff := 14*M+22, rot := 0, meas := M+2 } := by
  rw [measAdder_shape M env]
  exact gam_cost M (3*(M+2)) (("n", M+2) :: env)

/-! ## §3 THE COLUMN -/

/-- ★★★★★★ **THE ROW.**  Five keys are `specCostOK`'s; the other five dispatch to `True`. -/
theorem measAdder_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = (((N+2 : ℕ)) : ℂ)) :
    specCostOK maR mmGD F c
      { t := 7*(N+2), toff := N+2, cliff := 12*(N+2) - 6, rot := 0, meas := N+2 } := by
  intro key val hmem
  rw [measAdder_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    |⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := N+2) (valN_var _ _ _ _ _ hn)
  · exact toI_of_natCast_eq (m := 7*(N+2))
      (valN_mul mmGD F c _ _ 7 (N+2) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 12*(N+2) - 6)
      (valN_sub mmGD F c _ _ (12*(N+2)) 6
        (valN_mul mmGD F c _ _ 12 (N+2) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
        (valN_lit _ _ _ _) (by omega))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N+2) (valN_var _ _ _ _ _ hn)
  · trivial   -- ⚠ `depth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem measAdder_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = (((N+2 : ℕ)) : ℂ)) (k : Cost) (hk : k.cliff ≠ 12*(N+2) - 6) :
    ¬ specCostOK maR mmGD F c k := by
  intro h
  have hc := measAdder_specCostOK F c N hn
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n")) (SExpr.lit 6)) ∈ maR.resource := by
    rw [measAdder_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠⚠⚠ **THE ROW'S OWN CIRCUIT DOES NOT MEET IT.**  `measAdder_cost` prices the program at
    `14*M + 22 = 14*n − 6` Clifford and the block declares `12*n − 6`; the gap is `2*n`, ONE PER
    `CZ`, exactly as `gidneyMeasReverse` and `gidneyAddMeasured` are short.  This is the prediction
    of `CorpusArithResourceMeasParam` §0c confirmed on the row it was made for.
    ⚠ It is a REFUTATION, not a repair: the `.prog` is untouched. -/
theorem measAdder_circuit_refutes_the_declared_clifford (F : Nat) (c : Ctx) (M : Nat)
    (hn : c.lookupVar "n" = (((M+2 : ℕ)) : ℂ)) :
    ¬ specCostOK maR mmGD F c
        { t := 7*M+14, toff := M+2, cliff := 14*M+22, rot := 0, meas := M+2 } :=
  measAdder_refutes_a_wrong_clifford F c M hn
    { t := 7*M+14, toff := M+2, cliff := 14*M+22, rot := 0, meas := M+2 }
    (by show (14*M+22 : Nat) ≠ 12*(M+2) - 6; omega)

/-- ★ and the GAP, as a number: `2*n` at every `n`, so no single sampled point could have been an
    accident of the data. -/
theorem measAdder_gap_is_two_per_n (M : Nat) : (14*M+22) - (12*(M+2) - 6) = 2*(M+2) := by omega

#print axioms measAdder_body_is_the_parse
#print axioms measAdder_cost
#print axioms measAdder_specCostOK
#print axioms measAdder_refutes_a_wrong_clifford
#print axioms measAdder_circuit_refutes_the_declared_clifford

end FormalRV.QParamSpec.CorpusArithResourceMeasProgram
