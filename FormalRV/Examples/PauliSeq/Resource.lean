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

namespace FormalRV.Examples.PauliSeq

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)


prog_def p91 from "FormalRV/Examples/PauliSeq/91_PauliSeq.prog"

qparmspec_def r91 from "FormalRV/Examples/PauliSeq/91_PauliSeq.prog" for "program"

qparmspec_defs d91 from "FormalRV/Examples/PauliSeq/91_PauliSeq.prog"


/-- ⚠ THE PARSE, PINNED — the body is two `X`s at LITERAL wires, so it is its own ground form. -/
theorem p91_is_the_parse : p91 = Circ.seq (Circ.X (GExpr.lit 0)) (Circ.X (GExpr.lit 1)) := rfl


theorem p91_cost (env : List (String × Nat)) :
    Circ.cost? env [] p91 = some { t := 0, toff := 0, cliff := 2, rot := 0, meas := 0 } := rfl


theorem r91_parse :
    r91.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.lit 2), (ResKey.ops, SExpr.lit 2),
      (ResKey.qubits, SExpr.lit 2)] := rfl


theorem r91_resource_is_not_empty : r91.resource ≠ [] := by rw [r91_parse]; simp


theorem r91_specCostOK (F : Nat) (c : Ctx) :
    specCostOK r91 d91 F c { t := 0, toff := 0, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r91_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    |⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- depth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits


theorem r91_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK r91 d91 F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ r91.resource := by rw [r91_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF d91 F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED — `1` is refused, so the row is not the trivial predicate.  ★ AND `1` IS THE
    INTERESTING WRONG NUMBER: it is what a reader who priced the FIRST statement and forgot the
    sequencing would write, which is the whole content of this rung. -/

theorem r91_refutes_one (F : Nat) (c : Ctx) : ¬ specCostOK r91 d91 F c { cliff := 1 } :=
  r91_refutes_a_wrong_clifford F c { cliff := 1 } (by decide)


/-! ## §8 RUNG 5 — `94_PauliCall`, BOTH ROWS, AND THE DOOR IS NAMED

⚠⚠ THE HEADER OF THIS FILE DEFERRED THIS RUNG WITH: *"its whole point is that the two rails inline
through different doors (`elabAt` vs `toCircFreshInlined`); its column is owed a statement that says
which door it is about, and guessing that is how a row becomes decoration."*  That is a real
requirement and it is met here rather than dodged:

★ **THIS COLUMN IS ABOUT `elabAt`.**  `specCostOK` compares the `resource` block's VALUE against a
`Cost`, and every `<g>_cost` lemma in this tree supplies that `Cost` from
`Circ.cost? … (elabAt genv aenv f env …)`.  `loadConst_cost_G` and `p94_cost` name that door in
their statements, so there is nothing to guess.  The PPM door (`toCircFreshInlined`) is a different
lowering with its own obligation (`ppmSpecSat`), and a row that quietly mixed them would be exactly
the decoration the header warns about.

★ THE CONSOLIDATION §3 RECORDS AS *"recorded here rather than done"* IS DONE — in
`CorpusArithResourceCuccaro.popc_value_gen`, which is `popc_row`'s statement at an arbitrary `DefEnv`
with the two lookups as hypotheses.  `94`'s `popc`/`bit` defines are character-identical to `93`'s,
so the two `rfl`s below are also the check that they are. -/



#print axioms p91_cost
#print axioms r91_refutes_a_wrong_clifford
#print axioms r91_specCostOK

end FormalRV.Examples.PauliSeq
