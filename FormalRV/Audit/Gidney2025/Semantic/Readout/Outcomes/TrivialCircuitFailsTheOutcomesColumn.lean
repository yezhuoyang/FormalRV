import FormalRV.Audit.Gidney2025.Semantic.Composition.SemanticEnforcement
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopOutcome
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.TrivialCircuitFailsTheOutcomesColumn

/-!
# The trivial circuit fails Gidney2025's outcomes column

Gidney2025's parsed top `outcomes` row is a conjunction of its layout clauses with the event bound
`1/8` (`g25_outcomes_is_g25Pred`); its `requires` fixes the record bands inside the register
(`g25_record_band_fits_the_register`). So the idle program, which satisfies the row's quantum
`ensures` (`SemanticEnforcement.cskip_satisfies_the_gidney2025_row`), fails the outcomes obligation
(`trivial_program_fails_the_gidney2025_obligation`): the outcomes column is what separates `skip`
from the paper (`the_outcomes_column_is_what_separates_skip_from_the_paper`).
-/

namespace FormalRV.Audit.TrivialFails

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open Matrix
open FormalRV.Audit.Gidney2025.ResourceProof (gTopReq gDefs)
open FormalRV.Audit.SemanticEnforcement (gTopPre gTop_binders gTop_assumes)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability
  (zeros_record_fails_the_event evalF_one_eighth)
open FormalRV.Audit.Gidney2025.TopFramed (tBand1 tBase2 tPhysicalEnd2 tBand2 tPred t_cBands)

open FormalRV.QParamSpec.BasisBandProj (projFold_mul_f_to_vec bandProj_mul_f_to_vec)

/-! ## Gidney2025's top-level block

Every hypothesis of `trivial_program_fails_a_positive_outcomes_bound` is discharged from the
artifact:

| hypothesis | discharged by |
|---|---|
| `hBinders`, `hAssumes` | `gTop_binders`, `gTop_assumes` — `rfl` against the parse |
| `hBasisWriter` | `rfl` — the `assumes` is `ketConst false` over the whole register |
| `hAssumesIsAllZero` | `foldl_setAt_false_forall` — the shipped fold lemma |
| `hEventRejectsAllZeroRecord` | `zeros_record_fails_the_event` — the event's `≠ 0` conjunct |
| `hBoundIsPositive` | `evalF_one_eighth` — the bound really is `1/8` |

What is left as a hypothesis is the block's `requires`: the record band lies inside the register
by its layout clauses (`g25_record_band_fits_the_register`).  The first word of the event is the
record band itself, as recorded (finding S14 of docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md: the
event applies no `wordRev` to it, so there is no width argument to account for). -/

/-- The artifact's `outcomes` line, with both the `≠ 0` conjunct on the first record band and the
`1/8` bound, pinned by `rfl`.  If either is edited away, this stops compiling. -/
theorem g25_outcomes_carries_the_conjunct_and_the_bound :
    ∃ (l : SProp') (sp : Space) (lo hi st : SExpr),
      gTopReq.outcomes = Outcomes.prPred
        (SProp'.and l (SProp'.cmp CmpOp.ne (SExpr.bandRead sp lo hi st) (SExpr.lit 0)))
        CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, _, _, _, _, rfl⟩

/-! ### The `outcomes` predicate, pinned to the parse

`SExpr.cBands` recurses through `List.map` on the `.app` arm, so Lean compiles it by
well-founded recursion and it does not reduce definitionally — `rfl` cannot compute a band census.
Writing the predicate out lets `simp` use the equation lemmas instead, and the `rfl` pin below is
what guarantees the transcription is the artifact's own (get one leaf wrong and it fails to
compile).  As a bonus the `.prog`'s `outcomes` line is now legible in Lean beside the text.

`ehGoodPair(...)` is a `define`, and the parser has already expanded it to
`bmodAbs(ehLogD*⟨word1⟩ + 2^(mx-my)*⟨word2⟩, 2^(my + (mx-my))) ≤ 2^((mx-my)-2)`.  The two words are
the two record bands as recorded (`TopFramed.tBand1`, `TopFramed.tBand2`). The predicate `tPred`
and its band census `t_cBands` (every `c`-band it names is `mx` or `my` wide, both bare
parameters) are `TopFramed`'s. -/

/-- **The transcription is the artifact's own `outcomes` line** — `rfl` against the parse,
bound and all. -/
theorem g25_outcomes_is_g25Pred :
    gTopReq.outcomes = Outcomes.prPred tPred CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) := rfl

/-! ### Layout clauses and band bounds -/

/-- The four layout conditions needed by the outcome regression. -/
def g25LayoutClauses : SProp' :=
      SProp'.and
        (SProp'.cmp CmpOp.le
          (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (SExpr.var "D"))).add (SExpr.lit 1))
          (SExpr.var "dim"))
        (SProp'.and
          (SProp'.cmp CmpOp.le
            (((SExpr.var "accBase").add
              ((SExpr.lit 3).mul ((SExpr.var "f").add (SExpr.lit 1)))).add (SExpr.lit 1))
            (SExpr.var "dim"))
          (SProp'.and
            (SProp'.cmp CmpOp.le
              (((SExpr.var "top").add (SExpr.var "cb")).add (SExpr.var "mx")) (SExpr.var "dim"))
            (SProp'.cmp CmpOp.le tPhysicalEnd2 (SExpr.var "dim"))))

/-- Derive the actual layout requirements without depending on their position
in the source conjunction. Unrelated new requirements do not break this interface. -/
theorem g25_layout_clauses_of_requires (de : DefEnv) (fuel : Nat) (c : Ctx)
    (h : SProp'.holds de fuel c gTopReq.requires) :
    SProp'.holds de fuel c g25LayoutClauses := by
  unfold gTopReq at h
  simp only [g25LayoutClauses, tPhysicalEnd2, SProp'.holds] at h ⊢
  tauto

/-! ### Pins of the parsed row -/

/-- The unit's `q:` width, which is what `Ctx.rbase` is fed from. -/
theorem g25_qWidth : gTopReq.qWidth = some (SExpr.var "top") := rfl

/-! ### The two wire bounds, from the `requires` column

They are consequences of four clauses of `Gidney2025.prog`'s `requires`, not hypotheses of the
theorems below. -/

/-- The block has no binders, so its `requires` column reads directly. -/
theorem g25_requires_holds (F dim : Nat) (env : VarEnv)
    (h : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    SProp'.holds gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) gTopReq.requires := by
  simpa [SpecBlock.pre, gTop_binders, underBinders] using h

/-- **The four written clauses, as four inequalities.** -/
theorem g25_layout_bounds (F dim : Nat) (env : VarEnv)
    (h : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    toI (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
      (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (SExpr.var "D"))).add (SExpr.lit 1)))
        ≤ (dim : ℤ)
    ∧ toI (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
        (((SExpr.var "accBase").add
          ((SExpr.lit 3).mul ((SExpr.var "f").add (SExpr.lit 1)))).add (SExpr.lit 1)))
        ≤ (dim : ℤ)
    ∧ toI (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
        (((SExpr.var "top").add (SExpr.var "cb")).add (SExpr.var "mx"))) ≤ (dim : ℤ)
    ∧ toI (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
        tPhysicalEnd2) ≤ (dim : ℤ) := by
  have hq := g25_layout_clauses_of_requires gDefs (F + 2)
    (blockCtx gTopReq gDefs (F + 2) dim env) (g25_requires_holds F dim env h)
  simp only [g25LayoutClauses, SProp'.holds, CmpOp.rel] at hq
  have hdim : toI (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
      (SExpr.var "dim")) = (dim : ℤ) := by
    rw [blockCtx_dim_value]; exact toI_natCast dim
  rw [hdim] at hq
  exact hq

/-- **(i) The `ensures` names only wires of the register** — was `hwires` of
`cskip_satisfies_the_gidney2025_row`, a Lean-only obligation since that theorem was written.  Now
it comes off the `.prog`. -/
theorem g25_ensures_wires_fit_the_register (F dim : Nat) (env : VarEnv)
    (h : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    ∀ p ∈ writerCells gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
      FormalRV.Audit.SemanticEnforcement.gTopPost, p.1 < dim := by
  obtain ⟨h1, h2, -, -⟩ := g25_layout_bounds F dim env h
  intro p hp
  rw [show FormalRV.Audit.SemanticEnforcement.gTopPost
        = Writer.tensor
            (Writer.ketConst false (Band.strided Space.q
              (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (SExpr.var "gradBits"))).add
              (SExpr.lit 1))
              (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (SExpr.var "D"))).add (SExpr.lit 1))
              (SExpr.lit 3)))
            (Writer.ketConst false (Band.strided Space.q
              ((SExpr.var "accBase").add (SExpr.lit 1))
              (((SExpr.var "accBase").add
                ((SExpr.lit 3).mul ((SExpr.var "f").add (SExpr.lit 1)))).add (SExpr.lit 1))
              (SExpr.lit 3))) from rfl, writerCells] at hp
  rcases List.mem_append.mp hp with hp' | hp'
  · have hw := strided_q_wire_lt_hi gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) _ _ _ _
      (mem_writerCells_ketConst _ _ _ _ _ _ hp')
    have h1' : toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
        (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (SExpr.var "D"))).add (SExpr.lit 1)))
        ≤ dim := by simp only [toN]; omega
    omega
  · have hw := strided_q_wire_lt_hi gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) _ _ _ _
      (mem_writerCells_ketConst _ _ _ _ _ _ hp')
    have h2' : toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
        (((SExpr.var "accBase").add
          ((SExpr.lit 3).mul ((SExpr.var "f").add (SExpr.lit 1)))).add (SExpr.lit 1)))
        ≤ dim := by simp only [toN]; omega
    omega

/-- **The window `eventProb` samples, computed off the artifact's own `cBands`.**

`eventWidth` is the maximum band extent, so for `tPred` it is the larger of the
two band tops — `cb + mx` and `base2 + my`.  Nothing here is assumed: `t_cBands` is
the census of the predicate's own bands. -/
theorem g25_eventWidth_le_the_larger_band_extent (F dim : Nat) (env : VarEnv) :
    eventWidth gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) tPred
      ≤ Nat.max
          (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
            ((SExpr.var "cb").add (SExpr.var "mx"))))
          (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
            (tBase2.add (SExpr.var "my")))) := by
  show ((tPred.cBands.map (fun b =>
    toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) b.2))).foldl
      Nat.max 0) ≤ _
  rw [t_cBands]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  exact max_le (max_le (max_le (Nat.zero_le _) (le_max_left _ _)) (le_max_right _ _))
               (le_max_left _ _)

/-- The physical record window fits by the two endpoint clauses in the parsed requires. -/
theorem g25_record_band_fits_the_register (F dim : Nat) (env : VarEnv)
    (h : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    ∀ j, j < eventWidth gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) tPred →
      (blockCtx gTopReq gDefs (F + 2) dim env).recBase + j < dim := by
  let c := blockCtx gTopReq gDefs (F + 2) dim env
  obtain ⟨top, htop⟩ := evalF_var_is_a_nat gTopReq gDefs (F + 2) dim env "top"
  have hrec : c.recBase = top := by
    rw [blockCtx_recBase_of_qWidth_var gTopReq gDefs (F + 2) dim env "top" g25_qWidth,
      htop, toN_natCast]
  have htopN : top ≤ dim := by
    have hp := g25_requires_holds F dim env h
    have ht : SProp'.holds gDefs (F + 2) c (.cmp .le (.var "top") (.var "dim")) := by
      unfold gTopReq at hp
      simp only [SProp'.holds] at hp ⊢
      tauto
    simp only [SProp'.holds, CmpOp.rel, c, htop, blockCtx_dim_value, toI_natCast] at ht
    exact_mod_cast ht
  have shiftBound (z : ℂ) (hz : toI ((top : ℂ) + z) ≤ (dim : ℤ)) :
      top + toN z ≤ dim := by
    have hs : toI ((top : ℂ) + z) = (top : ℤ) + toI z := by
      simp [toI, Complex.add_re, Int.floor_natCast_add]
    rw [hs] at hz
    simp only [toN]
    omega
  obtain ⟨_, _, h1, h2⟩ := g25_layout_bounds F dim env h
  have htop' : (blockCtx gTopReq gDefs (F + 2) dim env).lookupVar "top" =
      (top : ℂ) := by simpa only [SExpr.evalF] using htop
  have h1' : top + toN (SExpr.evalF gDefs (F + 2) c
      ((SExpr.var "cb").add (SExpr.var "mx"))) ≤ dim := by
    apply shiftBound
    simpa only [c, SExpr.evalF, htop', add_assoc] using h1
  have h2' : top + toN (SExpr.evalF gDefs (F + 2) c
      (tBase2.add (SExpr.var "my"))) ≤ dim := by
    apply shiftBound
    simpa only [c, tPhysicalEnd2, tBase2, SExpr.evalF, htop', add_assoc] using h2
  intro j hj
  have hle := g25_eventWidth_le_the_larger_band_extent F dim env
  change j < eventWidth gDefs (F + 2) c tPred at hj
  change eventWidth gDefs (F + 2) c tPred ≤ _ at hle
  change c.recBase + j < dim
  rw [hrec]
  have hend : Nat.max
      (toN (SExpr.evalF gDefs (F + 2) c ((SExpr.var "cb").add (SExpr.var "mx"))))
      (toN (SExpr.evalF gDefs (F + 2) c (tBase2.add (SExpr.var "my"))))
        ≤ dim - top := max_le (by omega) (by omega)
  have hw := hle.trans hend
  omega

/-- …and the first word's width is the bare parameter `mx`: the word is the record band
`c[cb, cb + mx)` at stride `1`, `rfl` against the parse.  Nothing about the artifact's expressions
is left as a hypothesis. -/
theorem g25_first_word_width_is_the_parameter_mx :
    ∃ (l : SProp'),
      gTopReq.outcomes = Outcomes.prPred
        (SProp'.and l (SProp'.cmp CmpOp.ne
          (SExpr.bandRead Space.c (SExpr.var "cb") ((SExpr.var "cb").add (SExpr.var "mx"))
            (SExpr.lit 1)) (SExpr.lit 0)))
        CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, rfl⟩

open Classical in
/-- **The trivial program does not satisfy `Gidney2025.prog`'s top-level block.**

The counterweight to `cskip_satisfies_the_gidney2025_row`.  Same block, same artifact, same parse —
and the obligation `specSat` refuses what the state column `specTriple` accepts. -/
theorem trivial_program_fails_the_gidney2025_obligation
    (F : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat) (env : VarEnv)
    (hRequiresHolds : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    ¬ specSat gTopReq gDefs (F + 2) genv aenv Circ.skip efuel := by
  refine trivial_program_fails_a_positive_outcomes_bound gTopReq gDefs (F + 2) genv aenv efuel
    dim env gTopPre tPred ((SExpr.lit 1).div (SExpr.lit 8))
    gTop_binders gTop_assumes g25_outcomes_is_g25Pred rfl ?_
    (g25_record_band_fits_the_register F dim env hRequiresHolds) ?_ ?_ hRequiresHolds
    -- `gidney2025`'s `requires` is a conjunction, not an implication, so its guard is `.tt`.
    trivial
  · -- the `assumes` prepares the all-|0> assignment (`foldl_setAt_false_forall`, shipped)
    funext w
    exact foldl_setAt_false_forall _ (fun _ => false) (fun _ => rfl) w
  · -- the artifact's own event rejects the all-zero record, by its `≠ 0` conjunct
    exact zeros_record_fails_the_event gDefs (F + 2) _ _ (fun _ => rfl) Space.c
      (SExpr.var "cb") ((SExpr.var "cb").add (SExpr.var "mx")) (SExpr.lit 1)
  · -- the artifact's own bound is 1/8, which is positive
    rw [evalF_one_eighth]; norm_num

/-! ## What the state column cannot see -/

open Classical in
/-- **One block, two verdicts.**

`specTriple` — the state column, which is what every one of the corpus's 146 rows proves — accepts
the empty circuit on Gidney-2025's top-level block.  `specSat` — the whole obligation — refuses it.
The difference is `specOutcomesOf`, and the information that makes the difference is the
`∧ c[cb, cb + mx) ≠ 0` conjunct written in the `.prog`.

This is why "closing all 21 open `specTriple` rows would not prove Shor" is a statement about the
columns and not about the proofs: the state column is genuinely blind here, and the `outcomes`
column genuinely is not. -/
theorem the_outcomes_column_is_what_separates_skip_from_the_paper
    (F : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat) (env : VarEnv)
    (hRequiresHolds : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    -- the state column accepts the empty circuit …
    specTriple gTopReq gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) dim Com.cskip
    -- … and the obligation refuses it.
    ∧ ¬ specSat gTopReq gDefs (F + 2) genv aenv Circ.skip efuel :=
  ⟨FormalRV.Audit.SemanticEnforcement.cskip_satisfies_the_gidney2025_row (F + 2)
      (blockCtx gTopReq gDefs (F + 2) dim env) dim
      (g25_ensures_wires_fit_the_register F dim env hRequiresHolds),
   trivial_program_fails_the_gidney2025_obligation F genv aenv efuel dim env hRequiresHolds⟩

/-! ### The failure is not vacuous

`ProgramSatisfiesItsSpec.unbacked_resource_key_makes_the_spec_unsatisfiable` shows that a block
whose `resource` mentions `qubits` / `ops` / `width` fails `specSat` for every program.  If
`gidney2025` were such a block, §5 would be true without the `outcomes` column doing any work.  It
is not: the block's `resource` names only backed keys, and this is `rfl` against the parse. -/

/-- The block's `resource` keys, `rfl` against the parse. -/
theorem g25_resource_keys : gTopReq.resource.map Prod.fst
    = [ResKey.toffoli, ResKey.t, ResKey.rot, ResKey.meas, ResKey.clifford] := rfl

theorem g25_resource_is_fully_meant : resourceIsFullyMeant gTopReq := by
  intro k v hk
  have hk' : k ∈ gTopReq.resource.map Prod.fst := List.mem_map_of_mem hk
  rw [g25_resource_keys] at hk'
  fin_cases hk' <;> rfl

#verify_clean FormalRV.Audit.TrivialFails.g25_outcomes_carries_the_conjunct_and_the_bound
#verify_clean FormalRV.Audit.TrivialFails.g25_outcomes_is_g25Pred
#verify_clean FormalRV.Audit.TrivialFails.g25_layout_clauses_of_requires
#verify_clean FormalRV.Audit.TrivialFails.g25_layout_bounds
#verify_clean FormalRV.Audit.TrivialFails.g25_ensures_wires_fit_the_register
#verify_clean FormalRV.Audit.TrivialFails.g25_eventWidth_le_the_larger_band_extent
#verify_clean FormalRV.Audit.TrivialFails.g25_record_band_fits_the_register
#verify_clean FormalRV.Audit.TrivialFails.trivial_program_fails_the_gidney2025_obligation
#verify_clean FormalRV.Audit.TrivialFails.the_outcomes_column_is_what_separates_skip_from_the_paper
#verify_clean FormalRV.Audit.TrivialFails.g25_resource_is_fully_meant

end FormalRV.Audit.TrivialFails
