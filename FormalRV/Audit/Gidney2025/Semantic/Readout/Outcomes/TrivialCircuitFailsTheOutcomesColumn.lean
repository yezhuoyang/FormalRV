import FormalRV.Audit.Gidney2025.Semantic.Composition.SemanticEnforcement
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.TrivialCircuitFailsTheOutcomesColumn

/-!
# The trivial circuit fails Gidney2025's outcomes column

Gidney2025's parsed top `outcomes` row is a conjunction of its layout clauses with the event bound `1/8`
(`g25_outcomes_is_g25Pred`); its `requires` fixes the record bands inside the register
(`g25_record_band_fits_the_register`). So the idle program, which satisfies the row's quantum `ensures`
(`SemanticEnforcement.cskip_satisfies_the_gidney2025_row`), fails the outcomes obligation
(`trivial_program_fails_the_gidney2025_obligation`): the outcomes column is what separates `skip` from the paper
(`the_outcomes_column_is_what_separates_skip_from_the_paper`).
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
open FormalRV.Audit.SemanticEnforcement (gTopPre gTop_binders gTop_assumes setAt_false_fold)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability
  (zeros_record_fails_the_event evalF_one_eighth)

open FormalRV.QParamSpec.BasisBandProj (projFold_mul_f_to_vec bandProj_mul_f_to_vec)

/-! ## Gidney2025's top-level block

Every hypothesis of `trivial_program_fails_a_positive_outcomes_bound` is discharged from the artifact:

| hypothesis | discharged by |
|---|---|
| `hBinders`, `hAssumes` | `gTop_binders`, `gTop_assumes` — `rfl` against the parse |
| `hBasisWriter` | `rfl` — the `assumes` is `ketConst false` over the whole register |
| `hAssumesIsAllZero` | `setAt_false_fold` — the shipped fold lemma |
| `hEventRejectsAllZeroRecord` | `zeros_record_fails_the_event` — the 2026-08-29 repair |
| `hBoundIsPositive` | `evalF_one_eighth` — the bound really is `1/8` |

What is left as a hypothesis is the block's `requires`: the record band lies inside the register
by its layout clauses (§3f).  The first word of the event is the record band itself, as recorded
(finding S14 of docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md, 2026-10-11: the event applies no
`wordRev` to it, so there is no width argument to account for). -/

/-- The artifact's `outcomes` line, with BOTH the `≠ 0` conjunct on the first record band and the
`1/8` bound, pinned by `rfl`.  If either is edited away, this stops compiling. -/
theorem g25_outcomes_carries_the_conjunct_and_the_bound :
    ∃ (l : SProp') (sp : Space) (lo hi st : SExpr),
      gTopReq.outcomes = Outcomes.prPred
        (SProp'.and l (SProp'.cmp CmpOp.ne (SExpr.bandRead sp lo hi st) (SExpr.lit 0)))
        CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, _, _, _, _, rfl⟩

/-! ### The `outcomes` predicate, pinned to the parse

`SExpr.cBands` recurses through `List.map` on the `.app` arm, so Lean compiles it by
WELL-FOUNDED recursion and it does NOT reduce definitionally — `rfl` cannot compute a band census.
Writing the predicate out lets `simp` use the equation lemmas instead, and the `rfl` pin below is
what guarantees the transcription is the artifact's own (get one leaf wrong and it fails to
compile).  As a bonus the `.prog`'s `outcomes` line is now legible in Lean beside the text.

`ehGoodPair(...)` is a `define`, and the parser has already expanded it to
`bmodAbs(ehLogD*⟨word1⟩ + 2^(mx-my)*⟨word2⟩, 2^(my + (mx-my))) ≤ 2^((mx-my)-2)`.  The two words are
the two record bands as recorded (`g25Band1`, `g25Band2`). -/

/-- the first record band — `c[cb, cb + mx)`: the FIRST WORD, the one the `≠ 0` conjunct names. -/
def g25Band1 : SExpr :=
  SExpr.bandRead Space.c (SExpr.var "cb")
    ((SExpr.var "cb").add (SExpr.var "mx")) (SExpr.lit 1)

/-- the second band's base — `cb + mx + (mx-1)*(gradBits-1)` -/
def g25Base2 : SExpr :=
  ((SExpr.var "cb").add (SExpr.var "mx")).add
    (((SExpr.var "mx").sub (SExpr.lit 1)).mul ((SExpr.var "gradBits").sub (SExpr.lit 1)))

/-- The physical upper endpoint of the source's second outcome band. -/
def g25PhysicalEnd2 : SExpr :=
  ((((SExpr.var "top").add (SExpr.var "cb")).add (SExpr.var "mx")).add
    (((SExpr.var "mx").sub (SExpr.lit 1)).mul
      ((SExpr.var "gradBits").sub (SExpr.lit 1)))).add (SExpr.var "my")

/-- the second record band — `c[base2, base2 + my)` -/
def g25Band2 : SExpr :=
  SExpr.bandRead Space.c g25Base2 (g25Base2.add (SExpr.var "my")) (SExpr.lit 1)

/-- the whole parsed event predicate. -/
def g25Pred : SProp' :=
  SProp'.and
    (SProp'.cmp CmpOp.le
      (SExpr.app "bmodAbs"
        [ (SExpr.mul (SExpr.var "ehLogD") g25Band1).add
            (SExpr.mul (SExpr.pow (SExpr.lit 2) ((SExpr.var "mx").sub (SExpr.var "my"))) g25Band2)
        , SExpr.pow (SExpr.lit 2)
            ((SExpr.var "my").add ((SExpr.var "mx").sub (SExpr.var "my"))) ])
      (SExpr.pow (SExpr.lit 2) (((SExpr.var "mx").sub (SExpr.var "my")).sub (SExpr.lit 2))))
    (SProp'.cmp CmpOp.ne g25Band1 (SExpr.lit 0))

/-- **THE TRANSCRIPTION IS THE ARTIFACT'S OWN `outcomes` LINE** — `rfl` against the parse,
bound and all. -/
theorem g25_outcomes_is_g25Pred :
    gTopReq.outcomes = Outcomes.prPred g25Pred CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) := rfl

/-- **EVERY `c`-BAND THE PREDICATE NAMES IS `mx` OR `my` WIDE**, and both widths are BARE
PARAMETERS — so the record band's extent is COMPUTED from the artifact, never assumed. -/
theorem g25_cBands_are_mx_and_my :
    g25Pred.cBands =
      [((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx")),
       (g25Base2, g25Base2.add (SExpr.var "my")),
       ((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx"))] := by
  simp [g25Pred, g25Band1, g25Band2, SProp'.cBands, SExpr.cBands]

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
            (SProp'.cmp CmpOp.le g25PhysicalEnd2 (SExpr.var "dim"))))

/-- Derive the actual layout requirements without depending on their position
in the source conjunction. Unrelated new requirements do not break this interface. -/
theorem g25_layout_clauses_of_requires (de : DefEnv) (fuel : Nat) (c : Ctx)
    (h : SProp'.holds de fuel c gTopReq.requires) :
    SProp'.holds de fuel c g25LayoutClauses := by
  unfold gTopReq at h
  simp only [g25LayoutClauses, g25PhysicalEnd2, SProp'.holds] at h ⊢
  tauto

/-! ### Pins of the parsed row -/

/-- The unit's `q:` width, which is what `Ctx.rbase` is fed from. -/
theorem g25_qWidth : gTopReq.qWidth = some (SExpr.var "top") := rfl

/-! ### The two wire bounds, from the `requires` column

These were hypotheses of the theorems below until 2026-08-30.  They are now consequences of four
clauses a human can read in `Gidney2025.prog`. -/

/-- The block has no binders, so its `requires` column reads directly. -/
theorem g25_requires_holds (F dim : Nat) (env : VarEnv)
    (h : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    SProp'.holds gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) gTopReq.requires := by
  simpa [SpecBlock.pre, gTop_binders, underBinders] using h

/-- **THE FOUR WRITTEN CLAUSES, AS FOUR INEQUALITIES.** -/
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
        g25PhysicalEnd2) ≤ (dim : ℤ) := by
  have hq := g25_layout_clauses_of_requires gDefs (F + 2)
    (blockCtx gTopReq gDefs (F + 2) dim env) (g25_requires_holds F dim env h)
  simp only [g25LayoutClauses, SProp'.holds, CmpOp.rel] at hq
  have hdim : toI (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
      (SExpr.var "dim")) = (dim : ℤ) := by
    rw [blockCtx_dim_value]; exact toI_natCast dim
  rw [hdim] at hq
  exact hq

/-- **(i) THE `ensures` NAMES ONLY WIRES OF THE REGISTER** — was `hwires` of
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
              (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (SExpr.var "gradBits"))).add (SExpr.lit 1))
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

/-- **THE WINDOW THE REPAIRED `eventProb` SAMPLES, COMPUTED OFF THE ARTIFACT'S OWN `cBands`.**

`eventWidth` is the maximum band EXTENT since 2026-09-04, so for `g25Pred` it is the larger of the
two band tops — `cb + mx` and `base2 + my`.  Nothing here is assumed: `g25_cBands_are_mx_and_my` is
the census of the predicate's own bands. -/
theorem g25_eventWidth_le_the_larger_band_extent (F dim : Nat) (env : VarEnv) :
    eventWidth gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) g25Pred
      ≤ Nat.max
          (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
            ((SExpr.var "cb").add (SExpr.var "mx"))))
          (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
            (g25Base2.add (SExpr.var "my")))) := by
  show ((g25Pred.cBands.map (fun b =>
    toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) b.2))).foldl
      Nat.max 0) ≤ _
  rw [g25_cBands_are_mx_and_my]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  exact max_le (max_le (max_le (Nat.zero_le _) (le_max_left _ _)) (le_max_right _ _))
               (le_max_left _ _)

/-- The physical record window fits by the two endpoint clauses in the parsed requires. -/
theorem g25_record_band_fits_the_register (F dim : Nat) (env : VarEnv)
    (h : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    ∀ j, j < eventWidth gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) g25Pred →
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
      (g25Base2.add (SExpr.var "my"))) ≤ dim := by
    apply shiftBound
    simpa only [c, g25PhysicalEnd2, g25Base2, SExpr.evalF, htop', add_assoc] using h2
  intro j hj
  have hle := g25_eventWidth_le_the_larger_band_extent F dim env
  change j < eventWidth gDefs (F + 2) c g25Pred at hj
  change eventWidth gDefs (F + 2) c g25Pred ≤ _ at hle
  change c.recBase + j < dim
  rw [hrec]
  have hend : Nat.max
      (toN (SExpr.evalF gDefs (F + 2) c ((SExpr.var "cb").add (SExpr.var "mx"))))
      (toN (SExpr.evalF gDefs (F + 2) c (g25Base2.add (SExpr.var "my"))))
        ≤ dim - top := max_le (by omega) (by omega)
  have hw := hle.trans hend
  omega

/-- …and the first word's WIDTH is the bare parameter `mx`: the word is the record band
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
/-- **THE TRIVIAL PROGRAM DOES NOT SATISFY `Gidney2025.prog`'s TOP-LEVEL BLOCK.**

The counterweight to `cskip_satisfies_the_gidney2025_row`.  Same block, same artifact, same parse —
and the obligation `specSat` refuses what the state column `specTriple` accepts. -/
theorem trivial_program_fails_the_gidney2025_obligation
    (F : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat) (env : VarEnv)
    (hRequiresHolds : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    ¬ specSat gTopReq gDefs (F + 2) genv aenv Circ.skip efuel := by
  refine trivial_program_fails_a_positive_outcomes_bound gTopReq gDefs (F + 2) genv aenv efuel
    dim env gTopPre g25Pred ((SExpr.lit 1).div (SExpr.lit 8))
    gTop_binders gTop_assumes g25_outcomes_is_g25Pred rfl ?_
    (g25_record_band_fits_the_register F dim env hRequiresHolds) ?_ ?_ hRequiresHolds
    -- `gidney2025`'s `requires` is a CONJUNCTION, not an implication, so its guard is `.tt`.
    trivial
  · -- the `assumes` prepares the all-|0> assignment (`setAt_false_fold`, shipped)
    funext w
    exact setAt_false_fold _ (fun _ => false) (fun _ => rfl) w
  · -- the artifact's own event REJECTS the all-zero record — the 2026-08-29 `≠ 0` repair
    exact zeros_record_fails_the_event gDefs (F + 2) _ _ (fun _ => rfl) Space.c
      (SExpr.var "cb") ((SExpr.var "cb").add (SExpr.var "mx")) (SExpr.lit 1)
  · -- the artifact's own bound is 1/8, which is positive
    rw [evalF_one_eighth]; norm_num

/-! ## What the state column cannot see -/

open Classical in
/-- **ONE BLOCK, TWO VERDICTS.**

`specTriple` — the state column, which is what every one of the corpus's 146 rows proves — ACCEPTS
the empty circuit on Gidney-2025's top-level block.  `specSat` — the whole obligation — REFUSES it.
The difference is `specOutcomesOf`, and the information that makes the difference is the
`∧ c[cb, cb + mx) ≠ 0` conjunct written in the `.prog`.

This is why "closing all 21 open `specTriple` rows would not prove Shor" is a statement about the
COLUMNS and not about the proofs: the state column is genuinely blind here, and the `outcomes`
column genuinely is not. -/
theorem the_outcomes_column_is_what_separates_skip_from_the_paper
    (F : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat) (env : VarEnv)
    (hRequiresHolds : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    -- the STATE column accepts the empty circuit …
    specTriple gTopReq gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) dim Com.cskip
    -- … and the OBLIGATION refuses it.
    ∧ ¬ specSat gTopReq gDefs (F + 2) genv aenv Circ.skip efuel :=
  ⟨FormalRV.Audit.SemanticEnforcement.cskip_satisfies_the_gidney2025_row (F + 2)
      (blockCtx gTopReq gDefs (F + 2) dim env) dim
      (g25_ensures_wires_fit_the_register F dim env hRequiresHolds),
   trivial_program_fails_the_gidney2025_obligation F genv aenv efuel dim env hRequiresHolds⟩

/-! ### The failure is not vacuous

`ProgramSatisfiesItsSpec.unbacked_resource_key_makes_the_spec_unsatisfiable` shows that a block
whose `resource` mentions `qubits` / `ops` / `width` fails `specSat` for EVERY program.  If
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
#verify_clean FormalRV.Audit.TrivialFails.g25_cBands_are_mx_and_my
#verify_clean FormalRV.Audit.TrivialFails.g25_layout_clauses_of_requires
#verify_clean FormalRV.Audit.TrivialFails.g25_layout_bounds
#verify_clean FormalRV.Audit.TrivialFails.g25_ensures_wires_fit_the_register
#verify_clean FormalRV.Audit.TrivialFails.g25_eventWidth_le_the_larger_band_extent
#verify_clean FormalRV.Audit.TrivialFails.g25_record_band_fits_the_register
#verify_clean FormalRV.Audit.TrivialFails.trivial_program_fails_the_gidney2025_obligation
#verify_clean FormalRV.Audit.TrivialFails.the_outcomes_column_is_what_separates_skip_from_the_paper
#verify_clean FormalRV.Audit.TrivialFails.g25_resource_is_fully_meant

end FormalRV.Audit.TrivialFails
