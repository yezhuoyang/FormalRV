/-
  FormalRV.Audit.TrivialCircuitFailsTheOutcomesColumn —
  ★★★★★★★ **THE EMPTY CIRCUIT PASSES THE STATE COLUMN AND FAILS THE OBLIGATION.**

  `Audit/SemanticEnforcement.lean:133` proves `cskip_satisfies_the_gidney2025_row`: `Com.cskip`,
  which computes nothing, satisfies `specTriple` of Gidney-2025's top-level block — because that
  block's `ensures` is ancilla cleanliness.  That has stood as the standing complaint about the
  state column, with no counterweight.

  **This file supplies the counterweight, and it is not a new column.**  `specSat`
  (`QParamSpec/ProgramSatisfiesItsSpec.lean`) conjoins `specOutcomesOf`, and the artifact's own
  `outcomes` line — repaired 2026-08-29 to carry `∧ wordRev(mx, c[…]) ≠ 0` — is FALSE of a program
  that outputs zeros.  So:

      specTriple  gTopReq … Com.cskip     is PROVED  (SemanticEnforcement §2)
      ¬ specSat   gTopReq … Circ.skip     is PROVED  (§5 here)

  ⚠ NO SPEC SYNTAX IS ADDED.  Owner's rule: *"Everything you prove must directly come from Parsed
  QParamSpec, written in QParamSpec syntax, directly exposed in the `.prog` file."*  Every
  hypothesis below is read off the parsed block (`hOutcomes`, `hAssumes`, `hBinders` are `rfl`
  against the artifact) or is the block's own wire bound.  The non-degeneracy lives INSIDE
  `outcomes`, exactly where the 2026-08-29 repair put it.

  ── THE CHAIN ────────────────────────────────────────────────────────────────
  §1  a band projector on a basis state — keeps it, or annihilates it
  §2  the Born read of the all-zero state is `0` off the all-zero value
  §3  `eventProb = 0` when the predicate excludes the all-zero record
  §4  the GENERIC theorem: a positive `outcomes` bound refutes `Circ.skip`
  §5  instantiated at `70_Gidney2025.prog`'s top-level block, beside the row it passes

  ── ⚠⚠⚠ NO PROOF OBLIGATION LIVES ONLY IN LEAN.  OWNER'S RULE, 2026-08-30 ────
  The artifact-level theorems (§5, §6) take the block's own `requires` column (`gTopReq.pre`) plus
  `rfl` pins against the parse — and, since 2026-09-04, ONE numeric hypothesis the artifact does
  not state (`hwindow`; see the third bullet below).  Everything else is derived.

  Three obligations used to be carried as Lean-side hypotheses and are now gone:

    * the `wordRev` WIDTH is a natural number  — DERIVED (§3b): `blockCtx` casts every parameter
      from `Nat` and `lookupVar` defaults to `0`, so a `.var` is ALWAYS a `Nat` cast.  Plus the
      `rfl` pin that the width is the bare parameter `mx`.
    * the `ensures` NAMES ONLY WIRES OF THE REGISTER — this was `hwires` of
      `SemanticEnforcement.cskip_satisfies_the_gidney2025_row`, invisible since that theorem was
      written.  Now DERIVED (§3f) from two clauses written into the `.prog`.
    * the RECORD BAND the `outcomes` line reads LIES INSIDE THE REGISTER — ⚠⚠ **THIS ONE CAME
      BACK ON 2026-09-04, AND SAY SO OUT LOUD.**  It was derived from two written `≤ dim` clauses
      while the Born window was `max(mx, my)` slots wide — the widest BAND.  `Meaning.eventProb`
      now samples by band EXTENT (the repair that makes an OFFSET band readable at all), so the
      window is `[top, top + max(cb + mx, base2 + my))` and the `.prog` bounds no such thing: it
      writes `cb = top + … + f + 1`, a record WIRE, where `outcomes` reads a record SLOT.  WHICH
      SLOTS the window covers is still computed from the artifact (`g25_cBands_are_mx_and_my`,
      `g25_eventWidth_le_the_larger_band_extent`); only the `≤ dim` fit is now a hypothesis
      (`hwindow`), carried by §5 and §6.

  ★ The four clauses are written in `70_Gidney2025.prog`'s `requires`, in that column's own idiom,
  each with a comment saying which obligation reads it.  `g25_requires_ends_with_the_wire_layout_clauses`
  is the `rfl` pin tying the Lean side to that text: edit either and this file stops compiling.

  ⚠ **WHAT IS STILL NOT PROVED, STATED PLAINLY.** This file does not prove the block's `requires`
  SATISFIABLE — it is a 47-clause parameter conjunction and exhibiting a witness environment is
  separate work.  So §6 says: *under exactly the artifact's own preconditions*, the state column
  accepts and the obligation refuses.  §6a rules out the one OTHER way `¬ specSat` could hold for
  free (an unbacked `resource` key), and §6b's two theorems carry the substance at arbitrary
  `de`/`fuel`/`c`/`pr` with no artifact hypotheses at all.

  ── REUSE ────────────────────────────────────────────────────────────────────
  `f_to_vec_proj_eq` / `f_to_vec_proj_neq` (Core/GateDecompositions) are the leaf facts;
  `toVec_of_isBasis` and `pureOf` come from the corpus rail; `zeros_record_fails_the_event`
  (Audit/ShorSucceedsWithBoundedProbability) is the artifact-level predicate fact.  §1 is the one
  genuinely new lemma — the tree had `bandReadsProb_of_support` (the `Pr = 1` side) and nothing for
  the `Pr = 0` side.
-/
import FormalRV.QParamSpec.Basis.BandProjBasis
import FormalRV.Audit.SemanticEnforcement
import FormalRV.Audit.ShorSucceedsWithBoundedProbability
import FormalRV.QParamSpec.ProgramSatisfiesItsSpec
import FormalRV.Verifier.ProofGate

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

/-! ## §1.  A BAND PROJECTOR ON A BASIS STATE — now on the RAIL.

`bandProj` folds one `BaseUCom.proj` per band wire.  Against `f_to_vec dim f` each factor either
acts as the identity (its bit agrees with `f`) or annihilates (it disagrees) — so the fold is the
identity exactly when every cell agrees, and `0` otherwise.  There is no third case.

⚠ `projFold_mul_f_to_vec` and `bandProj_mul_f_to_vec` USED TO BE DECLARED HERE.  Nothing in
either mentions a program, a lane or an artifact — they are facts about `bandProj` and
`f_to_vec`, i.e. about the layer that DEFINES those.  Keeping them here made them unreachable
from any `Semantic/` module, because this file sits ABOVE the lane aggregators
(`→ Audit.SemanticEnforcement → Audit.GidneyEkera2021.SemanticProof`), so importing it from one
is a BUILD CYCLE — which `GidneyEkera2021/Semantic/UnlookPhaseup.lean` hit head-on.

They now live, unchanged, in `FormalRV/QParamSpec/Basis/BandProjBasis.lean`
(`FormalRV.QParamSpec.BasisBandProj`), which is the ONE copy: this file and `UnlookPhaseup` both
read it from there.  A second copy would be a second proof path for the same fact. -/

open FormalRV.QParamSpec.BasisBandProj (projFold_mul_f_to_vec bandProj_mul_f_to_vec)

/-! ## §2.  THE BORN READ OF THE ALL-ZERO STATE. -/

/-- Every band wire is at `|0⟩`, so any value with a set bit inside the band reads `0`. -/
theorem bandReadsProb_zeros_eq_zero (dim : Nat) (ws : List Nat) (v : Nat)
    (hw : ∀ w ∈ ws, w < dim)
    (hbit : ¬ (∀ p ∈ ws.zipIdx, Nat.testBit v p.2 = false)) :
    bandReadsProb dim ws v (pureOf dim (fun _ => false)) = 0 := by
  have hcond : ¬ (∀ p ∈ ws.zipIdx, (fun _ : Nat => false) p.1 = Nat.testBit v p.2) := by
    intro h; exact hbit (fun p hp => (h p hp).symm)
  show Matrix.trace (bandProj dim ws (fun j => Nat.testBit v j)
        * (f_to_vec dim (fun _ => false) * (f_to_vec dim (fun _ => false))ᴴ)) = 0
  rw [← Matrix.mul_assoc, bandProj_mul_f_to_vec dim ws _ (fun _ => false) hw, if_neg hcond,
    Matrix.zero_mul, Matrix.trace_zero]


/-! ## §3.  `eventProb = 0` WHEN THE PREDICATE EXCLUDES THE ALL-ZERO RECORD.

`eventProb` sums the band's Born weight over every record value the predicate accepts.  Against the
all-`|0⟩` state exactly one value carries weight — `v = 0` — and that is the one value the repaired
`outcomes` predicate rejects.  So the sum is empty of mass: every term is `0`, for one of two
DIFFERENT reasons, and neither reason covers the other. -/

/-! ⚠⚠ **`eventWidth` USED TO BE DECLARED HERE, AND THAT IS WHY IT COULD DRIFT.**  It was a local
`abbrev` restating `eventProb`'s window width — so a repair to `eventProb` left this copy behind
and the two silently disagreed.  It now lives WITH the definition it describes, in
`QParamSpec/QParamMeaning.lean` (`Meaning.eventWidth`), which this file already opens; there is one
copy and it cannot fall out of step.  ★ It is also no longer the band WIDTH: since 2026-09-04 the
window is the maximum band EXTENT, so that a band written at a nonzero offset is inside it. -/

open Classical in
/-- ★★★★★ **A CIRCUIT THAT OUTPUTS ZEROS GIVES THE EVENT PROBABILITY ZERO.** -/
theorem eventProb_zeros_eq_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (pr : SProp')
    (hw : ∀ j, j < eventWidth de fuel c pr → c.recBase + j < dim)
    (hfail : ¬ SProp'.holds de fuel { c with regs := fun _ => false } pr) :
    eventProb de fuel c dim (pureOf dim (fun _ => false)) pr = 0 := by
  set W := eventWidth de fuel c pr with hW
  set WS : List Nat := (List.range W).map (fun j => c.recBase + j) with hWS
  have hWSlen : WS.length = W := by rw [hWS, List.length_map, List.length_range]
  have hWSmem : ∀ w ∈ WS, w < dim := by
    intro w hw'
    rw [hWS, List.mem_map] at hw'
    obtain ⟨j, hj, rfl⟩ := hw'
    exact hw j (List.mem_range.mp hj)
  show ((List.range (2 ^ W)).map (fun v =>
      if SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr
      then bandReadsProb dim WS v (pureOf dim (fun _ => false)) else 0)).sum = 0
  refine List.sum_eq_zero ?_
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  have hvlt : v < 2 ^ W := List.mem_range.mp hv
  by_cases hbits : ∀ p ∈ WS.zipIdx, Nat.testBit v p.2 = false
  · -- every band bit of `v` is zero, and `v < 2^W`, so `v` IS the all-zero record …
    have hallbits : ∀ k, Nat.testBit v k = false := by
      intro k
      by_cases hk : k < W
      · have hk' : k < WS.zipIdx.length := by rw [List.length_zipIdx, hWSlen]; exact hk
        have hmem : (WS[k]'(by rw [hWSlen]; exact hk), k) ∈ WS.zipIdx := by
          refine List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.zero_le _, ?_⟩
          simp [List.getElem?_eq_getElem (show k < WS.length by rw [hWSlen]; exact hk)]
        exact hbits _ hmem
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by omega)
          (Nat.le_of_not_lt hk)))
    -- … so the predicate REJECTS it, and the `if` takes the zero branch.
    have : ¬ SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr := by
      have hfun : (fun k => Nat.testBit v k) = (fun _ : Nat => false) := funext hallbits
      rw [hfun]; exact hfail
    rw [if_neg this]
  · -- some band bit of `v` is set, so the all-`|0⟩` state gives it no Born weight.
    rw [bandReadsProb_zeros_eq_zero dim WS v hWSmem hbits]
    split <;> rfl



/-! ## §3b.  ⚠⚠ EVERY PARAMETER AT A `blockCtx` IS A NATURAL NUMBER — SO THE `wordRev`
    WIDTH IS NOT AN ASSUMPTION.

`blockCtx` builds `vars` as `("dim", ↑dim) :: env.map (fun p => (p.1, ↑p.2))` — every entry is a
`Nat` cast — and `Ctx.lookupVar` defaults to `0`, which is `((0 : ℕ) : ℂ)`.  So a `.var` at a
`blockCtx` is ALWAYS a `Nat` cast, bound or not.  That turns what was a hypothesis about the
artifact into a theorem about `blockCtx`. -/

theorem blockCtx_var_value_is_a_nat (b : SpecBlock) (de : DefEnv) (fuel dim : Nat)
    (env : VarEnv) (s : String) :
    ∃ n : Nat, (blockCtx b de fuel dim env).lookupVar s = ((n : Nat) : ℂ) := by
  have hall : ∀ p ∈ (blockCtx b de fuel dim env).vars, ∃ n : Nat, p.2 = ((n : Nat) : ℂ) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨dim, rfl⟩
    · rw [List.mem_map] at hp'
      obtain ⟨q, -, rfl⟩ := hp'
      exact ⟨q.2, rfl⟩
  show ∃ n : Nat, (((blockCtx b de fuel dim env).vars.find?
    (fun p => p.1 == s)).map (·.2)).getD 0 = ((n : Nat) : ℂ)
  rcases hf : (blockCtx b de fuel dim env).vars.find? (fun p => p.1 == s) with _ | p
  · exact ⟨0, by rw [hf]; simp⟩
  · obtain ⟨n, hn⟩ := hall p (List.mem_of_find?_eq_some hf)
    exact ⟨n, by rw [hf]; simpa using hn⟩

/-- …hence the width argument of a `wordRev` that is a bare parameter needs no hypothesis. -/
theorem evalF_var_is_a_nat (b : SpecBlock) (de : DefEnv) (fuel dim : Nat)
    (env : VarEnv) (s : String) :
    ∃ n : Nat, SExpr.evalF de fuel (blockCtx b de fuel dim env) (SExpr.var s)
      = ((n : Nat) : ℂ) := by
  simpa [SExpr.evalF] using blockCtx_var_value_is_a_nat b de fuel dim env s

/-- ⚠ And the same at a ctx whose `regs` have been overwritten: `lookupVar` reads `vars` only, so
    the record contents cannot change a parameter's value. -/
theorem evalF_var_is_a_nat_at_zero_regs (b : SpecBlock) (de : DefEnv) (fuel efuel dim : Nat)
    (env : VarEnv) (s : String) :
    ∃ n : Nat, SExpr.evalF de efuel
      { blockCtx b de fuel dim env with regs := fun _ => false } (SExpr.var s)
      = ((n : Nat) : ℂ) := by
  simpa [SExpr.evalF, Ctx.lookupVar] using blockCtx_var_value_is_a_nat b de fuel dim env s

/-- The record base a `blockCtx` builds is its block's own `q:` width, read at that context. -/
theorem blockCtx_recBase_of_qWidth_var (b : SpecBlock) (de : DefEnv) (fuel dim : Nat)
    (env : VarEnv) (s : String) (hq : b.qWidth = some (SExpr.var s)) :
    (blockCtx b de fuel dim env).recBase
      = toN (SExpr.evalF de fuel (blockCtx b de fuel dim env) (SExpr.var s)) := by
  simp [Ctx.recBase, blockCtx, hq, SExpr.evalF, Ctx.lookupVar]

/-! ## §4.  THE GENERIC THEOREM.

⚠ EVERY HYPOTHESIS IS READ OFF THE PARSED BLOCK, and §5 discharges each of them at
`70_Gidney2025.prog` — three by `rfl` against the artifact, one from the block's own wire bound, one
from `zeros_record_fails_the_event`, one from `evalF_one_eighth`.  Nothing is a new column and
nothing is assumed about the program beyond its being `Circ.skip`. -/

/-- The trivial program elaborates to itself, at EVERY fuel.  ⚠ `QParam.elab_skip` is the shipped
form and covers `f + 1` only; `specSat` quantifies over an arbitrary `efuel`, which includes the
fuel floor, so the zero case has to be taken too. -/
private theorem elabAt_skip (genv : GadgetEnv) (aenv : ArrEnv) (efuel : Nat) (env : VarEnv) :
    elabAt genv aenv efuel env Circ.skip = Circ.skip := by
  cases efuel <;> rfl

open Classical in
/-- ★★★★★★★★ **A BLOCK WHOSE `outcomes` BOUND IS POSITIVE AND WHOSE EVENT REJECTS THE ALL-ZERO
RECORD IS NOT SATISFIED BY THE TRIVIAL PROGRAM.**

This is the counterweight to `cskip_satisfies_the_gidney2025_row`.  The state column cannot see the
difference between the paper's circuit and `skip`; the OBLIGATION can, and the discriminating
information is in the `outcomes` column the 2026-08-29 repair fixed. -/
theorem trivial_program_fails_a_positive_outcomes_bound
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel : Nat)
    (dim : Nat) (env : VarEnv) (pre : Writer) (pr : SProp') (bound : SExpr)
    (hBinders : b.binders = [])
    (hAssumes : b.assumes = some { ket := .w pre })
    (hOutcomes : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hBasisWriter : isBasisWriter pre = true)
    (hAssumesIsAllZero :
      basisOf de fuel (blockCtx b de fuel dim env) pre (fun _ => false) = (fun _ => false))
    (hRecordBandFitsRegister : ∀ j, j < eventWidth de fuel (blockCtx b de fuel dim env) pr →
      (blockCtx b de fuel dim env).recBase + j < dim)
    (hEventRejectsAllZeroRecord : ¬ SProp'.holds de fuel
      { blockCtx b de fuel dim env with regs := fun _ => false } pr)
    (hBoundIsPositive : 0 < (SExpr.evalF de fuel (blockCtx b de fuel dim env) bound).re)
    (hRequiresHolds : b.pre de fuel (blockCtx b de fuel dim env))
    -- ⚠ NEW 2026-08-31: `specOutcomesOf` now GUARDS its column on `b.requires.guard` (the
    --   requires' ANTECEDENT).  The column is an implication, so a consumer must supply the
    --   antecedent.  ★ For a block whose `requires` is not an implication this is `.tt`
    --   (`SProp'.guard_of_not_imp`) and §5 discharges it by `trivial` — no artifact changed.
    (hGuardHolds : SProp'.holds de fuel (blockCtx b de fuel dim env) b.requires.guard) :
    ¬ specSat b de fuel genv aenv Circ.skip efuel := by
  intro hsat
  -- ⚠ EIGHT components since 2026-08-30: `specSat` gained a `specCregOf` conjunct AFTER
  --   `specOutcomesOf`, so the trailing `-` is load-bearing — without it `hOutcomesOf` binds the
  --   PAIR and the `≤` below no longer typechecks.
  obtain ⟨C, hLowers, -, -, -, -, hOutcomesOf, -⟩ := hsat dim env hRequiresHolds
  -- (i) the trivial program elaborates to itself and lowers to the empty command.
  have hC : C = Com.cskip := by
    have hskip : Circ.toBaseCom aenv dim
        (elabAt genv aenv efuel env Circ.skip) env 0 = some (Com.cskip : BaseCom dim) := by
      rw [elabAt_skip]; rfl
    exact (Option.some.inj (hskip.symm.trans hLowers)).symm
  subst hC
  -- (ii) the block's `assumes` prepares the all-|0> state, and `cskip` leaves it there.
  have hState : (c_eval (Com.cskip : BaseCom dim)
      (Assertion.toVec de fuel (blockCtx b de fuel dim env) dim { ket := (.w pre : Ket) }
        * (Assertion.toVec de fuel (blockCtx b de fuel dim env) dim { ket := (.w pre : Ket) })ᴴ))
      = pureOf dim (fun _ => false) := by
    show c_eval (Com.cskip : BaseCom dim)
        (Ket.toVec de fuel (blockCtx b de fuel dim env) dim (.w pre)
          * (Ket.toVec de fuel (blockCtx b de fuel dim env) dim (.w pre))ᴴ) = _
    rw [toVec_of_isBasis de fuel (blockCtx b de fuel dim env) dim pre hBasisWriter,
      hAssumesIsAllZero, c_eval_skip]
    rfl
  -- (iii) so the `outcomes` column is read against a state that carries no event mass.
  simp only [specOutcomesOf, hBinders, underBinders, hAssumes] at hOutcomesOf
  rw [hState] at hOutcomesOf
  simp only [specOutcomes, hOutcomes, outcomesHolds,
    eventProb_zeros_eq_zero de fuel (blockCtx b de fuel dim env) dim pr
      hRecordBandFitsRegister hEventRejectsAllZeroRecord] at hOutcomesOf
  -- (iv) `Pr[…] ≥ bound` with `Pr = 0` and `bound > 0` is false.
  have hle : (SExpr.evalF de fuel (blockCtx b de fuel dim env) bound).re ≤ (0 : ℂ).re :=
    hOutcomesOf hGuardHolds
  rw [Complex.zero_re] at hle
  exact absurd hle (not_le.mpr hBoundIsPositive)



/-! ## §5.  INSTANTIATED AT `70_Gidney2025.prog`'s TOP-LEVEL BLOCK.

Every hypothesis of §4 is discharged from the artifact:

| §4 hypothesis | discharged by |
|---|---|
| `hBinders`, `hAssumes` | `gTop_binders`, `gTop_assumes` — `rfl` against the parse |
| `hBasisWriter` | `rfl` — the `assumes` is `ketConst false` over the whole register |
| `hAssumesIsAllZero` | `setAt_false_fold` — the shipped fold lemma |
| `hEventRejectsAllZeroRecord` | `zeros_record_fails_the_event` — the 2026-08-29 repair |
| `hBoundIsPositive` | `evalF_one_eighth` — the bound really is `1/8` |

What is left as a hypothesis is the block's own wire bound (the record band lies inside the
register — the same `hwires` that `cskip_satisfies_the_gidney2025_row` carries), the block's
`requires`, and the width of the `wordRev` argument. -/

/-- The artifact's `outcomes` line, with BOTH the `≠ 0` conjunct and the `1/8` bound, pinned by
`rfl`.  If either is edited away, this stops compiling. -/
theorem g25_outcomes_carries_the_conjunct_and_the_bound :
    ∃ (l : SProp') (NE : SExpr) (sp : Space) (lo hi st : SExpr),
      gTopReq.outcomes = Outcomes.prPred
        (SProp'.and l (SProp'.cmp CmpOp.ne
          (SExpr.app "wordRev" [NE, SExpr.bandRead sp lo hi st]) (SExpr.lit 0)))
        CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, _, _, _, _, _, rfl⟩

/-! ### THE ARTIFACT'S `outcomes` PREDICATE, WRITTEN OUT AND PINNED TO THE PARSE.

⚠ `SExpr.cBands` recurses through `List.map` on the `.app` arm, so Lean compiles it by
WELL-FOUNDED recursion and it does NOT reduce definitionally — `rfl` cannot compute a band census.
Writing the predicate out lets `simp` use the equation lemmas instead, and the `rfl` pin below is
what guarantees the transcription is the artifact's own (get one leaf wrong and it fails to
compile).  As a bonus the `.prog`'s `outcomes` line is now legible in Lean beside the text.

★ `ehGoodPair(...)` is a `define`, and the parser has already expanded it to
`bmodAbs(ehLogD*⟨word1⟩ + 2^(mx-my)*⟨word2⟩, 2^(my + (mx-my))) ≤ 2^((mx-my)-2)`. -/

/-- the first record band — `c[cb, cb + mx)` -/
def g25Band1 : SExpr :=
  SExpr.bandRead Space.c (SExpr.var "cb")
    ((SExpr.var "cb").add (SExpr.var "mx")) (SExpr.lit 1)

/-- the second band's base — `cb + mx + (mx-1)*(gradBits-1)` -/
def g25Base2 : SExpr :=
  ((SExpr.var "cb").add (SExpr.var "mx")).add
    (((SExpr.var "mx").sub (SExpr.lit 1)).mul ((SExpr.var "gradBits").sub (SExpr.lit 1)))

/-- the second record band — `c[base2, base2 + my)` -/
def g25Band2 : SExpr :=
  SExpr.bandRead Space.c g25Base2 (g25Base2.add (SExpr.var "my")) (SExpr.lit 1)

/-- `wordRev(mx, c[cb, cb+mx))` — the FIRST WORD, the one the `≠ 0` conjunct names. -/
def g25Word1 : SExpr := SExpr.app "wordRev" [SExpr.var "mx", g25Band1]

/-- `wordRev(my, c[base2, base2+my))` -/
def g25Word2 : SExpr := SExpr.app "wordRev" [SExpr.var "my", g25Band2]

/-- the whole parsed event predicate. -/
def g25Pred : SProp' :=
  SProp'.and
    (SProp'.cmp CmpOp.le
      (SExpr.app "bmodAbs"
        [ (SExpr.mul (SExpr.var "ehLogD") g25Word1).add
            (SExpr.mul (SExpr.pow (SExpr.lit 2) ((SExpr.var "mx").sub (SExpr.var "my"))) g25Word2)
        , SExpr.pow (SExpr.lit 2)
            ((SExpr.var "my").add ((SExpr.var "mx").sub (SExpr.var "my"))) ])
      (SExpr.pow (SExpr.lit 2) (((SExpr.var "mx").sub (SExpr.var "my")).sub (SExpr.lit 2))))
    (SProp'.cmp CmpOp.ne g25Word1 (SExpr.lit 0))

/-- ★★★ **THE TRANSCRIPTION IS THE ARTIFACT'S OWN `outcomes` LINE** — `rfl` against the parse,
bound and all. -/
theorem g25_outcomes_is_g25Pred :
    gTopReq.outcomes = Outcomes.prPred g25Pred CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) := rfl

/-- ★★ **EVERY `c`-BAND THE PREDICATE NAMES IS `mx` OR `my` WIDE**, and both widths are BARE
PARAMETERS — so the record band's extent is COMPUTED from the artifact, never assumed. -/
theorem g25_cBands_are_mx_and_my :
    g25Pred.cBands =
      [((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx")),
       (g25Base2, g25Base2.add (SExpr.var "my")),
       ((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx"))] := by
  simp [g25Pred, g25Word1, g25Word2, g25Band1, g25Band2, SProp'.cBands, SExpr.cBands]

/-! ### §3d.  THE `requires` COLUMN AS CLAUSES, AND TWO BAND LEMMAS.

`SProp'` carries no `DecidableEq`, so clause membership cannot be `decide`d.  `rtail` peels the
right-associated `∧` chain instead, and the peel COUNT is a deliberate tripwire: insert a clause
earlier in the column and the pin below stops being `rfl`. -/

/-- Peel `n` conjuncts off the right-associated `∧` chain. -/
def rtail : Nat → SProp' → SProp'
  | 0,     p => p
  | n+1, .and _ r => rtail n r
  | _+1,   p => p

theorem holds_rtail (de : DefEnv) (fuel : Nat) (c : Ctx) :
    ∀ (n : Nat) (p : SProp'), SProp'.holds de fuel c p → SProp'.holds de fuel c (rtail n p) := by
  intro n
  induction n with
  | zero => intro p h; exact h
  | succ n ih =>
      intro p h
      cases p <;> try exact h
      case and l r => exact ih r h.2

/-- ★★★ **THE FOUR WIRE-LAYOUT CLAUSES WRITTEN INTO `70_Gidney2025.prog` ON 2026-08-30, `rfl`
AGAINST THE PARSE.**  They are the last four conjuncts of the `requires` column.  This pin is the
whole tie between the Lean side and the text a human reviews: edit either and it stops compiling. -/
theorem g25_requires_ends_with_the_wire_layout_clauses :
    rtail 44 gTopReq.requires =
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
            (SProp'.cmp CmpOp.le ((SExpr.var "top").add (SExpr.var "mx")) (SExpr.var "dim"))
            (SProp'.cmp CmpOp.le ((SExpr.var "top").add (SExpr.var "my")) (SExpr.var "dim")))) :=
  rfl

/-- **A band whose upper endpoint is `lo + W` is at most `W` wide.**  No hypothesis that `lo`
itself is a natural number: `⌊x + n⌋ = ⌊x⌋ + n` and `Int.toNat` is monotone, so the truncated
subtraction is bounded whichever side of zero `lo` falls. -/
theorem bandWidth_le (de : DefEnv) (fuel : Nat) (c : Ctx) (X W : SExpr) (n : Nat)
    (hW : SExpr.evalF de fuel c W = ((n : Nat) : ℂ)) :
    toN (SExpr.evalF de fuel c (X.add W)) - toN (SExpr.evalF de fuel c X) ≤ n := by
  have h1 : SExpr.evalF de fuel c (X.add W) = SExpr.evalF de fuel c X + ((n : Nat) : ℂ) := by
    simp [SExpr.evalF, hW]
  have h2 : toI (SExpr.evalF de fuel c X + ((n : Nat) : ℂ))
      = toI (SExpr.evalF de fuel c X) + (n : ℤ) := by
    show ⌊(SExpr.evalF de fuel c X + ((n : Nat) : ℂ)).re⌋ = ⌊(SExpr.evalF de fuel c X).re⌋ + (n : ℤ)
    rw [Complex.add_re, Complex.natCast_re]
    first
    | exact Int.floor_add_natCast _ _
    | exact Int.floor_add_nat _ _
    | simp
  show (toI (SExpr.evalF de fuel c (X.add W))).toNat
      - (toI (SExpr.evalF de fuel c X)).toNat ≤ n
  rw [h1, h2]
  omega

/-- **Every wire of a `q`-space strided band is below the band's upper endpoint.** -/
theorem strided_q_wire_lt_hi (de : DefEnv) (fuel : Nat) (c : Ctx) (lo hi st : SExpr) (w : Nat)
    (hw : w ∈ Band.wires de fuel c (Band.strided Space.q lo hi st)) :
    w < toN (SExpr.evalF de fuel c hi) := by
  set a := toN (SExpr.evalF de fuel c lo) with ha
  set b := toN (SExpr.evalF de fuel c hi) with hb
  set s := toN (SExpr.evalF de fuel c st) with hs
  by_cases h0 : s = 0
  · simp [Band.wires, ← hs, h0] at hw
  · rw [show Band.wires de fuel c (Band.strided Space.q lo hi st)
          = (if s == 0 then [] else
              (List.range ((b - a + s - 1) / s)).map (fun j => 0 + a + s * j)) from rfl] at hw
    rw [if_neg (by simpa using h0)] at hw
    rw [List.mem_map] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hjlt : j + 1 ≤ (b - a + s - 1) / s := List.mem_range.mp hj
    have hmul : s * (j + 1) ≤ s * ((b - a + s - 1) / s) := Nat.mul_le_mul_left s hjlt
    have hdiv : s * ((b - a + s - 1) / s) ≤ b - a + s - 1 := Nat.mul_div_le _ _
    have hexp : s * (j + 1) = s * j + s := by ring
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr h0
    set m := s * j with hm
    omega

/-- The first components of a `ketConst` writer's cells are exactly its band's wires. -/
theorem mem_writerCells_ketConst (de : DefEnv) (fuel : Nat) (c : Ctx) (bit : Bool) (bd : Band)
    (p : Nat × Bool) (hp : p ∈ writerCells de fuel c (Writer.ketConst bit bd)) :
    p.1 ∈ bd.wires de fuel c := by
  simp only [writerCells, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨-, -, hget⟩ := List.mem_zipIdx (x := q.1) (i := q.2) (by simpa using hq)
  exact hget ▸ List.getElem_mem _

/-! ### §3e.  THE PINS THE TWO DERIVATIONS NEED — all `rfl` against the parse. -/

/-- The unit's `q:` width, which is what `Ctx.rbase` is fed from. -/
theorem g25_qWidth : gTopReq.qWidth = some (SExpr.var "top") := rfl

/-- `dim` is the head of `blockCtx`'s `vars`, so it reads back as itself. -/
theorem blockCtx_dim_value (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (env : VarEnv) :
    SExpr.evalF de fuel (blockCtx b de fuel dim env) (SExpr.var "dim") = ((dim : Nat) : ℂ) := by
  simp [SExpr.evalF, Ctx.lookupVar, blockCtx]

#eval repr g25Pred

/-! ### §3f.  THE TWO WIRE BOUNDS, **DERIVED FROM THE `requires` COLUMN**.

These were hypotheses of the theorems below until 2026-08-30.  They are now consequences of four
clauses a human can read in `70_Gidney2025.prog`. -/

/-- The block has no binders, so its `requires` column reads directly. -/
theorem g25_requires_holds (F dim : Nat) (env : VarEnv)
    (h : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    SProp'.holds gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) gTopReq.requires := by
  simpa [SpecBlock.pre, gTop_binders, underBinders] using h

/-- ★★ **THE FOUR WRITTEN CLAUSES, AS FOUR INEQUALITIES.** -/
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
        ((SExpr.var "top").add (SExpr.var "mx"))) ≤ (dim : ℤ)
    ∧ toI (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
        ((SExpr.var "top").add (SExpr.var "my"))) ≤ (dim : ℤ) := by
  have hq := holds_rtail gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) 44
    gTopReq.requires (g25_requires_holds F dim env h)
  rw [g25_requires_ends_with_the_wire_layout_clauses] at hq
  simp only [SProp'.holds, CmpOp.rel] at hq
  have hdim : toI (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
      (SExpr.var "dim")) = (dim : ℤ) := by
    rw [blockCtx_dim_value]; exact toI_natCast dim
  rw [hdim] at hq
  exact hq

/-- ★★★ **(i) THE `ensures` NAMES ONLY WIRES OF THE REGISTER** — was `hwires` of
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
              ((SExpr.var "dlogBase").add (SExpr.lit 1))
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

/-- ★★ **THE WINDOW THE REPAIRED `eventProb` SAMPLES, COMPUTED OFF THE ARTIFACT'S OWN `cBands`.**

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

/-- ★★★ **(ii) THE RECORD WINDOW THE `outcomes` LINE SAMPLES LIES INSIDE THE REGISTER.**

⚠⚠⚠ **THIS THEOREM LOST ITS ARTIFACT PROOF ON 2026-09-04, AND THE REASON IS WORTH READING.**  It
used to be derived from `70_Gidney2025.prog`'s own `requires` (`top + mx ≤ dim`, `top + my ≤ dim`)
because the sampled window was `max(mx, my)` slots wide — the widest BAND.  Since `eventProb`
samples by EXTENT the window is `[top, top + max(cb + mx, base2 + my))`, and the `requires` column
bounds the band WIDTHS and never the window, so the fit is no longer entailed by the artifact.

★ WHY IT IS NOT ENTAILED, PLAINLY: the block writes `cb = top + P*(…) + … + f + 1` — a record WIRE
index — while `outcomes` reads a band base as a record SLOT.  Read as a slot, `cb` alone already
reaches past `top`, so `top + cb + mx` is beyond every `≤ dim` clause the column writes.  That is
the same mismatch `Gidney2025/Semantic/OutcomesChain.lean` records, seen from the wire-bound side;
repairing it is the owner's text and not this file's.

So the window fit is taken here as ONE explicit hypothesis, and everything else — which slots the
window covers, and that the base is the block's own `q:` width — stays derived from the parse. -/
theorem g25_record_band_fits_the_register (F dim : Nat) (env : VarEnv)
    (hwindow : (blockCtx gTopReq gDefs (F + 2) dim env).recBase
        + Nat.max
            (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
              ((SExpr.var "cb").add (SExpr.var "mx"))))
            (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
              (g25Base2.add (SExpr.var "my")))) ≤ dim) :
    ∀ j, j < eventWidth gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) g25Pred →
      (blockCtx gTopReq gDefs (F + 2) dim env).recBase + j < dim := by
  intro j hj
  have hle := g25_eventWidth_le_the_larger_band_extent F dim env
  omega

/-- ★★ …and the `wordRev` WIDTH is the bare parameter `mx`, `rfl` against the parse.  With §3b
this removes the last hypothesis that was about the artifact's expressions rather than its
columns. -/
theorem g25_first_word_width_is_the_parameter_mx :
    ∃ (l : SProp') (sp : Space) (lo hi st : SExpr),
      gTopReq.outcomes = Outcomes.prPred
        (SProp'.and l (SProp'.cmp CmpOp.ne
          (SExpr.app "wordRev" [SExpr.var "mx", SExpr.bandRead sp lo hi st]) (SExpr.lit 0)))
        CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, _, _, _, _, rfl⟩

open Classical in
/-- ★★★★★★★★ **THE TRIVIAL PROGRAM DOES NOT SATISFY `70_Gidney2025.prog`'s TOP-LEVEL BLOCK.**

The counterweight to `cskip_satisfies_the_gidney2025_row`.  Same block, same artifact, same parse —
and the obligation `specSat` refuses what the state column `specTriple` accepts. -/
theorem trivial_program_fails_the_gidney2025_obligation
    (F : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat) (env : VarEnv)
    -- ⚠ NEW 2026-09-04, and it is a REAL weakening: see `g25_record_band_fits_the_register`.  The
    --   Born window is now `[top, top + max(cb + mx, base2 + my))` and the block's `requires`
    --   bounds only `top + mx` and `top + my`, so the fit has to be supplied.
    (hwindow : (blockCtx gTopReq gDefs (F + 2) dim env).recBase
        + Nat.max
            (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
              ((SExpr.var "cb").add (SExpr.var "mx"))))
            (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
              (g25Base2.add (SExpr.var "my")))) ≤ dim)
    (hRequiresHolds : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    ¬ specSat gTopReq gDefs (F + 2) genv aenv Circ.skip efuel := by
  obtain ⟨nv, hnv⟩ :=
    evalF_var_is_a_nat_at_zero_regs gTopReq gDefs (F + 2) (F + 1) dim env "mx"
  refine trivial_program_fails_a_positive_outcomes_bound gTopReq gDefs (F + 2) genv aenv efuel
    dim env gTopPre g25Pred ((SExpr.lit 1).div (SExpr.lit 8))
    gTop_binders gTop_assumes g25_outcomes_is_g25Pred rfl ?_
    (g25_record_band_fits_the_register F dim env hwindow) ?_ ?_ hRequiresHolds
    -- ★ `gidney2025`'s `requires` is a CONJUNCTION, not an implication, so its guard is `.tt`.
    trivial
  · -- the `assumes` prepares the all-|0> assignment (`setAt_false_fold`, shipped)
    funext w
    exact setAt_false_fold _ (fun _ => false) (fun _ => rfl) w
  · -- ★ the artifact's own event REJECTS the all-zero record — the 2026-08-29 `≠ 0` repair
    exact zeros_record_fails_the_event F _ _ (fun _ => rfl) (SExpr.var "mx") nv Space.c
      (SExpr.var "cb") ((SExpr.var "cb").add (SExpr.var "mx")) (SExpr.lit 1) hnv
  · -- ★ the artifact's own bound is 1/8, which is positive
    rw [evalF_one_eighth]; norm_num

/-! ## §6.  ★★★★★★★★ THE PAIR — WHAT THE STATE COLUMN CANNOT SEE, AND WHAT THE OBLIGATION CAN. -/

open Classical in
/-- ★★★★★★★★ **ONE BLOCK, TWO VERDICTS.**

`specTriple` — the state column, which is what every one of the corpus's 146 rows proves — ACCEPTS
the empty circuit on Gidney-2025's top-level block.  `specSat` — the whole obligation — REFUSES it.
The difference is `specOutcomesOf`, and the information that makes the difference is the
`∧ wordRev(mx, c[…]) ≠ 0` conjunct written in the `.prog`.

★ This is why "closing all 21 open `specTriple` rows would not prove Shor" is a statement about the
COLUMNS and not about the proofs: the state column is genuinely blind here, and the `outcomes`
column genuinely is not. -/
theorem the_outcomes_column_is_what_separates_skip_from_the_paper
    (F : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat) (env : VarEnv)
    -- ⚠ carried from `trivial_program_fails_the_gidney2025_obligation`; see the note there.
    (hwindow : (blockCtx gTopReq gDefs (F + 2) dim env).recBase
        + Nat.max
            (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
              ((SExpr.var "cb").add (SExpr.var "mx"))))
            (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
              (g25Base2.add (SExpr.var "my")))) ≤ dim)
    (hRequiresHolds : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    -- the STATE column accepts the empty circuit …
    specTriple gTopReq gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) dim Com.cskip
    -- … and the OBLIGATION refuses it.
    ∧ ¬ specSat gTopReq gDefs (F + 2) genv aenv Circ.skip efuel :=
  ⟨FormalRV.Audit.SemanticEnforcement.cskip_satisfies_the_gidney2025_row (F + 2)
      (blockCtx gTopReq gDefs (F + 2) dim env) dim
      (g25_ensures_wires_fit_the_register F dim env hRequiresHolds),
   trivial_program_fails_the_gidney2025_obligation F genv aenv efuel dim env hwindow
     hRequiresHolds⟩

/-! ### §6a.  ⚠ ANTI-VACUITY — `¬ specSat` IS NOT TRUE HERE FOR AN UNRELATED REASON.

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

/-! ### §6b.  THE CONTROL — AND IT DISCRIMINATES.

House rule: ship the witness where the two readings disagree.  §4's `hBoundIsPositive` is exactly
that hinge.  Against the SAME all-zero output state and the SAME predicate, a bound of `0` is
SATISFIED and a bound of `1/8` is REFUTED.  So the theorem is not true for a structural reason
about `Circ.skip` — it is true because the artifact declares a POSITIVE bound, and it would go away
if anyone weakened that line to `≥ 0`. -/

open Classical in
/-- ★ At bound `0` the very same `outcomes` line passes: `Pr[…] ≥ 0` holds of every state,
including the one a program that computes nothing produces. -/
theorem a_zero_bound_is_satisfied_by_the_trivial_output
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (pr : SProp')
    (hRecordBandFitsRegister : ∀ j, j < eventWidth de fuel c pr → c.recBase + j < dim)
    (hEventRejectsAllZeroRecord : ¬ SProp'.holds de fuel
      { c with regs := fun _ => false } pr) :
    outcomesHolds de fuel c dim (pureOf dim (fun _ => false))
      (Outcomes.prPred pr CmpOp.ge (SExpr.lit 0)) := by
  show (SExpr.evalF de fuel c (SExpr.lit 0)).re
      ≤ (eventProb de fuel c dim (pureOf dim (fun _ => false)) pr).re
  rw [eventProb_zeros_eq_zero de fuel c dim pr hRecordBandFitsRegister
    hEventRejectsAllZeroRecord]
  simp [SExpr.evalF]

/-- ★ …and at the artifact's own `1/8` it does not.  ONE state, ONE predicate, TWO bounds, opposite
verdicts — which is what makes `hBoundIsPositive` load-bearing rather than decorative. -/
theorem the_one_eighth_bound_is_not_satisfied_by_the_trivial_output
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (pr : SProp')
    (hRecordBandFitsRegister : ∀ j, j < eventWidth de fuel c pr → c.recBase + j < dim)
    (hEventRejectsAllZeroRecord : ¬ SProp'.holds de fuel
      { c with regs := fun _ => false } pr) :
    ¬ outcomesHolds de fuel c dim (pureOf dim (fun _ => false))
      (Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))) := by
  intro h
  have hle : (SExpr.evalF de fuel c ((SExpr.lit 1).div (SExpr.lit 8))).re
      ≤ (eventProb de fuel c dim (pureOf dim (fun _ => false)) pr).re := h
  rw [eventProb_zeros_eq_zero de fuel c dim pr hRecordBandFitsRegister
    hEventRejectsAllZeroRecord, evalF_one_eighth, Complex.zero_re] at hle
  norm_num at hle

/-! ## §7.  VERIFICATION GATES. -/

#verify_clean FormalRV.QParamSpec.BasisBandProj.bandProj_mul_f_to_vec
#verify_clean FormalRV.Audit.TrivialFails.bandReadsProb_zeros_eq_zero
#verify_clean FormalRV.Audit.TrivialFails.eventProb_zeros_eq_zero
#verify_clean FormalRV.Audit.TrivialFails.trivial_program_fails_a_positive_outcomes_bound
#verify_clean FormalRV.Audit.TrivialFails.g25_outcomes_carries_the_conjunct_and_the_bound
#verify_clean FormalRV.Audit.TrivialFails.g25_outcomes_is_g25Pred
#verify_clean FormalRV.Audit.TrivialFails.g25_cBands_are_mx_and_my
#verify_clean FormalRV.Audit.TrivialFails.g25_requires_ends_with_the_wire_layout_clauses
#verify_clean FormalRV.Audit.TrivialFails.blockCtx_var_value_is_a_nat
#verify_clean FormalRV.Audit.TrivialFails.blockCtx_recBase_of_qWidth_var
#verify_clean FormalRV.Audit.TrivialFails.bandWidth_le
#verify_clean FormalRV.Audit.TrivialFails.strided_q_wire_lt_hi
#verify_clean FormalRV.Audit.TrivialFails.g25_layout_bounds
#verify_clean FormalRV.Audit.TrivialFails.g25_ensures_wires_fit_the_register
#verify_clean FormalRV.Audit.TrivialFails.g25_eventWidth_le_the_larger_band_extent
#verify_clean FormalRV.Audit.TrivialFails.g25_record_band_fits_the_register
#verify_clean FormalRV.Audit.TrivialFails.trivial_program_fails_the_gidney2025_obligation
#verify_clean FormalRV.Audit.TrivialFails.the_outcomes_column_is_what_separates_skip_from_the_paper
#verify_clean FormalRV.Audit.TrivialFails.g25_resource_is_fully_meant
#verify_clean FormalRV.Audit.TrivialFails.a_zero_bound_is_satisfied_by_the_trivial_output
#verify_clean FormalRV.Audit.TrivialFails.the_one_eighth_bound_is_not_satisfied_by_the_trivial_output


end FormalRV.Audit.TrivialFails
