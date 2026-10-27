import FormalRV.QParamSpec.Basis.BandProjBasis
import FormalRV.Audit.Semantic.Shared.Composition.SemanticEnforcement
import FormalRV.Audit.Semantic.Shared.Composition.ShorSucceedsWithBoundedProbability
import FormalRV.QParamSpec.ProgramSatisfiesItsSpec
import FormalRV.Verifier.ProofGate

/-!
# The all-zero output fails a positive outcomes bound

On the all-`|0⟩` state a band reads `0` with probability one (`bandReadsProb_zeros_eq_zero`), so an
event that excludes the all-zero record has probability `0` (`eventProb_zeros_eq_zero`), and a program
that leaves its register clear fails any `outcomes` row with a positive bound on such an event
(`trivial_program_fails_a_positive_outcomes_bound`). The bound is the hinge: the same state meets a zero
bound (`a_zero_bound_is_satisfied_by_the_trivial_output`) and misses `1/8`
(`the_one_eighth_bound_is_not_satisfied_by_the_trivial_output`). Gidney2025's instance is
`Gidney2025/Semantic/Readout/Outcomes/TrivialCircuitFailsTheOutcomesColumn`.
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
open FormalRV.Audit.SemanticEnforcement (setAt_false_fold)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability
  (zeros_record_fails_the_event evalF_one_eighth)

/-! ## §1.  A band projector on a basis state — now on the rail.

`bandProj` folds one `BaseUCom.proj` per band wire.  Against `f_to_vec dim f` each factor either
acts as the identity (its bit agrees with `f`) or annihilates (it disagrees) — so the fold is the
identity exactly when every cell agrees, and `0` otherwise.  There is no third case.

`projFold_mul_f_to_vec` and `bandProj_mul_f_to_vec` USED TO BE DECLARED HERE.  Nothing in
either mentions a program, a lane or an artifact — they are facts about `bandProj` and
`f_to_vec`, i.e. about the layer that DEFINES those.  Keeping them here made them unreachable
from any `Semantic/` module, because this file sits ABOVE the lane aggregators
(`→ Audit.SemanticEnforcement → Audit.GidneyEkera2021.SemanticProof`), so importing it from one
is a BUILD CYCLE — which `GidneyEkera2021/Semantic/UnlookPhaseup.lean` hit head-on.

They now live, unchanged, in `FormalRV/QParamSpec/Basis/BandProjBasis.lean`
(`FormalRV.QParamSpec.BasisBandProj`), which is the ONE copy: this file and `UnlookPhaseup` both
read it from there.  A second copy would be a second proof path for the same fact. -/

open FormalRV.QParamSpec.BasisBandProj (projFold_mul_f_to_vec bandProj_mul_f_to_vec)

/-! ## §2.  The Born read of the all-zero state. -/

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

/-! ## §3.  `eventProb = 0` when the predicate excludes the all-zero record.

`eventProb` sums the band's Born weight over every record value the predicate accepts.  Against the
all-`|0⟩` state exactly one value carries weight — `v = 0` — and that is the one value the repaired
`outcomes` predicate rejects.  So the sum is empty of mass: every term is `0`, for one of two
DIFFERENT reasons, and neither reason covers the other. -/

/-! **`eventWidth` USED TO BE DECLARED HERE, AND THAT IS WHY IT COULD DRIFT.**  It was a local
`abbrev` restating `eventProb`'s window width — so a repair to `eventProb` left this copy behind
and the two silently disagreed.  It now lives WITH the definition it describes, in
`QParamSpec/QParamMeaning.lean` (`Meaning.eventWidth`), which this file already opens; there is one
copy and it cannot fall out of step.  It is also no longer the band WIDTH: since 2026-09-04 the
window is the maximum band EXTENT, so that a band written at a nonzero offset is inside it. -/

open Classical in
/-- **A CIRCUIT THAT OUTPUTS ZEROS GIVES THE EVENT PROBABILITY ZERO.** -/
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

/-! ## §3b.  Every parameter at a `blockCtx` is a natural number — so a bare parameter
    (the record base `top`) is not an assumption.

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

/-- …hence a bare parameter (the record base `top` of §3f) needs no hypothesis to be a natural. -/
theorem evalF_var_is_a_nat (b : SpecBlock) (de : DefEnv) (fuel dim : Nat)
    (env : VarEnv) (s : String) :
    ∃ n : Nat, SExpr.evalF de fuel (blockCtx b de fuel dim env) (SExpr.var s)
      = ((n : Nat) : ℂ) := by
  simpa [SExpr.evalF] using blockCtx_var_value_is_a_nat b de fuel dim env s

/-- And the same at a ctx whose `regs` have been overwritten: `lookupVar` reads `vars` only, so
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

/-! ## §4.  The generic theorem.

EVERY HYPOTHESIS IS READ OFF THE PARSED BLOCK, and §5 discharges each of them at
`Gidney2025.prog` — three by `rfl` against the artifact, one from the block's own wire bound, one
from `zeros_record_fails_the_event`, one from `evalF_one_eighth`.  Nothing is a new column and
nothing is assumed about the program beyond its being `Circ.skip`. -/

/-- The trivial program elaborates to itself, at EVERY fuel.  `QParam.elab_skip` is the shipped
form and covers `f + 1` only; `specSat` quantifies over an arbitrary `efuel`, which includes the
fuel floor, so the zero case has to be taken too. -/
private theorem elabAt_skip (genv : GadgetEnv) (aenv : ArrEnv) (efuel : Nat) (env : VarEnv) :
    elabAt genv aenv efuel env Circ.skip = Circ.skip := by
  cases efuel <;> rfl

open Classical in
/-- **A BLOCK WHOSE `outcomes` BOUND IS POSITIVE AND WHOSE EVENT REJECTS THE ALL-ZERO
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
    -- NEW 2026-08-31: `specOutcomesOf` now GUARDS its column on `b.requires.guard` (the
    --   requires' ANTECEDENT).  The column is an implication, so a consumer must supply the
    --   antecedent.  For a block whose `requires` is not an implication this is `.tt`
    --   (`SProp'.guard_of_not_imp`) and §5 discharges it by `trivial` — no artifact changed.
    (hGuardHolds : SProp'.holds de fuel (blockCtx b de fuel dim env) b.requires.guard) :
    ¬ specSat b de fuel genv aenv Circ.skip efuel := by
  intro hsat
  -- EIGHT components since 2026-08-30: `specSat` gained a `specCregOf` conjunct AFTER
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

/-! ## Band bounds from layout clauses -/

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

/-- `dim` is the head of `blockCtx`'s `vars`, so it reads back as itself. -/
theorem blockCtx_dim_value (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (env : VarEnv) :
    SExpr.evalF de fuel (blockCtx b de fuel dim env) (SExpr.var "dim") = ((dim : Nat) : ℂ) := by
  simp [SExpr.evalF, Ctx.lookupVar, blockCtx]

/-! ### §6b.  The control — and it discriminates.

House rule: ship the witness where the two readings disagree.  §4's `hBoundIsPositive` is exactly
that hinge.  Against the SAME all-zero output state and the SAME predicate, a bound of `0` is
SATISFIED and a bound of `1/8` is REFUTED.  So the theorem is not true for a structural reason
about `Circ.skip` — it is true because the artifact declares a POSITIVE bound, and it would go away
if anyone weakened that line to `≥ 0`. -/

open Classical in
/-- At bound `0` the very same `outcomes` line passes: `Pr[…] ≥ 0` holds of every state,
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

/-- …and at the artifact's own `1/8` it does not.  ONE state, ONE predicate, TWO bounds, opposite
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

#verify_clean FormalRV.QParamSpec.BasisBandProj.bandProj_mul_f_to_vec
#verify_clean FormalRV.Audit.TrivialFails.bandReadsProb_zeros_eq_zero
#verify_clean FormalRV.Audit.TrivialFails.eventProb_zeros_eq_zero
#verify_clean FormalRV.Audit.TrivialFails.trivial_program_fails_a_positive_outcomes_bound
#verify_clean FormalRV.Audit.TrivialFails.blockCtx_var_value_is_a_nat
#verify_clean FormalRV.Audit.TrivialFails.blockCtx_recBase_of_qWidth_var
#verify_clean FormalRV.Audit.TrivialFails.bandWidth_le
#verify_clean FormalRV.Audit.TrivialFails.strided_q_wire_lt_hi
#verify_clean FormalRV.Audit.TrivialFails.a_zero_bound_is_satisfied_by_the_trivial_output
#verify_clean FormalRV.Audit.TrivialFails.the_one_eighth_bound_is_not_satisfied_by_the_trivial_output

end FormalRV.Audit.TrivialFails
