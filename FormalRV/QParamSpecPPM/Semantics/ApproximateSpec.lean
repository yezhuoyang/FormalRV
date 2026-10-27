import FormalRV.QParamSpec.QParam.QParamCompose
import FormalRV.QParamSpecPPM.Semantics.KetStabTransport
import FormalRV.QParamSpecPPM.Semantics.Approximation
import FormalRV.QParamSpecPPM.Surface.ErrorInputs
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Approximate quantum postconditions from the parsed PPM specification

An `ensures` assertion retains the source's quantum meaning and supplies its approximation bound
through `Assertion.err`. Bounds are evaluated by the existing complex-valued specification
interpreter, checked to be real and nonnegative, and scaled by the input density's operator norm.
The context is an explicit argument; this module does not supply missing arrays with zero.

An approximate output is close to an exact output satisfying the existing writer or general-ket
postcondition. The transfer theorem chooses the actual source output as that witness and reuses
the source's `specTriple`. It does not assume the desired compiled postcondition. All specification
binders are retained. Probability, classical-register, resource, and lowering-success obligations
remain separate: none is implied or certified by this quantum postcondition alone.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateSpec

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Array names occurring directly in an error expression, including its indices and bounds.
This total syntax walk is an input-presence check, not another expression evaluator. It is
retained for direct-array diagnostics; the full input guard separately refuses function calls. -/
def errorArrayNames : SExpr → List String
  | .var _ | .lit _ | .pi | .iota => []
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a
  | .isqrt a | .ilog2 a | .floorE a => errorArrayNames a
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b
  | .pow a b | .shr a b | .max a b | .min a b | .xor a b | .omega a b =>
      errorArrayNames a ++ errorArrayNames b
  | .sum _ bound body | .prod _ bound body => errorArrayNames bound ++ errorArrayNames body
  | .idx name i => name :: errorArrayNames i
  | .amp _ i => errorArrayNames i
  | .app _ args => args.flatMap errorArrayNames
  | .appFun _ args x => args.flatMap errorArrayNames ++ errorArrayNames x
  | .bandRead _ lo hi step => errorArrayNames lo ++ errorArrayNames hi ++ errorArrayNames step
  | .iteCmp _ l r a b =>
      errorArrayNames l ++ errorArrayNames r ++ errorArrayNames a ++ errorArrayNames b

/-- Every array directly mentioned by the parsed bound has an explicit binding in the context.
An absent bound mentions no arrays. Array functions are total, as in the existing `Ctx`. -/
def errorArraysBound (c : Ctx) (post : Assertion) : Prop :=
  match post.err with
  | none => True
  | some e => ∀ name ∈ errorArrayNames e, ∃ values, (name, values) ∈ c.arrs

/-- The real part of the parsed error bound. Absence means an exact, zero-error claim. -/
noncomputable def errorValue (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion) : ℝ :=
  match post.err with
  | none => 0
  | some e => (SExpr.evalF de fuel c e).re

/-- Every scalar, array, and amplitude input to the bound is explicitly supplied. Function
calls are refused until a separate definition-resolution and fuel-coverage proof is available. -/
def errorInputsSupplied (c : Ctx) (post : Assertion) : Prop :=
  match post.err with
  | none => True
  | some e => ErrorInputs.Supplied c e

/-- The parsed bound is meaningful: its arrays are supplied, its imaginary part is zero, and
its real part is nonnegative. The input checker also refuses unresolved function calls and
missing scalar inputs. A missing bound is the well-formed exact case. -/
noncomputable def errorWellFormed (de : DefEnv) (fuel : Nat) (c : Ctx)
    (post : Assertion) : Prop :=
  errorArraysBound c post ∧
    (errorInputsSupplied c post ∧ match post.err with
    | none => True
    | some e => (SExpr.evalF de fuel c e).im = 0) ∧
    0 ≤ errorValue de fuel c post

/-- The exact quantum postcondition already used by `specTriple`. Error bounds and classical
conjuncts are intentionally not quantum predicates; the latter have their own specification
column. -/
noncomputable def assertionHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρ : DensityMat dim) : Prop :=
  match Assertion.asWriter post with
  | some w => satisfiesWriter de fuel c dim w ρ
  | none => satisfiesKetStab de fuel c dim post.ket ρ

/-- Density prepared by the existing parsed `assumes` assertion. -/
noncomputable def inputDensity (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pre : Assertion) : DensityMat dim :=
  Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ

/-- Proximity to an exact output satisfying the parsed quantum postcondition. Scaling by the
input norm keeps the bound honest for the specification language's unnormalized amplitudes. -/
noncomputable def approxAssertionHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout : DensityMat dim) : Prop :=
  errorWellFormed de fuel c post ∧
    ∃ ρexact : DensityMat dim,
      assertionHolds de fuel c dim post ρexact ∧
      ‖ρout - ρexact‖ ≤ errorValue de fuel c post * ‖ρin‖

/-- The approximate quantum column, under the same binders as `specTriple`. As with that exact
column, the full specification obligation separately guards this column by `SpecBlock.pre`. -/
noncomputable def approxSpecTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun c' ↦
    match b.assumes, b.ensures with
    | some pre, some post =>
        let ρin := inputDensity de fuel c' dim pre
        approxAssertionHolds de fuel c' dim post ρin (c_eval C ρin)
    | _, _ => False)

/-- Source and target retain the same semantic clauses. Only approximation annotations and
resource columns may differ. Equality of classical and outcome clauses is preservation of their
textual meaning, not a proof that those separate obligations hold for the compiled program. -/
structure SameClauses (source target : SpecBlock) : Prop where
  binders : source.binders = target.binders
  requires : source.requires = target.requires
  assumes : source.assumes = target.assumes
  postKet : source.ensures.map Assertion.ket = target.ensures.map Assertion.ket
  postCreg : source.ensures.map Assertion.creg = target.ensures.map Assertion.creg
  outcomes : source.outcomes = target.outcomes

/-- Changing approximation annotations leaves the source's exact quantum predicate unchanged. -/
theorem assertionHolds_congr_ket (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    {a b : Assertion} (h : a.ket = b.ket) (ρ : DensityMat dim) :
    assertionHolds de fuel c dim a ρ ↔ assertionHolds de fuel c dim b ρ := by
  unfold assertionHolds Assertion.asWriter
  rw [h]

/-- Reuse the source's exact quantum column for the same parsed postcondition, even when the
target assertion additionally carries an approximation annotation. -/
theorem specTriple_of_sameClauses {source target : SpecBlock}
    (h : SameClauses source target) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hsource : specTriple source de fuel c dim C) :
    specTriple target de fuel c dim C := by
  unfold specTriple at hsource ⊢
  rw [h.binders] at hsource
  refine underBinders_mp1 de fuel target.binders c _ _ ?_ hsource
  intro c' hs
  rw [h.assumes] at hs
  cases ha : target.assumes with
  | none => simp only [ha] at hs
  | some pre =>
      cases he : source.ensures with
      | none => simp only [ha, he] at hs
      | some postS =>
          cases ht : target.ensures with
          | none => simpa [he, ht] using h.postKet
          | some postT =>
              have hk : postS.ket = postT.ket := by simpa [he, ht] using h.postKet
              simp only [ha, he] at hs
              exact (assertionHolds_congr_ket de fuel c' dim hk _).mp hs

/-- Preserve the precondition along with the clauses. -/
theorem pre_of_sameClauses {source target : SpecBlock} (h : SameClauses source target)
    (de : DefEnv) (fuel : Nat) (c : Ctx) :
    source.pre de fuel c ↔ target.pre de fuel c := by
  unfold SpecBlock.pre
  rw [h.binders, h.requires]

/-- A local error estimate around an actual exact output establishes the approximate assertion. -/
theorem approxAssertionHolds_of_error (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout ρsource : DensityMat dim)
    (hwf : errorWellFormed de fuel c post)
    (hsource : assertionHolds de fuel c dim post ρsource)
    (herror : ‖ρout - ρsource‖ ≤ errorValue de fuel c post * ‖ρin‖) :
    approxAssertionHolds de fuel c dim post ρin ρout :=
  ⟨hwf, ρsource, hsource, herror⟩

/-- A zero budget recovers exactly the existing quantum predicate. No normalization or positivity
of the input is needed: a zero norm difference is equality for every matrix. -/
theorem approxAssertionHolds_zero_iff (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout : DensityMat dim)
    (hzero : errorValue de fuel c post = 0) :
    approxAssertionHolds de fuel c dim post ρin ρout ↔
      errorWellFormed de fuel c post ∧ assertionHolds de fuel c dim post ρout := by
  constructor
  · rintro ⟨hwf, σ, hσ, hdist⟩
    have hz : ‖ρout - σ‖ = 0 := le_antisymm (by simpa [hzero] using hdist) (norm_nonneg _)
    have heq : ρout = σ := sub_eq_zero.mp (norm_eq_zero.mp hz)
    exact ⟨hwf, heq.symm ▸ hσ⟩
  · rintro ⟨hwf, hpost⟩
    exact ⟨hwf, ρout, hpost, by simp [hzero]⟩

/-- Omitting `within` states exactness; it cannot silently become a positive tolerance. -/
theorem approxAssertionHolds_no_error_iff (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout : DensityMat dim) (h : post.err = none) :
    approxAssertionHolds de fuel c dim post ρin ρout ↔ assertionHolds de fuel c dim post ρout := by
  have hv : errorValue de fuel c post = 0 := by simp [errorValue, h]
  have hwf : errorWellFormed de fuel c post := by
    simp [errorWellFormed, errorArraysBound, errorInputsSupplied, errorValue, h]
  rw [approxAssertionHolds_zero_iff de fuel c dim post ρin ρout hv]
  simp only [hwf, true_and]

/-- Per-binder comparison of the compiled channel with the actual source channel, read at the
parsed input state and against the target's own bound. It includes successful error
interpretation. -/
noncomputable def sourceError (target : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (compiled source : BaseCom dim) : Prop :=
  underBinders de fuel target.binders c (fun c' ↦
    match target.assumes, target.ensures with
    | some pre, some post =>
        let ρin := inputDensity de fuel c' dim pre
        errorWellFormed de fuel c' post ∧
          ‖c_eval compiled ρin - c_eval source ρin‖ ≤ errorValue de fuel c' post * ‖ρin‖
    | _, _ => False)

/-- Transfer a proved source quantum specification through a quantitative compilation estimate.
The exact witness is the source command's actual output; the target state is not assumed. -/
theorem approxSpecTriple_of_source_error {source target : SpecBlock}
    (hclauses : SameClauses source target) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (Cp Cs : BaseCom dim)
    (hsource : specTriple source de fuel c dim Cs)
    (herror : sourceError target de fuel c dim Cp Cs) :
    approxSpecTriple target de fuel c dim Cp := by
  have hs := specTriple_of_sameClauses hclauses de fuel c dim Cs hsource
  unfold specTriple at hs
  unfold approxSpecTriple sourceError at *
  refine underBinders_mp2 de fuel target.binders c _ _ _ ?_ hs herror
  intro c' hpost hbound
  cases ha : target.assumes with
  | none => simp only [ha] at hpost
  | some pre =>
      cases he : target.ensures with
      | none => simp only [ha, he] at hpost
      | some post =>
          simp only [ha, he] at hpost hbound ⊢
          exact approxAssertionHolds_of_error de fuel c' dim post _ _ _ hbound.1 hpost hbound.2

/-- The same transfer under the source's parsed precondition. Target preconditions are identical
by `SameClauses`; the theorem does not establish their satisfiability or any other spec column. -/
theorem approxSpecTriple_of_source_error_under_pre {source target : SpecBlock}
    (hclauses : SameClauses source target) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (Cp Cs : BaseCom dim)
    (hsource : source.pre de fuel c → specTriple source de fuel c dim Cs)
    (herror : source.pre de fuel c → sourceError target de fuel c dim Cp Cs) :
    target.pre de fuel c → approxSpecTriple target de fuel c dim Cp := by
  intro htarget
  have hp := (pre_of_sameClauses hclauses de fuel c).mpr htarget
  exact approxSpecTriple_of_source_error hclauses de fuel c dim Cp Cs (hsource hp) (herror hp)

/-- A junk map is invisible to the existing assertion: writer locality uses the established
projector relation, and a general ket uses equality after forgetting its unnamed wires. -/
noncomputable def junkInvisible (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (J : DensityMat dim → DensityMat dim) (ρ : DensityMat dim) : Prop :=
  match Assertion.asWriter post with
  | some w => Junk.ResourceLocal (Writer.proj de fuel c dim w) J
  | none =>
      forgetRest dim (restWires dim (Ket.wires de fuel c post.ket)) (J ρ) =
        forgetRest dim (restWires dim (Ket.wires de fuel c post.ket)) ρ

/-- Reuse the existing writer-locality and ket-forgetting transport lemmas. -/
theorem assertionHolds_of_invisible_junk (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (J : DensityMat dim → DensityMat dim) (ρ : DensityMat dim)
    (hpost : assertionHolds de fuel c dim post ρ)
    (hJ : junkInvisible de fuel c dim post J ρ) :
    assertionHolds de fuel c dim post (J ρ) := by
  unfold assertionHolds at hpost ⊢
  unfold junkInvisible at hJ
  cases hw : Assertion.asWriter post with
  | some w =>
      simp only [hw] at hpost hJ ⊢
      exact Junk.satisfiesWriter_junk de fuel c dim w J hJ ρ hpost
  | none =>
      simp only [hw] at hpost hJ ⊢
      exact KetStabTransport.satisfiesKetStab_of_forgetRest_eq
        de fuel c dim post.ket ρ (J ρ) hpost hJ

/-- A quantitative capsule may compare the compiled output with the actual source output plus
its explicitly supplied resource junk. The junk's invisibility is a separate, meaningful premise. -/
noncomputable def sourceJunkError (target : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (compiled source : BaseCom dim)
    (J : Ctx → DensityMat dim → DensityMat dim) : Prop :=
  underBinders de fuel target.binders c (fun c' ↦
    match target.assumes, target.ensures with
    | some pre, some post =>
        let ρin := inputDensity de fuel c' dim pre
        errorWellFormed de fuel c' post ∧
          junkInvisible de fuel c' dim post (J c') (c_eval source ρin) ∧
          ‖c_eval compiled ρin - J c' (c_eval source ρin)‖ ≤
            errorValue de fuel c' post * ‖ρin‖
    | _, _ => False)

/-- Approximate transfer around a source-plus-junk capsule, retaining all source binders and
using the existing exact source proof. The source postcondition is never reproved for the target. -/
theorem approxSpecTriple_of_source_junk_error {source target : SpecBlock}
    (hclauses : SameClauses source target) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (Cp Cs : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (hsource : specTriple source de fuel c dim Cs)
    (herror : sourceJunkError target de fuel c dim Cp Cs J) :
    approxSpecTriple target de fuel c dim Cp := by
  have hs := specTriple_of_sameClauses hclauses de fuel c dim Cs hsource
  unfold specTriple at hs
  unfold approxSpecTriple sourceJunkError at *
  refine underBinders_mp2 de fuel target.binders c _ _ _ ?_ hs herror
  intro c' hpost hbound
  cases ha : target.assumes with
  | none => simp only [ha] at hpost
  | some pre =>
      cases he : target.ensures with
      | none => simp only [ha, he] at hpost
      | some post =>
          simp only [ha, he] at hpost hbound ⊢
          exact approxAssertionHolds_of_error de fuel c' dim post _ _ _ hbound.1
            (assertionHolds_of_invisible_junk de fuel c' dim post (J c') _ hpost hbound.2.1)
            hbound.2.2

/-- Bridge from an existing clean-wire capsule. All obligations occur under the block's binders:
the input must be clean, the existing lowering theorem must apply, the junk must be invisible,
and the target's parsed error must be well formed. Exact capsules fit every nonnegative budget. -/
theorem approxSpecTriple_of_clean_lowering {source target : SpecBlock}
    (hclauses : SameClauses source target) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (Cp Cs : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (W : Ctx → List Nat) (hsource : specTriple source de fuel c dim Cs)
    (hside : underBinders de fuel target.binders c (fun c' ↦
      match target.assumes, target.ensures with
      | some pre, some post =>
          let ρin := inputDensity de fuel c' dim pre
          errorWellFormed de fuel c' post ∧
            Junk.CleanOn dim (W c') ρin ∧
            Junk.LowersUpToJunkOn (W c') Cp Cs (J c') ∧
            junkInvisible de fuel c' dim post (J c') (c_eval Cs ρin)
      | _, _ => False)) :
    approxSpecTriple target de fuel c dim Cp := by
  apply approxSpecTriple_of_source_junk_error hclauses de fuel c dim Cp Cs J hsource
  unfold sourceJunkError
  refine underBinders_mp1 de fuel target.binders c _ _ ?_ hside
  intro c' hlocal
  cases ha : target.assumes with
  | none => simp only [ha] at hlocal
  | some pre =>
      cases he : target.ensures with
      | none => simp only [ha, he] at hlocal
      | some post =>
          simp only [ha, he] at hlocal ⊢
          refine ⟨hlocal.1, hlocal.2.2.2, ?_⟩
          rw [hlocal.2.2.1 _ hlocal.2.1, sub_self, norm_zero]
          exact mul_nonneg hlocal.1.2.2 (norm_nonneg _)

/-- All local approximation premises, under the target's actual parsed binders. -/
noncomputable def approxLoweringConditions (target : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (Cp Cs : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (W : Ctx → List Nat) (ε : Ctx → ℝ) : Prop :=
    underBinders de fuel target.binders c (fun c' ↦
      match target.assumes, target.ensures with
      | some pre, some post =>
          let ρin := inputDensity de fuel c' dim pre
          errorWellFormed de fuel c' post ∧
            Junk.CleanOn dim (W c') ρin ∧
            Junk.ApproxLowersUpToJunkOn (W c') Cp Cs (J c') (ε c') ∧
            junkInvisible de fuel c' dim post (J c') (c_eval Cs ρin) ∧
            ε c' ≤ errorValue de fuel c' post
      | _, _ => False)

/-- Approximate clean-wire capsules use the same source-proof transfer as exact capsules.
Their accumulated channel error must fit the bound actually parsed from the target assertion.
Neither cleanliness nor invisibility of resource junk is inferred from a numeric estimate. -/
theorem approxSpecTriple_of_approx_clean_lowering {source target : SpecBlock}
    (hclauses : SameClauses source target) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (Cp Cs : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (W : Ctx → List Nat) (ε : Ctx → ℝ)
    (hsource : specTriple source de fuel c dim Cs)
    (hside : approxLoweringConditions target de fuel c dim Cp Cs J W ε) :
    approxSpecTriple target de fuel c dim Cp := by
  apply approxSpecTriple_of_source_junk_error hclauses de fuel c dim Cp Cs J hsource
  unfold sourceJunkError
  unfold approxLoweringConditions at hside
  refine underBinders_mp1 de fuel target.binders c _ _ ?_ hside
  intro c' hlocal
  cases ha : target.assumes with
  | none => simp only [ha] at hlocal
  | some pre =>
      cases he : target.ensures with
      | none => simp only [ha, he] at hlocal
      | some post =>
          simp only [ha, he] at hlocal ⊢
          refine ⟨hlocal.1, hlocal.2.2.2.1, ?_⟩
          exact le_trans (hlocal.2.2.1 _ hlocal.2.1)
            (mul_le_mul_of_nonneg_right hlocal.2.2.2.2 (norm_nonneg _))

/-- Existing exact rows with no error annotation have precisely the new zero-error quantum
meaning, for every parsed binder, with no extra source or target-state hypothesis. -/
theorem approxSpecTriple_no_error_iff (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim)
    (hno : ∀ post, b.ensures = some post → post.err = none) :
    approxSpecTriple b de fuel c dim C ↔ specTriple b de fuel c dim C := by
  unfold approxSpecTriple specTriple
  constructor
  all_goals
    intro h
    refine underBinders_mp1 de fuel b.binders c _ _ ?_ h
    intro c' hp
    cases ha : b.assumes with
    | none => simp only [ha] at hp
    | some pre =>
        cases he : b.ensures with
        | none => simp only [ha, he] at hp
        | some post =>
            simp only [ha, he] at hp ⊢
            first
            | exact (approxAssertionHolds_no_error_iff de fuel c' dim post _ _ (hno post he)).mp hp
            | exact (approxAssertionHolds_no_error_iff de fuel c' dim post _ _ (hno post he)).mpr hp

/-- An unbound error-array occurrence is rejected before its default-zero evaluator result can
be mistaken for a proof of exactness. -/
theorem unbound_array_rejects {de : DefEnv} {fuel : Nat} {c : Ctx} {post : Assertion}
    {e : SExpr} {name : String} (he : post.err = some e) (hn : name ∈ errorArrayNames e)
    (hmissing : ∀ values, (name, values) ∉ c.arrs) : ¬ errorWellFormed de fuel c post := by
  rintro ⟨hbound, _, _⟩
  rw [errorArraysBound, he] at hbound
  obtain ⟨values, hv⟩ := hbound name hn
  exact hmissing values hv

/-- Control: an explicit `synthEps[k]` with an empty array environment cannot certify a bound. -/
theorem empty_arrays_reject_synthEps (de : DefEnv) (fuel : Nat) (c : Ctx)
    (post : Assertion) (k : SExpr) (he : post.err = some (.idx "synthEps" k))
    (hc : c.arrs = []) : ¬ errorWellFormed de fuel c post := by
  apply unbound_array_rejects (name := "synthEps") he (by simp [errorArrayNames])
  intro values
  simp [hc]

/-- A nonreal bound is not accepted by discarding its imaginary part. -/
theorem nonreal_error_rejects (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (e : SExpr) (he : post.err = some e) (him : (SExpr.evalF de fuel c e).im ≠ 0) :
    ¬ errorWellFormed de fuel c post := by
  intro hwf
  exact him (by simpa [he] using hwf.2.1.2)

/-- A negative real bound cannot be used as an approximation tolerance. -/
theorem negative_error_rejects (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (hneg : errorValue de fuel c post < 0) : ¬ errorWellFormed de fuel c post := by
  intro hwf
  exact (not_le_of_gt hneg) hwf.2.2

/-- Control for real-valued interpretation: the parsed `1 / 2` is one half, not natural-number
division rounded down to zero, independently of the context or definition fuel. -/
theorem half_error_value (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (he : post.err = some (.div (.lit 1) (.lit 2))) :
    errorValue de fuel c post = (1 / 2 : ℝ) ∧ errorWellFormed de fuel c post := by
  norm_num [errorValue, errorWellFormed, errorArraysBound, errorArrayNames,
    errorInputsSupplied, he, SExpr.evalF]

/-- Missing scalar inputs cannot be accepted through the evaluator's default zero. -/
theorem unbound_scalar_rejects (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (name : String) (he : post.err = some (.var name))
    (hmissing : name ∉ c.vars.map Prod.fst) : ¬ errorWellFormed de fuel c post := by
  intro hwf
  have hs : ErrorInputs.Supplied c (.var name) := by
    simpa [errorInputsSupplied, he] using hwf.2.1.1
  exact hmissing ((ErrorInputs.supplied_var c name).mp hs)

/-- A function call is refused until its resolution and evaluation fuel have been certified.
In particular, missing definitions and the fuel-zero default cannot certify an exact bound. -/
theorem function_error_rejects (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (name : String) (args : List SExpr) (he : post.err = some (.app name args)) :
    ¬ errorWellFormed de fuel c post := by
  intro hwf
  have hs : ErrorInputs.Supplied c (.app name args) := by
    simpa [errorInputsSupplied, he] using hwf.2.1.1
  exact ErrorInputs.function_rejected c name args hs

#print axioms approxSpecTriple_of_source_error
#print axioms approxSpecTriple_of_source_error_under_pre
#print axioms approxAssertionHolds_zero_iff
#print axioms empty_arrays_reject_synthEps
#print axioms approxSpecTriple_of_source_junk_error
#print axioms approxSpecTriple_of_clean_lowering
#print axioms approxSpecTriple_of_approx_clean_lowering
#print axioms approxSpecTriple_no_error_iff
#print axioms half_error_value
#print axioms unbound_scalar_rejects
#print axioms function_error_rejects

end FormalRV.QParamSpecPPM.ApproximateSpec
