import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation

/-!
# `QuarterRotPin` — THE LEAF `mzIntoComC` IS NOT THE IDENTITY ON A DIRTY RECORD

`quarterRotZ_encapsulates` (in `QuarterRotEncapsulation.lean`) proves

  `EncapsulatesGateOn [M, rr, r0, r1] (quarterRotZComC dim Q A M rr r0 r1) (Rz (π/2) Q) qrJunk`

— i.e. `c_eval Cp ρ = J (c_eval Cs ρ)` **only for inputs `ρ` that are `CleanOn` the ancilla and
record wires**.  This file is its leaf-level companion: it proves, as a theorem, that the FIRST
LEAF of the gadget, `mzIntoComC dim A rr`, is NOT the identity channel on every input
(`¬ (∀ ρ, c_eval (mzIntoComC dim A rr) ρ = ρ)`).  ⚠ That is the whole of what is proved here.
The UNCONDITIONAL encapsulation of `quarterRotZComC` is NOT refuted as a theorem in this file
(see below); that the `CleanOn` hypothesis of `quarterRotZ_encapsulates` cannot be dropped is an
INFORMAL inference from the leaf statement, not a theorem here.

The precondition enters at the very first leaf of the gadget, `mzIntoComC dim A rr`
(`measure A → rr ; if rr then X A`), which the encapsulation proof uses as the identity channel
on inputs that are clean on `rr`.  On an input that is DIRTY on `rr` (`rr = |1⟩`) and clean on
`A` it is NOT the identity: it flips `A` (`mzInto_flips_A_on_dirty_rr`).  We refute at that leaf:

* `mzInto_not_identity_on_dirty` — `¬ (∀ ρ : DensityMat 2, c_eval (mzIntoComC 2 0 1) ρ = ρ)`
  (the required deliverable, `dim = 2`, wires `A = 0`, `rr = 1`);
* `mzInto_not_identity_on_dirty_general` — the same at every `dim` and every pair `A ≠ rr`.

The witness is the basis state `|A = 0, rr = 1⟩` as `v * vᴴ` for `v = f_to_vec dim (· == rr)`.
The inequality is shown at the SUPPORT level, not by matrix entries: the input is supported at
`A = false`, the output at `A = true` (`suppAt_conjBy_flip_ft`), and a state supported on both
branches of one wire is `0` (`suppAt_both_branches_zero`) — while `v * vᴴ` has a `1` on its
diagonal (`f_to_vec_outer_ne_zero`).

**Lifting to `quarterRotZComC` is NOT done here** (item (2) of the handoff): on a dirty `rr`
both sides of the encapsulation run the SAME `mzIntoComC ⨾ prepYComC` on `A` (the junk channel
`qrJunk` starts with it too), so the two sides differ only in the *phase* applied to `Q`
(`S` vs `S†`), which is invisible on every single-wire marginal and needs the four branch
lemmas re-proved for the wrong `prepY` eigenstate, or the 64×64 computation.  Neither is cheap;
the leaf refutation above is where the precondition actually breaks.

⚠ The artifact pin of `quarterRotZComC` against the current `.qppm` artifact is done per-trip in
`FormalRV/Examples/Primer/NparHPin.lean` — it is NOT duplicated here.
-/

namespace FormalRV.QParamPPM.QuarterRotPin

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.Junk
open Matrix

/-! ## §1 SUPPORT FACTS -/

/-- A state supported on BOTH branches of one wire is zero. -/
theorem suppAt_both_branches_zero {dim k : Nat} {σ : DensityMat dim}
    (hf : SuppAt dim k false σ) (ht : SuppAt dim k true σ) : σ = 0 := by
  have h := suppAt_kill_ft hf
  rw [ht] at h
  exact h

/-- A pure state whose vector is fixed by `proj k b` has support at `k = b`
(a copy of `FormalRV.Examples.Primer.MzPPMSpecSat.suppAt_outer`, `MzPPMSpecSat.lean:174`, kept
here so that this file does not import an `Examples` file). -/
theorem suppAt_outer_of_proj_fix (dim k : Nat) (b : Bool) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hv : BaseUCom.proj k dim b * v = v) : SuppAt dim k b (v * vᴴ) := by
  have hv' : vᴴ * BaseUCom.proj k dim b = vᴴ := by
    have := congrArg conjTranspose hv
    rwa [Matrix.conjTranspose_mul, BaseUCom.proj_conjTranspose] at this
  show BaseUCom.proj k dim b * (v * vᴴ) * BaseUCom.proj k dim b = v * vᴴ
  calc BaseUCom.proj k dim b * (v * vᴴ) * BaseUCom.proj k dim b
      = (BaseUCom.proj k dim b * v) * (vᴴ * BaseUCom.proj k dim b) := by
        simp only [Matrix.mul_assoc]
    _ = v * vᴴ := by rw [hv, hv']

/-- The basis-state density `f_to_vec dim f * (f_to_vec dim f)ᴴ` is supported at `k = f k`. -/
theorem suppAt_f_to_vec_outer (dim k : Nat) (hk : k < dim) (f : Nat → Bool) :
    SuppAt dim k (f k) (f_to_vec dim f * (f_to_vec dim f)ᴴ) :=
  suppAt_outer_of_proj_fix dim k (f k) _ (f_to_vec_classical dim k hk f)

/-- `f_to_vec dim f * (f_to_vec dim f)ᴴ ≠ 0` — its diagonal entry at the encoded index is `1`. -/
theorem f_to_vec_outer_ne_zero (dim : Nat) (f : Nat → Bool) :
    f_to_vec dim f * (f_to_vec dim f)ᴴ ≠ 0 := by
  intro h
  have hi : (funbool_to_nat dim f) < 2 ^ dim := funbool_to_nat_lt dim f
  have := congrFun (congrFun h ⟨funbool_to_nat dim f, hi⟩) ⟨funbool_to_nat dim f, hi⟩
  simp [Matrix.mul_apply, f_to_vec_apply] at this

-- ⚠ THE QUANTITATIVE FORM IS ALREADY SHIPPED: `trace (f_to_vec dim f * (f_to_vec dim f)ᴴ) = 1`
--   is `Shor.ProgramAdapters.CircBornRail.trace_pureOf` (both `pureOf` declarations ARE that
--   outer product, by definition), cited at a dozen-odd in-tree proof sites.  At THIS unfolded
--   spelling the idiom is `show … from` (`Examples/DJ/GadgetSpec.lean:2805`,
--   `Examples/Primer/NparHPPMSpecSat.lean:495`); at the `pureOf` spelling it is a type-ascribed
--   `have` (`Audit/DeterministicOutcomes.lean:73`) — ⚠ `pureOf` is declared TWICE and `rw`
--   matches syntactically, see `Audit/Gidney2025/Semantic/MzOutcomes.lean:238`.  Do not restate
--   it here.

/-! ## §2 THE LEAF ON A DIRTY RECORD -/

/-- ★ **`mzIntoComC` FLIPS `A` WHEN `rr` IS DIRTY.**  On an input clean on `A` and supported at
`|1⟩` on `rr`, the first measurement is the identity and the second applies `X_A` — the channel
is `X_A`, not the identity the encapsulation proof needs. -/
theorem mzInto_flips_A_on_dirty_rr {dim A rr : Nat} (ρ : DensityMat dim)
    (hA : SuppAt dim A false ρ) (hrr : SuppAt dim rr true ρ) :
    c_eval (mzIntoComC dim A rr) ρ = conjBy (pad_u dim A σx) ρ := by
  have h1 : c_eval (Com.meas A (Com.embedU (BaseUCom.X rr)) Com.cskip : BaseCom dim) ρ = ρ := by
    rw [c_eval_meas_X_conj, suppAt_conjBy_kill_ft hA, conjBy_zero, zero_add, suppAt_conjBy_eq hA]
  unfold mzIntoComC
  rw [c_eval_useq, h1, c_eval_meas_X_conj, suppAt_conjBy_eq hrr, suppAt_conjBy_kill_tf hrr,
      add_zero]

/-- The dirty witness: `|A = 0, rr = 1⟩` as a pure-state density. -/
noncomputable def dirtyOnRr (dim rr : Nat) : DensityMat dim :=
  f_to_vec dim (fun k => k == rr) * (f_to_vec dim (fun k => k == rr))ᴴ

theorem dirtyOnRr_suppAt_A (dim A rr : Nat) (hA : A < dim) (hArr : A ≠ rr) :
    SuppAt dim A false (dirtyOnRr dim rr) := by
  have h := suppAt_f_to_vec_outer dim A hA (fun k => k == rr)
  have hne : (A == rr) = false := beq_eq_false_iff_ne.mpr hArr
  simp only [hne] at h
  exact h

theorem dirtyOnRr_suppAt_rr (dim rr : Nat) (hrr : rr < dim) :
    SuppAt dim rr true (dirtyOnRr dim rr) := by
  have h := suppAt_f_to_vec_outer dim rr hrr (fun k => k == rr)
  simp only [beq_self_eq_true] at h
  exact h

theorem dirtyOnRr_ne_zero (dim rr : Nat) : dirtyOnRr dim rr ≠ 0 :=
  f_to_vec_outer_ne_zero dim _

/-! ## §3 THE REFUTATION -/

/-- ★★★ **THE LEAF `mzIntoComC dim A rr` IS NOT THE IDENTITY ON ALL INPUTS, AT EVERY `dim` AND
EVERY `A ≠ rr`.**  On `|A = 0, rr = 1⟩` it moves the support of `A` from `false` to `true`, and a
state supported on both branches is `0`.  ⚠ This says nothing about `quarterRotZComC`. -/
theorem mzInto_not_identity_on_dirty_general (dim A rr : Nat)
    (hA : A < dim) (hrr : rr < dim) (hArr : A ≠ rr) :
    ¬ (∀ ρ : DensityMat dim, c_eval (mzIntoComC dim A rr) ρ = ρ) := by
  intro h
  have hρA := dirtyOnRr_suppAt_A dim A rr hA hArr
  have hρrr := dirtyOnRr_suppAt_rr dim rr hrr
  have hout : c_eval (mzIntoComC dim A rr) (dirtyOnRr dim rr)
      = conjBy (pad_u dim A σx) (dirtyOnRr dim rr) :=
    mzInto_flips_A_on_dirty_rr _ hρA hρrr
  have hflip : SuppAt dim A true (conjBy (pad_u dim A σx) (dirtyOnRr dim rr)) :=
    suppAt_conjBy_flip_ft hA hρA
  rw [← hout, h] at hflip
  exact dirtyOnRr_ne_zero dim rr (suppAt_both_branches_zero hρA hflip)

/-- ★★★ **THE LEAF AT `dim = 2`, `A = 0`, `rr = 1`**: `mzIntoComC 2 0 1` — the first leaf of
`quarterRotZComC` — is NOT the identity channel on all inputs.  ⚠ Exactly that, and no more: the
lift to `quarterRotZComC` / `EncapsulatesGateOn` is not done (header §"Lifting"), so "the
`CleanOn` hypothesis of `quarterRotZ_encapsulates` cannot be dropped" is an informal inference
from this statement, not a theorem of this file. -/
theorem mzInto_not_identity_on_dirty :
    ¬ (∀ ρ : DensityMat 2, c_eval (mzIntoComC 2 0 1) ρ = ρ) :=
  mzInto_not_identity_on_dirty_general 2 0 1 (by decide) (by decide) (by decide)

end FormalRV.QParamPPM.QuarterRotPin
