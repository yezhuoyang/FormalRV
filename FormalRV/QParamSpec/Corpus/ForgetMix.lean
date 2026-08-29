/-
  FormalRV.QParamSpec.Corpus.ForgetMix —
  ★★★★★★★ **A MEASUREMENT MIXTURE HAS THE SAME MARGINAL AS ITS CORE.**

  `MxLC dim base k C F` — the mixture ledger the whole measured-adder lane is written in — says

      c_eval C (pureOf dim f) = bandMix dim base k (F f)

  and `bandMix` is a `2^k`-fold, PROPERLY NORMALISED mixture over the record band's outcomes
  (`| m+1 => (1/2) • (bandMix m g + bandMix m (update g (base+m) true))`).  Every measuring block
  in the corpus ends in one, and that is exactly why none of them can meet `specTripleTooStrong`:
  the record wires come back MIXED where a full density equality demands `|0⟩`.

  ★ **THIS FILE IS THE BRIDGE FROM THAT LEDGER TO `specTriple`'s `| none =>` ARM.**  The `ensures`
  of a measuring block does not name the record band, so those wires are in `restWires` — and
  `forgetRest` resets them.  Both halves of every `bandMix` step then collapse onto the same
  marginal (`ForgetBasis.forgetRest_pure_congr`: they differ only at `base + m`), the `1/2`s pair
  off, and what survives is the marginal of the CORE.

  ⇒ `MxLC_satisfiesKetStab`: a proved `MxLC` row plus "the ensures' basis assignment agrees with
  `F f` off the rest-band" IS the `| none =>` arm.  No branch enumeration, no `2^k` blow-up.

  ⚠ WHY THIS IS NOT `Lookup/ListDriver`'s `forgetRest_branchSum`.  That driver takes a BRANCH LIST
  with unit weights and returns `bs.length • marginal` — a COUNT, which is right for the shape it
  was built for and wrong here: `bandMix` carries its `1/2`s, so the count must come out as `1`.
  The two are complementary, not duplicates.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.ForgetBasis
import FormalRV.QParamSpec.Corpus.MeasAdder.Proof

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusForget

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder (bandMix)
open FormalRV.QParamSpec.CorpusMeasAdder (MxLC)
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

/-! ## §1 `forgetRest` IS LINEAR — it is a `c_eval`, and `c_eval` is -/

theorem forgetRest_smul (dim : Nat) (rs : List Nat) (k : ℂ) (ρ : DensityMat dim) :
    forgetRest dim rs (k • ρ) = k • forgetRest dim rs ρ :=
  FormalRV.Framework.BaseCom.c_eval_smul _ _ _

theorem forgetRest_add (dim : Nat) (rs : List Nat) (ρ σ : DensityMat dim) :
    forgetRest dim rs (ρ + σ) = forgetRest dim rs ρ + forgetRest dim rs σ :=
  FormalRV.Framework.BaseCom.c_eval_add _ _ _

/-! ## §2 ★★★★★★★ THE COLLAPSE -/

/-- ★★★★★★★ **FORGETTING THE RECORD BAND ERASES THE MIXTURE.**  At every width, every base,
every core assignment — provided the band's own slots are among the forgotten wires, which is
exactly what "the `ensures` does not name the record band" means. -/
theorem forgetRest_bandMix (dim base : Nat) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim) :
    ∀ (k : Nat), (∀ i, i < k → base + i ∈ rs) → ∀ g : BasisFn,
      forgetRest dim rs (bandMix dim base k g) = forgetRest dim rs (pureOf dim g)
  | 0,     _, g => rfl
  | m + 1, h, g => by
      have hup : forgetRest dim rs (pureOf dim (update g (base + m) true))
          = forgetRest dim rs (pureOf dim g) := by
        refine forgetRest_pure_congr dim rs hrs _ _ (fun w hw => ?_)
        have hne : w ≠ base + m := fun he => hw (he ▸ h m (by omega))
        simp [update, hne]
      show forgetRest dim rs
          (((1 : ℂ) / 2) • (bandMix dim base m g + bandMix dim base m (update g (base + m) true)))
        = _
      rw [forgetRest_smul, forgetRest_add,
        forgetRest_bandMix dim base rs hrs m (fun i hi => h i (by omega)) g,
        forgetRest_bandMix dim base rs hrs m (fun i hi => h i (by omega))
          (update g (base + m) true),
        hup, ← two_smul ℂ, smul_smul]
      norm_num

/-! ## §3 ★★★★★★★ …SO AN `MxLC` ROW **IS** THE `| none =>` ARM

The three hypotheses are exactly what a measuring row already has: the ledger, the record band's
cleanliness on the input, and the `ensures`'s own assignment.  Nothing else is asked. -/

theorem MxLC_forgetRest (dim base k : Nat) (C : BaseCom dim) (F : BasisFn → BasisFn)
    (hC : MxLC dim base k C F) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (hband : ∀ i, i < k → base + i ∈ rs)
    (f : BasisFn) (hf : ∀ i, i < k → f (base + i) = false) :
    forgetRest dim rs (c_eval C (pureOf dim f)) = forgetRest dim rs (pureOf dim (F f)) := by
  rw [hC f hf]
  exact forgetRest_bandMix dim base rs hrs k hband (F f)

/-- ★★★★★★★ **THE ARM ITSELF.**  `g` is the assignment the `ensures` prepares; the last
hypothesis says the channel's output agrees with it on every wire the `ensures` NAMES. -/
theorem MxLC_satisfiesKetStab (de : DefEnv) (fuel : Nat) (c : Ctx) (dim base k : Nat)
    (C : BaseCom dim) (F : BasisFn → BasisFn) (kt : Ket)
    (hC : MxLC dim base k C F)
    (hband : ∀ i, i < k → base + i ∈ restWires dim (Ket.wires de fuel c kt))
    (f g : BasisFn) (hf : ∀ i, i < k → f (base + i) = false)
    (hket : Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ = pureOf dim g)
    (hagree : ∀ w, w ∉ restWires dim (Ket.wires de fuel c kt) → F f w = g w) :
    satisfiesKetStab de fuel c dim kt (c_eval C (pureOf dim f)) := by
  show forgetRest dim (restWires dim (Ket.wires de fuel c kt)) (c_eval C (pureOf dim f))
    = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) _
  rw [hket, MxLC_forgetRest dim base k C F hC _ (restWires_lt dim _) hband f hf]
  exact forgetRest_pure_congr dim _ (restWires_lt dim _) _ _ hagree

/-! ## §V ANTI-VACUITY -/

section AntiVacuity

/-- CONTROL.  §2's band hypothesis is LOAD-BEARING: a `bandMix` whose slot is NOT forgotten is a
genuinely different matrix from its core.  At `dim = 1`, `base = 0`, `k = 1`, `rs = []`, the
mixture is `diag(1/2, 1/2)` and the core is `|0⟩⟨0|`. -/
theorem forgetRest_bandMix_needs_the_band :
    forgetRest 1 [] (bandMix 1 0 1 (fun _ => false))
      ≠ forgetRest 1 [] (pureOf 1 (fun _ => false)) := by
  rw [forgetRest_nil, forgetRest_nil]
  intro hEq
  have h00 := congrArg (fun M => M ⟨0, by norm_num⟩ ⟨0, by norm_num⟩) hEq
  simp only [bandMix, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf, pureOf,
    Matrix.mul_apply, Finset.univ_unique, Matrix.conjTranspose_apply,
    Finset.sum_singleton] at h00
  norm_num [f_to_vec, FormalRV.Framework.basis_vector, funbool_to_nat, update] at h00

/-- CONTROL.  §2 really does COLLAPSE — the mixture and its core are NOT equal before forgetting,
so the theorem is not a restatement of `rfl`. -/
theorem forgetRest_bandMix_collapses :
    forgetRest 1 [0] (bandMix 1 0 1 (fun _ => false))
      = forgetRest 1 [0] (pureOf 1 (fun _ => false)) :=
  forgetRest_bandMix 1 0 [0] (by simp) 1 (by intro i hi; interval_cases i; simp) _

end AntiVacuity

end FormalRV.QParamSpec.CorpusForget
