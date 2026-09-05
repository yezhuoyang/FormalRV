/-
  FormalRV.Examples.Grover.BandSpan — ★★★★★ **`BandSpan` IS A THEOREM.**  Grover's L1 is UNCONDITIONAL.

  `FormalRV/QParamSpec/GroverIterate.lean:683` states `BandSpan` — `H^⊗n` maps a band basis state into
  the SPAN of the band's basis states — and every L1 result took it as a HYPOTHESIS.  Its own
  §3 header called it "the only remaining hypothesis".  It is now discharged, so
  `grover_iterate_on_superOf` and the four results below it lose their last hypothesis.

  ★ WHY IT WAS TRACTABLE, and worth remembering: the coefficients in `BandSpan` are EXISTENTIAL.
  The Walsh–Hadamard SIGNS and character orthogonality are NOT needed — only that the H-band maps
  a band basis vector into the band's span.  The proof is an induction on the band width with a
  `splice` of the coefficient family at each step (`2^(n+1) = 2^n + 2^n`), and the wire just above
  the band is untouched (`bandUpd_at_top`), which is what makes the Hadamard sign factor constant
  in `y` so one splice covers the whole sum.

  ⚠ WHAT THIS DOES **NOT** CLOSE — `grover_S` is still open.  L1 is the circuit→state level only.
  Untouched: (a) `MidSpec` proper still has circuit witnesses at band width ≤ 2 (the `mcz` route is
  moot — `GroverDiffusion` inhabits `MidSpecOffBandZero` at ∀ `n` from the gadget's own lowering);
  (b) NOTHING here connects `FormalRV.QParamSpec.Programs.grover`'s `toBaseCom` to these matrices; (c) L2 is
  still not landed.  Do not read "L1 is unconditional" as "S is proved".
-/
/-
  SCRATCH — `FormalRV.Examples.Grover.Spec.L1.BandSpan` IS A THEOREM, and the unconditional corollaries.
-/
import FormalRV.Examples.Grover.Diffusion
import FormalRV.Verifier.ProofGate
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisTransport

set_option autoImplicit false

namespace FormalRV.Examples.Grover.Spec.L1.BandSpanProof

open FormalRV.Framework
open FormalRV.QParam.Ex1 (bandMat bandAssign bandMat_succ)
open Matrix

/-! ## §1. The band update -/

/-- `bandUpd base n g y` overwrites the band `[base, base+n)` of `g` with the bits of `y`,
    leaving every wire outside the band at `g`.  `bandAssign base n x = bandUpd base n (fun _ =>
    false) x`, and (`bandUpd_bandAssign`) the band-update of a `bandAssign` is a `bandAssign`. -/
def bandUpd (base n : Nat) (g : Nat → Bool) (y : Nat) : Nat → Bool :=
  fun j => if base ≤ j ∧ j < base + n then Nat.testBit y (j - base) else g j

theorem bandUpd_zero (base : Nat) (g : Nat → Bool) (y : Nat) :
    bandUpd base 0 g y = g := by
  funext j; simp only [bandUpd]; rw [if_neg]; omega

/-- The wire just above the band is untouched by the band update — this is what makes the
    Hadamard's sign factor CONSTANT in `y`, so one splice covers the whole sum. -/
theorem bandUpd_at_top (base n : Nat) (g : Nat → Bool) (y : Nat) :
    bandUpd base n g y (base + n) = g (base + n) := by
  simp only [bandUpd]; rw [if_neg]; omega

theorem bandUpd_snoc_false (base n : Nat) (g : Nat → Bool) (y : Nat) (hy : y < 2 ^ n) :
    update (bandUpd base n g y) (base + n) false = bandUpd base (n + 1) g y := by
  funext j
  by_cases hj : j = base + n
  · subst hj
    rw [update_eq]
    simp only [bandUpd]
    rw [if_pos (by omega), show base + n - base = n by omega]
    exact (Nat.testBit_lt_two_pow hy).symm
  · rw [update_neq _ _ _ _ hj]
    simp only [bandUpd]
    by_cases hb : base ≤ j ∧ j < base + n
    · rw [if_pos hb, if_pos (by omega)]
    · rw [if_neg hb, if_neg (by omega)]

theorem bandUpd_snoc_true (base n : Nat) (g : Nat → Bool) (y : Nat) (hy : y < 2 ^ n) :
    update (bandUpd base n g y) (base + n) true = bandUpd base (n + 1) g (2 ^ n + y) := by
  funext j
  by_cases hj : j = base + n
  · subst hj
    rw [update_eq]
    simp only [bandUpd]
    rw [if_pos (by omega), show base + n - base = n by omega,
      Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hy]
    rfl
  · rw [update_neq _ _ _ _ hj]
    simp only [bandUpd]
    by_cases hb : base ≤ j ∧ j < base + n
    · rw [if_pos hb, if_pos (by omega),
        Nat.testBit_two_pow_add_gt (by omega : j - base < n)]
    · rw [if_neg hb, if_neg (by omega)]

/-- Overwriting the band of a `bandAssign` gives a `bandAssign` — this is what specialises the
    general span lemma below back to `BandSpan`'s statement. -/
theorem bandUpd_bandAssign (base n x y : Nat) :
    bandUpd base n (bandAssign base n x) y = bandAssign base n y := by
  funext j
  simp only [bandUpd, bandAssign]
  by_cases hb : base ≤ j ∧ j < base + n
  · simp only [if_pos hb]
  · simp only [if_neg hb]

/-! ## §2. The coefficient splice — the `2^(n+1) = 2^n + 2^n` bookkeeping, as a named function -/

/-- The coefficient family produced by one more Hadamard: the low half of `range (2^(n+1))`
    scales `c` by `a`, the high half scales it by `b`. -/
noncomputable def splice (n : Nat) (a b : ℂ) (c : Nat → ℂ) : Nat → ℂ :=
  fun z => if z < 2 ^ n then c z * a else c (z - 2 ^ n) * b

theorem splice_lo (n : Nat) (a b : ℂ) (c : Nat → ℂ) (z : Nat) (h : z < 2 ^ n) :
    splice n a b c z = c z * a := by
  simp only [splice, if_pos h]

theorem splice_hi (n : Nat) (a b : ℂ) (c : Nat → ℂ) (z : Nat) :
    splice n a b c (2 ^ n + z) = c z * b := by
  simp only [splice]
  rw [if_neg (by omega), show 2 ^ n + z - 2 ^ n = z by omega]

/-! ## §3. The general band-span lemma -/

/-- ★★★★★★ **THE GENERAL BAND-SPAN LEMMA.**  For ANY wire assignment `g`, the H-band sends
    `|g⟩` into the span of the `2^n` assignments that agree with `g` OUTSIDE the band.  The
    coefficients are existential, so no Walsh–Hadamard sign bookkeeping and no character
    orthogonality is needed.  Induction on `n`, peeling the TOP wire — the same shape as
    `Ex1.bandMat_on_zeros`, with the input generalised from `fun _ => false` to `g` and the
    single scalar `(√2/2)^n` replaced by the existential family. -/
theorem bandMat_span (dim base : Nat) :
    ∀ (n : Nat), base + n ≤ dim → ∀ (g : Nat → Bool),
      ∃ c : Nat → ℂ,
        bandMat dim base n * f_to_vec dim g
          = ∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandUpd base n g y) := by
  intro n
  induction n with
  | zero =>
      intro _ g
      refine ⟨fun _ => 1, ?_⟩
      rw [show bandMat dim base 0 = 1 from rfl, Matrix.one_mul, pow_zero,
        Finset.sum_range_one, bandUpd_zero]
      simp
  | succ n ih =>
      intro hn g
      have hlt : base + n < dim := by omega
      obtain ⟨c, hc⟩ := ih (by omega) g
      refine ⟨splice n (Real.sqrt 2 / 2 : ℂ)
                ((if g (base + n) then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) c, ?_⟩
      rw [bandMat_succ, Matrix.mul_assoc, hc, Matrix.mul_sum]
      have hterm : ∀ y ∈ Finset.range (2 ^ n),
          pad_u dim (base + n) hMatrix * (c y • f_to_vec dim (bandUpd base n g y))
            = (c y * (Real.sqrt 2 / 2 : ℂ)) • f_to_vec dim (bandUpd base (n + 1) g y)
              + (c y * ((if g (base + n) then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)))
                  • f_to_vec dim (bandUpd base (n + 1) g (2 ^ n + y)) := by
        intro y hy
        rw [Finset.mem_range] at hy
        rw [Matrix.mul_smul, f_to_vec_H_proved dim (base + n) hlt,
          bandUpd_at_top base n g y,
          bandUpd_snoc_false base n g y hy, bandUpd_snoc_true base n g y hy,
          smul_add, smul_smul, smul_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        show (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl (fun y hy => by
          rw [splice_lo n _ _ c y (Finset.mem_range.mp hy)])
      · exact Finset.sum_congr rfl (fun y _ => by rw [splice_hi n _ _ c y])

/-! ## §4. `BandSpan` -/

/-- ★★★★★★ **`BandSpan` IS A THEOREM.**  The last free-`Prop` hypothesis of
    `grover_iterate_on_superOf` is discharged, ∀-parametrically in `dim`, `base`, `n`, `x`.
    (`x < 2 ^ n` is not even needed.) -/
theorem bandSpan_holds : FormalRV.Examples.Grover.Spec.L1.BandSpan := by
  intro dim base n x hfit _
  obtain ⟨c, hc⟩ := bandMat_span dim base n hfit (bandAssign base n x)
  refine ⟨c, ?_⟩
  rw [hc]
  exact Finset.sum_congr rfl (fun y _ => by rw [bandUpd_bandAssign])

/-! ## §5. THE PAYOFF — the unconditional forms -/

open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary)
open FormalRV.Examples.Grover.Spec (groverGenv)
open FormalRV.Examples.Grover.Spec.L1

/-- `diffusion_half_of_bandSpan` with `hBS` removed. -/
theorem diffusion_half_unconditional
    (dim base n : Nat) (hfit : base + n ≤ dim) (Dmid : Square dim)
    (hDmid : ∀ g : Nat → Bool, Dmid * f_to_vec dim g
      = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g)
    (α : Nat → ℂ) :
    (bandMat dim base n * Dmid * bandMat dim base n)
        * superOf dim (Finset.range (2 ^ n)) α (bandAssign base n)
        * (bandMat dim base n * Dmid * bandMat dim base n)ᴴ
      = superOf dim (Finset.range (2 ^ n))
          (fun x => α x - 2 * ((∑ y ∈ Finset.range (2 ^ n), α y) / ((2 : ℂ) ^ n)))
          (bandAssign base n) :=
  diffusion_half_of_bandSpan bandSpan_holds dim base n hfit Dmid hDmid α

/-- ★★★★★★ **L1's HEADLINE, UNCONDITIONAL IN `BandSpan`.**  Only `hD` and `hDmid` remain, and
    both are statements ABOUT the two sign-flip matrices, not free `Prop`s. -/
theorem grover_iterate_on_superOf_unconditional
    (dim base n : Nat) (hfit : base + n ≤ dim) (p : Nat → Bool)
    {D : Square dim} {mark : (Nat → Bool) → Bool} (hD : BasisAct dim D (signFlip mark) id)
    (Dmid : Square dim)
    (hDmid : ∀ g : Nat → Bool, Dmid * f_to_vec dim g
      = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g)
    (α : Nat → ℂ) :
    (bandMat dim base n * Dmid * bandMat dim base n)
        * ((maskMat dim base p n * D * maskMat dim base p n)
            * superOf dim (Finset.range (2 ^ n)) α (bandAssign base n)
            * (maskMat dim base p n * D * maskMat dim base p n)ᴴ)
        * (bandMat dim base n * Dmid * bandMat dim base n)ᴴ
      = superOf dim (Finset.range (2 ^ n))
          (fun x =>
            (fun z => if mark (maskPerm base p n (bandAssign base n z)) then -(α z) else α z) x
            - 2 * ((∑ y ∈ Finset.range (2 ^ n),
                (fun z => if mark (maskPerm base p n (bandAssign base n z)) then -(α z) else α z) y)
                / ((2 : ℂ) ^ n)))
          (bandAssign base n) :=
  grover_iterate_on_superOf bandSpan_holds dim base n hfit p hD Dmid hDmid α

/-- `GroverIterate` §6.4's `grover_iterate_language_n2` — whose ONLY hypothesis was `BandSpan` —
    is now a theorem with no hypotheses at all beyond `base + 2 ≤ dim`. -/
theorem grover_iterate_language_n2_unconditional (dim base : Nat) (hfit : base + 2 ≤ dim)
    (p : Nat → Bool) (α : Nat → ℂ) :
    ∃ Orc Dif : Square dim,
      Dif * (Orc * superOf dim (Finset.range (2 ^ 2)) α (bandAssign base 2) * Orcᴴ) * Difᴴ
        = superOf dim (Finset.range (2 ^ 2))
            (fun x =>
              (fun z => if (maskPerm base p 2 (bandAssign base 2 z)) base
                          && (maskPerm base p 2 (bandAssign base 2 z)) (base + 1)
                        then -(α z) else α z) x
              - 2 * ((∑ y ∈ Finset.range (2 ^ 2),
                  (fun z => if (maskPerm base p 2 (bandAssign base 2 z)) base
                              && (maskPerm base p 2 (bandAssign base 2 z)) (base + 1)
                            then -(α z) else α z) y) / ((2 : ℂ) ^ 2)))
            (bandAssign base 2) :=
  grover_iterate_language_n2 bandSpan_holds dim base hfit p α

/-- ★★★★★★★ **THE REAL PAYOFF.**  `GroverDiffusion`'s `grover_iterate_mcz_forall_n` was
    "ONE GROVER ITERATE AT ABSTRACT BAND WIDTH `n`, BOTH HALVES FROM THE `mcz` GADGET'S OWN
    LOWERING, CONDITIONAL ON `BandSpan` AND NOTHING ELSE".  `BandSpan` is discharged, so this is
    now unconditional. -/
theorem grover_iterate_mcz_forall_n_unconditional {dim : Nat} (aenv : ArrEnv)
    (env envL : VarEnv) (fu base : Nat) (nE ancE : GExpr) (s : Nat)
    (h2 : 2 ≤ nE.eval env aenv) (hna : nE.eval env aenv ≤ ancE.eval env aenv)
    (hdim : base + ancE.eval env aenv + nE.eval env aenv < dim)
    (hs : s < 2 ^ nE.eval env aenv) (α : Nat → ℂ) :
    ∃ (M : BaseCom dim) (U : BaseUCom dim),
      (elabAt groverGenv aenv (fu + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL base = some M
      ∧ comUnitary M = some U
      ∧ (bandMat dim base (nE.eval env aenv)
            * (maskMat dim base (fun _ => false) (nE.eval env aenv) * uc_eval U
                * maskMat dim base (fun _ => false) (nE.eval env aenv))
            * bandMat dim base (nE.eval env aenv))
          * ((maskMat dim base (Nat.testBit s) (nE.eval env aenv) * uc_eval U
                * maskMat dim base (Nat.testBit s) (nE.eval env aenv))
              * superOf dim (Finset.range (2 ^ nE.eval env aenv)) α
                  (bandAssign base (nE.eval env aenv))
              * (maskMat dim base (Nat.testBit s) (nE.eval env aenv) * uc_eval U
                  * maskMat dim base (Nat.testBit s) (nE.eval env aenv))ᴴ)
          * (bandMat dim base (nE.eval env aenv)
              * (maskMat dim base (fun _ => false) (nE.eval env aenv) * uc_eval U
                  * maskMat dim base (fun _ => false) (nE.eval env aenv))
              * bandMat dim base (nE.eval env aenv))ᴴ
        = superOf dim (Finset.range (2 ^ nE.eval env aenv))
            (fun x => (if x = s then -(α x) else α x)
              - 2 * ((∑ y ∈ Finset.range (2 ^ nE.eval env aenv),
                  (if y = s then -(α y) else α y)) / ((2 : ℂ) ^ nE.eval env aenv)))
            (bandAssign base (nE.eval env aenv)) :=
  FormalRV.Examples.Grover.Mcz.grover_iterate_mcz_forall_n bandSpan_holds aenv env envL fu base
    nE ancE s h2 hna hdim hs α

/-- The `n = 6`, `anc = 7`, `dim = 20` chain control, unconditional. -/
theorem control_capstone_chain_setting_unconditional (α : Nat → ℂ) :
    ∃ (M : BaseCom 20) (U : BaseUCom 20),
      (elabAt groverGenv [] (0 + 9) []
          (Circ.call "mcz" [GExpr.lit 6, GExpr.lit 7] MapExpr.idM)).toBaseCom [] 20 [] 0 = some M
      ∧ comUnitary M = some U :=
  FormalRV.Examples.Grover.Mcz.control_capstone_chain_setting bandSpan_holds α

#print axioms bandMat_span
#print axioms bandSpan_holds
#print axioms diffusion_half_unconditional
#print axioms grover_iterate_on_superOf_unconditional
#print axioms grover_iterate_language_n2_unconditional
#print axioms grover_iterate_mcz_forall_n_unconditional
#print axioms control_capstone_chain_setting_unconditional

#verify_clean FormalRV.Examples.Grover.Spec.L1.BandSpanProof.bandSpan_holds
#verify_clean FormalRV.Examples.Grover.Spec.L1.BandSpanProof.diffusion_half_unconditional
#verify_clean FormalRV.Examples.Grover.Spec.L1.BandSpanProof.grover_iterate_on_superOf_unconditional
#verify_clean FormalRV.Examples.Grover.Spec.L1.BandSpanProof.grover_iterate_language_n2_unconditional
#verify_clean FormalRV.Examples.Grover.Spec.L1.BandSpanProof.grover_iterate_mcz_forall_n_unconditional
#verify_clean FormalRV.Examples.Grover.Spec.L1.BandSpanProof.control_capstone_chain_setting_unconditional

end FormalRV.Examples.Grover.Spec.L1.BandSpanProof