/-
  FormalRV.QParamSpec.GroverIterate — **`grover_S` LEVEL 1: CIRCUIT → STATE.**  ⚠ REDUCED, NOT CLOSED.
  ══════════════════════════════════════════════════════════════════════════════════════════
  ★ LANDED 2026-08-15.  `lake build FormalRV.QParamSpec.GroverIterate`, EXIT=0.

  ## WHERE THIS SITS, AND WHAT IT IS NOT

  The owner's design for `grover_S` is L1 (circuit → state), L2 (state → amplitudes), L3 (closed
  form), and the rule is **translate the mathematics into a concrete quantum STATE specification the
  framework already carries** — no rank-2 projector, no `|ψ⟩⟨ψ|`, no `2|ψ⟩⟨ψ| − I` object.
  `FormalRV/QParamSpec/GroverClosedForm.lean` is L3 and is closed.  **THIS FILE IS L1, AND IT IS A
  REDUCTION, NOT A DISCHARGE.**  L2 is not landed.  `grover_S` IS NOT PROVED.

  ★ The design rule was FOLLOWED, and the audit below checked it: `superOf_eq_ket` re-associates
  `superOf`'s OWN double sum, it does not build a projector; `mid_on_bandSpan` states `I − 2P₀` as an
  ACTION on a sum, never as an object.  Nothing here is a new operator layer, and nothing here is a
  second rail — it reuses `CircPairRail.superOf` and `Ex1.bandMat` / `bandAssign` / `uniformBand` /
  `zeroKet` rather than restating them.

  ## THE HEADLINE

  `grover_iterate_on_superOf` — ONE Grover iterate maps `superOf S α F ↦ superOf S α' F`, SAME index
  set, SAME label map, with

      α₁ x = if mark (…) then -(α x) else α x          (oracle: a diagonal sign flip)
      α' x = α₁ x − 2·(∑ α₁)/2^n                        (diffusion: inversion about the mean)

  which is exactly L1's contract.  ⚠ The `α − 2μ` orientation is the standard `2μ − α` up to an
  overall sign, and the sign is global; `superOf_neg` is the lemma that cancels it.

  ## ⚠⚠ THE RESIDUALS — TWO, NOT ONE.  READ BEFORE QUOTING.

  1. **`BandSpan`** (§3) — `H^⊗n` maps a band basis state into the SPAN of the band's basis states.
     ★ Note how WEAK this is: the coefficients are EXISTENTIAL, so the Walsh–Hadamard SIGNS are not
     needed and neither is character orthogonality.  The repo already has
     `Ex1.bandMat_on_zeros_norm`, which is the `x = 0` instance.  It is TRUE, so §4 is
     conditional-but-not-vacuous.
  2. ⚠ **`hDmid` AT ∀ `n`** — and the file's own first draft DENIED this one.  §4's header said
     "Conditional on `BandSpan` ONLY"; that is FALSE, `hD` and `hDmid` are hypotheses too.  §6
     repairs it by INHABITING both from real language gates **at band width ≤ 2**, which is
     instantiation, not a proof (`SPEC_NORM.md` rule 3).  The ∀-`n` inhabitant needs a
     multi-controlled Z, and **`mcz` HAS NO MATRIX SEMANTICS IN THIS REPO** — it is syntax in
     `FormalRV/QParamSpec/Grover.lean` and `GateLang.lean` and nothing else.  ⇒ a SECOND gap, of the same
     size as `BandSpan`, and it is the same missing `mcz` semantic contract that blocks `grover_A`.

  3. ⚠ A THIRD gap this file does not close and does not claim to: nothing here says the PROGRAM's
     lowering IS these matrices.  The statements are about `bandMat … * Dmid * bandMat …` with
     `Dmid` characterised by its action on basis vectors; connecting that to
     `FormalRV.QParamSpec.Programs.grover`'s `toBaseCom` is still owed.

  ## ⚠ ONE TRAP FOR ANYONE RESTATING `hDmid`

  The `±1` in `hDmid` elaborates at type **ℤ** (zsmul), not ℂ — the literal is unconstrained by `•`.
  Harmless (`(-1:ℤ) • v = -v`) and §2 consumes it consistently, but a restatement that uses a ℂ
  scalar WILL NOT UNIFY.

  ## PROVENANCE

  Produced by a workflow lane, then adversarially re-audited; the audit is preserved verbatim below
  and it is the reason residual 2 is stated at all.  Verified here by a real `lake env lean` run with
  a deliberately failing sentinel in the same compilation unit (the sentinel errored, so the run was
  not a false green).  No `sorry`, no `decide`, no `native_decide`.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.QPE.ControlledGates
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.Core.UComUnitary
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.QParamSpec.Grover.L1

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParam.Ex1 (bandMat bandAssign uniformBand zeroKet)
open Matrix

/-! ## §0. THE TRANSPORT ALGEBRA

`BasisAct dim M φ π` is the ONLY interface §1 needs from a circuit: "`M` sends each computational
basis vector to a scalar multiple of another one".  It composes, and it transports `superOf` with
its amplitudes.

⚠ Deliberately NOT an existential.  `CircPairRail.dRev_superposition` already transports `superOf`
through the reversible fragment, but its phase `ω` is `∃`-bound with only `ω f · conj (ω f) = 1`
recorded — so it cannot be identified with a SIGN FLIP, and it cannot say WHICH labels are marked.
That is exactly why §1 is stated on `BasisAct` and not on `dRev`. -/

/-- `M |g⟩ = φ g · |π g⟩`. -/
def BasisAct (dim : Nat) (M : Square dim) (φ : (Nat → Bool) → ℂ)
    (π : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ g, M * f_to_vec dim g = φ g • f_to_vec dim (π g)

theorem BasisAct.comp {dim : Nat} {M₁ M₂ : Square dim} {φ₁ φ₂ : (Nat → Bool) → ℂ}
    {π₁ π₂ : (Nat → Bool) → (Nat → Bool)}
    (h₁ : BasisAct dim M₁ φ₁ π₁) (h₂ : BasisAct dim M₂ φ₂ π₂) :
    BasisAct dim (M₂ * M₁) (fun g => φ₁ g * φ₂ (π₁ g)) (fun g => π₂ (π₁ g)) := by
  intro g
  rw [Matrix.mul_assoc, h₁ g, Matrix.mul_smul, h₂ (π₁ g), smul_smul]

theorem BasisAct.one (dim : Nat) : BasisAct dim 1 (fun _ => 1) id := by
  intro g; rw [Matrix.one_mul, one_smul]; rfl

theorem BasisAct.congr {dim : Nat} {M : Square dim} {φ φ' : (Nat → Bool) → ℂ}
    {π π' : (Nat → Bool) → (Nat → Bool)} (h : BasisAct dim M φ π)
    (hφ : ∀ g, φ g = φ' g) (hπ : ∀ g, π g = π' g) : BasisAct dim M φ' π' := by
  intro g; rw [h g, hφ g, hπ g]

/-! ### §0.1 The two transport theorems -/

theorem conj_outer (dim : Nat) (M : Square dim)
    (v w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    M * (v * wᴴ) * Mᴴ = (M * v) * (M * w)ᴴ := by
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- `M |f⟩⟨g| Mᴴ = φ f · conj(φ g) · |π f⟩⟨π g|`. -/
theorem outerOf_transport {dim : Nat} {M : Square dim} {φ : (Nat → Bool) → ℂ}
    {π : (Nat → Bool) → (Nat → Bool)} (h : BasisAct dim M φ π) (f g : Nat → Bool) :
    M * outerOf dim f g * Mᴴ = (φ f * star (φ g)) • outerOf dim (π f) (π g) := by
  show M * (f_to_vec dim f * (f_to_vec dim g)ᴴ) * Mᴴ = _
  rw [conj_outer, h f, h g, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  rfl

/-- ★★★★★ **`superOf` IS TRANSPORTED, AMPLITUDES AND LABELS.**  Arbitrary `Finset`, arbitrary
    amplitudes, arbitrary label map — exactly `CircPairRail.superOf`'s own generality. -/
theorem superOf_transport {dim : Nat} {M : Square dim} {φ : (Nat → Bool) → ℂ}
    {π : (Nat → Bool) → (Nat → Bool)} (h : BasisAct dim M φ π)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    M * superOf dim S α F * Mᴴ
      = superOf dim S (fun x => φ (F x) * α x) (fun x => π (F x)) := by
  show M * (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) * Mᴴ = _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, outerOf_transport h, smul_smul]
  congr 1
  rw [star_mul']
  ring

/-- ★ `superOf` IS `|ψ⟩⟨ψ|` for the ket built from its OWN fields.  Needed by §2, where the
    operator is NOT a `BasisAct` and the double sum must be recombined. -/
theorem superOf_eq_ket (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool)) :
    superOf dim S α F
      = (∑ x ∈ S, α x • f_to_vec dim (F x)) * (∑ x ∈ S, α x • f_to_vec dim (F x))ᴴ := by
  show (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) = _
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  show (α x * star (α y)) • (f_to_vec dim (F x) * (f_to_vec dim (F y))ᴴ)
    = α x • star (α y) • (f_to_vec dim (F x) * (f_to_vec dim (F y))ᴴ)
  module

/-! ### §0.2 The primitive gate instances, at the LANGUAGE's own lowered terms -/

theorem BasisAct.X (dim n : Nat) (h : n < dim) :
    BasisAct dim (uc_eval (BaseUCom.X n : BaseUCom dim)) (fun _ => 1)
      (fun g => update g n (!g n)) := by
  intro g; rw [f_to_vec_X_uc_eval dim n h g, one_smul]

theorem BasisAct.Rz (dim n : Nat) (h : n < dim) (θ : ℝ) :
    BasisAct dim (uc_eval (BaseUCom.Rz θ n : BaseUCom dim))
      (fun g => if g n then Complex.exp ((θ : ℂ) * Complex.I) else 1) id :=
  fun g => f_to_vec_Rz_uc_eval dim n h θ g

theorem BasisAct.cRz (dim q t : Nat) (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) (lam : ℝ) :
    BasisAct dim (uc_eval (FormalRV.Framework.BaseUCom.controlled_Rz q t lam : BaseUCom dim))
      (fun g => if g q ∧ g t then Complex.exp ((lam : ℂ) * Complex.I) else 1) id :=
  fun g => FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt lam g

/-! ## §1. THE ORACLE HALF -/

/-- The amplitude function of a sign-flip oracle: `-1` exactly at the marked labels. -/
def signFlip (mark : (Nat → Bool) → Bool) : (Nat → Bool) → ℂ :=
  fun g => if mark g then -1 else 1

theorem exp_neg_pi_I : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- The language's `Circ.Z q = Circ.Rz q 0` lowers at angle `-(π / 2^0) = -π`, whose phase is `-1`.
    So `Z` IS a sign flip at the labels with wire `n` set. -/
theorem BasisAct.langZ (dim n : Nat) (h : n < dim) :
    BasisAct dim (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) n : BaseUCom dim))
      (signFlip (fun g => g n)) id := by
  have hang : (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) = -Real.pi := by norm_num
  rw [hang]
  refine (BasisAct.Rz dim n h (-Real.pi)).congr (fun g => ?_) (fun _ => rfl)
  simp only [signFlip]
  by_cases hg : g n <;> simp [hg, exp_neg_pi_I]

/-- The language's `Circ.CZ a b = Circ.ctrl a (Circ.Rz b 0)` lowers to `controlled_Rz a b (-π)`,
    a sign flip at exactly the labels with BOTH wires set.  ★ This is the `n = 2` kernel of `mcz`,
    and the general shape every multi-controlled `Z` must be shown to have. -/
theorem BasisAct.langCZ (dim q t : Nat) (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) :
    BasisAct dim (uc_eval (FormalRV.Framework.BaseUCom.controlled_Rz q t
        (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom dim))
      (signFlip (fun g => g q && g t)) id := by
  have hang : (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) = -Real.pi := by norm_num
  rw [hang]
  refine (BasisAct.cRz dim q t hq ht hqt (-Real.pi)).congr (fun g => ?_) (fun _ => rfl)
  simp only [signFlip]
  by_cases h1 : g q = true <;> by_cases h2 : g t = true <;>
    simp [h1, h2, exp_neg_pi_I]

/-- ★★★★★★ **L1(a) — THE ORACLE HALF.**  A unitary whose basis action is a SIGN FLIP at the marked
    labels sends `superOf dim S α F` to `superOf dim S α₁ F` with

      * the SAME index set `S`,
      * the SAME label map `F`,
      * `α₁ x = if mark (F x) then -(α x) else α x`   — the concrete amplitude function.

    ∀ `dim`, ∀ `ι`, ∀ `S`, ∀ `α`, ∀ `F`, ∀ `mark`.  No normalisation, no injectivity of `F`. -/
theorem oracle_half {dim : Nat} {M : Square dim} {mark : (Nat → Bool) → Bool}
    (h : BasisAct dim M (signFlip mark) id)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    M * superOf dim S α F * Mᴴ
      = superOf dim S (fun x => if mark (F x) then -(α x) else α x) F := by
  have hT := superOf_transport h S α F
  rw [hT]
  show superOf dim S (fun x => signFlip mark (F x) * α x) F = _
  congr 1
  funext x
  simp only [signFlip]
  by_cases hm : mark (F x) = true <;> simp [hm]

/-! ### §1.1 The X-mask conjugation — how `mcz`'s sign flip becomes the ORACLE's sign flip -/

/-- Conjugating a DIAGONAL action by a PERMUTATION action re-indexes the phase and keeps the action
    diagonal.  ★ Exactly the Grover oracle's shape: `X-mask ⨾ mcz ⨾ X-mask`. -/
theorem BasisAct.conj_perm {dim : Nat} {P Q D : Square dim} {φ : (Nat → Bool) → ℂ}
    {π σ : (Nat → Bool) → (Nat → Bool)}
    (hP : BasisAct dim P (fun _ => 1) π) (hD : BasisAct dim D φ id)
    (hQ : BasisAct dim Q (fun _ => 1) σ) (hinv : ∀ g, σ (π g) = g) :
    BasisAct dim (Q * D * P) (fun g => φ (π g)) id := by
  intro g
  have hd := hD (π g)
  simp only [id_eq] at hd
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hP g, one_smul, hd, Matrix.mul_smul, hQ (π g),
    one_smul, hinv g]
  simp only [id_eq]

/-! ### §1.2 The X-mask band, ∀-parametrically in the band width -/

/-- Flip every wire of the band `[base, base+n)` at which the mask bit `p` is FALSE.  For the Grover
    oracle `p i = Nat.testBit s i`, so this is exactly "X-mask the zero bits of `s`". -/
def maskPerm (base : Nat) (p : Nat → Bool) (n : Nat) (g : Nat → Bool) : Nat → Bool :=
  fun j => if base ≤ j ∧ j < base + n ∧ p (j - base) = false then !g j else g j

theorem maskPerm_zero (base : Nat) (p : Nat → Bool) (g : Nat → Bool) :
    maskPerm base p 0 g = g := by
  funext j; simp only [maskPerm]; rw [if_neg]; omega

/-- **THE MASK IS SELF-INVERSE** — the hypothesis `conj_perm` consumes. -/
theorem maskPerm_involutive (base : Nat) (p : Nat → Bool) (n : Nat) (g : Nat → Bool) :
    maskPerm base p n (maskPerm base p n g) = g := by
  funext j
  simp only [maskPerm]
  by_cases h : base ≤ j ∧ j < base + n ∧ p (j - base) = false
  · rw [if_pos h, if_pos h, Bool.not_not]
  · rw [if_neg h, if_neg h]

/-- The X-mask band's matrix: an `X` on wire `base + k` exactly where the mask bit is FALSE. -/
noncomputable def maskMat (dim base : Nat) (p : Nat → Bool) : Nat → Square dim
  | 0 => 1
  | k + 1 => (if p k then (1 : Square dim)
              else uc_eval (BaseUCom.X (base + k) : BaseUCom dim)) * maskMat dim base p k

theorem maskPerm_succ (base : Nat) (p : Nat → Bool) (k : Nat) (g : Nat → Bool) :
    maskPerm base p (k + 1) g
      = if p k then maskPerm base p k g
        else update (maskPerm base p k g) (base + k) (!(maskPerm base p k g) (base + k)) := by
  have hbk : base + k - base = k := by omega
  by_cases hk : p k = true
  · rw [if_pos hk]
    funext j
    simp only [maskPerm]
    by_cases hj : j = base + k
    · subst hj
      have hn1 : ¬ (base ≤ base + k ∧ base + k < base + (k + 1)
          ∧ p (base + k - base) = false) := by
        intro h
        have h2 := h.2.2
        rw [hbk, hk] at h2
        exact Bool.noConfusion h2
      have hn2 : ¬ (base ≤ base + k ∧ base + k < base + k ∧ p (base + k - base) = false) :=
        fun h => absurd h.2.1 (by omega)
      rw [if_neg hn1, if_neg hn2]
    · by_cases hb : base ≤ j ∧ j < base + k ∧ p (j - base) = false
      · exact (if_pos ⟨hb.1, by have := hb.2.1; omega, hb.2.2⟩).trans (if_pos hb).symm
      · refine (if_neg ?_).trans (if_neg hb).symm
        intro hc
        exact hb ⟨hc.1, by have := hc.2.1; omega, hc.2.2⟩
  · simp only [Bool.not_eq_true] at hk
    rw [if_neg (by simp [hk])]
    funext j
    by_cases hj : j = base + k
    · subst hj
      rw [update_eq]
      simp only [maskPerm]
      have hp1 : base ≤ base + k ∧ base + k < base + (k + 1)
          ∧ p (base + k - base) = false := ⟨by omega, by omega, by rw [hbk]; exact hk⟩
      have hn2 : ¬ (base ≤ base + k ∧ base + k < base + k ∧ p (base + k - base) = false) :=
        fun h => absurd h.2.1 (by omega)
      rw [if_pos hp1, if_neg hn2]
    · rw [update_neq _ _ _ _ hj]
      simp only [maskPerm]
      by_cases hb : base ≤ j ∧ j < base + k ∧ p (j - base) = false
      · exact (if_pos ⟨hb.1, by have := hb.2.1; omega, hb.2.2⟩).trans (if_pos hb).symm
      · refine (if_neg ?_).trans (if_neg hb).symm
        intro hc
        exact hb ⟨hc.1, by have := hc.2.1; omega, hc.2.2⟩

/-- ★★★★ **THE X-MASK BAND IS A PERMUTATION ACTION, ∀ BAND WIDTH.**  Induction on `n`; nothing is
    instantiated. -/
theorem BasisAct.maskBand (dim base : Nat) (p : Nat → Bool) :
    ∀ n, base + n ≤ dim →
      BasisAct dim (maskMat dim base p n) (fun _ => 1) (maskPerm base p n) := by
  intro n
  induction n with
  | zero =>
      intro _
      exact (BasisAct.one dim).congr (fun _ => rfl) (fun g => (maskPerm_zero base p g).symm)
  | succ k ih =>
      intro hfit
      have hk : base + k < dim := by omega
      have hprev := ih (by omega)
      by_cases hp : p k = true
      · have hstep : BasisAct dim (maskMat dim base p (k + 1)) (fun _ => 1)
            (fun g => maskPerm base p k g) := by
          show BasisAct dim ((if p k then (1 : Square dim)
              else uc_eval (BaseUCom.X (base + k) : BaseUCom dim)) * maskMat dim base p k) _ _
          rw [if_pos hp]
          intro g; rw [Matrix.one_mul]; exact hprev g
        exact hstep.congr (fun _ => rfl) (fun g => by rw [maskPerm_succ, if_pos hp])
      · simp only [Bool.not_eq_true] at hp
        have hstep := hprev.comp (BasisAct.X dim (base + k) hk)
        have hm : maskMat dim base p (k + 1)
            = uc_eval (BaseUCom.X (base + k) : BaseUCom dim) * maskMat dim base p k := by
          show (if p k then (1 : Square dim)
              else uc_eval (BaseUCom.X (base + k) : BaseUCom dim)) * maskMat dim base p k = _
          rw [hp]; simp
        rw [hm]
        exact hstep.congr (fun _ => by simp)
          (fun g => by rw [maskPerm_succ, if_neg (by simp [hp])])

/-! ### §1.3 ★★★★★★ THE ORACLE, ASSEMBLED — mask · (sign flip) · mask -/

/-- **THE GROVER ORACLE'S BASIS ACTION, ∀-PARAMETRICALLY.**  Given ONLY that the kernel `D` between
    the masks is a sign flip at `mark`, the whole `X-mask ⨾ D ⨾ X-mask` is a sign flip at
    `mark ∘ mask`.  For the shipped oracle `p i = Nat.testBit s i` and `mark g = ⋀_{i<n} g i`, so
    `mark (maskPerm base p n g)` is "`g` agrees with `s` on the band" — the single marked label.
    ★ That last sentence is PROVED in §6 (`masked_marks_exactly_one`); it was prose here. -/
theorem BasisAct.maskedOracle (dim base : Nat) (p : Nat → Bool) (n : Nat) (hfit : base + n ≤ dim)
    {D : Square dim} {mark : (Nat → Bool) → Bool} (hD : BasisAct dim D (signFlip mark) id) :
    BasisAct dim (maskMat dim base p n * D * maskMat dim base p n)
      (signFlip (fun g => mark (maskPerm base p n g))) id := by
  have hm := BasisAct.maskBand dim base p n hfit
  exact (BasisAct.conj_perm hm hD hm (maskPerm_involutive base p n)).congr
    (fun _ => rfl) (fun _ => rfl)

/-- ★★★★★★ **L1(a), END TO END.** -/
theorem oracle_half_masked (dim base : Nat) (p : Nat → Bool) (n : Nat) (hfit : base + n ≤ dim)
    {D : Square dim} {mark : (Nat → Bool) → Bool} (hD : BasisAct dim D (signFlip mark) id)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    (maskMat dim base p n * D * maskMat dim base p n) * superOf dim S α F
        * (maskMat dim base p n * D * maskMat dim base p n)ᴴ
      = superOf dim S
          (fun x => if mark (maskPerm base p n (F x)) then -(α x) else α x) F :=
  oracle_half (BasisAct.maskedOracle dim base p n hfit hD) S α F

/-! ### §1.4 NON-VACUITY CONTROLS -/

/-- The oracle half is INHABITED at a real gate — the language's own `CZ`, at abstract `dim`. -/
theorem oracle_half_is_inhabited (dim base q t : Nat) (p : Nat → Bool) (n : Nat)
    (hfit : base + n ≤ dim) (hq : q < dim) (ht : t < dim) (hqt : q ≠ t)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∃ M : Square dim, M * superOf dim S α F * Mᴴ
      = superOf dim S
          (fun x => if (maskPerm base p n (F x)) q && (maskPerm base p n (F x)) t
                    then -(α x) else α x) F :=
  ⟨_, oracle_half_masked dim base p n hfit (BasisAct.langCZ dim q t hq ht hqt) S α F⟩

/-- ⚠ **THE `α' = α` DEGENERACY IS REAL.**  At `mark = fun _ => false` the conclusion of
    `oracle_half` is discharged by the IDENTITY.  So `oracle_half` alone certifies nothing about the
    shipped oracle: what does the work is the `BasisAct … (signFlip mark) id` INPUT together with a
    proof that `mark` is inhabited. -/
theorem oracle_half_degenerates_at_empty_mark {dim : Nat}
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    (1 : Square dim) * superOf dim S α F * (1 : Square dim)ᴴ
      = superOf dim S (fun x => if (fun _ => false) (F x) then -(α x) else α x) F :=
  oracle_half (dim := dim) (M := 1) (mark := fun _ => false)
    ((BasisAct.one dim).congr (fun _ => by simp [signFlip]) (fun _ => rfl)) S α F

/-! ## §2. THE DIFFUSION HALF

`H^⊗n` is NOT a `BasisAct`: it sends one basis vector to a `2^n`-term sum, so §0 does not reach it.
Everything below is what the diffusion needs BESIDES that one fact, and all of it is PROVED. -/

/-! ### §2.1 `H^⊗n` on the band is Hermitian and involutive -/

theorem hMatrix_herm : (hMatrix)ᴴ = hMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hMatrix, Matrix.conjTranspose_apply]

/-- A `pad_u` on a wire OUTSIDE the band commutes with the whole band. -/
theorem pad_comm_bandMat (dim base j : Nat) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ k, (∀ i, i < k → base + i ≠ j) →
      pad_u dim j A * bandMat dim base k = bandMat dim base k * pad_u dim j A := by
  intro k
  induction k with
  | zero => intro _; rw [FormalRV.QParam.Ex1.bandMat_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
      intro hne
      rw [FormalRV.QParam.Ex1.bandMat_succ, ← Matrix.mul_assoc,
        pad_u_disjoint_comm' dim j (base + k) A hMatrix (fun h => hne k (by omega) h.symm),
        Matrix.mul_assoc, ih (fun i hi => hne i (by omega)), ← Matrix.mul_assoc]

/-- **(D1)** `H^⊗n` on the band is HERMITIAN.  ⚠ Needs NO fit hypothesis. -/
theorem bandMat_herm (dim base : Nat) :
    ∀ n, (bandMat dim base n)ᴴ = bandMat dim base n := by
  intro n
  induction n with
  | zero => rw [FormalRV.QParam.Ex1.bandMat_zero, Matrix.conjTranspose_one]
  | succ k ih =>
      rw [FormalRV.QParam.Ex1.bandMat_succ, Matrix.conjTranspose_mul, ih,
        pad_u_conjTranspose, hMatrix_herm,
        pad_comm_bandMat dim base (base + k) hMatrix k (fun i hi => by omega)]

/-- **(D2)** `H^⊗n` on the band is an INVOLUTION. -/
theorem bandMat_involutive (dim base : Nat) :
    ∀ n, base + n ≤ dim → bandMat dim base n * bandMat dim base n = 1 := by
  intro n
  induction n with
  | zero => intro _; rw [FormalRV.QParam.Ex1.bandMat_zero, Matrix.mul_one]
  | succ k ih =>
      intro hfit
      have hk : base + k < dim := by omega
      rw [FormalRV.QParam.Ex1.bandMat_succ]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (bandMat dim base k),
        ← pad_comm_bandMat dim base (base + k) hMatrix k (fun i hi => by omega),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, pad_u_mul_pad_u, hMatrix_mul_hMatrix,
        pad_u_id hk, Matrix.one_mul]
      exact ih (by omega)

/-! ### §2.2 The band labels are an orthonormal family, and `⟨ψ|x⟩ = 2^(-n/2)` -/

/-- `⟨g|f⟩ = 0` for distinct labels.  ⚠ Existed only INLINE inside
    `CircBornRail.trace_outerOf_of_ne`; re-derived because it is not exported.
    (Confirmed: `lean_local_search "f_to_vec_ortho"` returns no declaration.) -/
theorem f_to_vec_ortho (dim : Nat) (f g : Nat → Bool)
    (h : funbool_to_nat dim f ≠ funbool_to_nat dim g) :
    (f_to_vec dim g)ᴴ * f_to_vec dim f = 0 := by
  ext i j
  fin_cases i; fin_cases j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  simp only [Matrix.conjTranspose_apply, f_to_vec_apply]
  by_cases hf : b.val = funbool_to_nat dim f
  · have hgne : ¬ (b.val = funbool_to_nat dim g) := by rw [hf]; exact h
    simp [hgne]
  · simp [hf]

theorem bandAssign_orthonormal (dim base n y z : Nat) (hfit : base + n ≤ dim)
    (hy : y < 2 ^ n) (hz : z < 2 ^ n) :
    (f_to_vec dim (bandAssign base n y))ᴴ * f_to_vec dim (bandAssign base n z)
      = if y = z then 1 else 0 := by
  by_cases h : y = z
  · subst h
    rw [if_pos rfl]
    exact FormalRV.Shor.ProgramAdapters.CircPairRail.f_to_vec_unit dim _
  · rw [if_neg h]
    refine f_to_vec_ortho dim _ _ (fun hc => h ?_)
    exact (FormalRV.QParam.Ex1.f_to_vec_bandAssign_inj dim base n z y hfit hz hy
      (by unfold f_to_vec; rw [hc])).symm

theorem bandAssign_zero_idx (base n : Nat) : bandAssign base n 0 = (fun _ => false) := by
  funext j; simp only [bandAssign]; split <;> simp

theorem star_coeff (n : Nat) :
    star ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_div]
  exact Complex.conj_ofReal _

/-- **(D3)** every band label has the SAME overlap `2^(-n/2)` with the uniform vector.  ★ The ONLY
    place `f_to_vec_bandAssign_inj` is used. -/
theorem uniform_overlap (dim base n x : Nat) (hfit : base + n ≤ dim) (hx : x < 2 ^ n) :
    (uniformBand dim base n)ᴴ * f_to_vec dim (bandAssign base n x)
      = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  simp only [FormalRV.QParam.Ex1.uniformBand]
  rw [Matrix.conjTranspose_smul, star_coeff, Matrix.smul_mul, Matrix.conjTranspose_sum,
    Matrix.sum_mul]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [bandAssign_orthonormal dim base n x x hfit hx hx, if_pos rfl]
  · intro y hy hne
    rw [bandAssign_orthonormal dim base n y x hfit (Finset.mem_range.mp hy) hx, if_neg hne]
  · intro hx'; exact absurd (Finset.mem_range.mpr hx) hx'

/-! ### §2.3 The diagonal middle `X-band ⨾ mcz ⨾ X-band` -/

theorem bandAssign_band_bit (base n y i : Nat) (hi : i < n) :
    bandAssign base n y (base + i) = Nat.testBit y i := by
  simp only [bandAssign]
  rw [if_pos (by omega), show base + i - base = i by omega]

theorem bandZero_iff (base n y : Nat) (hy : y < 2 ^ n) :
    ((∀ i, i < n → bandAssign base n y (base + i) = false)) ↔ y = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < n
    · rw [← bandAssign_band_bit base n y i hi]; exact h i hi
    · exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · intro h i hi
    subst h
    rw [bandAssign_band_bit base n 0 i hi, Nat.zero_testBit]

/-- The diagonal middle acts on the band span by subtracting TWICE its `y = 0` component. -/
theorem mid_on_bandSpan (dim base n : Nat) (Dmid : Square dim)
    (hDmid : ∀ g : Nat → Bool, Dmid * f_to_vec dim g
      = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g)
    (c : Nat → ℂ) :
    Dmid * (∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandAssign base n y))
      = (∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandAssign base n y))
        - ((2 : ℂ) * c 0) • f_to_vec dim (bandAssign base n 0) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hone : ∑ y ∈ Finset.range (2 ^ n),
      ((if y = 0 then (2 : ℂ) * c 0 else 0) • f_to_vec dim (bandAssign base n y))
      = ((2 : ℂ) * c 0) • f_to_vec dim (bandAssign base n 0) := by
    rw [Finset.sum_eq_single 0]
    · rw [if_pos rfl]
    · intro b _ hne; rw [if_neg hne, zero_smul]
    · intro h; exact absurd (Finset.mem_range.mpr hpos) h
  rw [Matrix.mul_sum, ← hone, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Matrix.mul_smul, hDmid]
  by_cases hy0 : y = 0
  · subst hy0
    rw [if_pos ((bandZero_iff base n 0 hpos).mpr rfl), if_pos rfl]
    module
  · rw [if_neg (fun hcon => hy0 ((bandZero_iff base n y (Finset.mem_range.mp hy)).mp hcon)),
      if_neg hy0]
    module

/-! ### §2.4 Reading off the `y = 0` coefficient, and the basis-level diffusion -/

theorem c_zero_eq (dim base n x : Nat) (hfit : base + n ≤ dim) (hx : x < 2 ^ n) (c : Nat → ℂ)
    (hc : bandMat dim base n * f_to_vec dim (bandAssign base n x)
        = ∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandAssign base n y)) :
    c 0 = (1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h1 : (f_to_vec dim (bandAssign base n 0))ᴴ * bandMat dim base n
      = (uniformBand dim base n)ᴴ := by
    rw [← FormalRV.QParam.Ex1.bandMat_on_zeros_norm dim base n hfit,
      Matrix.conjTranspose_mul, bandMat_herm, bandAssign_zero_idx]
    rfl
  have key : (f_to_vec dim (bandAssign base n 0))ᴴ
      * (bandMat dim base n * f_to_vec dim (bandAssign base n x))
      = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [← Matrix.mul_assoc, h1, uniform_overlap dim base n x hfit hx]
  rw [hc, Matrix.mul_sum] at key
  have key2 : ∑ y ∈ Finset.range (2 ^ n),
      (f_to_vec dim (bandAssign base n 0))ᴴ * (c y • f_to_vec dim (bandAssign base n y))
      = c 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [Finset.sum_eq_single 0]
    · rw [Matrix.mul_smul, bandAssign_orthonormal dim base n 0 0 hfit hpos hpos, if_pos rfl]
    · intro b hb hne
      rw [Matrix.mul_smul,
        bandAssign_orthonormal dim base n 0 b hfit hpos (Finset.mem_range.mp hb),
        if_neg (fun h => hne h.symm), smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hpos) h
  rw [key2] at key
  have hfin := congrFun (congrFun key 0) 0
  simpa using hfin

theorem scalar_fact (n : Nat) :
    ((2 : ℂ) * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))
      = (2 : ℂ) / ((2 : ℂ) ^ n) := by
  have hs : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)
      = (2 : ℂ) ^ n := by
    have h : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
      Real.mul_self_sqrt (by positivity)
    exact_mod_cast h
  have hinv : ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))
      = (1 : ℂ) / ((2 : ℂ) ^ n) := by
    rw [div_mul_div_comm, one_mul, hs]
  calc ((2 : ℂ) * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)))
          * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))
      = (2 : ℂ) * (((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))
          * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) := by ring
    _ = (2 : ℂ) * ((1 : ℂ) / ((2 : ℂ) ^ n)) := by rw [hinv]
    _ = (2 : ℂ) / ((2 : ℂ) ^ n) := by ring

/-- ★★★★★ **THE BASIS-LEVEL DIFFUSION**, from the band-span expansion of `H^⊗n |x⟩`.
    `H (I − 2P₀) H |x⟩ = |x⟩ − (2/2^n) ∑_y |y⟩` — inversion about the mean, one basis vector at a
    time.  ⚠ `Dmid`'s sign flip is on "the BAND is all-zero", NOT on "ALL `dim` wires are zero". -/
theorem diffusion_from_bandSpan (dim base n : Nat) (hfit : base + n ≤ dim)
    (Dmid : Square dim)
    (hDmid : ∀ g : Nat → Bool, Dmid * f_to_vec dim g
      = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g)
    (x : Nat) (hx : x < 2 ^ n) (c : Nat → ℂ)
    (hc : bandMat dim base n * f_to_vec dim (bandAssign base n x)
        = ∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandAssign base n y)) :
    (bandMat dim base n * Dmid * bandMat dim base n) * f_to_vec dim (bandAssign base n x)
      = f_to_vec dim (bandAssign base n x)
        - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
            ∑ y ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n y) := by
  have hc0 := c_zero_eq dim base n x hfit hx c hc
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hc, mid_on_bandSpan dim base n Dmid hDmid c, ← hc,
    Matrix.mul_sub, ← Matrix.mul_assoc, bandMat_involutive dim base n hfit, Matrix.one_mul,
    Matrix.mul_smul, bandAssign_zero_idx,
    show f_to_vec dim (fun _ => false) = zeroKet dim from rfl,
    FormalRV.QParam.Ex1.bandMat_on_zeros_norm dim base n hfit, hc0,
    FormalRV.QParam.Ex1.uniformBand, ← scalar_fact n]
  congr 1
  module

/-! ### §2.5 ★★★★★★ THE DIFFUSION AT `superOf` LEVEL — INVERSION ABOUT THE MEAN

⚠ **THE INDEX SET IS FORCED.**  It is `Finset.range (2^n)`, NOT an arbitrary `S`.  On a proper
subset the diffusion's output is supported OUTSIDE `S` (every absent label picks up `2μ`), so
"the SAME index set" is FALSE unless `S` is the whole band.  Hence `S.card = 2^n` and `μ` is
`(∑ α)/2^n`, not `(∑ α)/S.card` for an arbitrary `S`.

⚠ **THE SIGN.**  The circuit gives `α − 2μ`, not `2μ − α`.  The two `superOf`s agree (a global
phase cancels in `α x · conj (α y)`), but the VECTOR-level statement carries the minus sign.
★ That parenthetical is PROVED in §6 (`superOf_neg`); it was prose here. -/
theorem diffusion_on_superOf (dim base n : Nat) (Ddiff : Square dim) (α : Nat → ℂ)
    (hD : ∀ x ∈ Finset.range (2 ^ n), Ddiff * f_to_vec dim (bandAssign base n x)
      = f_to_vec dim (bandAssign base n x)
        - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
            ∑ z ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n z)) :
    Ddiff * superOf dim (Finset.range (2 ^ n)) α (bandAssign base n) * Ddiffᴴ
      = superOf dim (Finset.range (2 ^ n))
          (fun x => α x - 2 * ((∑ y ∈ Finset.range (2 ^ n), α y) / ((2 : ℂ) ^ n)))
          (bandAssign base n) := by
  have hket : Ddiff * (∑ x ∈ Finset.range (2 ^ n), α x • f_to_vec dim (bandAssign base n x))
      = ∑ x ∈ Finset.range (2 ^ n),
          (α x - 2 * ((∑ y ∈ Finset.range (2 ^ n), α y) / ((2 : ℂ) ^ n)))
            • f_to_vec dim (bandAssign base n x) := by
    rw [Matrix.mul_sum]
    have hL : ∀ x ∈ Finset.range (2 ^ n),
        Ddiff * (α x • f_to_vec dim (bandAssign base n x))
          = α x • f_to_vec dim (bandAssign base n x)
            - (α x * ((2 : ℂ) / ((2 : ℂ) ^ n)))
              • ∑ z ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n z) := by
      intro x hx; rw [Matrix.mul_smul, hD x hx]; module
    have hR : ∀ x ∈ Finset.range (2 ^ n),
        (α x - 2 * ((∑ y ∈ Finset.range (2 ^ n), α y) / ((2 : ℂ) ^ n)))
            • f_to_vec dim (bandAssign base n x)
          = α x • f_to_vec dim (bandAssign base n x)
            - (2 * ((∑ y ∈ Finset.range (2 ^ n), α y) / ((2 : ℂ) ^ n)))
              • f_to_vec dim (bandAssign base n x) := by
      intro x _; module
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
    congr 1
    congr 1
    rw [← Finset.sum_mul]
    ring
  rw [superOf_eq_ket, conj_outer, hket, superOf_eq_ket]

/-! ## §3. ★★★ THE RESIDUAL — ONE NAMED LEMMA -/

/-- ★★★★★★ **THE REMAINING MATHEMATICAL FACT IN L1.**

    `H^⊗n` maps a band basis state INTO THE SPAN of the band's basis states.  ⚠ Note how WEAK this
    is: the coefficients `c` are EXISTENTIAL — the Walsh–Hadamard SIGNS `(-1)^⟨x,y⟩` are NOT needed,
    and neither is character orthogonality.  §2 recovers the only coefficient it uses (`c 0`) from
    `bandMat_herm` + `uniform_overlap`.

    The repo has `Ex1.bandMat_on_zeros_norm`, which is exactly the `x = 0` instance.
    ⚠ It is TRUE (so §4 is not vacuous), but it is NOT the only gap — see §6. -/
def BandSpan : Prop :=
  ∀ (dim base n x : Nat), base + n ≤ dim → x < 2 ^ n →
    ∃ c : Nat → ℂ,
      bandMat dim base n * f_to_vec dim (bandAssign base n x)
        = ∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandAssign base n y)

/-- ★★★★★★ **L1(b) — THE DIFFUSION HALF, CONDITIONAL ON `BandSpan` AND ON `hDmid`.**
    ⚠ The original header said "AND NOTHING ELSE"; `hDmid` is a second hypothesis.  §6 inhabits
    it from language gates at band width ≤ 2. -/
theorem diffusion_half_of_bandSpan (hBS : BandSpan)
    (dim base n : Nat) (hfit : base + n ≤ dim) (Dmid : Square dim)
    (hDmid : ∀ g : Nat → Bool, Dmid * f_to_vec dim g
      = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g)
    (α : Nat → ℂ) :
    (bandMat dim base n * Dmid * bandMat dim base n)
        * superOf dim (Finset.range (2 ^ n)) α (bandAssign base n)
        * (bandMat dim base n * Dmid * bandMat dim base n)ᴴ
      = superOf dim (Finset.range (2 ^ n))
          (fun x => α x - 2 * ((∑ y ∈ Finset.range (2 ^ n), α y) / ((2 : ℂ) ^ n)))
          (bandAssign base n) := by
  refine diffusion_on_superOf dim base n _ α (fun x hx => ?_)
  obtain ⟨c, hc⟩ := hBS dim base n x hfit (Finset.mem_range.mp hx)
  exact diffusion_from_bandSpan dim base n hfit Dmid hDmid x (Finset.mem_range.mp hx) c hc

/-! ## §4. ★★★★★★ THE ITERATE — §1 ∘ §2 -/

/-- **ONE GROVER ITERATE MAPS `superOf` TO `superOf`, SAME INDEX SET, SAME LABEL MAP.**

    Oracle: `X-mask ⨾ D ⨾ X-mask` with `D` a sign flip at `mark`.
    Diffusion: `H-band ⨾ Dmid ⨾ H-band` with `Dmid` a sign flip at "the band is all-zero".

    New amplitude, written out:
      `α₁ x = if mark (maskPerm base p n (bandAssign base n x)) then -(α x) else α x`
      `α' x = α₁ x − 2·(∑ α₁)/2^n`.

    ⚠ The original header read "Conditional on `BandSpan` (§3) ONLY".  That is FALSE: `hD` and
    `hDmid` are hypotheses too.  `hD` is inhabited by `oracle_half_is_inhabited`; `hDmid` is
    inhabited in §6 at band width ≤ 2.  See `grover_iterate_language_n2` for the version whose
    only remaining hypothesis really is `BandSpan`. -/
theorem grover_iterate_on_superOf (hBS : BandSpan)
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
          (bandAssign base n) := by
  rw [oracle_half_masked dim base p n hfit hD (Finset.range (2 ^ n)) α (bandAssign base n)]
  exact diffusion_half_of_bandSpan hBS dim base n hfit Dmid hDmid _

/-! ## §5. THE GATE (original ten). -/

#print axioms oracle_half_masked
#print axioms oracle_half_is_inhabited
#print axioms oracle_half_degenerates_at_empty_mark
#print axioms bandMat_herm
#print axioms bandMat_involutive
#print axioms uniform_overlap
#print axioms diffusion_from_bandSpan
#print axioms diffusion_on_superOf
#print axioms diffusion_half_of_bandSpan
#print axioms grover_iterate_on_superOf

/-! ## §6. ★ AUDIT ADDITIONS -/

/-! ### §6.1 The §2.5 sign claim, discharged.

§2.5's docstring asserted "a global phase cancels in `α x · conj (α y)`" as PROSE.  It is true,
and here it is.  This is what licenses reading the circuit's `α − 2μ` as the design's `2μ − α`. -/
theorem superOf_neg (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    superOf dim S (fun x => -(α x)) F = superOf dim S α F := by
  show (∑ x ∈ S, ∑ y ∈ S, ((-(α x)) * star (-(α y))) • outerOf dim (F x) (F y)) = _
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  congr 1
  rw [star_neg]
  ring

/-! ### §6.2 "the single marked label", discharged.

§1.3's docstring asserted that with `p i = Nat.testBit s i` the masked mark picks out exactly the
label `s`.  That was PROSE.  Proved here, ∀-parametrically in `base`, `n`, `s`, `x`. -/
theorem masked_bit (base n s x i : Nat) (hi : i < n) :
    maskPerm base (Nat.testBit s) n (bandAssign base n x) (base + i) = true
      ↔ Nat.testBit x i = Nat.testBit s i := by
  simp only [maskPerm]
  rw [show base + i - base = i by omega]
  by_cases hs : Nat.testBit s i = false
  · rw [if_pos ⟨by omega, by omega, hs⟩, bandAssign_band_bit base n x i hi, hs]
    cases hx : Nat.testBit x i <;> simp
  · simp only [Bool.not_eq_false] at hs
    rw [if_neg (by intro h; rw [hs] at h; exact Bool.noConfusion h.2.2),
      bandAssign_band_bit base n x i hi, hs]

/-- ★★★ **THE ORACLE MARKS EXACTLY ONE LABEL.**  `mark` = "every band wire set" (the `mcz` mark),
    `p i = testBit s i` (X-mask the zero bits of `s`).  The masked mark holds at
    `bandAssign base n x` **iff `x = s`**.  This is the non-vacuity control §1.4 was missing:
    `oracle_half_degenerates_at_empty_mark` shows the mark CAN be empty; this shows the SHIPPED
    mark is a singleton. -/
theorem masked_marks_exactly_one (base n s x : Nat) (hs : s < 2 ^ n) (hx : x < 2 ^ n) :
    (∀ i, i < n → maskPerm base (Nat.testBit s) n (bandAssign base n x) (base + i) = true)
      ↔ x = s := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact (masked_bit base n s x i hi).mp (h i hi)
    · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · intro h i hi
    exact (masked_bit base n s x i hi).mpr (by rw [h])

/-! ### §6.3 ★★★ THE SECOND GAP — `hDmid`.

`MidSpec dim base n Dmid` is LITERALLY the `hDmid` hypothesis of `diffusion_half_of_bandSpan` and
`grover_iterate_on_superOf`.  ⚠ Note the `±1` is at type **ℤ** (zsmul): the literal in the original
statement is unconstrained by `•`, so it defaults to ℤ, not ℂ.  Harmless, but any restatement must
match it.

`hDmid` is a diagonal ±1 unitary whose `-1` locus is "the whole band is zero" — i.e. an
`n`-controlled Z conjugated by X's.  The repo has NO matrix semantics for a multi-controlled Z
(`grep` finds `mcz` only as SYNTAX in `FormalRV/QParamSpec/Grover.lean` and `GateLang.lean`; no
`multi_controlled` / `mcz_eval` under `FormalRV/`).  So `hDmid` is inhabited from real language
gates only up to band width 2, and closing it ∀ n is a SECOND residual of comparable size to
`BandSpan`.  It is NOT unsatisfiable, so §4 is conditional-but-not-vacuous. -/
def MidSpec (dim base n : Nat) (Dmid : Square dim) : Prop :=
  ∀ g : Nat → Bool, Dmid * f_to_vec dim g
    = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g

theorem midSpec_of_basisAct {dim base n : Nat} {M : Square dim} {mark : (Nat → Bool) → Bool}
    (h : BasisAct dim M (signFlip mark) id)
    (hm : ∀ g, mark g = true ↔ (∀ i, i < n → g (base + i) = false)) :
    MidSpec dim base n M := by
  intro g
  have hg : M * f_to_vec dim g = signFlip mark g • f_to_vec dim g := h g
  rw [hg]
  by_cases hmk : mark g = true
  · rw [show signFlip mark g = (-1 : ℂ) from by simp [signFlip, hmk],
      if_pos ((hm g).mp hmk)]
    simp
  · rw [show signFlip mark g = (1 : ℂ) from by simp [signFlip, hmk],
      if_neg (fun hc => hmk ((hm g).mpr hc))]
    simp

/-- ⚠ Band width 0: inhabited, but DEGENERATE — the "diffusion" is `-1` times the identity, and
    `Finset.range (2^0)` is a single label.  Recorded so the `n = 0` arm cannot be mistaken for
    evidence. -/
theorem midSpec_zero (dim base : Nat) : MidSpec dim base 0 (-1) := by
  intro g
  rw [if_pos (fun i hi => absurd hi (Nat.not_lt_zero i)), Matrix.neg_mul, Matrix.one_mul]
  simp

/-- Band width 1: inhabited by the language's own `Z`, X-masked. -/
theorem midSpec_one (dim base : Nat) (hfit : base + 1 ≤ dim) :
    ∃ D : Square dim, MidSpec dim base 1 D := by
  refine ⟨_, midSpec_of_basisAct
    (BasisAct.maskedOracle dim base (fun _ => false) 1 hfit
      (BasisAct.langZ dim base (by omega))) (fun g => ?_)⟩
  simp only [maskPerm]
  rw [if_pos ⟨by omega, by omega, trivial⟩]
  constructor
  · intro h i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [Nat.add_zero]
    by_cases hb : g base = true
    · rw [hb] at h; simp at h
    · simpa using hb
  · intro h
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0]
    simp

/-- ★ Band width 2: inhabited by the language's own `CZ`, X-masked.  This is the largest band at
    which `hDmid` currently has a circuit-level witness. -/
theorem midSpec_two (dim base : Nat) (hfit : base + 2 ≤ dim) :
    ∃ D : Square dim, MidSpec dim base 2 D := by
  refine ⟨_, midSpec_of_basisAct
    (BasisAct.maskedOracle dim base (fun _ => false) 2 hfit
      (BasisAct.langCZ dim base (base + 1) (by omega) (by omega) (by omega))) (fun g => ?_)⟩
  simp only [maskPerm]
  rw [if_pos ⟨by omega, by omega, trivial⟩, if_pos ⟨by omega, by omega, trivial⟩]
  constructor
  · intro h i hi
    have hb : g base = false := by
      by_cases hb : g base = true
      · rw [hb] at h; simp at h
      · simpa using hb
    have hc : g (base + 1) = false := by
      by_cases hc : g (base + 1) = true
      · rw [hc] at h; simp at h
      · simpa using hc
    interval_cases i
    · rw [Nat.add_zero]; exact hb
    · exact hc
  · intro h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, h1]
    simp

/-! ### §6.4 ★★★★ THE ITERATE WHOSE ONLY HYPOTHESIS IS `BandSpan`.

Both the oracle kernel `D` and the diffusion middle `Dmid` are discharged by REAL language gates
(`CZ` at wires `base`, `base+1`, X-masked).  What remains is `BandSpan` and nothing else — which is
what §4 claimed for all `n` but could only deliver here. -/
theorem grover_iterate_language_n2 (hBS : BandSpan) (dim base : Nat) (hfit : base + 2 ≤ dim)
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
            (bandAssign base 2) := by
  obtain ⟨Dmid, hDmid⟩ := midSpec_two dim base hfit
  exact ⟨_, _, grover_iterate_on_superOf hBS dim base 2 hfit p
    (BasisAct.langCZ dim base (base + 1) (by omega) (by omega) (by omega)) Dmid hDmid α⟩

/-! ### §6.5 The §6 gate. -/

#print axioms superOf_neg
#print axioms masked_bit
#print axioms masked_marks_exactly_one
#print axioms midSpec_of_basisAct
#print axioms midSpec_zero
#print axioms midSpec_one
#print axioms midSpec_two
#print axioms grover_iterate_language_n2

end FormalRV.QParamSpec.Grover.L1

/-! ## §7.  THE VERIFIER GATE -/

#verify_clean FormalRV.QParamSpec.Grover.L1.grover_iterate_on_superOf
#verify_clean FormalRV.QParamSpec.Grover.L1.diffusion_half_of_bandSpan
#verify_clean FormalRV.QParamSpec.Grover.L1.diffusion_on_superOf
#verify_clean FormalRV.QParamSpec.Grover.L1.superOf_transport
#verify_clean FormalRV.QParamSpec.Grover.L1.oracle_half_is_inhabited
#verify_clean FormalRV.QParamSpec.Grover.L1.oracle_half_degenerates_at_empty_mark
#verify_clean FormalRV.QParamSpec.Grover.L1.grover_iterate_language_n2
#verify_clean FormalRV.QParamSpec.Grover.L1.masked_marks_exactly_one
