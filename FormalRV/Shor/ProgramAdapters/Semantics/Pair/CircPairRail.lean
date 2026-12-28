import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.ControlsAndDemo
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Verifier.ProofGate

/-!
# Channel actions on outer products `|f⟩⟨g|`

Channel theorems stated on `pureOf dim f` see only the diagonal, so this module states them on the
outer product `outerOf f g = |f⟩⟨g|`, which linearity carries to every superposition. Conjugation
plus a known diagonal determines the pair action, because equal rank-one projectors give vectors
equal up to a unit phase (`vec_eq_smul_of_outer_eq`, `pair_of_diag_and_conj`), so every reversible
`dRev` circuit has a pair channel (`dRev_pair_channel`) and transports an arbitrary superposition
`superOf` with its amplitudes (`dRev_superposition`). The measured leaves are treated one by one:
`.cif` keeps a block only when both labels agree on the guard (`cif_pair_channel`, `cifKappa`,
`cif_kills_disagreeing_guards`), the `mz` and X-basis `mx` release cells map `|f⟩⟨g|` to
`[f j = g j]·|f[j:=0]⟩⟨g[j:=0]|` by different mechanisms (`mzChan_pair`, `mxChanX_pair`,
`mzChan_mxChanX_agree_on_pairs`), and the conditional-`Z` vent loop is lowered and given its pair
action (`ventLoop_toBaseCom`, `ventLoop_pair`). For a release whose fixup carries a diagonal phase
`ω`, the coefficient `½(1 + ε_f·ε_g·ω(f[j:=1])·conj(ω(g[j:=1])))`, with `ε_f = (-1)^(f j)`, kills
only disagreement at the released wire and does not dephase in general
(`mxRzCell_kills_wire_only_disagreement`, `mxRzCell_does_not_dephase_in_general`); the parts such a
cell is assembled from are `dPhase_pair`, `pair_useq` and `embedU_H_then_pair`. There is no
induction over `seq`, loops and `embed` for whole `dFrag` circuits here; `pair_useq` is the `seq`
rule.

The coefficient `½(1 + …)` is not the channel of `mxRzCell`: the cell records into its own wire,
so its `cif` reads a wire the measurement has just reset and the fixup never runs
(`mxRzCell_fixup_is_guarded_by_its_own_reset`, §6e and §6f). It is the channel a release with a
record slot distinct from the released wire would have, and no channel theorem for that cell is
proved here. -/

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.CircPairRail

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open Matrix

/-! ## §1. The outer product, and its diagonal slice -/

/-- `|f⟩⟨g|`. Taking `g = f` gives `pureOf`. -/
noncomputable def outerOf (dim : Nat) (f g : Nat → Bool) : DensityMat dim :=
  f_to_vec dim f * (f_to_vec dim g)ᴴ

/-- At `f = g` the outer product is `pureOf`. -/
theorem outerOf_self (dim : Nat) (f : Nat → Bool) : outerOf dim f f = pureOf dim f := rfl

/-! ## §2. Basis vectors are unit vectors, as a matrix identity -/

/-- `⟨f|f⟩ = 1`, in the `1 × 1` matrix form the algebra below needs.  (`Pure_State_Vector_f_to_vec`
    states the same fact as a sum of `normSq`s, which is not the form that composes with
    `Matrix.mul_assoc`.) -/
theorem f_to_vec_unit (dim : Nat) (f : Nat → Bool) :
    (f_to_vec dim f)ᴴ * f_to_vec dim f = 1 := by
  ext i j
  fin_cases i; fin_cases j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩ : Fin (2 ^ dim))]
  · simp [Matrix.conjTranspose_apply, f_to_vec_apply]
  · intro b _ hb
    have : b.val ≠ funbool_to_nat dim f := fun h => hb (Fin.ext h)
    simp [Matrix.conjTranspose_apply, f_to_vec_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `|f⟩⟨f| ≠ 0` — needed to cancel a scalar below, and true because `|f⟩` is a unit vector. -/
theorem outerOf_self_ne_zero (dim : Nat) (f : Nat → Bool) : outerOf dim f f ≠ 0 := by
  intro h
  have h1 : (f_to_vec dim f) * ((f_to_vec dim f)ᴴ * f_to_vec dim f) = 0 := by
    rw [← Matrix.mul_assoc]
    show outerOf dim f f * f_to_vec dim f = 0
    rw [h, Matrix.zero_mul]
  rw [f_to_vec_unit, Matrix.mul_one] at h1
  exact f_to_vec_ne_zero dim f h1

/-! ## §3. The key algebraic step

If two vectors have the same outer product with themselves, they differ by a unit scalar.  This
turns a statement about basis states into a statement about pairs (§4). -/

/-- **Equal rank-one projectors ⇒ equal vectors up to a unit phase.**

    `v vᴴ = w wᴴ` with `w` a unit vector forces `v = ω • w` with `|ω| = 1`.

    Right-multiplying the hypothesis by `w` turns the rank-one equation into a linear one, and
    substituting back determines `|ω|`. -/
theorem vec_eq_smul_of_outer_eq {N : Nat} (v w : Matrix (Fin N) (Fin 1) ℂ)
    (hw : wᴴ * w = 1) (h : v * vᴴ = w * wᴴ) :
    ∃ ω : ℂ, v = ω • w ∧ ω * star ω = 1 := by
  classical
  -- `w ≠ 0`, since a zero vector has zero self-inner-product.
  have hw0 : w ≠ 0 := by
    intro hz; rw [hz] at hw; simp at hw
  -- Right-multiply the hypothesis by `w`.
  have key : v * (vᴴ * w) = w := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hw, Matrix.mul_one]
  -- A `1 × 1` matrix is a scalar.
  set c : ℂ := (vᴴ * w) 0 0 with hc
  have hscal : vᴴ * w = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [hc]
  have hcv : c • v = w := by
    rw [← key, hscal, Matrix.mul_smul, Matrix.mul_one]
  -- Substituting back into the hypothesis isolates `|c|²`.
  have hcc : (c * star c) • (v * vᴴ) = v * vᴴ := by
    have e : w * wᴴ = (c * star c) • (v * vᴴ) := by
      rw [← hcv, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← e, ← h]
  have hvv : v * vᴴ ≠ 0 := by
    rw [h]; intro hz
    exact hw0 (by rw [← Matrix.mul_one w, ← hw, ← Matrix.mul_assoc, hz, Matrix.zero_mul])
  have hcc1 : c * star c = 1 := by
    by_contra hne
    apply hvv
    have : (c * star c - 1) • (v * vᴴ) = 0 := by
      rw [sub_smul, hcc, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact h2
  have hcne : c ≠ 0 := by
    intro hz; rw [hz] at hcc1; simp at hcc1
  have hsc : star c = c⁻¹ := eq_inv_of_mul_eq_one_right hcc1
  refine ⟨c⁻¹, ?_, ?_⟩
  · rw [← hcv, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  · rw [star_inv₀, hsc, inv_inv, inv_mul_cancel₀ hcne]

/-! ## §4. Conjugation + a known diagonal ⇒ the pair action -/

/-- **The pair channel, from the conjugation form and the diagonal.**

    A channel of conjugation form whose diagonal is a known relabelling `π` acts on every outer
    product `|f⟩⟨g|` as `ω(f)·conj(ω(g)) · |πf⟩⟨πg|`, with every `ω` of modulus one.

    Nothing is assumed about `M` beyond the conjugation form — in particular `M` need not be
    unitary, and the degenerate `M = 0` case is excluded automatically by the diagonal hypothesis
    (which forces `M|f⟩ ≠ 0`). Setting `g = f` recovers the diagonal statement, because
    `ω f * star (ω f) = 1`. -/
theorem pair_of_diag_and_conj (dim : Nat) (C : BaseCom dim) (M : Square dim)
    (hconj : ∀ ρ : DensityMat dim, c_eval C ρ = M * ρ * Mᴴ)
    (π : (Nat → Bool) → (Nat → Bool))
    (hdiag : ∀ f, c_eval C (pureOf dim f) = pureOf dim (π f)) :
    ∃ ω : (Nat → Bool) → ℂ, (∀ f, ω f * star (ω f) = 1) ∧
      ∀ f g, c_eval C (outerOf dim f g)
        = (ω f * star (ω g)) • outerOf dim (π f) (π g) := by
  classical
  have hstep : ∀ f, ∃ w : ℂ, M * f_to_vec dim f = w • f_to_vec dim (π f) ∧ w * star w = 1 := by
    intro f
    refine vec_eq_smul_of_outer_eq _ _ (f_to_vec_unit dim (π f)) ?_
    have := hdiag f
    rw [hconj] at this
    calc (M * f_to_vec dim f) * (M * f_to_vec dim f)ᴴ
        = M * pureOf dim f * Mᴴ :=
          -- `MeasuredANDUncompute.conj_outer_product`
          (FormalRV.Shor.MeasuredANDUncompute.conj_outer_product M (f_to_vec dim f)).symm
      _ = pureOf dim (π f) := this
  choose ω hω hmod using hstep
  refine ⟨ω, hmod, fun f g => ?_⟩
  rw [hconj]
  calc M * outerOf dim f g * Mᴴ
      = (M * f_to_vec dim f) * (M * f_to_vec dim g)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [outerOf, Matrix.mul_assoc]
    _ = (ω f * star (ω g)) • outerOf dim (π f) (π g) := by
        rw [hω f, hω g, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rfl

/-! ## §5. The reversible fragment on pairs -/

/-- **Every `dRev` circuit has a pair channel.**

    At every width, offset and environment, under its wire conditions, such a circuit sends `|f⟩⟨g|`
    to a unit multiple of `|dSem f⟩⟨dSem g|`. The proof combines `dRev_channel_is_conjugation` with
    `dFrag_channel_dSem` through §4.

    `dRev` excludes `.cif`, `.measure` and `.H`, hence all three release cells
    (`dRev_refuses_measurement_and_feedforward`). §6 treats those. -/
theorem dRev_pair_channel (dim : Nat) (hd : 0 < dim) (c : Circ) (hrev : dRev c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hsafe : dSafe dim off c env aenv) :
    ∃ (C : BaseCom dim) (ω : (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ f, ω f * star (ω f) = 1)
      ∧ ∀ f g, c_eval C (outerOf dim f g)
          = (ω f * star (ω g)) • outerOf dim (dSem aenv off c env f) (dSem aenv off c env g) := by
  obtain ⟨C, M, hC, hconj⟩ := dRev_channel_is_conjugation dim c hrev aenv env off
  obtain ⟨C', hC', hdiag⟩ := dFrag_channel_dSem dim hd c (dRev_dFrag c hrev) aenv env off hsafe
  have hCC : C' = C := by
    have hx := hC'
    rw [hC] at hx
    exact (Option.some.inj hx).symm
  subst hCC
  obtain ⟨ω, hmod, hpair⟩ :=
    pair_of_diag_and_conj dim _ M hconj (fun f => dSem aenv off c env f) hdiag
  exact ⟨_, ω, hC', hmod, hpair⟩

/-- §5 at `g = f` gives the conclusion of `dFrag_channel_dSem`. -/
theorem dRev_pair_channel_diagonal_agrees (dim : Nat) (hd : 0 < dim) (c : Circ)
    (hrev : dRev c = true) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hsafe : dSafe dim off c env aenv) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
      ∧ ∀ f, c_eval C (pureOf dim f) = pureOf dim (dSem aenv off c env f) := by
  obtain ⟨C, ω, hC, hmod, hpair⟩ := dRev_pair_channel dim hd c hrev aenv env off hsafe
  refine ⟨C, hC, fun f => ?_⟩
  rw [← outerOf_self, hpair f f, hmod f, one_smul, outerOf_self]

/-! ## §5b. Superpositions

Linearity of `c_eval` over finite sums (`c_eval_finset_sum`, `c_eval_smul`) turns the pair statement
into a statement about an arbitrary superposed input. -/

/-- The density matrix of the pure superposition `∑ x ∈ S, α x • |F x⟩`, written as the double sum
    of outer products it expands to.  Neither normalisation nor injectivity of `F` is assumed. -/
noncomputable def superOf (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (F : ι → (Nat → Bool)) : DensityMat dim :=
  ∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)

theorem superOf_congr {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F G : ι → Nat → Bool) (h : ∀ i ∈ S, F i = G i) : superOf dim S α F = superOf dim S α G := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

theorem superOf_map {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (C : BaseCom dim) (π : (Nat → Bool) → Nat → Bool)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      c_eval C (outerOf dim (F x) (F y)) = outerOf dim (π (F x)) (π (F y))) :
    c_eval C (superOf dim S α F) = superOf dim S α (fun x ↦ π (F x)) := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, h x hx y hy]

theorem superOf_congr_amp {ι : Type} (dim : Nat) (S : Finset ι) (α β : ι → ℂ)
    (F : ι → Nat → Bool) (h : ∀ i ∈ S, α i = β i) : superOf dim S α F = superOf dim S β F := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

/-- At a single label the superposition is the pure state. -/
theorem superOf_singleton (dim : Nat) {ι : Type} [DecidableEq ι] (x : ι) (F : ι → (Nat → Bool)) :
    superOf dim ({x} : Finset ι) (fun _ => 1) F = pureOf dim (F x) := by
  simp [superOf, outerOf_self]

/-- `superOf` as one sum over ordered pairs of labels. -/
theorem superOf_pairs {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) :
    superOf dim S α F = ∑ p ∈ S ×ˢ S, (α p.1 * star (α p.2)) • outerOf dim (F p.1) (F p.2) := by
  unfold superOf
  rw [Finset.sum_product]

/-- **A `dRev` circuit transports an arbitrary superposition.**

    Input `∑ x ∈ S, α x • |F x⟩`; output `∑ x ∈ S, (α x · ω (F x)) • |dSem (F x)⟩`.  The labels move
    by `dSem`, and each branch picks up a phase `ω` of modulus one. The theorem says that such an
    `ω` exists and does not give its value. -/
theorem dRev_superposition (dim : Nat) (hd : 0 < dim) (c : Circ) (hrev : dRev c = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hsafe : dSafe dim off c env aenv)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∃ (C : BaseCom dim) (ω : (Nat → Bool) → ℂ),
      c.toBaseCom aenv dim env off = some C
      ∧ (∀ f, ω f * star (ω f) = 1)
      ∧ c_eval C (superOf dim S α F)
          = superOf dim S (fun x => α x * ω (F x))
              (fun x => dSem aenv off c env (F x)) := by
  obtain ⟨C, ω, hC, hmod, hpair⟩ := dRev_pair_channel dim hd c hrev aenv env off hsafe
  refine ⟨C, ω, hC, hmod, ?_⟩
  show c_eval C (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) = _
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [c_eval_smul, hpair (F x) (F y), smul_smul]
  congr 1
  rw [star_mul']
  ring

/-! ## §6. The measured leaves

`dFrag` is `dRev` plus three constructs:

  1. `.cif c b`, which lowers to `Com.meas` and branches on the wire `c`;
  2. the `isMz` release cell, `measure q ; cif (X q)`;
  3. the `isMx` and `isMxRz` release cells, the same with an `H` (and a phase fixup) in front.

A projector on the measured wire annihilates `|f⟩⟨g|` when `f` and `g` disagree there, so the
coefficient of a pair can be `0`. -/

/-- If both branches of a `Com.meas` send their projected input to `0`, the whole node sends `ρ` to
`0`. This is the case for `|f⟩⟨g|` when the labels disagree on the measured wire, because then both
projections vanish. -/
theorem meas_pair_vanishes (dim : Nat) (n : Nat) (t e : BaseCom dim) (ρ : DensityMat dim)
    (h1 : c_eval t (FormalRV.Framework.BaseUCom.proj n dim true * ρ *
      (FormalRV.Framework.BaseUCom.proj n dim true).conjTranspose) = 0)
    (h0 : c_eval e (FormalRV.Framework.BaseUCom.proj n dim false * ρ *
      (FormalRV.Framework.BaseUCom.proj n dim false).conjTranspose) = 0) :
    c_eval (Com.meas n t e) ρ = 0 := by
  rw [c_eval_meas, h1, h0, add_zero]

/-! ## §6b. The conditional `.cif`

It lowers to `Com.meas c b' cskip`. Its pair action has the body's coefficient, or `1`, when the two
labels agree on the guard wire, and is zero when they do not. -/

/-- **A projector acts on an outer product by a product of indicators.**

    `P_b |f⟩⟨g| P_bᴴ = [f n = b]·[g n = b] · |f⟩⟨g|` — so the result vanishes when the two labels
    disagree on the measured wire. -/
theorem proj_outerOf (dim n : Nat) (h : n < dim) (b : Bool) (f g : Nat → Bool) :
    FormalRV.Framework.BaseUCom.proj n dim b * outerOf dim f g
        * (FormalRV.Framework.BaseUCom.proj n dim b).conjTranspose
      = ((if f n = b then (1 : ℂ) else 0) * star (if g n = b then (1 : ℂ) else 0))
          • outerOf dim f g := by
  have hsplit : FormalRV.Framework.BaseUCom.proj n dim b * outerOf dim f g
        * (FormalRV.Framework.BaseUCom.proj n dim b).conjTranspose
      = (FormalRV.Framework.BaseUCom.proj n dim b * f_to_vec dim f)
        * (FormalRV.Framework.BaseUCom.proj n dim b * f_to_vec dim g)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  rw [hsplit, f_to_vec_proj dim n h b f, f_to_vec_proj dim n h b g,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

/-- The `dSem` clause for `.cif`: the guard is read off the label. -/
noncomputable def cifSem (n : Nat) (π : (Nat → Bool) → (Nat → Bool)) (f : Nat → Bool) :
    Nat → Bool := if f n then π f else f

/-- The coefficient `.cif` contributes: the branch's own coefficient when both labels take the
    `then` arm, `1` when both take the `else` arm, and **`0` when they disagree**. -/
noncomputable def cifKappa (n : Nat) (κ : (Nat → Bool) → (Nat → Bool) → ℂ)
    (f g : Nat → Bool) : ℂ :=
  if f n = g n then (if f n then κ f g else 1) else 0

/-- **`.cif` on pairs.**

    If the guarded body has a pair channel `(κ, π)`, so does the whole `.cif`, with `cifKappa` and
    `cifSem`. When both labels have the guard set the body acts on the pair, when neither has it set
    the pair is unchanged, and when they disagree the pair is annihilated. -/
theorem cif_pair_channel (dim n : Nat) (hn : n < dim) (T : BaseCom dim)
    (π : (Nat → Bool) → (Nat → Bool)) (κ : (Nat → Bool) → (Nat → Bool) → ℂ)
    (hT : ∀ f g, c_eval T (outerOf dim f g) = κ f g • outerOf dim (π f) (π g))
    (f g : Nat → Bool) :
    c_eval (Com.meas n T Com.cskip) (outerOf dim f g)
      = cifKappa n κ f g • outerOf dim (cifSem n π f) (cifSem n π g) := by
  rw [c_eval_meas, proj_outerOf dim n hn true f g, proj_outerOf dim n hn false f g,
    c_eval_smul, hT]
  show _ + (((if f n = false then (1 : ℂ) else 0) * star (if g n = false then (1 : ℂ) else 0))
      • outerOf dim f g) = _
  cases hf : f n <;> cases hg : g n <;>
    simp [cifKappa, cifSem, hf, hg, smul_smul]

/-- When the labels disagree on the guard, the channel sends `|f⟩⟨g|` to `0`: the measurement of the
guard wire destroys that coherence. -/
theorem cif_kills_disagreeing_guards (dim n : Nat) (hn : n < dim) (T : BaseCom dim)
    (π : (Nat → Bool) → (Nat → Bool)) (κ : (Nat → Bool) → (Nat → Bool) → ℂ)
    (hT : ∀ f g, c_eval T (outerOf dim f g) = κ f g • outerOf dim (π f) (π g))
    (f g : Nat → Bool) (hne : f n ≠ g n) :
    c_eval (Com.meas n T Com.cskip) (outerOf dim f g) = 0 := by
  rw [cif_pair_channel dim n hn T π κ hT f g]
  simp [cifKappa, hne]

/-- At `g = f` the coefficient is `1`, so §6b agrees with the statement about basis states. -/
theorem cifKappa_diagonal (n : Nat) (κ : (Nat → Bool) → (Nat → Bool) → ℂ)
    (hκ : ∀ f, κ f f = 1) (f : Nat → Bool) : cifKappa n κ f f = 1 := by
  simp [cifKappa, hκ f]

/-! ## §6c. The `mz` release cell

`Circ.mz q` is `measure q q ; cif q (X q)`. At offset 0 it lowers to
`CircMeasuredRailBridge.mzChan`, and §6b with one basis-action step computes its pair action. -/

/-- **A basis-action unitary relabels both sides.**  If `M` sends every basis vector to a basis
    vector, conjugation by `M` sends `|f⟩⟨g|` to `|πf⟩⟨πg|`, with coefficient 1.
    (`MeasuredANDUncompute.conj_outer_product` is the case `f = g`.) -/
theorem conj_outerOf_of_basisAction (dim : Nat) (M : Square dim)
    (π : (Nat → Bool) → (Nat → Bool))
    (hM : ∀ f, M * f_to_vec dim f = f_to_vec dim (π f)) (f g : Nat → Bool) :
    M * outerOf dim f g * Mᴴ = outerOf dim (π f) (π g) := by
  have hsplit : M * outerOf dim f g * Mᴴ
      = (M * f_to_vec dim f) * (M * f_to_vec dim g)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  rw [hsplit, hM f, hM g]
  rfl

/-- **A bare measurement dephases.**  `Com.meas n cskip cskip` keeps `|f⟩⟨g|` when the labels
    agree on wire `n` and sends it to `0` when they do not. -/
theorem measure_pair (dim n : Nat) (hn : n < dim) (f g : Nat → Bool) :
    c_eval (Com.meas n Com.cskip Com.cskip : BaseCom dim) (outerOf dim f g)
      = (if f n = g n then (1 : ℂ) else 0) • outerOf dim f g := by
  rw [c_eval_meas]
  show (FormalRV.Framework.BaseUCom.proj n dim true * outerOf dim f g *
          (FormalRV.Framework.BaseUCom.proj n dim true).conjTranspose)
      + (FormalRV.Framework.BaseUCom.proj n dim false * outerOf dim f g *
          (FormalRV.Framework.BaseUCom.proj n dim false).conjTranspose) = _
  rw [proj_outerOf dim n hn true f g, proj_outerOf dim n hn false f g]
  cases hf : f n <;> cases hg : g n <;> simp

/-- The `X` gate's pair action, in the shape `cif_pair_channel` consumes. -/
theorem embedU_X_pair (dim n : Nat) (hn : n < dim) (f g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.X n) : BaseCom dim) (outerOf dim f g)
      = (1 : ℂ) • outerOf dim (update f n (!f n)) (update g n (!g n)) := by
  rw [one_smul]
  show uc_eval (FormalRV.Framework.BaseUCom.X n : BaseUCom dim) * outerOf dim f g *
      (uc_eval (FormalRV.Framework.BaseUCom.X n : BaseUCom dim)).conjTranspose = _
  exact conj_outerOf_of_basisAction dim _ _
    (fun h => f_to_vec_X_uc_eval dim n hn h) f g

/-! ### `Rz` on pairs, with its coefficient

`dRev_pair_channel` and `dPhase_pair` say that a coefficient `ω` exists. That does not determine
relative phases. This section gives the coefficient of `Rz` as a formula and uses it for the
`ventCorrectAt` gadget of Gidney 2025, a loop of conditional `Z` gates. `dPhase` has no `.cif` arm,
so `dPhase_pair` applies to the `Z` inside each guard and not to the whole gadget. -/

/-- The phase `Rz θ` puts on a basis label's wire value (`GateLang.lean`: `exp(−iπ/2^k)` on
    `|1⟩`, and the lowering sends `Rz q k` to the angle `−π/2^k`). -/
noncomputable def rzPhase (θ : ℝ) (b : Bool) : ℂ :=
  if b then Complex.exp ((θ : ℂ) * Complex.I) else 1

/-- **The scaled counterpart of `conj_outerOf_of_basisAction`.**  A gate that multiplies each
    basis vector by a scalar conjugates `|f⟩⟨g|` by `ω f · conj (ω g)`. -/
theorem conj_outerOf_of_scaledBasisAction (dim : Nat) (M : Square dim)
    (ω : (Nat → Bool) → ℂ)
    (hM : ∀ f, M * f_to_vec dim f = ω f • f_to_vec dim f) (f g : Nat → Bool) :
    M * outerOf dim f g * Mᴴ = (ω f * star (ω g)) • outerOf dim f g := by
  have hsplit : M * outerOf dim f g * Mᴴ
      = (M * f_to_vec dim f) * (M * f_to_vec dim g)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  rw [hsplit, hM f, hM g, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  rfl

/-- **The pair action of `Rz`**, in the form `cif_pair_channel` uses (`π = id`). -/
theorem embedU_Rz_pair (dim n : Nat) (hn : n < dim) (θ : ℝ) (f g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.Rz θ n) : BaseCom dim) (outerOf dim f g)
      = (rzPhase θ (f n) * star (rzPhase θ (g n))) • outerOf dim f g := by
  show uc_eval (FormalRV.Framework.BaseUCom.Rz θ n : BaseUCom dim) * outerOf dim f g *
      (uc_eval (FormalRV.Framework.BaseUCom.Rz θ n : BaseUCom dim)).conjTranspose = _
  exact conj_outerOf_of_scaledBasisAction dim _ (fun h => rzPhase θ (h n))
    (fun h => f_to_vec_Rz_uc_eval dim n hn θ h) f g

/-- `Circ.Z q = Rz q 0` (`FormalRV/QParam/GateLang/CircAndGadgets.lean`), which `toBaseCom` sends to
    the angle `−π` (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`); that phase is
    `−1`, so `Circ.Z` is `Z` and not only `Z` up to a global phase. -/
theorem rzPhase_neg_pi_true : rzPhase (-Real.pi) true = -1 := by
  show Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1
  have h : ((-Real.pi : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- **The sign a pair picks up from a `Z`**: `+1` when the two labels agree on the target,
    `−1` otherwise. -/
theorem zpair_sign (a b : Bool) :
    rzPhase (-Real.pi) a * star (rzPhase (-Real.pi) b) = if a = b then 1 else -1 := by
  cases a <;> cases b <;>
    simp [rzPhase, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- The coefficient one `ventCorrectAt` cell contributes to `|f⟩⟨g|`: a disagreeing guard
    annihilates the block, an unset guard leaves it alone, and a set guard applies the `Z` sign. -/
noncomputable def ventCellKappa (mw tw : Nat) (f g : Nat → Bool) : ℂ :=
  if f mw = g mw then (if f mw then (if f tw = g tw then 1 else -1) else 1) else 0

/-- **One `ventCorrectAt` cell on pairs.**  `Circ.cif m (Circ.Z t)` — the
    record-conditioned phase flip that `ventCorrectAt`'s `forRange` repeats — acts on `|f⟩⟨g|` by
    the coefficient `ventCellKappa`, leaving both labels unchanged. -/
theorem ventCell_pair (dim mw tw : Nat) (hm : mw < dim) (ht : tw < dim) (f g : Nat → Bool) :
    c_eval (Com.meas mw
              (Com.embedU (FormalRV.Framework.BaseUCom.Rz (-Real.pi) tw) : BaseCom dim) Com.cskip)
            (outerOf dim f g)
      = ventCellKappa mw tw f g • outerOf dim f g := by
  have hbody : ∀ f' g' : Nat → Bool,
      c_eval (Com.embedU (FormalRV.Framework.BaseUCom.Rz (-Real.pi) tw) : BaseCom dim)
        (outerOf dim f' g')
        = (rzPhase (-Real.pi) (f' tw) * star (rzPhase (-Real.pi) (g' tw)))
          • outerOf dim (id f') (id g') :=
    fun f' g' => embedU_Rz_pair dim tw ht (-Real.pi) f' g'
  rw [cif_pair_channel dim mw hm _ id _ hbody f g]
  have hsem : ∀ h : Nat → Bool, cifSem mw id h = h := by
    intro h; unfold cifSem; by_cases hh : h mw <;> simp [hh]
  rw [hsem f, hsem g]
  congr 1
  unfold cifKappa ventCellKappa
  simp only [zpair_sign]

/-- **Control 1: the cell is not the identity channel.**  With the guard set on both labels and the
labels disagreeing on the target, the coefficient is `−1`. -/
theorem ventCellKappa_is_not_one (mw tw : Nat) (f g : Nat → Bool)
    (hf : f mw = true) (hg : g mw = true) (ht : f tw ≠ g tw) :
    ventCellKappa mw tw f g = -1 := by
  unfold ventCellKappa; simp [hf, hg, ht]

/-- **Control 2: a disagreeing guard annihilates the pair**, because the record wire is measured. -/
theorem ventCellKappa_vanishes_off_guard (mw tw : Nat) (f g : Nat → Bool)
    (h : f mw ≠ g mw) : ventCellKappa mw tw f g = 0 := by
  unfold ventCellKappa; simp [h]

/-- **Control 3: an unset guard leaves the pair unchanged.** -/
theorem ventCellKappa_trivial_off (mw tw : Nat) (f g : Nat → Bool)
    (hf : f mw = false) (hg : g mw = false) : ventCellKappa mw tw f g = 1 := by
  unfold ventCellKappa; simp [hf, hg]

/-! ### The whole band of `ventCorrectAt`, as a product of coefficients -/

/-- The `BaseCom` one `ventCorrectAt` cell lowers to: guard wire `p.1`, `Z` target `p.2`. -/
noncomputable def ventCellCom (dim : Nat) (p : Nat × Nat) : BaseCom dim :=
  Com.meas p.1 (Com.embedU (FormalRV.Framework.BaseUCom.Rz (-Real.pi) p.2)) Com.cskip

/-- The accumulate-shaped chain `toBaseCom` builds for a `Circ.forRange`
    (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`: `foldl` of `Com.useq` from
    `Com.cskip`). -/
noncomputable def ventChainCom (dim : Nat) (cells : List (Nat × Nat)) (C : BaseCom dim) :
    BaseCom dim :=
  cells.foldl (fun acc p => Com.useq acc (ventCellCom dim p)) C

/-- **The chain multiplies its coefficients.**  Every cell leaves both labels unchanged, so
    the whole `forRange` acts on `|f⟩⟨g|` by the product of the per-cell `ventCellKappa`s.

    The accumulator `C` and its coefficient `κ0` are arbitrary, as the `foldl` induction needs. -/
theorem ventChain_pair (dim : Nat) :
    ∀ (cells : List (Nat × Nat)) (C : BaseCom dim) (κ0 : (Nat → Bool) → (Nat → Bool) → ℂ),
    (∀ p ∈ cells, p.1 < dim ∧ p.2 < dim) →
    (∀ f g, c_eval C (outerOf dim f g) = κ0 f g • outerOf dim f g) →
    ∀ f g, c_eval (ventChainCom dim cells C) (outerOf dim f g)
      = (κ0 f g * (cells.map (fun p => ventCellKappa p.1 p.2 f g)).prod) • outerOf dim f g := by
  intro cells
  induction cells with
  | nil => intro C κ0 _ hC f g; simp [ventChainCom, hC f g]
  | cons p ps ih =>
      intro C κ0 hmem hC f g
      have hp := hmem p (by simp)
      have hC' : ∀ f' g' : Nat → Bool,
          c_eval (Com.useq C (ventCellCom dim p)) (outerOf dim f' g')
            = (κ0 f' g' * ventCellKappa p.1 p.2 f' g') • outerOf dim f' g' := by
        intro f' g'
        rw [c_eval_useq, hC f' g', c_eval_smul, ventCellCom,
          ventCell_pair dim p.1 p.2 hp.1 hp.2 f' g', smul_smul]
      have := ih (Com.useq C (ventCellCom dim p))
        (fun f' g' => κ0 f' g' * ventCellKappa p.1 p.2 f' g')
        (fun q hq => hmem q (by simp [hq])) hC' f g
      rw [ventChainCom, List.foldl_cons, ← ventChainCom, this]
      simp [mul_assoc]

/-- The chain from `Com.cskip` — the shape the `forRange` lowering actually produces. -/
theorem ventChain_pair_cskip (dim : Nat) (cells : List (Nat × Nat))
    (h : ∀ p ∈ cells, p.1 < dim ∧ p.2 < dim) (f g : Nat → Bool) :
    c_eval (ventChainCom dim cells Com.cskip) (outerOf dim f g)
      = (cells.map (fun p => ventCellKappa p.1 p.2 f g)).prod • outerOf dim f g := by
  have := ventChain_pair dim cells Com.cskip (fun _ _ => 1) h (fun _ _ => by simp) f g
  simpa using this

/-- The cell list of `ventCorrectAt(mBase, stride, width, tgtBase, tgtStride)`, a gadget of
`Audit/Gidney2025/Gidney2025.prog`. -/
def ventCells (mBase stride tgtBase tgtStride width : Nat) : List (Nat × Nat) :=
  (List.range width).map (fun b => (mBase + stride * b, tgtBase + tgtStride * b))

/-- **`ventCorrectAt` on pairs**: the product of the coefficients of its cells. The gadget is the
paper's optimization #4 (lines 297–298 of its Python code, `qpu.cz(Q_helper, phase_mask)`). -/
theorem ventCorrectAt_pair (dim mBase stride tgtBase tgtStride width : Nat)
    (h : ∀ b, b < width → mBase + stride * b < dim ∧ tgtBase + tgtStride * b < dim)
    (f g : Nat → Bool) :
    c_eval (ventChainCom dim (ventCells mBase stride tgtBase tgtStride width) Com.cskip)
           (outerOf dim f g)
      = ((List.range width).map
           (fun b => ventCellKappa (mBase + stride * b) (tgtBase + tgtStride * b) f g)).prod
        • outerOf dim f g := by
  rw [ventChain_pair_cskip dim _ (by
    intro p hp
    simp only [ventCells, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    exact h b hb)]
  simp [ventCells, Function.comp_def]

/-- **Control: the chain is not the identity.**  One cell with its guard set, whose labels disagree
on the target, gives `−1`. -/
theorem ventChain_is_not_one (mw tw : Nat) (f g : Nat → Bool)
    (hf : f mw = true) (hg : g mw = true) (ht : f tw ≠ g tw) :
    ([(mw, tw)].map (fun p => ventCellKappa p.1 p.2 f g)).prod = -1 := by
  simp [ventCellKappa_is_not_one mw tw f g hf hg ht]

/-- The same cell twice is `Z² = I`, with coefficient `+1`. -/
theorem ventChain_squares_to_one (mw tw : Nat) (f g : Nat → Bool)
    (hf : f mw = true) (hg : g mw = true) (ht : f tw ≠ g tw) :
    ([(mw, tw), (mw, tw)].map (fun p => ventCellKappa p.1 p.2 f g)).prod = 1 := by
  simp [ventCellKappa_is_not_one mw tw f g hf hg ht]

/-! ### The lowering of `ventCorrectAt`

The results above are about `BaseCom` terms. The next ones connect them to the circuit of the
gadget, `forRange b 0 width (cif (mBase + stride·b) (Z (tgtBase + tgtStride·b)))`. -/

/-- One `ventCorrectAt` cell, as syntax. -/
def ventCellCirc (mE tE : GExpr) : Circ := Circ.cif mE (Circ.Z tE)

/-- The cell lowers to `ventCellCom`.  `Circ.Z` is `Rz _ 0`, which the lowering sends to
    the angle `−π/2^0`; which is `−π`.

    The pair is `(mE.eval, off + tE.eval)` (`CircBaseComBridge.cif_toBaseCom`): the vent's guard is
    a record slot and its `Z` target is a qubit, and the two index spaces shift differently. -/
theorem ventCellCirc_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (mE tE : GExpr) :
    (ventCellCirc mE tE).toBaseCom aenv dim env off
      = some (ventCellCom dim (mE.eval env aenv, off + tE.eval env aenv)) := by
  show (match (Circ.Z tE).toBaseCom aenv dim env off with
        | some b' => some (Com.meas (mE.eval env aenv) b' Com.cskip)
        | none => none) = _
  have hz : (Circ.Z tE).toBaseCom aenv dim env off
      = some (Com.embedU (FormalRV.Framework.BaseUCom.Rz (-Real.pi) (off + tE.eval env aenv))) := by
    show some (Com.embedU (FormalRV.Framework.BaseUCom.Rz
      (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit 0).eval env aenv))) (off + tE.eval env aenv))) = _
    norm_num [nexpr_eval]
  rw [hz]
  rfl

/-- **The loop lowers to the chain**, via `toBaseCom_forRange_foldl_mem`.  As in
    `ventCellCirc_toBaseCom`, the guard coordinate of every cell is not shifted by `off`. -/
theorem ventLoop_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (vb : String) (hiE mE tE : GExpr) :
    (Circ.forRange vb (.lit 0) hiE (ventCellCirc mE tE)).toBaseCom aenv dim env off
      = some (ventChainCom dim
          ((List.range (hiE.eval env aenv)).map
            (fun k => (mE.eval ((vb, 0 + k) :: env) aenv,
                       off + tE.eval ((vb, 0 + k) :: env) aenv)))
          Com.cskip) := by
  have h := toBaseCom_forRange_foldl_mem dim aenv env off vb (.lit 0) hiE (ventCellCirc mE tE)
    (fun k => ventCellCom dim (mE.eval ((vb, (0:Nat) + k) :: env) aenv,
                               off + tE.eval ((vb, (0:Nat) + k) :: env) aenv))
    (fun k _ => ventCellCirc_toBaseCom dim aenv _ off mE tE)
  rw [h]
  congr 1
  rw [ventChainCom, List.foldl_map]
  simp [nexpr_eval]

/-- **`ventCorrectAt` on pairs, for the lowered circuit.**  The action on `|f⟩⟨g|` of the lowering
of the gadget's `Circ.forRange` is the product of the per-cell coefficients.

    The guard wire of each cell is `mE.eval …` (a record slot, not shifted by `off`) while the `Z`
    target is `off + tE.eval …`, so the wire hypothesis demands `mE.eval … < dim`. -/
theorem ventLoop_pair (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (vb : String) (hiE mE tE : GExpr)
    (hwire : ∀ k, k < hiE.eval env aenv →
       mE.eval ((vb, 0 + k) :: env) aenv < dim
       ∧ off + tE.eval ((vb, 0 + k) :: env) aenv < dim)
    (C : BaseCom dim)
    (hC : (Circ.forRange vb (.lit 0) hiE (ventCellCirc mE tE)).toBaseCom aenv dim env off = some C)
    (f g : Nat → Bool) :
    c_eval C (outerOf dim f g)
      = ((List.range (hiE.eval env aenv)).map (fun k =>
           ventCellKappa (mE.eval ((vb, 0 + k) :: env) aenv)
                         (off + tE.eval ((vb, 0 + k) :: env) aenv) f g)).prod
        • outerOf dim f g := by
  rw [ventLoop_toBaseCom dim aenv env off vb hiE mE tE] at hC
  have hCeq : C = ventChainCom dim
      ((List.range (hiE.eval env aenv)).map
        (fun k => (mE.eval ((vb, 0 + k) :: env) aenv,
                   off + tE.eval ((vb, 0 + k) :: env) aenv))) Com.cskip :=
    Option.some_inj.mp hC.symm
  subst hCeq
  rw [ventChain_pair_cskip dim _ (by
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact hwire k hk)]
  simp [Function.comp_def]

/-- Clearing a wire that is already clear is a no-op.  (`update_self` is stated at `f j`; this is
    the form the case split below produces.) -/
theorem update_false_of_false (f : Nat → Bool) (j : Nat) (h : f j = false) :
    update f j false = f := by rw [← h]; exact update_self f j

/-- **The reset cell on pairs.**  `Com.meas j (X j) cskip` (`CircMeasuredRailBridge.resetCell`)
clears the wire on both sides and keeps the pair exactly when the two labels agreed on it.

    At offset 0 `Circ.measure q q` lowers to this node. `measure_pair` is about the bare
    `Com.meas n cskip cskip`, which is not the image of a `Circ` constructor. -/
theorem resetCell_pair (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell dim j)
        (outerOf dim f g)
      = (if f j = g j then (1 : ℂ) else 0)
        • outerOf dim (update f j false) (update g j false) := by
  show c_eval (Com.meas j (Com.embedU (FormalRV.Framework.BaseUCom.X j)) Com.cskip : BaseCom dim)
      (outerOf dim f g) = _
  rw [cif_pair_channel dim j hj (Com.embedU (FormalRV.Framework.BaseUCom.X j))
      (fun h => update h j (!h j)) (fun _ _ => 1)
      (fun a b => embedU_X_pair dim j hj a b) f g]
  cases hf : f j
  · cases hg : g j
    · simp [cifKappa, cifSem, hf, hg, update_false_of_false f j hf,
        update_false_of_false g j hg]
    · simp [cifKappa, cifSem, hf, hg]
  · cases hg : g j
    · simp [cifKappa, cifSem, hf, hg]
    · simp [cifKappa, cifSem, hf, hg]

/-- **The `mz` cell on pairs.**

    `|f⟩⟨g| ↦ [f j = g j] · |f[j:=0]⟩⟨g[j:=0]|`.  The wire is cleared on both sides, and the pair
    survives exactly when the two labels agreed on it.

    `mzChan` is `resetCell ⨾ resetCell`. The first node resets the wire and the second, which is the
    trailing `cif q (X q)` of `Circ.mz`, then acts as the identity. `mzChan` is the lowering of
    `Circ.mz` only at `off = 0` (`mz_toBaseCom'`), because at another offset the record slot and the
    qubit are different wires. -/
theorem mzChan_pair (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j) (outerOf dim f g)
      = (if f j = g j then (1 : ℂ) else 0)
        • outerOf dim (update f j false) (update g j false) := by
  show c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell dim j)
        (c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell dim j)
          (outerOf dim f g)) = _
  rw [resetCell_pair dim j hj f g, c_eval_smul, resetCell_pair dim j hj _ _]
  simp [update_eq, update_idem]

/-- The `mz` cell sends a pair that disagrees on the released wire to `0`. -/
theorem mzChan_kills_disagreeing_blocks (dim j : Nat) (hj : j < dim) (f g : Nat → Bool)
    (hne : f j ≠ g j) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j)
      (outerOf dim f g) = 0 := by
  rw [mzChan_pair dim j hj f g, ite_eq_right hne, zero_smul]

/-! ## §6d. The X-basis release cell

The cell of `isMx` is `H q ; mz q`, which lowers at offset 0 to
`mxChanX = useq (embedU (H j)) (mzChan dim j)`.

With the `H` in front, the input to the measurement is a sum of four outer products of basis
vectors. `mzChan` annihilates the two cross terms, and the two other terms add with the coefficient
`½(1 + (−1)^(f_j ⊕ g_j))`. A pair that disagrees on the wire is therefore cancelled by interference
and not by a projector. -/

/-- The bilinear expansion of the outer product of two two-term vectors. -/
theorem outer_of_two_term {N : Nat} (a b c d : ℂ)
    (u v x y : Matrix (Fin N) (Fin 1) ℂ) :
    (a • u + b • v) * (c • x + d • y)ᴴ
      = (a * star c) • (u * xᴴ) + (a * star d) • (u * yᴴ)
        + ((b * star c) • (v * xᴴ) + (b * star d) • (v * yᴴ)) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- `H`'s action on an outer product: the four-term expansion, with the `√2/2` factors already
    multiplied out to `½`. -/
theorem embedU_H_outer (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim) (outerOf dim f g)
      = ((1 : ℂ) / 2) • outerOf dim (update f j false) (update g j false)
        + ((if g j then (-1 : ℂ) else 1) * (1 / 2))
            • outerOf dim (update f j false) (update g j true)
        + (((if f j then (-1 : ℂ) else 1) * (1 / 2))
            • outerOf dim (update f j true) (update g j false)
          + ((if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1) * (1 / 2))
            • outerOf dim (update f j true) (update g j true)) := by
  have hsplit : c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim)
        (outerOf dim f g)
      = (uc_eval (FormalRV.Framework.BaseUCom.H j : BaseUCom dim) * f_to_vec dim f)
        * (uc_eval (FormalRV.Framework.BaseUCom.H j : BaseUCom dim) * f_to_vec dim g)ᴴ := by
    show uc_eval (FormalRV.Framework.BaseUCom.H j : BaseUCom dim) * outerOf dim f g *
      (uc_eval (FormalRV.Framework.BaseUCom.H j : BaseUCom dim)).conjTranspose = _
    rw [Matrix.conjTranspose_mul]
    simp only [outerOf, Matrix.mul_assoc]
  have hs : (Real.sqrt 2 / 2 : ℂ) * star (Real.sqrt 2 / 2 : ℂ) = 1 / 2 :=
    FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  have hstar : ∀ p : Bool, star ((if p then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ))
      = (if p then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ) := by
    intro p; cases p <;> simp
  have e2 : (Real.sqrt 2 / 2 : ℂ) *
      ((if g j then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ))
      = (if g j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [← mul_assoc, mul_comm (Real.sqrt 2 / 2 : ℂ) (if g j then (-1 : ℂ) else 1),
      mul_assoc, hs]
  have e3 : ((if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) *
      star (Real.sqrt 2 / 2 : ℂ) = (if f j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [mul_assoc, hs]
  have e4 : ((if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) *
      ((if g j then (-1 : ℂ) else 1) * star (Real.sqrt 2 / 2 : ℂ))
      = (if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1) * (1 / 2) := by
    rw [mul_mul_mul_comm, hs]
  rw [hsplit, f_to_vec_H_uc_eval dim j hj f, f_to_vec_H_uc_eval dim j hj g,
    outer_of_two_term, hstar (g j), e4, e3, e2, hs]
  simp only [outerOf]

/-- **The X-basis release cell at pair strength.**

    The conclusion is that of the Z-basis cell, `|f⟩⟨g| ↦ [f j = g j]·|f[j:=0]⟩⟨g[j:=0]|`, by a
    different mechanism: the two cross terms are dephased away and the two surviving
    terms interfere, constructively when `f j = g j` and destructively when they differ.

    `mxChanX` is the lowering of `H q ; Circ.mz q` at offset 0 (`mxCell_toBaseCom`). -/
theorem mxChanX_pair (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxChanX dim j) (outerOf dim f g)
      = (if f j = g j then (1 : ℂ) else 0)
        • outerOf dim (update f j false) (update g j false) := by
  show c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j)
        (c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim)
          (outerOf dim f g)) = _
  rw [embedU_H_outer dim j hj f g]
  rw [c_eval_add, c_eval_add, c_eval_add, c_eval_smul, c_eval_smul, c_eval_smul, c_eval_smul,
    mzChan_pair dim j hj _ _, mzChan_pair dim j hj _ _, mzChan_pair dim j hj _ _,
    mzChan_pair dim j hj _ _]
  simp only [update_eq, update_idem]
  cases hf : f j <;> cases hg : g j <;>
    simp [← add_smul] <;> norm_num

/-- The X-basis cell also sends a pair that disagrees on the released wire to `0`, by destructive
interference. -/
theorem mxChanX_kills_disagreeing_blocks (dim j : Nat) (hj : j < dim) (f g : Nat → Bool)
    (hne : f j ≠ g j) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxChanX dim j)
      (outerOf dim f g) = 0 := by
  rw [mxChanX_pair dim j hj f g, ite_eq_right hne, zero_smul]

/-- **The two release cells agree.**  `mz` and `mx` have the same pair channel, although they lower
to different commands. -/
theorem mzChan_mxChanX_agree_on_pairs (dim j : Nat) (hj : j < dim) (f g : Nat → Bool) :
    c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxChanX dim j) (outerOf dim f g)
      = c_eval (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan dim j)
          (outerOf dim f g) := by
  rw [mxChanX_pair dim j hj f g, mzChan_pair dim j hj f g]

/-! ## §6e. The `mx_rz` cell

`mxRzCell q P = H q ; measure q q ; cif q (P ; X q)` is the release of `powerProductRelease`
(`gidneyGadgets`), with a diagonal phase fixup `P` in the classical branch.

The cell uses its own qubit as its record slot. At `off = 0` the measurement therefore resets the
guard to `0`, and the trailing `cif`, with its fixup, never runs (§6f). `Circ.runAt` keeps the
record in a separate classical store and does run the fixup, so the two semantics differ on this
cell. Statements about basis states cannot see the difference, because `P` fixes every basis state.
A release that has to apply a phase needs a separate record slot, as in `Circ.mzInto q rec`.

The theorems `mxRzCell_kills_wire_only_disagreement` and `mxRzCell_does_not_dephase_in_general` are
about the coefficient `½(1 + ε_f·ε_g·ω·conj ω)`, which a release with a separate slot would have,
and not about the channel of `mxRzCell`. -/

/-- A phase circuit is in the reversible sub-fragment. -/
theorem dPhase_dRev : ∀ c : Circ, dPhase c = true → dRev c = true := by
  intro c
  induction c with
  | skip => intro _; rfl
  | Rz _ _ => intro _; rfl
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro _; rfl
      all_goals intro h; exact absurd h (by simp [dPhase])
  | seq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show (dRev a && dRev b) = true
      rw [iha h'.1, ihb h'.2]; rfl
  | ite _ x y ihx ihy =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      show (dRev x && dRev y) = true
      rw [ihx h'.1, ihy h'.2]; rfl
  | forRange _ _ _ b ih => intro h; exact ih h
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro h; exact absurd h (by simp [dPhase])

/-- **A phase circuit acts on a pair by a phase.**

    `pSafe_channel_id` says a `dPhase` circuit is the identity on `pureOf`. On `|f⟩⟨g|` it
    multiplies by `ω f · conj(ω g)` for some `ω` of modulus one, which is `1` when `f = g`. -/
theorem dPhase_pair (dim : Nat) (hd : 0 < dim) (P : Circ) (hP : dPhase P = true)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (hPs : pSafe dim off P env aenv) :
    ∃ (Pc : BaseCom dim) (ω : (Nat → Bool) → ℂ),
      P.toBaseCom aenv dim env off = some Pc
      ∧ (∀ f, ω f * star (ω f) = 1)
      ∧ ∀ f g, c_eval Pc (outerOf dim f g) = (ω f * star (ω g)) • outerOf dim f g := by
  obtain ⟨C, ω, hC, hmod, hpair⟩ := dRev_pair_channel dim hd P (dPhase_dRev P hP) aenv env off
    (pSafe_dSafe dim P hP aenv env off hPs)
  refine ⟨C, ω, hC, hmod, fun f g => ?_⟩
  rw [hpair f g, dPhase_dSem_id P hP env aenv off f, dPhase_dSem_id P hP env aenv off g]

/-- **Pair channels compose.**  Coefficients multiply along the chain and labels compose.

    This is the `seq` rule for pair channels. -/
theorem pair_useq (dim : Nat) (A B : BaseCom dim)
    (κA κB : (Nat → Bool) → (Nat → Bool) → ℂ) (πA πB : (Nat → Bool) → (Nat → Bool))
    (hA : ∀ f g, c_eval A (outerOf dim f g) = κA f g • outerOf dim (πA f) (πA g))
    (hB : ∀ f g, c_eval B (outerOf dim f g) = κB f g • outerOf dim (πB f) (πB g))
    (f g : Nat → Bool) :
    c_eval (Com.useq A B) (outerOf dim f g)
      = (κA f g * κB (πA f) (πA g)) • outerOf dim (πB (πA f)) (πB (πA g)) := by
  show c_eval B (c_eval A (outerOf dim f g)) = _
  rw [hA, c_eval_smul, hB, smul_smul]

/-- **`H` followed by any pair channel.**  The `H` turns the input into a four-term sum, and the
rest of the cell is applied to each term. -/
theorem embedU_H_then_pair (dim j : Nat) (hj : j < dim) (S : BaseCom dim)
    (κ : (Nat → Bool) → (Nat → Bool) → ℂ) (π : (Nat → Bool) → (Nat → Bool))
    (hS : ∀ f g, c_eval S (outerOf dim f g) = κ f g • outerOf dim (π f) (π g))
    (f g : Nat → Bool) :
    c_eval (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.H j)) S) (outerOf dim f g)
      = ((1 / 2 : ℂ) * κ (update f j false) (update g j false))
          • outerOf dim (π (update f j false)) (π (update g j false))
        + ((if g j then (-1 : ℂ) else 1) * (1 / 2) *
            κ (update f j false) (update g j true))
          • outerOf dim (π (update f j false)) (π (update g j true))
        + (((if f j then (-1 : ℂ) else 1) * (1 / 2) *
              κ (update f j true) (update g j false))
            • outerOf dim (π (update f j true)) (π (update g j false))
          + ((if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1) * (1 / 2) *
              κ (update f j true) (update g j true))
            • outerOf dim (π (update f j true)) (π (update g j true))) := by
  show c_eval S (c_eval (Com.embedU (FormalRV.Framework.BaseUCom.H j) : BaseCom dim)
      (outerOf dim f g)) = _
  rw [embedU_H_outer dim j hj f g, c_eval_add, c_eval_add, c_eval_add,
    c_eval_smul, c_eval_smul, c_eval_smul, c_eval_smul, hS, hS, hS, hS,
    smul_smul, smul_smul, smul_smul, smul_smul]

/-! ## §6f. The phase fixup of `mxRzCell` does not run

`mxRzCell q P` records into its own wire. The first `Com.meas` writes wire `q`, which resets it, and
the following `cif q` reads a wire that is already `0`, so the guarded branch with `P` is not taken.
The cell clears its wire and does not apply its phase. A coefficient that contains
`ω (update f j true) * star (ω (update g j true))` would be wrong for it.

With a record slot distinct from the released wire the fixup survives (`measStep` in
`GE2021/Unlookup/MeasuredRelease.lean` §2). `Circ.mzInto` is that shape without a fixup. An `mx_rz`
cell with a separate slot has no pair theorem here: it would need pair lemmas for a guard on a wire
other than the measured one. -/

/-- **The lowering of `mxRzCell`.**  The guard of the second `Com.meas` is wire `q`, the wire that
the first one writes. At `off = 0` that wire is also the measured one, so it has been reset and the
branch with `P` does not run. The theorem is only the lowering equation. -/
theorem mxRzCell_fixup_is_guarded_by_its_own_reset
    (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q : GExpr) (P : Circ) (Pc : BaseCom dim)
    (hPc : P.toBaseCom aenv dim env off = some Pc) :
    (mxRzCell q P).toBaseCom aenv dim env off
      = some (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.H (off + q.eval env aenv)))
          (Com.useq (Com.meas (off + q.eval env aenv)
                      (Com.embedU (FormalRV.Framework.BaseUCom.X (q.eval env aenv))) Com.cskip)
            (Com.meas (q.eval env aenv)
              (Com.useq Pc (Com.embedU (FormalRV.Framework.BaseUCom.X (off + q.eval env aenv))))
              Com.cskip))) := by
  simp only [mxRzCell, Circ.toBaseCom, hPc]

/-- **The coefficient vanishes for pairs that differ only at the released wire.**  There the two
phases coincide and `ε_f·ε_g = −1`, so the coefficient is `½(1 − 1) = 0`. -/
theorem mxRzCell_kills_wire_only_disagreement (dim j : Nat) (ω : (Nat → Bool) → ℂ)
    (f g : Nat → Bool) (hoff : ∀ i, i ≠ j → f i = g i) (hne : f j ≠ g j)
    (hmod : ∀ h, ω h * star (ω h) = 1) :
    (1 / 2 : ℂ) * (1 + (if f j then (-1 : ℂ) else 1) * (if g j then (-1 : ℂ) else 1)
        * (ω (update f j true) * star (ω (update g j true)))) = 0 := by
  have hup : update f j true = update g j true := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [update]
    · simp [update, hi, hoff i hi]
  rw [hup, hmod (update g j true)]
  cases hf : f j <;> cases hg : g j <;> simp [hf, hg] at hne ⊢

/-- **The coefficient does not vanish in general.**  For a pair that disagrees at the released wire
it is zero only if the two fixup phases agree. So when `P` gives `f[j:=1]` and `g[j:=1]` different
phases, some coherence survives. -/
theorem mxRzCell_does_not_dephase_in_general (ω : (Nat → Bool) → ℂ) (a b : Nat → Bool)
    (h0 : (1 / 2 : ℂ) * (1 + (-1 : ℂ) * (ω a * star (ω b))) = 0) :
    ω a * star (ω b) = 1 := by
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (by norm_num)
  · linear_combination -h

/-! ## §7. Non-vacuity -/

/-- **An outer product of two different labels is not a pure basis state**, so §5 speaks about
    matrices that `dFrag_channel_dSem` does not. `outerOf dim f g` has a `1` at
    `(funbool f, funbool g)` and `pureOf dim h` has its only nonzero entry on the diagonal, so the
    two differ at the off-diagonal index. -/
theorem outerOf_off_diagonal_is_not_pure (dim : Nat) (f g : Nat → Bool)
    (hne : funbool_to_nat dim f ≠ funbool_to_nat dim g) (h : Nat → Bool) :
    outerOf dim f g ≠ pureOf dim h := by
  intro heq
  have hentry : outerOf dim f g ⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩
      ⟨funbool_to_nat dim g, funbool_to_nat_lt dim g⟩ = 1 := by
    simp [outerOf, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply]
  rw [heq] at hentry
  simp only [pureOf, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply] at hentry
  by_cases h1 : funbool_to_nat dim g = funbool_to_nat dim h
  · by_cases h2 : funbool_to_nat dim f = funbool_to_nat dim h
    · exact hne (h2.trans h1.symm)
    · simp [h1, h2] at hentry
  · simp [h1] at hentry

/-- `dRev` excludes `.cif`. -/
theorem dRev_excludes_cif (q : GExpr) (b : Circ) : dRev (Circ.cif q b) = false := rfl

/-- `dRev` excludes `.H`. -/
theorem dRev_excludes_H (q : GExpr) : dRev (Circ.H q) = false := rfl

/-! ## §8. Verifier gate -/

#verify_clean f_to_vec_unit
#verify_clean outerOf_self_ne_zero
#verify_clean vec_eq_smul_of_outer_eq
#verify_clean pair_of_diag_and_conj
#verify_clean dRev_pair_channel
#verify_clean dRev_pair_channel_diagonal_agrees
#verify_clean superOf_singleton
#verify_clean dRev_superposition
#verify_clean meas_pair_vanishes
#verify_clean proj_outerOf
#verify_clean cif_pair_channel
#verify_clean cif_kills_disagreeing_guards
#verify_clean cifKappa_diagonal
#verify_clean conj_outerOf_of_basisAction
#verify_clean measure_pair
#verify_clean embedU_X_pair
#verify_clean conj_outerOf_of_scaledBasisAction
#verify_clean embedU_Rz_pair
#verify_clean rzPhase_neg_pi_true
#verify_clean zpair_sign
#verify_clean ventCell_pair
#verify_clean ventCellKappa_is_not_one
#verify_clean ventCellKappa_vanishes_off_guard
#verify_clean ventCellKappa_trivial_off
#verify_clean ventChain_pair
#verify_clean ventChain_pair_cskip
#verify_clean ventCorrectAt_pair
#verify_clean ventChain_is_not_one
#verify_clean ventChain_squares_to_one
#verify_clean ventCellCirc_toBaseCom
#verify_clean ventLoop_toBaseCom
#verify_clean ventLoop_pair
#verify_clean update_false_of_false
#verify_clean resetCell_pair
#verify_clean mzChan_pair
#verify_clean mzChan_kills_disagreeing_blocks
#verify_clean outer_of_two_term
#verify_clean embedU_H_outer
#verify_clean mxChanX_pair
#verify_clean mxChanX_kills_disagreeing_blocks
#verify_clean mzChan_mxChanX_agree_on_pairs
#verify_clean dPhase_dRev
#verify_clean dPhase_pair
#verify_clean pair_useq
#verify_clean embedU_H_then_pair
#verify_clean mxRzCell_fixup_is_guarded_by_its_own_reset
#verify_clean mxRzCell_kills_wire_only_disagreement
#verify_clean mxRzCell_does_not_dephase_in_general
#verify_clean outerOf_off_diagonal_is_not_pure
#verify_clean dRev_excludes_cif
#verify_clean dRev_excludes_H

end FormalRV.Shor.ProgramAdapters.CircPairRail
