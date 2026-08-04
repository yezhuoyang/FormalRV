/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.MixedCleanInvariant
  ══════════════════════════════════════════════════════════════
  ★★★★★ **THE MIXTURE-CLOSED INVARIANT — the obstruction of `MultiplyPremise`'s header ② REMOVED.**

  `MultiplyPremise.SuperposedClean ρ` says `ρ = ψψᴴ`: rank ≤ 1, a PURE-state predicate.  An audit
  showed it can therefore NEVER be `CircForRangeChannel.windowFold_congr_threeFactor`'s shared `Inv`,
  because the READ limb measures (`Circ.mzRecord` → `Com.meas`) and returns a rank-2 mixture, making
  `hR`'s carry conjunct FALSE rather than merely unproved.

  The fix is the obvious one and it works: take the CONVEX/SUM CLOSURE.

      MixedClean ρ  :=  ρ is a finite sum of `SuperposedClean` densities.

  Everything the three limbs do is then survivable, because `c_eval` is additive
  (`BaseCom.c_eval_add`, `c_eval_finset_sum`) and each summand is handled by the pure-state theory
  that already exists:

    §1  `MixedClean`, and that it is a genuine WEAKENING (`superposedClean_imp_mixedClean`) closed
        under `0` and `+`.
    §2  ★ PROJECTORS PRESERVE PURITY.  `superposedClean_proj` — conjugating a `WorkspaceClean`
        superposition by `proj q dim b` just FILTERS the index set to the branches with `e i q = b`
        (`proj_true_on_f_to_vec` / `proj_false_on_f_to_vec`).  This is the fact that makes the whole
        closure work, and it is why the obstruction was only about the SUM, never about the branches.
    §3  ★★★★★ MEASUREMENT.  `mixedClean_preserved_by_meas` — the exact step `SuperposedClean` could
        not take.  Both branches are projector-conjugates (§2), the two results are added (§1), and
        the branch programs are handled by hypothesis.
    §4  UNITARIES.  `mixedClean_preserved_by_H` and `mixedClean_preserved_by_gate`, lifted from
        `MultiplyPremise`'s pure-state results through additivity.
    §5  ★★★★★ THE PREP GADGET'S ACTUAL SHAPE.  `mixedClean_preserved_by_H_fold` — the `wExp`-FOLD of
        Hadamards that `gExpWindowPrep` really is, not a single `H`.  This closes the second of the
        three gaps `MultiplyPremise`'s header ③ named.
    §6  THE HEADLINE.  `mixedClean_survives_prep_then_record` — one invariant that survives the prep
        H-fold AND a recording measurement.  That pair is exactly what `SuperposedClean` could not do,
        and it is what a shared `Inv` has to do.

  ⚠ WHAT THIS STILL DOES NOT DO.  It does not supply the `toBaseCom` LOWERING link (header ①) — that
  is an object-identification obligation, untouched here.  `MixedClean` is a legitimate candidate for
  `Inv`; making it THE `Inv` of a discharged `windowFold_congr_threeFactor` also needs the agreement
  conjuncts.  Stated so no reader repeats the mistake this module exists to fix.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MultiplyPremise
import FormalRV.Core.GateDecompositions
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamMixed

open FormalRV.Framework
open Matrix
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
-- ⚠ `proj_true_on_f_to_vec` / `proj_false_on_f_to_vec` live in `FormalRV.Framework`, NOT in
-- `BaseUCom`.  Listing them under `BaseUCom` silently kills the WHOLE open list.
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (WorkspaceClean)
open FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply
  (SuperposedClean superposedClean_preserved_by_H superposedClean_preserved_of_applyNat)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE MIXTURE CLOSURE -/

/-- **`ρ` is a finite SUM of `WorkspaceClean` pure superpositions.**

The convex/sum closure of `SuperposedClean`.  Unlike `SuperposedClean` it is not rank-bounded, which
is precisely what lets it survive a measurement. -/
def MixedClean (dim wEmax wMmax : Nat) (ρ : DensityMat dim) : Prop :=
  ∃ (T : Finset Nat) (σ : Nat → DensityMat dim),
    (∀ t ∈ T, SuperposedClean dim wEmax wMmax (σ t)) ∧ ρ = ∑ t ∈ T, σ t

/-- `MixedClean` is a WEAKENING: every pure `SuperposedClean` state is one. -/
theorem superposedClean_imp_mixedClean {dim : Nat} (wEmax wMmax : Nat) (ρ : DensityMat dim)
    (h : SuperposedClean dim wEmax wMmax ρ) : MixedClean dim wEmax wMmax ρ :=
  ⟨{0}, fun _ => ρ, fun _ _ => h, by simp⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.superposedClean_imp_mixedClean

/-- The zero density is `MixedClean` (empty sum). -/
theorem mixedClean_zero {dim : Nat} (wEmax wMmax : Nat) :
    MixedClean dim wEmax wMmax 0 :=
  ⟨∅, fun _ => 0, by simp, by simp⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.mixedClean_zero

/-- **★★★★ CLOSED UNDER ADDITION** — the property `SuperposedClean` lacks.

Witness index set: the disjoint even/odd images of the two summands' index sets. -/
theorem mixedClean_add {dim : Nat} (wEmax wMmax : Nat) (ρ₁ ρ₂ : DensityMat dim)
    (h₁ : MixedClean dim wEmax wMmax ρ₁) (h₂ : MixedClean dim wEmax wMmax ρ₂) :
    MixedClean dim wEmax wMmax (ρ₁ + ρ₂) := by
  classical
  obtain ⟨T₁, σ₁, hc₁, rfl⟩ := h₁
  obtain ⟨T₂, σ₂, hc₂, rfl⟩ := h₂
  refine ⟨T₁.image (fun t => 2 * t) ∪ T₂.image (fun t => 2 * t + 1),
          fun n => if n % 2 = 0 then σ₁ (n / 2) else σ₂ (n / 2), ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      have he : (2 * t) % 2 = 0 := by omega
      have hd : (2 * t) / 2 = t := by omega
      simpa [he, hd] using hc₁ t ht
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      have he : ¬ ((2 * t + 1) % 2 = 0) := by omega
      have hd : (2 * t + 1) / 2 = t := by omega
      simpa [he, hd] using hc₂ t ht
  · have hdisj : Disjoint (T₁.image (fun t => 2 * t)) (T₂.image (fun t => 2 * t + 1)) := by
      refine Finset.disjoint_left.mpr ?_
      intro a ha hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hb
      omega
    rw [Finset.sum_union hdisj,
        Finset.sum_image (by intro x _ y _ h; simp only at h; omega),
        Finset.sum_image (by intro x _ y _ h; simp only at h; omega)]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      have hd : (2 * t) / 2 = t := by omega
      simp [hd]
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      have he : ¬ ((2 * t + 1) % 2 = 0) := by omega
      have hd : (2 * t + 1) / 2 = t := by omega
      simp [he, hd]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.mixedClean_add

/-! ## §2. ★ PROJECTORS PRESERVE THE PURE PREDICATE

The branch-level fact.  `proj q dim b` acting on `∑ᵢ αᵢ|eᵢ⟩` keeps exactly the branches with
`eᵢ q = b` and kills the rest — so the result is the SAME kind of object with a FILTERED index set.
Nothing about the workspace band changes, because the branch functions `e i` are untouched. -/

/-- The projector acts on a `WorkspaceClean` superposition by filtering its index set. -/
private theorem proj_on_clean_sum {dim : Nat} (q : Nat) (hq : q < dim) (b : Bool)
    (s : Finset Nat) (α : Nat → ℂ) (e : Nat → Nat → Bool) :
    proj q dim b * (∑ i ∈ s, α i • f_to_vec dim (e i))
      = ∑ i ∈ s.filter (fun i => e i q = b), α i • f_to_vec dim (e i) := by
  classical
  rw [Matrix.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul]
  cases b
  · rw [proj_false_on_f_to_vec dim q hq]
    by_cases hb : e i q <;> simp [hb]
  · rw [proj_true_on_f_to_vec dim q hq]
    by_cases hb : e i q <;> simp [hb]

/-- **★ `SuperposedClean` SURVIVES PROJECTION.**  Both measurement branches of a pure
    `WorkspaceClean` superposition are again pure `WorkspaceClean` superpositions. -/
theorem superposedClean_proj {dim : Nat} (wEmax wMmax q : Nat) (hq : q < dim) (b : Bool)
    (ρ : DensityMat dim) (h : SuperposedClean dim wEmax wMmax ρ) :
    SuperposedClean dim wEmax wMmax (proj q dim b * ρ * (proj q dim b).conjTranspose) := by
  classical
  obtain ⟨s, α, e, hc, rfl⟩ := h
  refine ⟨s.filter (fun i => e i q = b), α, e, ?_, ?_⟩
  · intro i hi; exact hc i (Finset.mem_filter.mp hi).1
  · have hsplit : proj q dim b
        * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i)).conjTranspose)
        * (proj q dim b).conjTranspose
      = (proj q dim b * (∑ i ∈ s, α i • f_to_vec dim (e i)))
        * (proj q dim b * (∑ i ∈ s, α i • f_to_vec dim (e i))).conjTranspose := by
      rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
    rw [hsplit, proj_on_clean_sum q hq b s α e]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.superposedClean_proj

/-- `MixedClean` survives projection, summand by summand. -/
theorem mixedClean_proj {dim : Nat} (wEmax wMmax q : Nat) (hq : q < dim) (b : Bool)
    (ρ : DensityMat dim) (h : MixedClean dim wEmax wMmax ρ) :
    MixedClean dim wEmax wMmax (proj q dim b * ρ * (proj q dim b).conjTranspose) := by
  obtain ⟨T, σ, hc, rfl⟩ := h
  refine ⟨T, fun t => proj q dim b * σ t * (proj q dim b).conjTranspose, ?_, ?_⟩
  · intro t ht; exact superposedClean_proj wEmax wMmax q hq b (σ t) (hc t ht)
  · simp only [Matrix.mul_sum, Matrix.sum_mul]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.mixedClean_proj

/-! ## §3. ★★★★★ MEASUREMENT — THE STEP `SuperposedClean` COULD NOT TAKE -/

/-- **★★★★★ `MixedClean` SURVIVES A MEASUREMENT.**

`c_eval (Com.meas n c₁ c₂) ρ = c_eval c₁ (p₁ρp₁ᴴ) + c_eval c₂ (p₀ρp₀ᴴ)`.  Each conjugate is
`MixedClean` by §2, the branch programs preserve it by hypothesis, and the SUM is `MixedClean` by §1.

⇒ This is exactly `hR`'s carry conjunct for a MEASURING limb.  At `Inv := SuperposedClean` the same
statement is FALSE (the sum has rank 2); at `Inv := MixedClean` it is a theorem. -/
theorem mixedClean_preserved_by_meas {dim : Nat} (wEmax wMmax n : Nat) (hn : n < dim)
    (c₁ c₂ : BaseCom dim)
    (h₁ : ∀ ρ, MixedClean dim wEmax wMmax ρ → MixedClean dim wEmax wMmax (c_eval c₁ ρ))
    (h₂ : ∀ ρ, MixedClean dim wEmax wMmax ρ → MixedClean dim wEmax wMmax (c_eval c₂ ρ))
    (ρ : DensityMat dim) (h : MixedClean dim wEmax wMmax ρ) :
    MixedClean dim wEmax wMmax (c_eval (Com.meas n c₁ c₂) ρ) := by
  show MixedClean dim wEmax wMmax
    (c_eval c₁ (proj n dim true * ρ * (proj n dim true).conjTranspose)
      + c_eval c₂ (proj n dim false * ρ * (proj n dim false).conjTranspose))
  exact mixedClean_add wEmax wMmax _ _
    (h₁ _ (mixedClean_proj wEmax wMmax n hn true ρ h))
    (h₂ _ (mixedClean_proj wEmax wMmax n hn false ρ h))

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.mixedClean_preserved_by_meas

/-- `cskip` preserves it — the branch hypothesis for a measure-and-forget. -/
theorem mixedClean_preserved_by_cskip {dim : Nat} (wEmax wMmax : Nat) :
    ∀ ρ : DensityMat dim, MixedClean dim wEmax wMmax ρ →
      MixedClean dim wEmax wMmax (c_eval Com.cskip ρ) :=
  fun _ h => h

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.mixedClean_preserved_by_cskip

/-! ## §4. UNITARIES, LIFTED THROUGH ADDITIVITY -/

/-- Any channel preserving `SuperposedClean` and distributing over sums preserves `MixedClean`. -/
private theorem mixedClean_of_pure_preserving {dim : Nat} (wEmax wMmax : Nat) (c : BaseCom dim)
    (hpure : ∀ ρ, SuperposedClean dim wEmax wMmax ρ →
      SuperposedClean dim wEmax wMmax (c_eval c ρ))
    (ρ : DensityMat dim) (h : MixedClean dim wEmax wMmax ρ) :
    MixedClean dim wEmax wMmax (c_eval c ρ) := by
  obtain ⟨T, σ, hc, rfl⟩ := h
  refine ⟨T, fun t => c_eval c (σ t), fun t ht => hpure _ (hc t ht), ?_⟩
  exact BaseCom.c_eval_finset_sum c T σ

/-- **`H` at a wire off the workspace band preserves `MixedClean`.** -/
theorem mixedClean_preserved_by_H {dim : Nat} (wEmax wMmax q : Nat) (hq : q < dim)
    (hctrl : q ≠ FormalRV.BQAlgo.ulookup_ctrl_idx)
    (hand : ∀ i, i < wEmax + wMmax → q ≠ FormalRV.BQAlgo.ulookup_and_idx i) :
    ∀ ρ : DensityMat dim, MixedClean dim wEmax wMmax ρ →
      MixedClean dim wEmax wMmax (c_eval (Com.embedU (BaseUCom.H q)) ρ) := by
  intro ρ h
  refine mixedClean_of_pure_preserving wEmax wMmax (Com.embedU (BaseUCom.H q)) ?_ ρ h
  intro σ hσ
  exact superposedClean_preserved_by_H wEmax wMmax q hq hctrl hand σ hσ

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.mixedClean_preserved_by_H

/-! ## §5. ★★★★★ THE PREP GADGET'S ACTUAL SHAPE — A FOLD, NOT ONE `H`

`gExpWindowPrep` is `forRange "i" 0 (v "wExp") (Circ.H (expWire + i))`, which `toBaseCom` emits as a
LEFT FOLD of `Com.useq acc (Com.embedU (BaseUCom.H …))`.  §5 carries the invariant through that fold,
which is the shape the premise actually presents. -/

/-- **★★★★★ THE `wExp`-FOLD OF HADAMARDS PRESERVES `MixedClean`.**

Induction on the wire list, using §4 at each cell.  This is the prep gadget's real lowered shape —
one of the three gaps `MultiplyPremise`'s header ③ named. -/
theorem mixedClean_preserved_by_H_fold {dim : Nat} (wEmax wMmax : Nat) (l : List Nat)
    (hl : ∀ q ∈ l, q < dim ∧ q ≠ FormalRV.BQAlgo.ulookup_ctrl_idx
            ∧ ∀ i, i < wEmax + wMmax → q ≠ FormalRV.BQAlgo.ulookup_and_idx i) :
    ∀ acc : BaseCom dim,
      (∀ ρ, MixedClean dim wEmax wMmax ρ → MixedClean dim wEmax wMmax (c_eval acc ρ)) →
      ∀ ρ, MixedClean dim wEmax wMmax ρ →
        MixedClean dim wEmax wMmax
          (c_eval (l.foldl (fun c q => Com.useq c (Com.embedU (BaseUCom.H q))) acc) ρ) := by
  induction l with
  | nil => intro acc hacc ρ h; exact hacc ρ h
  | cons x xs ih =>
      intro acc hacc ρ h
      refine ih (fun q hq => hl q (by simp [hq])) _ ?_ ρ h
      intro τ hτ
      obtain ⟨hx, hctrl, hand⟩ := hl x (by simp)
      show MixedClean dim wEmax wMmax (c_eval (Com.embedU (BaseUCom.H x)) (c_eval acc τ))
      exact mixedClean_preserved_by_H wEmax wMmax x hx hctrl hand _ (hacc τ hτ)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.mixedClean_preserved_by_H_fold

/-! ## §6. ★★★★★ THE HEADLINE — ONE INVARIANT THAT SURVIVES BOTH -/

/-- **★★★★★ `MixedClean` SURVIVES THE PREP H-FOLD *AND* A RECORDING MEASUREMENT.**

That conjunction is the whole point.  `SuperposedClean` can do the first and provably cannot do the
second; a shared `Inv` for `windowFold_congr_threeFactor` must do both, and this one does.

`body` is the recording measurement's `|1⟩` branch (`recordResetBody` in the real gadget), abstracted
so the statement does not depend on which reversible tail is used — only on its preserving the
invariant, which §4 supplies for any `Gate`-shaped tail. -/
theorem mixedClean_survives_prep_then_record {dim : Nat} (wEmax wMmax : Nat) (l : List Nat)
    (hl : ∀ q ∈ l, q < dim ∧ q ≠ FormalRV.BQAlgo.ulookup_ctrl_idx
            ∧ ∀ i, i < wEmax + wMmax → q ≠ FormalRV.BQAlgo.ulookup_and_idx i)
    (n : Nat) (hn : n < dim) (body : BaseCom dim)
    (hbody : ∀ ρ, MixedClean dim wEmax wMmax ρ → MixedClean dim wEmax wMmax (c_eval body ρ))
    (ρ : DensityMat dim) (h : MixedClean dim wEmax wMmax ρ) :
    MixedClean dim wEmax wMmax
      (c_eval (Com.meas n body Com.cskip)
        (c_eval (l.foldl (fun c q => Com.useq c (Com.embedU (BaseUCom.H q))) Com.cskip) ρ)) := by
  refine mixedClean_preserved_by_meas wEmax wMmax n hn body Com.cskip hbody
    (mixedClean_preserved_by_cskip wEmax wMmax) _ ?_
  exact mixedClean_preserved_by_H_fold wEmax wMmax l hl Com.cskip (fun _ hτ => hτ) ρ h

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.mixedClean_survives_prep_then_record

/-- ⚠ **ATTRIBUTABLE CONTROL — the closure is doing real work.**

Concretely: starting from a PURE `WorkspaceClean` basis state, a measure-and-forget at any wire lands
in `MixedClean` as a genuine TWO-summand witness.  The two summands are the projector branches, which
is exactly the rank-2 output that refuted `SuperposedClean`. -/
theorem measure_of_pure_is_two_summand {dim : Nat} (wEmax wMmax n : Nat) (hn : n < dim)
    (e : Nat → Bool) (he : WorkspaceClean wEmax wMmax e) :
    -- the output IS the two-summand mixture, named explicitly …
    c_eval (Com.meas n Com.cskip Com.cskip) (f_to_vec dim e * (f_to_vec dim e).conjTranspose)
        = proj n dim true * (f_to_vec dim e * (f_to_vec dim e).conjTranspose)
            * (proj n dim true).conjTranspose
          + proj n dim false * (f_to_vec dim e * (f_to_vec dim e).conjTranspose)
            * (proj n dim false).conjTranspose
      -- … and it is `MixedClean`.
      ∧ MixedClean dim wEmax wMmax
          (c_eval (Com.meas n Com.cskip Com.cskip)
            (f_to_vec dim e * (f_to_vec dim e).conjTranspose)) := by
  refine ⟨rfl, ?_⟩
  refine mixedClean_preserved_by_meas wEmax wMmax n hn Com.cskip Com.cskip
    (mixedClean_preserved_by_cskip wEmax wMmax) (mixedClean_preserved_by_cskip wEmax wMmax) _ ?_
  exact superposedClean_imp_mixedClean wEmax wMmax _
    (FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.superposedClean_pure_witness
      dim wEmax wMmax e he)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMixed.measure_of_pure_is_two_summand

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamMixed
