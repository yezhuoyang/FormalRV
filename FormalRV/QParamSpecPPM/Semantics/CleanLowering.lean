import FormalRV.QParamSpecPPM.Semantics.LoweringComposition
import FormalRV.QParamPPM.MeasureResetCore

/-!
# Lowering up to junk on clean wires

This module conditions the lowering relation on clean wires, because the unconditional relation fails for
every real rotation gadget, whose result depends on its ancilla and record wires starting in `|0⟩`.
`CleanOn` says a list of wires is clean, and `LowersUpToJunkOn` and `EncapsulatesGateOn` are the
conditional forms of `LowersUpToJunk` and `EncapsulatesGate` (`lowersUpToJunk_toOn`,
`encapsulatesGate_toOn`). It proves that fresh commands and resource-local junk preserve cleanliness
(`cleanOn_c_eval_of_fresh`, `cleanOn_of_resourceLocal_proj`) and gives the sequence and fold rules
(`encapsulatesGateOn_seq`, `encapsulatesGateOn_foldl`).

## Why the unconditional relation fails

`LowersUpToJunk Cp Cs J` quantifies over every input `ρ`. A compiled rotation gadget reads its
measurement-ancilla and record wires: DJ's `quarterRot` writes three records `m[base]`,
`m[base+1]`, `m[base+2]` and measures `anc[0]` twice, and a dirty record inverts the frame
correction (with `m[base+1] = |1⟩` on input the gadget applies `Z_Q · S` instead of `S`, which is
distinguishable on the data wire). No junk `J` supported away from the data repairs that, and the
only `J` meeting the `∀ ρ` form is the vacuous `c_eval Cp ∘ conj(S†)`. So the relation carries a
precondition: the wires the gadget reads and expects fresh are in `|0⟩`.

That precondition costs nothing where the relation is consumed: `ppmSpecSat_of_resourceLocal` uses
the lowering at the one state `toVec pre * (toVec pre)ᴴ`, and an `assumes` puts every wire it does
not name in `|0⟩` (`Ket.toVec`).

## Map

§1 `CleanOn`, stated with `SuppAt … false`; §2 the conditional relations; §3 preservation of
cleanliness by fresh commands (`ComFresh`) and by resource-local junk; §4 the sequence rule, where
the second step's precondition is delivered by the first step's channel; §5 the fold rule, over an
arbitrary seed with per-step wire sets and a `Nodup` list. No branch is enumerated here: the branch
collapse lives in the per-gadget leaf `FormalRV/QParamPPM/Quarter/QuarterRotEncapsulation.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.Junk

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore
open Matrix

/-! ## §1 Clean on a wire set -/

/-- **EVERY WIRE OF `W` IS IN `|0⟩`.**  `SuppAt dim w false ρ` is `P⁰_w ρ P⁰_w = ρ` — the same
predicate the writer arm of `specTriple` is stated with, so the obligation's own `assumes`
delivers it without translation. -/
def CleanOn (dim : Nat) (W : List Nat) (ρ : DensityMat dim) : Prop :=
  ∀ w ∈ W, SuppAt dim w false ρ

theorem cleanOn_nil {dim : Nat} (ρ : DensityMat dim) : CleanOn dim [] ρ := by
  intro w hw; simp at hw

theorem cleanOn_cons {dim w : Nat} {W : List Nat} {ρ : DensityMat dim}
    (hw : SuppAt dim w false ρ) (hW : CleanOn dim W ρ) : CleanOn dim (w :: W) ρ := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hw
  · exact hW v hv

theorem cleanOn_of_cons {dim w : Nat} {W : List Nat} {ρ : DensityMat dim}
    (h : CleanOn dim (w :: W) ρ) : SuppAt dim w false ρ ∧ CleanOn dim W ρ :=
  ⟨h w (by simp), fun v hv => h v (by simp [hv])⟩

/-- Monotone in the wire set: a state clean on a superset is clean on the subset. -/
theorem cleanOn_mono {dim : Nat} {W W' : List Nat} (hsub : ∀ w ∈ W', w ∈ W)
    {ρ : DensityMat dim} (h : CleanOn dim W ρ) : CleanOn dim W' ρ :=
  fun w hw => h w (hsub w hw)

theorem cleanOn_append {dim : Nat} {W₁ W₂ : List Nat} {ρ : DensityMat dim}
    (h₁ : CleanOn dim W₁ ρ) (h₂ : CleanOn dim W₂ ρ) : CleanOn dim (W₁ ++ W₂) ρ := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact h₁ w hw
  · exact h₂ w hw

theorem cleanOn_append_left {dim : Nat} {W₁ W₂ : List Nat} {ρ : DensityMat dim}
    (h : CleanOn dim (W₁ ++ W₂) ρ) : CleanOn dim W₁ ρ :=
  cleanOn_mono (fun _ hw => List.mem_append.mpr (Or.inl hw)) h

theorem cleanOn_append_right {dim : Nat} {W₁ W₂ : List Nat} {ρ : DensityMat dim}
    (h : CleanOn dim (W₁ ++ W₂) ρ) : CleanOn dim W₂ ρ :=
  cleanOn_mono (fun _ hw => List.mem_append.mpr (Or.inr hw)) h

/-! ## §2 The conditional relations -/

/-- **`Cp` LOWERS `Cs` UP TO `J`, ON INPUTS CLEAN ON `W`.**  The unconditional
`LowersUpToJunk` is the case `W = []`. -/
def LowersUpToJunkOn {dim : Nat} (W : List Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ ρ, CleanOn dim W ρ → c_eval Cp ρ = J (c_eval Cs ρ)

/-- **`Cp` IS THE GATE `U` UP TO JUNK, ON INPUTS CLEAN ON `W`.** -/
def EncapsulatesGateOn {dim : Nat} (W : List Nat) (Cp : BaseCom dim) (U : BaseUCom dim)
    (J : DensityMat dim → DensityMat dim) : Prop :=
  LowersUpToJunkOn W Cp (Com.embedU U) J

/-- An unconditional lowering is a conditional one at any wire set. -/
theorem lowersUpToJunk_toOn {dim : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} (h : LowersUpToJunk Cp Cs J) (W : List Nat) :
    LowersUpToJunkOn W Cp Cs J :=
  fun ρ _ => h ρ

/-- …and at `W = []` the two coincide. -/
theorem lowersUpToJunkOn_nil_iff {dim : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} :
    LowersUpToJunkOn [] Cp Cs J ↔ LowersUpToJunk Cp Cs J :=
  ⟨fun h ρ => h ρ (cleanOn_nil ρ), fun h => lowersUpToJunk_toOn h []⟩

theorem encapsulatesGate_toOn {dim : Nat} {Cp : BaseCom dim} {U : BaseUCom dim}
    {J : DensityMat dim → DensityMat dim} (h : EncapsulatesGate Cp U J) (W : List Nat) :
    EncapsulatesGateOn W Cp U J :=
  lowersUpToJunk_toOn h W

/-- Weakening: a lowering under a smaller precondition holds under a larger one. -/
theorem lowersUpToJunkOn_mono {dim : Nat} {W W' : List Nat} (hsub : ∀ w ∈ W', w ∈ W)
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim}
    (h : LowersUpToJunkOn W' Cp Cs J) : LowersUpToJunkOn W Cp Cs J :=
  fun ρ hρ => h ρ (cleanOn_mono hsub hρ)

theorem lowersUpToJunkOn_refl {dim : Nat} (W : List Nat) (C : BaseCom dim) :
    LowersUpToJunkOn W C C id :=
  fun _ _ => rfl

/-! ## §3 Cleanliness is preserved — by fresh commands and by resource-local junk

Both facts are one-liners over the existing rail, and both are needed by the sequence rule: the
first step's COMPILED channel must deliver the second step's precondition (a fact about `Cp₁`),
and the junk `J₁` must not dirty the wires the second step's SOURCE will be run on. -/

/-- **A COMMAND FRESH ON `w` LEAVES `w` CLEAN.**  `resourceLocal_c_eval_of_fresh` at
`M := proj0` says `P⁰_w · c_eval C σ · P⁰_w = c_eval C (P⁰_w σ P⁰_w)`, and `SuppAt` is exactly the
right-hand side collapsing to `c_eval C σ`. -/
theorem suppAt_c_eval_of_fresh {dim w : Nat} (hw : w < dim) (C : BaseCom dim)
    (hfresh : ComFresh w C) {σ : DensityMat dim} (hσ : SuppAt dim w false σ) :
    SuppAt dim w false (c_eval C σ) := by
  have hRL := resourceLocal_c_eval_of_fresh proj0 hw C hfresh
  have hproj : BaseUCom.proj w dim false = pad_u dim w proj0 := rfl
  have hH : (pad_u dim w proj0)ᴴ = pad_u dim w proj0 := by
    rw [← hproj]; exact BaseUCom.proj_conjTranspose w dim false
  show BaseUCom.proj w dim false * c_eval C σ * BaseUCom.proj w dim false = c_eval C σ
  rw [hproj]
  calc pad_u dim w proj0 * c_eval C σ * pad_u dim w proj0
      = pad_u dim w proj0 * c_eval C σ * (pad_u dim w proj0)ᴴ := by rw [hH]
    _ = c_eval C (pad_u dim w proj0 * σ * (pad_u dim w proj0)ᴴ) := hRL σ
    _ = c_eval C σ := by rw [hH, ← hproj, hσ]

/-- …lifted to a wire set. -/
theorem cleanOn_c_eval_of_fresh {dim : Nat} {W : List Nat} (hW : ∀ w ∈ W, w < dim)
    (C : BaseCom dim) (hfresh : ∀ w ∈ W, ComFresh w C)
    {σ : DensityMat dim} (hσ : CleanOn dim W σ) : CleanOn dim W (c_eval C σ) :=
  fun w hw => suppAt_c_eval_of_fresh (hW w hw) C (hfresh w hw) (hσ w hw)

/-- **RESOURCE-LOCAL JUNK LEAVES A CLEAN WIRE CLEAN.**  `ResourceLocal P J` with `P` the
`|0⟩` projector of `w`: `P · J σ · P = J (P σ P) = J σ`. -/
theorem suppAt_of_resourceLocal_proj {dim w : Nat} {J : DensityMat dim → DensityMat dim}
    (hJ : ResourceLocal (BaseUCom.proj w dim false) J)
    {σ : DensityMat dim} (hσ : SuppAt dim w false σ) : SuppAt dim w false (J σ) := by
  have hH := BaseUCom.proj_conjTranspose w dim false
  show BaseUCom.proj w dim false * J σ * BaseUCom.proj w dim false = J σ
  calc BaseUCom.proj w dim false * J σ * BaseUCom.proj w dim false
      = BaseUCom.proj w dim false * J σ * (BaseUCom.proj w dim false)ᴴ := by rw [hH]
    _ = J (BaseUCom.proj w dim false * σ * (BaseUCom.proj w dim false)ᴴ) := hJ σ
    _ = J σ := by rw [hH, hσ]

theorem cleanOn_of_resourceLocal_proj {dim : Nat} {W : List Nat}
    {J : DensityMat dim → DensityMat dim}
    (hJ : ∀ w ∈ W, ResourceLocal (BaseUCom.proj w dim false) J)
    {σ : DensityMat dim} (hσ : CleanOn dim W σ) : CleanOn dim W (J σ) :=
  fun w hw => suppAt_of_resourceLocal_proj (hJ w hw) (hσ w hw)

/-- The source side of a lowering is usually a data-only command; when it is fresh on the
junk's wires this discharges its cleanliness transport in the fold rule. -/
theorem cleanOn_c_eval_embedU_of_fresh {dim : Nat} {W : List Nat} (hW : ∀ w ∈ W, w < dim)
    (U : BaseUCom dim) (hfresh : ∀ w ∈ W, BaseUCom.is_fresh w U)
    {σ : DensityMat dim} (hσ : CleanOn dim W σ) : CleanOn dim W (c_eval (Com.embedU U) σ) :=
  cleanOn_c_eval_of_fresh hW (Com.embedU U) (fun w hw => hfresh w hw) hσ

/-! ## §4 The sequence rule

`useq Cp₁ Cp₂` lowers `useq Cs₁ Cs₂` up to `J₂ ∘ J₁` on inputs clean on `W`, provided
  (i)   step 1 lowers on `W₁`, and `W`-clean inputs are `W₁`-clean;
  (ii)  step 2 lowers on `W₂`, and step 1's COMPILED channel delivers `W₂`-cleanliness from
        `W`-cleanliness;
  (iii) `J₁` is transparent to `Cs₂` (the unconditional rule's hypothesis, unchanged).

(ii) is stated on `c_eval Cp₁`, not on `J₁ ∘ c_eval Cs₁` — the two are equal on the states in
question, but the freshness lemma of §3 is about the compiled command and that is what a caller
has in hand. -/
theorem lowersUpToJunkOn_useq {dim : Nat} {W W₁ W₂ : List Nat}
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
    (h₁ : LowersUpToJunkOn W₁ Cp₁ Cs₁ J₁) (h₂ : LowersUpToJunkOn W₂ Cp₂ Cs₂ J₂)
    (hcomm : JunkCommutesWith J₁ Cs₂)
    (hW₁ : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
    (hpres : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ)) :
    LowersUpToJunkOn W (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ J₁) := by
  intro ρ hρ
  show c_eval Cp₂ (c_eval Cp₁ ρ) = J₂ (J₁ (c_eval Cs₂ (c_eval Cs₁ ρ)))
  rw [h₂ (c_eval Cp₁ ρ) (hpres ρ hρ), h₁ ρ (hW₁ ρ hρ), hcomm (c_eval Cs₁ ρ)]

/-- The common case: both steps read the SAME wire set, and step 1 preserves it. -/
theorem lowersUpToJunkOn_useq_same {dim : Nat} {W : List Nat}
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
    (h₁ : LowersUpToJunkOn W Cp₁ Cs₁ J₁) (h₂ : LowersUpToJunkOn W Cp₂ Cs₂ J₂)
    (hcomm : JunkCommutesWith J₁ Cs₂)
    (hpres : ∀ ρ, CleanOn dim W ρ → CleanOn dim W (c_eval Cp₁ ρ)) :
    LowersUpToJunkOn W (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ J₁) :=
  lowersUpToJunkOn_useq h₁ h₂ hcomm (fun _ h => h) hpres

theorem encapsulatesGateOn_seq {dim : Nat} {W W₁ W₂ : List Nat}
    {Cp₁ Cp₂ : BaseCom dim} {U₁ U₂ : BaseUCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
    (h₁ : EncapsulatesGateOn W₁ Cp₁ U₁ J₁) (h₂ : EncapsulatesGateOn W₂ Cp₂ U₂ J₂)
    (hcomm : JunkCommutesWith J₁ (Com.embedU U₂))
    (hW₁ : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
    (hpres : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ)) :
    EncapsulatesGateOn W (Com.useq Cp₁ Cp₂) (UCom.seq U₁ U₂) (J₂ ∘ J₁) := by
  intro ρ hρ
  rw [c_eval_embedU_seq U₁ U₂ ρ]
  exact lowersUpToJunkOn_useq h₁ h₂ hcomm hW₁ hpres ρ hρ

/-! ## §5 The fold rule

Over an arbitrary seed `(A, B, J0, Wl)`, exactly as `lowersUpToJunk_foldl`, with per-step wire
sets `W k` and one extra hypothesis: step `k`'s COMPILED channel preserves cleanliness on every
OTHER step's wire set.  `l.Nodup` is what makes "other" meaningful — the same wire set may be
reused by the same step index only if the list never repeats it.

THE ORDER OF QUANTIFIERS IN `hpres` IS `k` (the step that runs) THEN `j` (the step whose
precondition must survive).  Both range over `l`; the `j ≠ k` guard is what a `Nodup` list
supplies at the cons step.

`hpres` IS THE STRONG FORM: step `k` runs on an input clean on ITS OWN wire set `W k` AS WELL
AS on `W j`.  The weak form (only `CleanOn (W j)`) is unprovable for a SHARED wire — `DJ`'s
`H` cells all measure into the same ancilla `M`, so `M ∈ W j` for every `j`, and step `k` keeps
`M` clean only when its own records are clean too (that is what the leaf equation gives).  The
seed `A` delivers every step's precondition, so the cons step has both. -/
theorem lowersUpToJunkOn_foldl {dim : Nat} (F S : Nat → BaseCom dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) (W : Nat → List Nat) :
    ∀ (l : List Nat), l.Nodup →
      (∀ k ∈ l, LowersUpToJunkOn (W k) (F k) (S k) (Jf k)) →
      (∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (S j)) →
      (∀ k ∈ l, ∀ j ∈ l, j ≠ k → ∀ ρ, CleanOn dim (W k) ρ → CleanOn dim (W j) ρ →
        CleanOn dim (W j) (c_eval (F k) ρ)) →
      ∀ (A B : BaseCom dim) (J0 : DensityMat dim → DensityMat dim) (Wl : List Nat),
        LowersUpToJunkOn Wl A B J0 →
        (∀ j ∈ l, JunkCommutesWith J0 (S j)) →
        (∀ j ∈ l, ∀ ρ, CleanOn dim Wl ρ → CleanOn dim (W j) (c_eval A ρ)) →
        LowersUpToJunkOn Wl (l.foldl (fun acc k => Com.useq acc (F k)) A)
                            (l.foldl (fun acc k => Com.useq acc (S k)) B)
                            (junkFoldL Jf l J0) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ A B J0 Wl hA _ _; exact hA
  | cons k ks ih =>
      intro hnd hleaf htr hpres A B J0 Wl hA hJ0 hdeliver
      have hnd' : ks.Nodup := (List.nodup_cons.mp hnd).2
      have hk : k ∉ ks := (List.nodup_cons.mp hnd).1
      refine ih hnd' (fun j hj => hleaf j (by simp [hj]))
        (fun a ha b hb => htr a (by simp [ha]) b (by simp [hb]))
        (fun a ha b hb hab => hpres a (by simp [ha]) b (by simp [hb]) hab)
        (Com.useq A (F k)) (Com.useq B (S k)) (Jf k ∘ J0) Wl
        ?_ ?_ ?_
      · -- the new seed lowers on `Wl`: sequence rule, step `k`'s precondition delivered by `A`
        exact lowersUpToJunkOn_useq hA (hleaf k (by simp)) (hJ0 k (by simp))
          (fun _ h => h) (hdeliver k (by simp))
      · exact fun j hj => junkCommutesWith_comp (hJ0 j (by simp [hj]))
          (htr k (by simp) j (by simp [hj]))
      · -- the new seed still delivers every remaining step's precondition
        intro j hj ρ hρ
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        show CleanOn dim (W j) (c_eval (F k) (c_eval A ρ))
        exact hpres k (by simp) j (by simp [hj]) hjk _ (hdeliver k (by simp) ρ hρ)
          (hdeliver j (by simp [hj]) ρ hρ)

/-- The fold, for a loop whose every step is an encapsulated gate. -/
theorem encapsulatesGateOn_foldl {dim : Nat} (F : Nat → BaseCom dim) (G : Nat → BaseUCom dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) (W : Nat → List Nat)
    (l : List Nat) (hnd : l.Nodup)
    (hleaf : ∀ k ∈ l, EncapsulatesGateOn (W k) (F k) (G k) (Jf k))
    (htr : ∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (Com.embedU (G j)))
    (hpres : ∀ k ∈ l, ∀ j ∈ l, j ≠ k →
      ∀ ρ, CleanOn dim (W k) ρ → CleanOn dim (W j) ρ → CleanOn dim (W j) (c_eval (F k) ρ))
    (A : BaseCom dim) (B : BaseUCom dim) (J0 : DensityMat dim → DensityMat dim) (Wl : List Nat)
    (hA : EncapsulatesGateOn Wl A B J0)
    (hJ0 : ∀ j ∈ l, JunkCommutesWith J0 (Com.embedU (G j)))
    (hdeliver : ∀ j ∈ l, ∀ ρ, CleanOn dim Wl ρ → CleanOn dim (W j) (c_eval A ρ)) :
    LowersUpToJunkOn Wl (l.foldl (fun acc k => Com.useq acc (F k)) A)
                        (l.foldl (fun acc k => Com.useq acc (Com.embedU (G k))) (Com.embedU B))
                        (junkFoldL Jf l J0) :=
  lowersUpToJunkOn_foldl F (fun k => Com.embedU (G k)) Jf W l hnd hleaf htr hpres
    A (Com.embedU B) J0 Wl hA hJ0 hdeliver

/-- The top-level seed: `cskip` lowers `cskip` with `id`, on any wire set, and delivers every
precondition that the wire set already contains. -/
theorem encapsulatesGateOn_foldl_from_skip {dim : Nat} (F : Nat → BaseCom dim)
    (G : Nat → BaseUCom dim) (Jf : Nat → DensityMat dim → DensityMat dim) (W : Nat → List Nat)
    (l : List Nat) (hnd : l.Nodup)
    (hleaf : ∀ k ∈ l, EncapsulatesGateOn (W k) (F k) (G k) (Jf k))
    (htr : ∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (Com.embedU (G j)))
    (hpres : ∀ k ∈ l, ∀ j ∈ l, j ≠ k →
      ∀ ρ, CleanOn dim (W k) ρ → CleanOn dim (W j) ρ → CleanOn dim (W j) (c_eval (F k) ρ))
    (Wl : List Nat) (hWl : ∀ j ∈ l, ∀ w ∈ W j, w ∈ Wl) :
    LowersUpToJunkOn Wl (l.foldl (fun acc k => Com.useq acc (F k)) Com.cskip)
                        (l.foldl (fun acc k => Com.useq acc (Com.embedU (G k))) Com.cskip)
                        (junkFoldL Jf l id) := by
  -- `cskip` as a source is `embedU`-free, so go through the raw fold rule
  exact lowersUpToJunkOn_foldl F (fun k => Com.embedU (G k)) Jf W l hnd hleaf htr hpres
    Com.cskip Com.cskip id Wl (lowersUpToJunkOn_refl Wl Com.cskip)
    (fun j _ => junkCommutesWith_id _)
    (fun j hj ρ hρ => by
      show CleanOn dim (W j) ρ
      exact cleanOn_mono (hWl j hj) hρ)

end FormalRV.QParamSpecPPM.Junk
