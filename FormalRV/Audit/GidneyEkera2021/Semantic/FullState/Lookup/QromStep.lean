import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromChain

/-!
# One level of `unaryQROMSegCoh` from its two halves' rows

This module proves `uq_step`: one level of the unary QROM `unaryQROMSegCoh` meets the lookup's row
at depth `d + 1` when its two halves are opaque commands with the lookup's own row at depth `d`. The
level's gates and cell are its own; the halves enter only through their rows.
-/

set_option autoImplicit false

/-! ### `unaryQROMSegCoh`: one level, composed -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohGeneric (blockComg)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

section UQStep

variable {dim W pb ps sl ss d ab anc ctl base tOff cb : Nat} {T : Nat → Nat}

/-- **One level from its two halves' rows.** The halves are opaque commands with the
lookup's own row at depth `d`; the level's gates and cell are its own. -/
theorem uq_step (G : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb) (C1 C2 : BaseCom dim)
    (h1 : MargAction C1 (uqPreN anc cb d) (restWires dim (gapWires dim cb (cb + 2 ^ d - 1)))
      (fun z ↦ setRegN (uqQN W pb ps sl ss ab anc (anc + d) (base + 2 ^ d) tOff d T z) cb
        (cb + 2 ^ d - 1 - cb) 0))
    (h2 : MargAction C2 (uqPreN anc (cb + 2 ^ d - 1) d)
      (restWires dim (gapWires dim (cb + 2 ^ d - 1) (cb + 2 ^ d - 1 + 2 ^ d - 1)))
      (fun z ↦ setRegN (uqQN W pb ps sl ss ab anc (anc + d) base tOff d T z) (cb + 2 ^ d - 1)
        (cb + 2 ^ d - 1 + 2 ^ d - 1 - (cb + 2 ^ d - 1)) 0))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + 2 ^ (d + 1) - 1)))
      (c_eval (Com.useq (Com.embedU (BaseUCom.CCX ctl (ab + d) (anc + d)))
        (Com.useq C1 (Com.useq (Com.embedU (BaseUCom.CNOT ctl (anc + d)))
          (Com.useq C2 (Com.useq (Com.embedU (BaseUCom.CNOT ctl (anc + d)))
            (blockComg dim (anc + d) ctl (ab + d) (cb + 2 ^ (d + 1) - 2)))))))
        (wordKet dim (uqPreN anc cb (d + 1)) α * (wordKet dim (uqPreN anc cb (d + 1)) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (uqQN W pb ps sl ss ab anc ctl base tOff (d + 1) T z) cb
          (cb + 2 ^ (d + 1) - 1 - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (uqQN W pb ps sl ss ab anc ctl base tOff (d + 1) T z) cb
          (cb + 2 ^ (d + 1) - 1 - cb) 0) α)ᴴ := by
  have ⟨hW, hsl, hps, hab, hac, hcc, hinj, hadr, hanc, hctl, hcb, hcbd⟩ := G
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  have e : cb + 2 ^ d - 1 + 2 ^ d - 1 = cb + 2 ^ (d + 1) - 2 := by omega
  rw [e] at h2
  have hcell := cell_margAction (dim := dim) (q := anc + d) (ct := ctl) (ad := ab + d)
    (r := cb + 2 ^ (d + 1) - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have e2 : cb + 2 ^ (d + 1) - 2 + 1 = cb + 2 ^ (d + 1) - 1 := by omega
  rw [e2] at hcell
  have hR1 : ∀ w ∈ restWires dim (gapWires dim cb (cb + 2 ^ d - 1)),
      cb ≤ w ∧ w < cb + 2 ^ d - 1 :=
    fun w hw ↦ (mem_gapRest (by omega) w).mp hw
  have hR2 : ∀ w ∈ restWires dim (gapWires dim (cb + 2 ^ d - 1) (cb + 2 ^ (d + 1) - 2)),
      cb + 2 ^ d - 1 ≤ w ∧ w < cb + 2 ^ (d + 1) - 2 :=
    fun w hw ↦ (mem_gapRest (by omega) w).mp hw
  have hR3 : ∀ w ∈ restWires dim (gapWires dim (cb + 2 ^ (d + 1) - 2) (cb + 2 ^ (d + 1) - 1)),
      cb + 2 ^ (d + 1) - 2 ≤ w ∧ w < cb + 2 ^ (d + 1) - 1 :=
    fun w hw ↦ (mem_gapRest (by omega) w).mp hw
  have hR21 : ∀ w ∈ restWires dim (gapWires dim (cb + 2 ^ d - 1) (cb + 2 ^ (d + 1) - 2)) ++
      restWires dim (gapWires dim cb (cb + 2 ^ d - 1)), cb ≤ w ∧ w < cb + 2 ^ (d + 1) - 2 := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · have := hR2 w h; omega
    · have := hR1 w h; omega
  have hv : ∀ x y, (∀ q, (q < cb ∨ cb + 2 ^ d - 1 ≤ q) → x.testBit q = y.testBit q) →
      bitN x (anc + d) * T (tOff + base + getRegN x ab d) =
        bitN y (anc + d) * T (tOff + base + getRegN y ab d) := by
    intro x y hxy
    have hg : getRegN x ab d = getRegN y ab d := getRegN_congr (fun j hj ↦ hxy _ (by omega))
    unfold bitN
    rw [hxy (anc + d) (by omega), hg]
  have fQ2 : BandFrame (fun x ↦ setRegN (uqQN W pb ps sl ss ab anc (anc + d) base tOff d T x)
      (cb + 2 ^ d - 1) (cb + 2 ^ (d + 1) - 2 - (cb + 2 ^ d - 1)) 0) cb (cb + 2 ^ d - 1) :=
    (bandFrame_posXor hinj (fun i hi ↦ Or.inl (hcb i hi))
      _ (bandFrame_setRegN anc d 0 cb (cb + 2 ^ d - 1) (Or.inl (by omega))) _ hv).comp
      (bandFrame_setRegN _ _ 0 cb (cb + 2 ^ d - 1) (Or.inr le_rfl))
  have fPre2 : BandFrame (fun x ↦ uqPreN anc (cb + 2 ^ d - 1) d x) cb (cb + 2 ^ d - 1) :=
    (bandFrame_setRegN anc d 0 cb (cb + 2 ^ d - 1) (Or.inl (by omega))).comp
      (bandFrame_setRegN _ _ 0 cb (cb + 2 ^ d - 1) (Or.inr le_rfl))
  have fCX1 : BandFrame (cxN ctl (anc + d)) cb (cb + 2 ^ d - 1) :=
    bandFrame_cxN _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega))
  have fCX2 : BandFrame (cxN ctl (anc + d)) cb (cb + 2 ^ (d + 1) - 2) :=
    bandFrame_cxN _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega))
  have fCell : BandFrame (cellPreN (anc + d) ctl (ab + d) (cb + 2 ^ (d + 1) - 2)) cb
      (cb + 2 ^ (d + 1) - 2) :=
    bandFrame_cellPre _ _ _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr le_rfl)
  have fOut : BandFrame (fun x ↦ setRegN (setRegN x (anc + d) 1 0) (cb + 2 ^ (d + 1) - 2) 1 0)
      cb (cb + 2 ^ (d + 1) - 2) :=
    (bandFrame_setRegN (anc + d) 1 0 cb _ (Or.inl (by omega))).comp
      (bandFrame_setRegN _ 1 0 cb _ (Or.inr le_rfl))
  have s1 : c_eval (Com.embedU (BaseUCom.CCX ctl (ab + d) (anc + d)))
      (wordKet dim (uqPreN anc cb (d + 1)) α * (wordKet dim (uqPreN anc cb (d + 1)) α)ᴴ) =
      wordKet dim (uqU1 ab anc ctl cb d) α * (wordKet dim (uqU1 ab anc ctl cb d) α)ᴴ := by
    have h := (MargAction.of_pair (ccx_pairAction (dim := dim) (a := ctl) (b := ab + d)
      (t := anc + d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).on_wordKet
      (by simp) (uqPreN anc cb (d + 1)) α (fun z hz ↦ ⟨(uq_lt (base := base) (tOff := tOff)
        (T := T) G hz).1, rfl⟩) (fun _ _ w hw ↦ by simp at hw)
    rw [forgetRest_nil] at h
    exact h
  have hρ1 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (Com.embedU (BaseUCom.CCX ctl (ab + d) (anc + d)) : BaseCom dim) _
    (wordKet_posSemidef dim (uqPreN anc cb (d + 1)) α)
  have s2 := h1.on_wordKet (gapRest_lt (by omega)) (uqU1 ab anc ctl cb d) α
    (fun z hz ↦ ⟨(uq_lt (base := base) (tOff := tOff) (T := T) G hz).2.1, uq_A2 G z⟩)
    (fun z _ w hw ↦ by
      have := hR1 w hw
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit])
  rw [← s1] at s2
  have hρ2 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C1 _ hρ1
  have s3 := (MargAction.of_pair (cx_pairAction (dim := dim) (a := ctl) (t := anc + d)
      (by omega) (by omega) (by omega))).afterS (fun _ ↦ True) (by simp) (gapRest_lt (by omega))
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    (fun x _ _ w hw ↦ fCX1.1 x w (hR1 w hw).1 (hR1 w hw).2)
    (fun x _ _ ↦ fCX1.clr _ hR1 x) (fun _ _ _ w hw ↦ by simp at hw) _ hρ2 α
    (uqU2 W pb ps sl ss ab anc ctl base tOff cb d T)
    (fun z hz ↦ ⟨(uq_lt G hz).2.2.1, trivial⟩) s2
  rw [List.nil_append] at s3
  have hρ3 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (Com.embedU (BaseUCom.CNOT ctl (anc + d)) : BaseCom dim) _ hρ2
  have s4 := h2.afterS (fun x ↦ uqPreN anc (cb + 2 ^ d - 1) d x = x) (gapRest_lt (by omega))
    (gapRest_lt (by omega))
    (fun w hw ↦ fPre2.setFrame (hR1 w hw).1 (hR1 w hw).2) (fun _ _ hx ↦ hx)
    (fun x _ _ w hw ↦ fQ2.1 x w (hR1 w hw).1 (hR1 w hw).2)
    (fun x _ _ ↦ fQ2.clr _ hR1 x)
    (fun x _ _ w hw ↦ by
      have := hR2 w hw
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit])
    _ hρ3 α (uqU3 W pb ps sl ss ab anc ctl base tOff cb d T)
    (fun z hz ↦ ⟨(uq_lt G hz).2.2.2.1, uq_A4 G z⟩) s3
  have hρ4 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C2 _ hρ3
  have s5 := (MargAction.of_pair (cx_pairAction (dim := dim) (a := ctl) (t := anc + d)
      (by omega) (by omega) (by omega))).afterS (fun _ ↦ True) (by simp) (fun w hw ↦ by
        have := hR21 w hw; omega)
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    (fun x _ _ w hw ↦ fCX2.1 x w (hR21 w hw).1 (hR21 w hw).2)
    (fun x _ _ ↦ fCX2.clr _ hR21 x) (fun _ _ _ w hw ↦ by simp at hw) _ hρ4 α
    (uqU4 W pb ps sl ss ab anc ctl base tOff cb d T)
    (fun z hz ↦ ⟨(uq_lt G hz).2.2.2.2.1, trivial⟩) s4
  rw [List.nil_append] at s5
  have hρ5 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (Com.embedU (BaseUCom.CNOT ctl (anc + d)) : BaseCom dim) _ hρ4
  have s6 := hcell.afterS (fun x ↦ cellPreN (anc + d) ctl (ab + d) (cb + 2 ^ (d + 1) - 2) x = x)
    (gapRest_lt (by omega)) (fun w hw ↦ by have := hR21 w hw; omega)
    (fun w hw ↦ fCell.setFrame (hR21 w hw).1 (hR21 w hw).2) (fun _ _ hx ↦ hx)
    (fun x _ _ w hw ↦ fOut.1 x w (hR21 w hw).1 (hR21 w hw).2)
    (fun x _ _ ↦ fOut.clr _ hR21 x)
    (fun x _ _ w hw ↦ by
      have := hR3 w hw
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit])
    _ hρ5 α (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T)
    (fun z hz ↦ ⟨(uq_lt G hz).2.2.2.2.2, uq_A6 G z⟩) s5
  have hfun : (fun z ↦ setRegN (setRegN (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z)
      (anc + d) 1 0) (cb + 2 ^ (d + 1) - 2) 1 0) =
      (fun z ↦ setRegN (uqQN W pb ps sl ss ab anc ctl base tOff (d + 1) T z) cb
        (cb + 2 ^ (d + 1) - 1 - cb) 0) :=
    funext (fun z ↦ uq_final G z)
  rw [c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq,
    forgetRest_perm dim (gapRest_split3 (a := cb) (b := cb + 2 ^ d - 1)
      (c := cb + 2 ^ (d + 1) - 2) (by omega) (by omega) (by omega)
      (show cb + 2 ^ (d + 1) - 1 ≤ dim by omega)), s6, hfun]

#verify_clean uq_step

end UQStep

end FormalRV.Audit.GidneyEkera2021.FullState
