import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedWordsRw

/-!
# The five rows of `gLaRwAtLoaded` with a folded source in sequence

This module composes the five rows of `gLaRwAtLoaded` reading a folded source register: copy,
virtual copy, lookup-add, virtual uncopy, uncopy, each read from its own action on inputs
precomposed with a word map `v` (`lr_chainV`). `lr_chain` is the instance at GE2021's own lookup-add
row, and `bandFrame_cf` shows that the virtual-window copy acts outside a band it neither reads nor
writes.
-/

set_option autoImplicit false

/-! ## `gLaRwAtLoaded` with a folded source: the five rows in sequence -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.SemanticProof (copyWindowN)
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- the virtual-window copy acts outside a band it neither reads nor writes -/
theorem bandFrame_cf (P g L sr wM k a lo hi : Nat) (hP : 0 < P) (hg : 0 < g) (hgL : g ≤ L)
    (hs : sr + P * (L + 1) ≤ lo ∨ hi ≤ sr) (ht : a + wM ≤ lo ∨ hi ≤ a) :
    BandFrame (fun x ↦ xorRegN x a wM (vwWindowN P g L sr wM k x)) lo hi := by
  refine ⟨fun x q h1 h2 ↦ testBit_xorRegN_out (by omega), fun x x' hxy q hq ↦ ?_⟩
  have hv : vwWindowN P g L sr wM k x = vwWindowN P g L sr wM k x' :=
    vw_congr hP hg hgL (fun q' h1 h2 ↦ hxy q' (by omega))
  show (xorRegN x a wM (vwWindowN P g L sr wM k x)).testBit q =
    (xorRegN x' a wM (vwWindowN P g L sr wM k x')).testBit q
  rw [hv]
  by_cases h : a ≤ q ∧ q < a + wM
  · rw [testBit_xorRegN_in h.1 h.2, testBit_xorRegN_in h.1 h.2, hxy q hq]
  · rw [testBit_xorRegN_out (by omega), testBit_xorRegN_out (by omega), hxy q hq]

section LRChain

variable {dim W g L P tg ob zb ctrl cb eb ew sr k wE wM tOff : Nat} {T : Nat → Nat}

/-- copy, virtual copy, lookup-add, virtual uncopy, uncopy: each row read from its own action,
on inputs precomposed with `v` -/
theorem lr_chainV (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM)
    (C1 C2 C3 C4 C5 : BaseCom dim)
    (h1 : PairAction C1 id (fun z ↦ word dim (copyWindowN z wE eb ew zb wE)))
    (h2 : PairAction C2 id (fun z ↦ word dim (xorRegN z (zb + wE) wM
      (vwWindowN P g L sr wM k z))))
    (inp3 g3 : Nat → Nat)
    (h3 : MargAction C3 inp3 (restWires dim (gapWires dim cb (cb + laM (wE + wM) W))) g3)
    (h4 : PairAction C4 id (fun z ↦ word dim (xorRegN z (zb + wE) wM
      (vwWindowN P g L sr wM k z))))
    (h5 : PairAction C5 id (fun z ↦ word dim (copyWindowN z wE eb ew zb wE)))
    (v : Nat → Nat) (hv : ∀ z, z < 2 ^ dim → v z < 2 ^ dim)
    (hfix3 : ∀ z, inp3 (lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W (v z)) =
      lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W (v z))
    (hout3 : ∀ z, g3 (lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W (v z)) =
      lrX3 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T (v z))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + laM (wE + wM) W)))
      (c_eval (Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5))))
        (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) (v z)) α *
          (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) (v z))
            α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (lrQN P L g tg ob zb (lwS wE wM) ctrl eb ew sr k wE wM tOff T
          (v z)) cb (cb + laM (wE + wM) W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (lrQN P L g tg ob zb (lwS wE wM) ctrl eb ew sr k wE wM tOff
          T (v z)) cb (cb + laM (wE + wM) W - cb) 0) α)ᴴ := by
  obtain ⟨hP, hg0, hgL0⟩ := lr_facts G
  have ⟨hwE, hwM, G0, hze, hec, hso, hst⟩ := G
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
  have e : P * (L + 1) = P * L + P := by ring
  have := Nat.two_pow_pos ((wE + wM) / 2)
  have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have hR : ∀ q ∈ restWires dim (gapWires dim cb (cb + laM (wE + wM) W)),
      cb ≤ q ∧ q < cb + laM (wE + wM) W := fun q hq ↦ (mem_gapRest (by omega) q).mp hq
  have fC2 := bandFrame_cf P g L sr wM k (zb + wE) cb (cb + laM (wE + wM) W) hP hg0 hgL0
    (Or.inl (by omega)) (Or.inl (by omega))
  have fC1 := bandFrame_cw wE eb ew zb cb (cb + laM (wE + wM) W) (Or.inl (by omega))
    (Or.inl (by omega))
  have hρ0 := wordKet_posSemidef dim
    (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) (v z)) α
  have s1 : c_eval C1 (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb
      (laM (wE + wM) W) (v z)) α * (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb
        (laM (wE + wM) W) (v z)) α)ᴴ) =
      wordKet dim (fun z ↦ lwX1 P L ob zb ctrl cb eb ew wE wM W (v z)) α *
        (wordKet dim (fun z ↦ lwX1 P L ob zb ctrl cb eb ew wE wM W (v z)) α)ᴴ := by
    have h := (MargAction.of_pair h1).on_wordKet (by simp)
      (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) (v z)) α
      (fun z hz ↦ ⟨(lr_lt (k := k) G (hv z hz)).1, rfl⟩) (fun _ _ w' hw' ↦ by simp at hw')
    rw [forgetRest_nil] at h
    exact h
  have s2 : c_eval C2 (c_eval C1 (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb
      (laM (wE + wM) W) (v z)) α * (wordKet dim (fun z ↦ lwPreN P L ob zb (lwS wE wM) ctrl cb
        (laM (wE + wM) W) (v z)) α)ᴴ)) =
      wordKet dim (fun z ↦ lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W (v z)) α *
        (wordKet dim (fun z ↦ lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W (v z)) α)ᴴ := by
    rw [s1]
    have h := (MargAction.of_pair h2).on_wordKet (by simp)
      (fun z ↦ lwX1 P L ob zb ctrl cb eb ew wE wM W (v z)) α
      (fun z hz ↦ ⟨(lr_lt (k := k) G (hv z hz)).2.1, rfl⟩) (fun _ _ w' hw' ↦ by simp at hw')
    rw [forgetRest_nil] at h
    exact h
  have s3 := h3.on_wordKet (gapRest_lt (by omega))
    (fun z ↦ lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W (v z))
    α (fun z hz ↦ ⟨(lr_lt (k := k) G (hv z hz)).2.2, hfix3 z⟩) (fun z _ w' hw' ↦ by
      have := hR w' hw'
      rw [hout3 z]
      simp (disch := omega) only [lrX3, testBit_setRegN_in, Nat.zero_testBit])
  rw [← s2, show (fun z ↦ g3 (lrX2 P L g ob zb ctrl cb eb ew sr k wE wM W (v z))) =
    (fun z ↦ lrX3 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T (v z)) from funext hout3] at s3
  have hρ3 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C3 _
    (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C2 _
    (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C1 _ hρ0))
  have s4 := (MargAction.of_pair h4).afterS (fun _ ↦ True) (by simp) (gapRest_lt (by omega))
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    (fun x _ _ q hq ↦ fC2.1 x q (hR q hq).1 (hR q hq).2)
    (fun x _ _ ↦ fC2.clr _ hR x) (fun _ _ _ q hq ↦ by simp at hq) _ hρ3 α
    (fun z ↦ lrX3 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T (v z))
    (fun z hz ↦ ⟨(lr_lt34 G (hv z hz)).1, trivial⟩) s3
  rw [List.nil_append] at s4
  have hρ4 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C4 _ hρ3
  have s5 := (MargAction.of_pair h5).afterS (fun _ ↦ True) (by simp) (gapRest_lt (by omega))
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    (fun x _ _ q hq ↦ fC1.1 x q (hR q hq).1 (hR q hq).2)
    (fun x _ _ ↦ fC1.clr _ hR x) (fun _ _ _ q hq ↦ by simp at hq) _ hρ4 α
    (fun z ↦ lrX4 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T (v z))
    (fun z hz ↦ ⟨(lr_lt34 G (hv z hz)).2, trivial⟩) s4
  rw [List.nil_append] at s5
  have hfun : (fun z ↦ copyWindowN (lrX4 P L g tg ob zb ctrl cb eb ew sr k wE wM W tOff T (v z)) wE
      eb ew zb wE) = (fun z ↦ setRegN (lrQN P L g tg ob zb (lwS wE wM) ctrl eb ew sr k wE wM tOff T
        (v z)) cb (cb + laM (wE + wM) W - cb) 0) :=
    funext (fun z ↦ lr_final G (v z))
  rw [c_eval_useq, c_eval_useq, c_eval_useq, c_eval_useq, s5, hfun]

/-- the five rows, at GE2021's own lookup-add row -/
theorem lr_chain (G : LRLay dim W g L P tg ob zb ctrl cb eb ew sr wE wM)
    (C1 C2 C3 C4 C5 : BaseCom dim)
    (h1 : PairAction C1 id (fun z ↦ word dim (copyWindowN z wE eb ew zb wE)))
    (h2 : PairAction C2 id (fun z ↦ word dim (xorRegN z (zb + wE) wM
      (vwWindowN P g L sr wM k z))))
    (h3 : MargAction C3 (laPreN P L ob (wE + wM) (zb + (wE + wM)) (zb + 2 * (wE + wM))
        (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ctrl cb W)
      (restWires dim (gapWires dim cb (cb + laM (wE + wM) W)))
      (fun z ↦ setRegN (laQN P L g tg ob (wE + wM) zb (zb + (wE + wM)) (zb + 2 * (wE + wM))
        (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) ctrl tOff T z) cb
        (cb + laM (wE + wM) W - cb) 0))
    (h4 : PairAction C4 id (fun z ↦ word dim (xorRegN z (zb + wE) wM
      (vwWindowN P g L sr wM k z))))
    (h5 : PairAction C5 id (fun z ↦ word dim (copyWindowN z wE eb ew zb wE)))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + laM (wE + wM) W)))
      (c_eval (Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5))))
        (wordKet dim (lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W)) α *
          (wordKet dim (lwPreN P L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W)) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (lrQN P L g tg ob zb (lwS wE wM) ctrl eb ew sr k wE wM tOff T z)
          cb (cb + laM (wE + wM) W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (lrQN P L g tg ob zb (lwS wE wM) ctrl eb ew sr k wE wM tOff
          T z) cb (cb + laM (wE + wM) W - cb) 0) α)ᴴ :=
  lr_chainV G C1 C2 C3 C4 C5 h1 h2 _ _ h3 h4 h5 id (fun _ h ↦ h) (fun z ↦ lr_A3 G z)
    (fun _ ↦ rfl) α

end LRChain

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.lr_chainV
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.lr_chain
