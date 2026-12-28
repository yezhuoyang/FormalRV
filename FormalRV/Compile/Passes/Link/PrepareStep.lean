import FormalRV.Compile.Passes.Link.Resolve
import FormalRV.Compile.Passes.Link.WirePrep
import FormalRV.QParamPPM.Pauli.PauliProductResources
import FormalRV.QParamPPM.JunkForget

/-!
# Preparations and frames are the same steps in the two meanings

A preparation takes the next fresh resource wires, resets them (which does nothing: they are
clean) and runs the preparation circuit; the instrument replaces the contents of the logical wires
`anc[a], …`.  Afterwards those logical wires are carried by the new channel wires
(`Sim.prepare`).  A frame applies the same Pauli product in both meanings (`Sim.frame`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.PPM.Prog (PKind PFactor PauliProduct)
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.QParamPPM.CczTeleport (rv prepCom prepCom_eval prepP within_prepP Within)
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation (paulis)
open FormalRV.QParamPPM.PauliMeasurementChannel (paulis_comm_resource)
open FormalRV.QParamPPM.TPreparation (prepT prepTCom prepT_channel)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.CanonicalPreparationChart (boundedPorts)
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile

/-! ## Frames -/

variable {L : Layout} {st : LinkSt} {off : Nat} {P : List PFactorS}
  {ws : List (PKind × Nat × Nat)}

/-- **A frame.** -/
theorem Sim.frame (hL : L.OK) (hw : WF L st) (h : resolve L st off P = some ws)
    {C : BaseCom L.dim} (hC : ∀ τ, c_eval C τ = conjBy (paulis L.dim (chanProduct ws)) τ) :
    Sim L st st C (fun s ↦ .ok
      [⟨product L.lw (logicalWords ws) * s.quantum * (product L.lw (logicalWords ws))ᴴ,
        s.records⟩]) := by
  have hf := (resolve_some L h).1
  have hd := chan_nodup h
  have hlt := chan_lt hL hw hf
  have o1 := hL.records; have o2 := hL.sites; have o3 := hL.slots
  have o4 := hL.parity; have o5 := hL.fits
  intro s τ hs
  obtain ⟨ω, hω, hq⟩ := hs.wires
  have hrel := wordsRel hL hw hω hf
  have keep : ∀ {w x}, w ∉ (chanProduct ws).map PFactor.qubit → SuppAt L.dim w x τ →
      SuppAt L.dim w x (conjBy (paulis L.dim (chanProduct ws)) τ) := fun hm hx ↦
    suppAt_conjBy _ (paulis_comm_resource L.dim _ _ hm _) hx
  refine ⟨_, [conjBy (paulis L.dim (chanProduct ws)) τ], rfl, .cons ?_ .nil, by simp [hC]⟩
  refine ⟨⟨ω, hω, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hA : ω.Lifts (rv L.dim (paulis L.dim (chanProduct ws)))
      (product L.lw (logicalWords ws)) := by
      rw [rv_paulis _ hd hlt]; exact ω.lifts_product hrel
    rw [view_conj hA, ← hq]
    exact ω.clean_conj (fun w hw ↦ ω.offWire_product hrel w hw)
      (fun w hw ↦ (ω.offWire_product hrel w hw).conjTranspose) _
  · refine keep (fun hm ↦ ?_) hs.parity
    rcases chan_wires hw hf hm with h' | ⟨k, _, _, h'⟩ <;> omega
  · intro k hk hk2
    refine keep (fun hm ↦ ?_) (hs.sites k hk hk2)
    rcases chan_wires hw hf hm with h' | ⟨k', h1, _, h'⟩ <;> omega
  · intro k hk hk2
    refine keep (fun hm ↦ ?_) (hs.slots k hk hk2)
    rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega
  · intro j hj1 hj2
    refine keep (fun hm ↦ ?_) (hs.crec j hj1 hj2)
    rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega
  · exact hs.cfresh
  · intro k w hk
    have hwr := hw.rm k w hk
    refine keep (fun hm ↦ ?_) (hs.mrec k w hk)
    rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega

/-! ## Preparations -/

/-- The preparation circuit leaves the other wires alone. -/
theorem prepOn_supp {dim : Nat} (sp : MagicSpecies) (s : Nat) (h : s + arity sp ≤ dim)
    {τ : DensityMat dim} (hc : ∀ t, t < arity sp → SuppAt dim (s + t) false τ) {w : Nat} {x : Bool}
    (hw : w < s ∨ s + arity sp ≤ w) (hx : SuppAt dim w x τ) :
    SuppAt dim w x (c_eval (prepOn dim s sp) τ) := by
  cases sp with
  | tState =>
    have hne : s ≠ w := by simp only [arity] at hw; omega
    rw [show prepOn dim s .tState = prepTCom dim s from rfl, prepT_channel dim s τ (hc 0 one_pos)]
    exact suppAt_conjBy _ (Within.pad (S := [s]) (by simp) _ w (by simpa using Ne.symm hne) _) hx
  | yState =>
    have hne : s ≠ w := by simp only [arity] at hw; omega
    rw [show prepOn dim s .yState = prepYComC dim s from rfl, prepY_channel dim s τ (hc 0 one_pos)]
    exact suppAt_conjBy _ (Within.pad (S := [s]) (by simp) _ w (by simpa using Ne.symm hne) _) hx
  | cczState =>
    have h3 : s + 3 ≤ dim := h
    have hw3 : w < s ∨ s + 3 ≤ w := hw
    have h0 : s < dim := by omega
    have h1 : s + 1 < dim := by omega
    have h2 : s + 2 < dim := by omega
    have e : (prepOn dim s .cczState : BaseCom dim) =
        prepCom ⟨s, h0⟩ ⟨s + 1, h1⟩ ⟨s + 2, h2⟩ := by simp only [prepOn, prepCom]
    have he := prepCom_eval (x := ⟨s, h0⟩) (y := ⟨s + 1, h1⟩) (z := ⟨s + 2, h2⟩) τ
      (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide))
    have hin : Within [s, s + 1, s + 2] (prepP (⟨s, h0⟩ : Fin dim) ⟨s + 1, h1⟩ ⟨s + 2, h2⟩) :=
      within_prepP (by simp) (by simp) (by simp)
        (fun e ↦ by have := congrArg Fin.val e; simp at this)
        (fun e ↦ by have := congrArg Fin.val e; simp at this)
        (fun e ↦ by have := congrArg Fin.val e; simp at this)
    rw [e, he]
    exact suppAt_conjBy _ (hin w (by simp; omega) _) hx

/-- **A preparation**, on the next fresh resource wires. -/
theorem Sim.prepare (hL : L.OK) (hw : WF L st) (sp : MagicSpecies) (a : Nat)
    (h1 : L.dc + a + arity sp ≤ L.lw) (h2 : L.ab + st.site + arity sp ≤ L.mb)
    (h3 : L.mb + st.slot + arity sp ≤ L.ma) {C : BaseCom L.dim}
    (hC : ∀ τ, (∀ t, t < arity sp → SuppAt L.dim (L.ab + st.site + t) false τ) →
      (∀ t, t < arity sp → SuppAt L.dim (L.mb + st.slot + t) false τ) →
        c_eval C τ = c_eval (prepOn L.dim (L.ab + st.site) sp) τ) :
    Sim L st (st.prepare a (arity sp)) C
      (fun s ↦ .ok [⟨prepW L.lw (boundedPorts L.lw (L.dc + a) (arity sp) h1)
        (fun p ↦ ket sp (bits.symm p)) s.quantum, s.records⟩]) := by
  have o0 := hL.data; have o1 := hL.records; have o2 := hL.sites; have o3 := hL.slots
  have o4 := hL.parity; have o5 := hL.fits
  intro s τ hs
  obtain ⟨ω, hω, hq⟩ := hs.wires
  have hsites : ∀ t, t < arity sp → SuppAt L.dim (L.ab + st.site + t) false τ := fun t ht ↦ by
    rw [Nat.add_assoc]; exact hs.sites _ (by omega) (by omega)
  have hslots : ∀ t, t < arity sp → SuppAt L.dim (L.mb + st.slot + t) false τ := fun t ht ↦ by
    rw [Nat.add_assoc]; exact hs.slots _ (by omega) (by omega)
  have hdim : L.ab + st.site + arity sp ≤ L.dim := by omega
  have hcom := hC τ hsites hslots
  have keep : ∀ {w x}, (w < L.ab + st.site ∨ L.ab + st.site + arity sp ≤ w) →
      SuppAt L.dim w x τ → SuppAt L.dim w x (c_eval C τ) := fun hm hx ↦ by
    rw [hcom]; exact prepOn_supp sp _ hdim hsites hm hx
  set W2 := boundedPorts L.dim (L.ab + st.site) (arity sp) hdim with hW2
  set W := boundedPorts L.lw (L.dc + a) (arity sp) h1 with hWdef
  have hinj2 : Function.Injective W2 := boundedPorts_injective _ _ _ _
  have hinj : Function.Injective W := boundedPorts_injective _ _ _ _
  have hfresh : ∀ t, ω.src (W2 t) = none := fun t ↦ by
    cases hsrc : ω.src (W2 t) with
    | none => rfl
    | some w =>
      have hv : (W2 t).val = L.ab + st.site + t := rfl
      rcases (hω _ _).mp hsrc with ⟨he, hlt⟩ | ⟨j, k, hj, _, he⟩
      · omega
      · have := (hw.pm j k hj).1; omega
  refine ⟨_, [c_eval C τ], rfl, .cons ?_ .nil, by simp⟩
  refine ⟨⟨ω.rebind W2 W hinj, fun e w ↦ ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the wires carried after the preparation
    show ω.rebindSrc W2 W e = some w ↔ _
    unfold Wiring.rebindSrc
    cases hp : portOf W2 e with
    | some t =>
      have he : e.val = L.ab + st.site + t := by rw [← portOf_some hp]; rfl
      have hWt : (W t).val = L.dc + a + t := rfl
      simp only [Option.some.injEq, LinkSt.prepare]
      constructor
      · intro hwt
        refine .inr ⟨a + t, st.site + t, ?_, by rw [← hwt, hWt]; omega, by omega⟩
        rw [ite_eq_left ⟨by omega, by omega⟩]
        congr 1; omega
      · rintro (⟨h4, h5⟩ | ⟨j, k, hj, hwj, hek⟩)
        · omega
        · split at hj
          · cases Option.some.inj hj
            exact Fin.ext (by rw [hWt]; omega)
          · have := (hw.pm j k hj).1; omega
    | none =>
      have hne : ∀ t : Fin (arity sp), e.val ≠ L.ab + st.site + t := fun t he ↦
        portOf_none hp t (Fin.ext he.symm)
      have hmem : ∀ v : Fin L.lw, v ∈ List.ofFn W ↔ L.dc + a ≤ v.val ∧ v.val <
        L.dc + a + arity sp := by
        intro v
        rw [List.mem_ofFn]
        constructor
        · rintro ⟨t, rfl⟩
          have hWt : (W t).val = L.dc + a + t := rfl
          have := t.isLt
          omega
        · rintro ⟨h4, h5⟩
          exact ⟨⟨v.val - (L.dc + a), by omega⟩, Fin.ext (by
            show L.dc + a + (v.val - (L.dc + a)) = v.val; omega)⟩
      show (ω.killSrcs (List.ofFn W)).src e = some w ↔ _
      rw [killSrcs_src_iff, hω, hmem]
      simp only [LinkSt.prepare]
      constructor
      · rintro ⟨h4 | ⟨j, k, hj, hwj, hek⟩, h5⟩
        · exact .inl h4
        · exact .inr ⟨j, k, by rw [ite_eq_right (by omega)]; exact hj, hwj, hek⟩
      · rintro (h4 | ⟨j, k, hj, hwj, hek⟩)
        · exact ⟨.inl h4, by omega⟩
        · split at hj
          · rename_i hr
            cases Option.some.inj hj
            exact absurd hek (by have := hne ⟨j - a, by omega⟩; simp only at this; omega)
          · exact ⟨.inr ⟨j, k, hj, hwj, hek⟩, by omega⟩
  · rw [ω.clean_rebind hinj2 hinj hfresh, hq, hcom, prep_channel sp _ hdim τ hsites,
      ω.view_prep hinj2 hinj hfresh]
  · exact keep (by omega) hs.parity
  · intro k hk hk2
    simp only [LinkSt.prepare] at hk
    exact keep (by omega) (hs.sites k (by omega) hk2)
  · intro k hk hk2
    simp only [LinkSt.prepare] at hk
    exact keep (by omega) (hs.slots k (by omega) hk2)
  · exact fun j hj1 hj2 ↦ keep (by omega) (hs.crec j hj1 hj2)
  · exact hs.cfresh
  · exact fun k w hk ↦ keep (by omega) (hs.mrec k w hk)

#verify_clean Sim.frame
#verify_clean Sim.prepare

end FormalRV.Compile.Passes.Link
