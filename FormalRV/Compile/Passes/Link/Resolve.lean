import FormalRV.Compile.Passes.Link.Relation
import FormalRV.Compile.Passes.Link.InstRun

/-!
# A resolved Pauli product in the two meanings

A product the walk resolves (`resolve`) names distinct channel wires, each of them data or a
prepared resource (`chan_wires`); a wiring that carries what the walk recorded relates the product
on channel wires to the product on logical wires (`wordsRel`); and the instrument reads the
program's factors as that logical product (`sourceWords_eq`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open FormalRV.Shor.Program.GateLang
open FormalRV.PPM.Prog (PKind PFactor PauliProduct)
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.CanonicalSourceExecution (sourceWords sourceWord)

variable {L : Layout} {st : LinkSt} {off : Nat} {P : List PFactorS}
  {ws : List (PKind × Nat × Nat)}

/-- A resolved factor's channel wire is a data wire or a prepared resource. -/
theorem factor_wires (hw : WF L st) (h : factorsAt L st off P = some ws) :
    ∀ x ∈ ws, (x.2.1 < L.dc ∧ x.2.2 = x.2.1) ∨
      ∃ j k, st.pm j = some k ∧ k < st.site ∧ L.ab + k < L.mb ∧ L.dc + j < L.lw ∧
        x.2 = (L.ab + k, L.dc + j) := by
  have := factorsAt_forall₂ L h
  clear h
  induction this with
  | nil => intro x hx; cases hx
  | cons h1 _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases factorAt_some L h1.2 with ⟨_, i, _, hi, he⟩ | ⟨_, j, k, _, hk, hj, he⟩
      · exact .inl (by rw [he]; exact ⟨hi, rfl⟩)
      · exact .inr ⟨j, k, hk, (hw.pm j k hk).1, (hw.pm j k hk).2, hj, he⟩
    · exact ih x hx

theorem chan_wires (hw : WF L st) (h : factorsAt L st off P = some ws) {w : Nat}
    (hm : w ∈ (chanProduct ws).map PFactor.qubit) :
    w < L.dc ∨ ∃ k, k < st.site ∧ L.ab + k < L.mb ∧ w = L.ab + k := by
  simp only [chanProduct, List.map_map, List.mem_map, Function.comp] at hm
  obtain ⟨x, hx, rfl⟩ := hm
  rcases factor_wires hw h x hx with h1 | ⟨j, k, _, h1, h2, _, he⟩
  · exact .inl h1.1
  · exact .inr ⟨k, h1, h2, by rw [he]⟩

theorem chan_lt (hL : L.OK) (hw : WF L st) (h : factorsAt L st off P = some ws) :
    ∀ f ∈ chanProduct ws, f.qubit < L.dim := by
  intro f hf
  have h1 := hL.records; have h2 := hL.sites; have h3 := hL.slots
  have h4 := hL.parity; have h5 := hL.fits
  rcases chan_wires hw h (List.mem_map_of_mem hf) with h' | ⟨k, _, h', h''⟩ <;> omega

theorem chan_nodup (h : resolve L st off P = some ws) :
    ((chanProduct ws).map PFactor.qubit).Nodup := by
  have := (resolve_some L h).2
  simpa [chanProduct, List.map_map, Function.comp] using! this

/-- **The channel's product is the logical product**, through any wiring the walk describes. -/
theorem wordsRel (hL : L.OK) (hw : WF L st) {ω : Wiring L.lw L.dim} (hω : Carries L st ω)
    (h : factorsAt L st off P = some ws) :
    ω.WordsRel (groundWords (chanProduct ws)) (logicalWords ws) := by
  have hf := factor_wires hw h
  have hlt := chan_lt hL hw h
  clear h
  simp only [Wiring.WordsRel, groundWords, chanProduct, logicalWords, List.map_map,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro x hx
  have h2 : x.2.1 < L.dim :=
    hlt ⟨x.2.1, x.1⟩ (List.mem_map_of_mem (f := fun x ↦ (⟨x.2.1, x.1⟩ : PFactor)) hx)
  have hd := hL.data
  rcases hf x hx with ⟨h1, he⟩ | ⟨j, k, hj, _, _, hlw, he⟩
  · refine ⟨rfl, h2, by rw [he]; omega, (hω _ _).mpr (.inl
      ⟨by simp [he], by simp only [he]; exact h1⟩)⟩
  · refine ⟨rfl, h2, by rw [he]; exact hlw, (hω _ _).mpr (.inr
      ⟨j, k, hj, by simp [he], by simp [he]⟩)⟩

/-- The placement the walk's offset stands for. -/
def placedAt (off : Nat) : Nat → Option Nat := fun i ↦ some (off + i)

/-- **The instrument reads the factors as the logical product.** -/
theorem sourceWords_eq (hL : L.OK) (ae : ArrEnv) (h : factorsAt L st off P = some ws) :
    sourceWords L.dc L.lw (groundCtx ae (placedAt off)) P = some (logicalWords ws) := by
  have := factorsAt_forall₂ L h
  clear h
  have hd := hL.data
  induction this with
  | nil => rfl
  | @cons f x P ws h1 _ ih =>
    have h2 : sourceWord L.dc L.lw (groundCtx ae (placedAt off)) f = some (x.1, x.2.2) := by
      obtain ⟨hk, hf⟩ := h1
      rcases factorAt_some L hf with ⟨hr, i, hi, hlt, he⟩ | ⟨hr, j, k, hj, hpm, hlt, he⟩
      · obtain ⟨q, kd, r⟩ := f
        simp only at hr hi hk
        subst hr hi
        have h3 : off + i < L.lw := by omega
        simp only [sourceWord, Context.site, groundCtx, Context.index, placedAt, nexpr_eval,
          Except.toOption, Option.bind_eq_bind, Option.bind_some, hk, he]
        simp [hlt, h3]
      · obtain ⟨q, kd, r⟩ := f
        simp only at hr hj hk
        subst hr hj
        simp only [sourceWord, Context.site, groundCtx, Context.index, nexpr_eval,
          Except.toOption, Option.bind_eq_bind, Option.bind_some, hk, he]
        simp [hlt]
    simp only [sourceWords, List.mapM_cons, Option.bind_eq_bind, h2, Option.bind_some,
      logicalWords, List.map_cons] at ih ⊢
    rw [ih]
    rfl

#verify_clean wordsRel
#verify_clean sourceWords_eq

end FormalRV.Compile.Passes.Link
