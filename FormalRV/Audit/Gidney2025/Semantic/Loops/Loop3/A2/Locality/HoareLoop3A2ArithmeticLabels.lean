import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackLabels
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryLabels
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutInstrument
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.ChainUnlookup

/-!
# Pointwise handoff from the measured arithmetic to the add-back

This module gives the pointwise handoff from the measured subtraction and the lookup readout to the
conditional add-back's input: the label after the readout `afterRead` leaves every other wire alone
(`outside`), meets the add-back's input facts (`input_facts`, `input_cells`), holds the read word
(`read_word`), and keeps them through the product release (`release_facts`). The A2 vent changes
amplitudes, not these labels; the intervening product release must separately preserve this helper
and its future records. This module does not claim a parsed third-loop row.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2ArithmeticLabels

open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open HoareXReadoutInstrument (branch branch_data branch_off)
open HoareModAddBackLabels (InputFacts)
open ModAddBackRow (flagW)

def afterRead (off bits readBase m : Nat) (f : Nat → Bool) : Nat → Bool :=
  branch off 3 readBase (bits + 1) m (addAct off (bits - 1) f)

theorem outside (off bits readBase m : Nat) (f : Nat → Bool)
    (hw : 1 ≤ bits)
    (hc : ∀ k < bits + 1, f (off + (3 * k + 2)) = false)
    (q : Nat) (hd : q < off ∨ off + 3 * (bits + 1) ≤ q)
    (hr : q < readBase ∨ readBase + bits + 1 ≤ q) :
    afterRead off bits readBase m f q = f q := by
  unfold afterRead
  rw [branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega) (fun k hk ↦ by omega)]
  exact final_rest off (bits - 1) f
    (fun k hk ↦ by simpa [Nat.add_assoc] using hc k (by omega)) q
    (fun k hk ↦ by omega)

theorem input_facts (off bits readBase backBase rOff m a b : Nat) (f : Nat → Bool)
    (hw : 1 ≤ bits) (hsep : off + 3 * (bits + 2) ≤ readBase)
    (hback : readBase + bits + 1 ≤ backBase)
    (hf : f (off + flagW bits) = false)
    (ha : ∀ k < bits + 1, f (off + 3 * k) = a.testBit k)
    (hb : ∀ k < bits + 1, f (off + (3 * k + 1)) = b.testBit k)
    (hc : ∀ k < bits + 1, f (off + (3 * k + 2)) = false)
    (hs : ∀ k < bits, f (backBase + k) = false)
    (hp : f (backBase + rOff) = false) :
    InputFacts off bits backBase rOff ((a + b) % 2 ^ (bits + 1))
      (afterRead off bits readBase m f) := by
  have clean : ∀ k, k ≤ (bits - 1) + 1 → f (off + 3 * k + 2) = false :=
    fun k hk ↦ by simpa [Nat.add_assoc] using hc k (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outside off bits readBase m f hw hc _
      (by right; unfold flagW; omega) (by left; unfold flagW; omega)]
    exact hf
  · intro k hk
    exact branch_data off 3 readBase (bits + 1) m _ (by decide)
      (fun i j hi hj ↦ by omega) k hk
  · intro k hk
    unfold afterRead
    rw [branch_off _ _ _ _ _ _ _ (fun i hi ↦ by omega) (fun i hi ↦ by omega)]
    have he := final_target_sum off (bits - 1) f clean a b
      (fun i hi ↦ ha i (by omega))
      (fun i hi ↦ by simpa [Nat.add_assoc] using hb i (by omega)) k (by omega)
    simpa [Nat.add_assoc, Nat.testBit_mod_two_pow, hk] using he
  · intro k hk
    unfold afterRead
    rw [branch_off _ _ _ _ _ _ _ (fun i hi ↦ by omega) (fun i hi ↦ by omega)]
    simpa [Nat.add_assoc] using final_carry off (bits - 1) f clean k (by omega)
  · intro k hk
    rw [outside off bits readBase m f hw hc _ (by right; omega) (by right; omega)]
    exact hs k hk
  · rw [outside off bits readBase m f hw hc _ (by right; omega) (by right; omega)]
    exact hp

theorem read_word (off bits : Nat) (f : Nat → Bool) (hw : 1 ≤ bits)
    (hc : ∀ k < bits + 1, f (off + (3 * k + 2)) = false)
    (a : Nat) (ha : ∀ k < bits + 1, f (off + 3 * k) = a.testBit k) :
    ∀ k < bits + 1, addAct off (bits - 1) f (off + 3 * k) = a.testBit k := by
  intro k hk
  rw [final_read off (bits - 1) f
    (fun i hi ↦ by simpa [Nat.add_assoc] using hc i (by omega)) k (by omega)]
  exact ha k hk

theorem release_facts (off bits backBase rOff b width addr pp : Nat) (f : Nat → Bool)
    (hsep : addr + width ≤ pp) (hd : off + 3 * (bits + 2) ≤ pp)
    (hr : pp + 2 ^ width ≤ backBase) (hf : InputFacts off bits backBase rOff b f) :
    InputFacts off bits backBase rOff b (SharedGadgets.LookupPP.relAct width addr pp f) := by
  have outside (q : Nat) (hq : q < pp ∨ pp + 2 ^ width ≤ q) :
      SharedGadgets.LookupPP.relAct width addr pp f q = f q := by
    apply SharedGadgets.SemanticProof.relAct_off width addr pp hsep f q
    rintro ⟨i, hi, he⟩
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outside _ (by left; unfold flagW; omega)]
    exact hf.flag
  · intro k hk
    rw [outside _ (by left; omega)]
    exact hf.rail0 k hk
  · intro k hk
    rw [outside _ (by left; omega)]
    exact hf.rail1 k hk
  · intro k hk
    rw [outside _ (by left; omega)]
    exact hf.rail2 k hk
  · intro k hk
    rw [outside _ (by right; omega)]
    exact hf.scratch k hk
  · rw [outside _ (by right; omega)]
    exact hf.persistent

theorem input_cells (off bits cb rOff b : Nat) (f : Nat → Bool)
    (hf : InputFacts off bits cb rOff b f) :
    ∀ p ∈ HoareModAddBackPlacement.input off bits cb rOff b, f p.1 = p.2 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hf.flag
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp only [HoareAddNoCarry.dataCells, HoareAddNoCarry.rail,
      List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · simpa using hf.rail0 k hk
    · exact hf.rail1 k hk
    · simpa using hf.rail2 k hk
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ :=
        (FormalRV.QParamSpec.Hoare.mem_zeroBandCells cb bits p).mp hp
      exact hf.scratch k hk
    · have he : p = (cb + rOff, false) := by simpa using hp
      subst p
      exact hf.persistent

#verify_clean outside
#verify_clean input_facts
#verify_clean read_word
#verify_clean release_facts
#verify_clean input_cells

end FormalRV.Audit.Gidney2025.HoareLoop3A2ArithmeticLabels
