import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2OutputFrame

/-!
# Arithmetic result, helper work and record of the A2 selected output

The selected output has the exact arithmetic result, clean helper work and its persistent record.
`output_data` shows that the output meets the add-back placement's output cells at the step's result, and
`output_record` that the saved slot `rslot` holds bit 0 of the reading `m`; `data_before` and `label_data` are
the placement facts they use. No assumption on the discarded scratch outcomes is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2OutputWork

open FormalRV.Shor.Program.GateLang (ArrEnv)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (values backBase)
open HoareLoop3A2Channel (output)
open HoareModAddBackFamily (label)
open HoareModAddBackChain (result)

theorem data_before (off bits b : Nat) (p : Nat × Bool)
    (hp : p ∈ HoareModAddBackPlacement.output off bits b) :
    p.1 < off + 3 * (bits + 2) := by
  rcases List.mem_cons.mp hp with rfl | hp
  · dsimp
    unfold ModAddBackRow.flagW
    omega
  · have := HoareAddNoCarry.dataCellsAt_bound off (bits + 1) 0 b p hp
    omega

theorem label_data (dim off bits cb rOff z b m : Nat)
    (h : HoareModAddBackPlacement.Layout dim off bits cb rOff) :
    ∀ p ∈ HoareModAddBackPlacement.output off bits b,
      label off bits cb rOff z b m p.1 = p.2 := by
  intro p hp
  have hq := data_before off bits b p hp
  have hd := h.records_after
  have hr : p.1 ≠ cb + rOff := by omega
  have he : label off bits cb rOff z b m p.1 = label off bits cb rOff z b 0 p.1 := by
    simp only [label, if_neg hr]
  rw [he]
  apply HoareLoop3A2ArithmeticLabels.input_cells off bits cb rOff b _
    (HoareModAddBackFamily.input_facts dim off bits cb rOff z b h) p
  rcases List.mem_cons.mp hp with rfl | hp
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hp)

theorem output_data (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool) (ad b m : Nat) :
    ∀ p ∈ HoareModAddBackPlacement.output (v "helpBase") (v "ell")
        (result (v "ell") (v "modulus") (HoareAnfMiddleConsume.word (values v) 0 aenv ad b)),
      output v aenv f ad b m p.1 = p.2 := by
  intro p hp
  have hq := data_before (v "helpBase") (v "ell") _ p hp
  have hh := h.helper_address
  unfold output
  rw [HoareLoop3CoherentCopies.uncopied_off v _ p.1 (by left; omega)]
  exact label_data (v "dim") (v "helpBase") (v "ell") (backBase v)
    (v "rslot" - backBase v) _ _ m (HoareLoop3A2Parameters.back_layout v h) p hp

theorem output_record (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool) (ad b m : Nat) :
    output v aenv f ad b m (v "rslot") = m.testBit 0 := by
  have ha := h.address_product
  have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := Nat.le_trans (Nat.le_add_right _ _) hp
  have hs := h.arithmetic.scratch_before_slot
  rw [HoareLoop3A2Parameters.old_back_base] at hs
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "cb" ≤ backBase v := by unfold backBase; omega
  unfold output
  rw [HoareLoop3CoherentCopies.uncopied_off v _ _ (by right; omega)]
  simp only [label, HoareLoop3A2Parameters.persistent v h, ite_true]

#verify_clean data_before
#verify_clean label_data
#verify_clean output_data
#verify_clean output_record

end FormalRV.Audit.Gidney2025.HoareLoop3A2OutputWork
