import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4LookupPrefix

/-!
# Conditional comparison lookup of the fourth step

The conditional comparison lookup consumes the existing coherent lookup row. Its guard and complete input
follow from the parsed parent and the proved arithmetic prefix (`lookup_layout`, `lower`, `input_handoff`);
`prefixCells` and `frame` are the prefix's cells and the lookup's frame, with `frame_disjoint` keeping them
apart. The surrounding conditional and the subsequent comparison are separate obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4ComparisonLookup

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLoop4Admission (StepGuard step_guard_iff stepSize)
open HoareLoop4Window (callEnv window)
open HoareLoop4LookupPrefix (comparisonLookup comparisonArgs tailBase kept)
open HoareLookupWriters (Layout argumentCtx argumentCtx_values)
open HoareLoop1CopyCells (wordCells)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def values (v : String → Nat) : String → Nat
  | "a" => v "w4"
  | "W" => v "f" + 1
  | "posBase" => v "accBase"
  | "posStride" => 3
  | "tOff" => v "tOff" + 2 ^ v "w4"
  | "cb" => tailBase v
  | s => v s

def nextBase (v : String → Nat) := tailBase v + HoareLookupWriters.records (values v)

theorem next_base_value (v : String → Nat) :
    nextBase v = v "cb" + 2 * (2 ^ v "w4" - v "w4") + 3 * v "f" := by
  have ht := HoareLoop4LookupPrefix.tail_base_value v
  have hp := Nat.lt_two_pow_self (n := v "w4")
  simp only [nextBase, HoareLookupWriters.records, values]
  omega

theorem records_within_step (v : String → Nat) : nextBase v ≤ v "cb" + stepSize v := by
  have hh := Nat.lt_two_pow_self (n := v "w4" / 2)
  have hl := Nat.lt_two_pow_self (n := v "w4" - v "w4" / 2)
  have hs := Nat.sub_add_cancel (Nat.div_le_self (v "w4") 2)
  rw [next_base_value]
  unfold stepSize
  omega

theorem lookup_layout (v : String → Nat) (h : StepGuard v) : Layout (values v) := by
  have old := HoareLoop4LookupContract.lookup_layout v h
  have ht := HoareLoop4LookupPrefix.tail_base_value v
  have hn := records_within_step v
  have hp := Nat.lt_two_pow_self (n := v "w4")
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, _, _, _, hd, _⟩
  refine ⟨old.address_pos, old.word_pos, old.stride_pos, old.data_address,
    old.address_product, ?_, ?_⟩
  · have ho := old.product_records
    change v "ppBase" + 2 ^ v "w4" ≤ v "cb" at ho
    change v "ppBase" + 2 ^ v "w4" ≤ tailBase v
    omega
  · change nextBase v ≤ v "dim"
    omega

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 13) (callEnv v) comparisonLookup).toBaseCom
      aenv (v "dim") (callEnv v) 0 =
        some (HoareLookupContract.command (values v) (arrAt aenv "Tanf")) := by
  rw [HoareLoop4LookupPrefix.comparison_lookup_source]
  exact LookupPP.lookupPP_call_lower (v "dim") _ _ _ _ _ _ _ _ G aenv
    (callEnv v) comparisonArgs (HoareLoop4LookupPrefix.comparison_argument_values v aenv)


def prefixCells (v : String → Nat) (r addr b : Nat) :=
  HoareModAddBackPlacement.output (v "accBase") (v "f") b ++ kept v r addr

def frame (v : String → Nat) (r b : Nat) :=
  ((HoareLoop4AdderReadout.flag v, false) ::
    HoareReadoutFrame.retainedCells (v "accBase") (v "f" + 1) b) ++
      (wordCells (v "resBase" + 1) 3 (v "W4" * v "w4") r ++
        zeroBandCells (nextBase v) (v "cb" + stepSize v - nextBase v))

theorem prefix_fit (v : String → Nat) (h : StepGuard v) (r addr b : Nat) :
    ∀ p ∈ prefixCells v r addr b, p.1 < v "dim" := by
  have hb := HoareLoop4AdderReadout.addback_layout v h
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · have hs := hb.records_after
      have hf := hb.records_fit
      simp only [ModAddBackRow.flagW]; omega
    · exact HoareModAddBackPlacement.data_fit _ _ _ _ _ _ hb p hp
  · exact (HoareLoop4LookupPrefix.kept_geometry v h r addr).1 p hp

theorem input_subset (v : String → Nat) (h : StepGuard v) (r addr b : Nat) :
    ∀ p ∈ HoareLookupCells.cells (values v) true addr 0, p ∈ prefixCells v r addr b := by
  have hh := lookup_layout v h
  have hn := records_within_step v
  intro p hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  simp only [HoareLookupContract.owned, ite_true, List.mem_append, strideWires,
    List.mem_map, List.mem_range, values, Nat.one_mul, HoareLookupWriters.records] at hq
  simp at hq
  rcases hq with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · have he : HoareLookupWriters.state (values v) addr 0 (v "addrBase" + k) =
        addr.testBit k := HoareLookupWriters.state_address (values v) hh addr 0 k hk
    rw [he]
    have hm : (v "addrBase" + k, addr.testBit k) ∈ wordCells (v "addrBase") 1 (v "w4") addr :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp⟩
    simp only [prefixCells, kept, List.mem_append]; tauto
  · have hk' : k < v "f" + 1 := by omega
    have he : HoareLookupWriters.state (values v) addr 0 (v "accBase" + 3 * k) =
        (0 : Nat).testBit k := HoareLookupWriters.state_position (values v) hh addr 0 k hk'
    rw [he]
    apply List.mem_append_left
    apply List.mem_cons_of_mem
    rw [HoareModAddBackPlacement.data, HoareReadoutFrame.data_partition]
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk', rfl⟩
  · rw [HoareLookupWriters.state_above (values v) hh addr 0 _ (by
      change v "ppBase" ≤ v "ppBase" + k; omega)]
    have hm : (v "ppBase" + k, false) ∈ wordCells (v "ppBase") 1 (2 ^ v "w4") 0 :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp⟩
    simp only [prefixCells, kept, List.mem_append]; tauto
  · rw [HoareLookupWriters.state_above (values v) hh addr 0 _ (by
      have := hh.product_records
      change v "ppBase" + 2 ^ v "w4" ≤ tailBase v at this
      change v "ppBase" ≤ tailBase v + k; omega)]
    have hm : (tailBase v + k, false) ∈ zeroBandCells (tailBase v)
        (v "cb" + stepSize v - tailBase v) := by
      apply (mem_zeroBandCells _ _ _).mpr
      refine ⟨k, ?_, rfl⟩
      simp only [nextBase, HoareLookupWriters.records, values] at hn
      omega
    simp only [prefixCells, kept, HoareLoop4LookupPrefix.extra, List.mem_append]; tauto

theorem frame_subset (v : String → Nat) (r addr b : Nat) :
    ∀ p ∈ frame v r b, p ∈ prefixCells v r addr b := by
  have ht : tailBase v ≤ nextBase v := Nat.le_add_right _ _
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · apply List.mem_append_left
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      rw [HoareModAddBackPlacement.data, HoareReadoutFrame.data_partition]
      exact List.mem_append_right _ hp
  · rcases List.mem_append.mp hp with hp | hp
    · simp only [prefixCells, kept, HoareLoop4LookupPrefix.extra, List.mem_append]; tauto
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      have hm : (nextBase v + k, false) ∈ zeroBandCells (tailBase v)
          (v "cb" + stepSize v - tailBase v) := by
        apply (mem_zeroBandCells _ _ _).mpr
        refine ⟨nextBase v + k - tailBase v, by omega, ?_⟩
        congr 1; omega
      simp only [prefixCells, kept, HoareLoop4LookupPrefix.extra, List.mem_append]; tauto

theorem input_handoff (v : String → Nat) (h : StepGuard v) (r addr b : Nat) :
    ∀ ρ, satCells (v "dim") (prefixCells v r addr b) ρ →
      satCells (v "dim") (HoareLookupCells.cells (values v) true addr 0 ++ frame v r b) ρ := by
  apply satCells_of_sub _ _ _ (prefix_fit v h r addr b)
  intro p hp
  exact (List.mem_append.mp hp).elim (input_subset v h r addr b p) (frame_subset v r addr b p)

theorem frame_disjoint (v : String → Nat) (h : StepGuard v) (r b : Nat) :
    ∀ p ∈ frame v r b, p.1 ∉ HoareLookupContract.owned (values v) true := by
  have hn := next_base_value v
  have ht := HoareLoop4LookupPrefix.tail_base_value v
  have hw := Nat.lt_two_pow_self (n := v "w4")
  rcases h with ⟨_, _, _, _, _, _, _, _, har, _, hap, _, _, _, hpt, htc, _, hpad⟩
  intro p hp hq
  simp only [HoareLookupContract.owned, ite_true, List.mem_append, strideWires,
    List.mem_map, List.mem_range, values, Nat.one_mul, HoareLookupWriters.records] at hq
  simp at hq
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · rcases hq with ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨k, hk, he⟩) | ⟨k, hk, he⟩ <;>
        simp only [HoareLoop4AdderReadout.flag] at * <;> omega
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hq' with hm | hm <;>
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm <;> rw [List.mem_range] at hi <;>
        rcases hq with ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨k, hk, he⟩) | ⟨k, hk, he⟩ <;>
        dsimp at * <;> omega
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi := List.mem_range.mp hi
      rcases hq with ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨k, hk, he⟩) | ⟨k, hk, he⟩ <;>
        dsimp at * <;> omega
    · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      rcases hq with ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨k, hk, he⟩) | ⟨k, hk, he⟩ <;>
        dsimp at * <;> omega

noncomputable def operand (v : String → Nat) (aenv : ArrEnv) (addr : Nat) : Nat :=
  xorNN (v "f" + 1) 0 (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4")
    (v "f" + 1) (v "tOff" + 2 ^ v "w4") addr (2 ^ v "w4"))


#verify_clean next_base_value
#verify_clean records_within_step
#verify_clean lookup_layout
#verify_clean lower
#verify_clean prefix_fit
#verify_clean input_subset
#verify_clean frame_subset
#verify_clean input_handoff
#verify_clean frame_disjoint

end FormalRV.Audit.Gidney2025.HoareLoop4ComparisonLookup
