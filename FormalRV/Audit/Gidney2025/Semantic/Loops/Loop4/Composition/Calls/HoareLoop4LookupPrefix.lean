import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4LookupArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4ArithmeticFrame

/-!
# Copy, lookup and arithmetic prefix of the fourth step

The parsed fourth-step `assumes` supplies copy, lookup and the complete arithmetic prefix. All state handoffs
are derived from the owned source bands, including fresh records. `source_handoff` shows that the copied
source writer entails both the lookup input and its retained frame, `kept_handoff` that the lookup's
postcondition retains the address and product cells, and `comparison_argument_values` that the retained record
suffix begins where the conditional lookup allocates.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LookupPrefix

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLoop4Admission (StepGuard step_guard_iff stepSize)
open HoareLoop4Window (state callEnv window addressed source_cells state_fit)
open HoareLoop1CopyCells (wordCells)
open HoareLoop4LookupContract (values lookup_layout)
open HoareLoop4LookupArithmetic (frame operand)
open HoareLoop4AdderReadout (recordBase future nextBase flag)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

theorem lookup_input_subset (v : String → Nat) (h : StepGuard v) (r b addr : Nat) :
    ∀ p ∈ HoareLookupCells.cells (values v) true addr 0, p ∈ state v r b addr := by
  have hh := lookup_layout v h
  have hr := HoareLoop4AdderReadout.records_within_step v
  have hp := Nat.lt_two_pow_self (n := v "w4")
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
    simp only [state, List.mem_append]; tauto
  · have hk' : k < v "f" + 1 := by omega
    have he : HoareLookupWriters.state (values v) addr 0 (v "accBase" + 3 * k) =
        (0 : Nat).testBit k := HoareLookupWriters.state_position (values v) hh addr 0 k hk'
    rw [he]
    have hm : (v "accBase" + 3 * k, (0 : Nat).testBit k) ∈
        wordCells (v "accBase") 3 (v "f" + 1) 0 :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk', rfl⟩
    simp only [state, List.mem_append]; tauto
  · rw [HoareLookupWriters.state_above (values v) hh addr 0 _ (by
      change v "ppBase" ≤ v "ppBase" + k; omega)]
    have hm : (v "ppBase" + k, false) ∈ wordCells (v "ppBase") 1 (2 ^ v "w4") 0 :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp⟩
    simp only [state, List.mem_append]; tauto
  · rw [HoareLookupWriters.state_above (values v) hh addr 0 _ (by
      have := hh.product_records; change v "ppBase" + 2 ^ v "w4" ≤ v "cb" at this
      change v "ppBase" ≤ v "cb" + k; omega)]
    have hm : (v "cb" + k, false) ∈ zeroBandCells (v "cb") (stepSize v) := by
      apply (mem_zeroBandCells _ _ _).mpr
      refine ⟨k, ?_, rfl⟩
      unfold recordBase at hr
      omega
    simp only [state, List.mem_append]; tauto

theorem frame_subset (v : String → Nat) (r b addr : Nat) :
    ∀ p ∈ frame v b, p ∈ state v r b addr := by
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have hr := HoareLoop4AdderReadout.records_within_step v
  have record_mem (q : Nat) (hlo : v "cb" ≤ q) (hhi : q < v "cb" + stepSize v) :
      (q, false) ∈ state v r b addr := by
    have hm : (q, false) ∈ zeroBandCells (v "cb") (stepSize v) :=
      (mem_zeroBandCells _ _ _).mpr ⟨q - v "cb", by omega, by congr 1; omega⟩
    simp only [state, List.mem_append]; tauto
  intro p hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hq with hq | hq <;>
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq <;> rw [List.mem_range] at hk
      · have hm : (v "accBase" + (3 * k + 1), b.testBit k) ∈
            wordCells (v "accBase" + 1) 3 (v "f" + 1) b :=
          List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by congr 1; omega⟩
        simp only [state, List.mem_append]; tauto
      · have hm : (v "accBase" + (3 * k + 2), (0 : Nat).testBit k) ∈
            wordCells (v "accBase" + 2) 3 (v "f" + 2) 0 :=
          List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), by congr 1; omega⟩
        simp only [state, List.mem_append]; tauto
    · rcases List.mem_append.mp hm with hm | hm <;>
        obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm <;>
        apply record_mem <;> unfold recordBase at * <;> omega
  · rcases List.mem_cons.mp hm with rfl | hm
    · have hm : (flag v, false) ∈ wordCells (v "accBase" + 2) 3 (v "f" + 2) 0 :=
        List.mem_map.mpr ⟨v "f" + 1, List.mem_range.mpr (by omega), by
          simp only [flag, Nat.zero_testBit]; congr 1; omega⟩
      simp only [state, List.mem_append]; tauto
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm
      apply record_mem <;> unfold nextBase recordBase at * <;> omega

/-- The actual copied source writer entails both the lookup input and its retained frame. -/
theorem source_handoff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepGuard v) :
    ∀ ρ, satisfiesWriter gDefs F c (v "dim") addressed ρ →
      satCells (v "dim")
        (HoareLookupCells.cells (values v) true (window v (v "res")) 0 ++
          frame v (v "acc")) ρ := by
  intro ρ hρ
  rw [satisfiesWriter_iff_satCells _ _ _ _ addressed rfl, (source_cells F c v hv).2] at hρ
  apply satCells_of_sub _ _ _ (state_fit v h _ _ _) ?_ ρ hρ
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact lookup_input_subset v h _ _ _ p hp
  · exact frame_subset v _ _ _ p hp

def statement : Circ := .seq HoareLoop4Window.copyStatement HoareLoop4LookupArithmetic.statement

theorem source_prefix_shape : statement = (match HoareLoop4Window.body with
    | .seq copy (.seq lookup (.seq add (.seq read (.seq copyFlag
        (.seq addBack (.seq had (.seq readFlag (.seq reset _)))))))) =>
        .seq copy (.seq lookup (.seq (.seq add read)
          (.seq copyFlag (.seq addBack (.seq had (.seq readFlag reset))))))
    | _ => .skip) := rfl

def tailBase (v : String → Nat) := nextBase v + v "f" + 1

def extra (v : String → Nat) (r : Nat) : List (Nat × Bool) :=
  wordCells (v "resBase" + 1) 3 (v "W4" * v "w4") r ++
    zeroBandCells (tailBase v) (v "cb" + stepSize v - tailBase v)

def kept (v : String → Nat) (r addr : Nat) : List (Nat × Bool) :=
  (wordCells (v "addrBase") 1 (v "w4") addr ++
    wordCells (v "ppBase") 1 (2 ^ v "w4") 0) ++ extra v r

theorem tail_base_value (v : String → Nat) :
    tailBase v = v "cb" + 2 ^ v "w4" - v "w4" + 3 * v "f" + 1 := by
  have := HoareLoop4AdderReadout.next_base_value v
  unfold tailBase
  omega

def comparisonLookup : Circ := match HoareLoop4Window.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _
      (.seq (.cif _ (.seq lookup _)) _))))))))) => lookup
  | _ => .skip

def comparisonArgs : List GExpr := [.var "w4", .add (.var "f") (.lit 1),
  .var "addrBase", .var "ppBase", .var "accBase", .lit 3,
  .add (.var "tOff") (.pow (.lit 2) (.var "w4")),
  .add (.add (.sub (.add (.var "cb") (.pow (.lit 2) (.var "w4"))) (.var "w4"))
    (.mul (.lit 3) (.var "f"))) (.lit 1)]

theorem comparison_lookup_source : comparisonLookup = .call "lookupPP" comparisonArgs .idM := rfl

/-- The retained record suffix begins exactly where the actual conditional lookup allocates. -/
theorem comparison_argument_values (v : String → Nat) (aenv : ArrEnv) :
    comparisonArgs.map (fun e ↦ e.eval (callEnv v) aenv) =
      [v "w4", v "f" + 1, v "addrBase", v "ppBase", v "accBase", 3,
        v "tOff" + 2 ^ v "w4", tailBase v] := by
  rw [tail_base_value]
  rfl

theorem extra_subset (v : String → Nat) (r b addr : Nat) :
    ∀ p ∈ extra v r, p ∈ state v r b addr := by
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have ht := HoareLoop4AdderReadout.addback_records_within_step v
  intro p hm
  rcases List.mem_append.mp hm with hm | hm
  · simp only [state, List.mem_append]; tauto
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm
    have hm : (tailBase v + k, false) ∈ zeroBandCells (v "cb") (stepSize v) := by
      apply (mem_zeroBandCells _ _ _).mpr
      refine ⟨tailBase v + k - v "cb", ?_, ?_⟩ <;>
        unfold tailBase nextBase recordBase at * <;> (try congr 1) <;> omega
    simp only [state, List.mem_append]; tauto

theorem kept_subset (v : String → Nat) (r b addr : Nat) :
    ∀ p ∈ kept v r addr, p ∈ state v r b addr := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp <;>
      simp only [state, List.mem_append] <;> tauto
  · exact extra_subset v r b addr p hp

theorem extra_disjoint (v : String → Nat) (h : StepGuard v) (r : Nat) :
    ∀ p ∈ extra v r, p.1 ∉ HoareLookupContract.owned (values v) true := by
  have hp := Nat.lt_two_pow_self (n := v "w4")
  rcases h with ⟨_, _, _, _, _, _, _, _, har, _, hap, _, _, _, hpt, htc, _, hpad⟩
  intro p hm hq
  simp only [HoareLookupContract.owned, ite_true, List.mem_append, strideWires,
    List.mem_map, List.mem_range, values, Nat.one_mul, HoareLookupWriters.records] at hq
  simp at hq
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have hi := List.mem_range.mp hi
    rcases hq with ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨k, hk, he⟩) | ⟨k, hk, he⟩ <;>
      dsimp at * <;> omega
  · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm
    rcases hq with ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨k, hk, he⟩) | ⟨k, hk, he⟩ <;>
      dsimp at * <;> unfold tailBase nextBase recordBase at * <;> omega

theorem kept_geometry (v : String → Nat) (h : StepGuard v) (r addr : Nat) :
    (∀ p ∈ kept v r addr, p.1 < v "dim") ∧
    (∀ p ∈ kept v r addr,
      p.1 < v "accBase" ∨ v "accBase" + 3 * (v "f" + 2) ≤ p.1) ∧
    (∀ p ∈ kept v r addr, p.1 < recordBase v ∨ nextBase v + v "f" + 1 ≤ p.1) := by
  refine ⟨fun p hp ↦ HoareLoop4Window.state_fit v h r 0 addr p
    (kept_subset v r 0 addr p hp), ?_, ?_⟩
  all_goals
    have hp := Nat.lt_two_pow_self (n := v "w4")
    rcases h with ⟨_, _, _, _, _, _, _, _, har, _, hap, _, _, _, hpt, htc, _, hpad⟩
    intro p hm
    simp only [kept, extra, wordCells, zeroBandCells, List.mem_append, List.mem_map,
      List.mem_range, Nat.one_mul] at hm
    rcases hm with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
      dsimp <;> (try simp only [tailBase, nextBase, recordBase] at *) <;> omega

/-- Lookup's own postcondition retains address/product cells; outside cells use its frame. -/
theorem kept_handoff (v : String → Nat) (h : StepGuard v) (r addr a : Nat) :
    ∀ p ∈ kept v r addr,
      p ∈ HoareLookupCells.cells (values v) false addr a ++ extra v r := by
  have hh := lookup_layout v h
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · apply List.mem_append_left
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      apply List.mem_map.mpr
      refine ⟨v "addrBase" + k, ?_, ?_⟩
      · simp only [HoareLookupContract.owned, Bool.false_eq_true, ite_false,
          List.append_nil, List.mem_append, strideWires, List.mem_map, List.mem_range,
          values, Nat.one_mul]
        exact Or.inl (Or.inl ⟨k, List.mem_range.mp hk, rfl⟩)
      · simp only [Nat.one_mul]
        congr 1
        exact HoareLookupWriters.state_address (values v) hh addr a k (List.mem_range.mp hk)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      apply List.mem_map.mpr
      refine ⟨v "ppBase" + k, ?_, ?_⟩
      · simp only [HoareLookupContract.owned, Bool.false_eq_true, ite_false,
          List.append_nil, List.mem_append, strideWires, List.mem_map, List.mem_range,
          values, Nat.one_mul]
        exact Or.inr ⟨k, List.mem_range.mp hk, rfl⟩
      · simp only [Nat.one_mul, Nat.zero_testBit]
        congr 1
        exact HoareLookupWriters.state_above (values v) hh addr a _ (by
          change v "ppBase" ≤ v "ppBase" + k; omega)
  · exact List.mem_append_right _ hp


#verify_clean lookup_input_subset
#verify_clean frame_subset
#verify_clean source_handoff
#verify_clean source_prefix_shape
#verify_clean tail_base_value
#verify_clean comparison_lookup_source
#verify_clean comparison_argument_values
#verify_clean extra_subset
#verify_clean kept_subset
#verify_clean extra_disjoint
#verify_clean kept_geometry
#verify_clean kept_handoff

end FormalRV.Audit.Gidney2025.HoareLoop4LookupPrefix
