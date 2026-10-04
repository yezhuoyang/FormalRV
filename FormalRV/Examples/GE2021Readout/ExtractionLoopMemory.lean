import FormalRV.Examples.GE2021Readout.ExtractionMemory
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemoryHistory

/-! Arbitrarily many opaque extraction calls over a resident data register and retained
caller ancillas. Only the compact frame is repeated. Coordinates may change at every call;
the implementation contract and private release proof are supplied by ExtractionMemory. -/
namespace FormalRV.Examples.GE2021Readout.ExtractionLoopMemory
open FormalRV.System.SysProg QParamSpecSys Materialize Lifetimes CallMemoryClosedFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def inputs (width base count : Nat) : List Key :=
  VerifiedResources.dataInputs width ++ (List.range count).map (fun j ↦ (.anc, base+j))

theorem input_count (width base count : Nat) : (inputs width base count).length = width+count := by
  simp [inputs, VerifiedResources.dataInputs]

theorem input_unique (width base count : Nat) : unique (inputs width base count) = true := by
  apply decide_eq_true
  rw [inputs, List.nodup_append]
  refine ⟨of_decide_eq_true (VerifiedResources.dataInputs_unique width), ?_, ?_⟩
  · apply List.Nodup.map _ List.nodup_range
    intro i j equal
    have same := congrArg Prod.snd equal
    change base+i = base+j at same
    omega
  · intro key data other ancilla equal
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp data
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ancilla
    cases congrArg Prod.fst equal

theorem scope (width base count data ancilla epoch : Nat)
    (patch : data+729 ≤ width) (fresh : base+count ≤ ancilla) :
    Scope (inputs width base count) (ExtractionMemory.summary data ancilla epoch) := by
  apply ExtractionMemory.scope
  · intro key member
    obtain ⟨kind, _, upper⟩ := ExtractionMemory.borrowed_region data ancilla member
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨key.2, List.mem_range.mpr (upper.trans_le patch), by cases key; simp_all⟩
  · intro key member kind
    rcases List.mem_append.mp member with dataMember | privateMember
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp dataMember
      cases kind
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp privateMember
      have bound := List.mem_range.mp inside
      change base+i < ancilla
      omega

def summaries (data ancilla : Nat → Nat) (epoch period : Nat) (i : Nat) :=
  ExtractionMemory.summary (data i) (ancilla i) (epoch+i*period)

theorem separated (data ancilla : Nat → Nat) (epoch period : Nat) (fits : 353800 ≤ period)
    (i j : Nat) (earlier : i < j) :
    (summaries data ancilla epoch period i).finish ≤
      (summaries data ancilla epoch period j).start := by
  have order := Nat.mul_le_mul_right period (Nat.succ_le_of_lt earlier)
  rw [Nat.succ_mul] at order
  change epoch+i*period+353800 ≤ epoch+j*period
  omega

noncomputable def certificate (globals : Bindings) (width base count epoch period n : Nat)
    (data ancilla : Nat → Nat) (fits : 353800 ≤ period)
    (patch : ∀ i, data i+729 ≤ width) (fresh : ∀ i, base+count ≤ ancilla i) :=
  CallMemoryClosedFamily.certificate Input.timing (envOf globals) (inputs width base count)
    (summaries data ancilla epoch period) (width+count+629) n (input_unique width base count)
    (by rw [input_count]; omega)
    (fun i ↦ scope width base count (data i) (ancilla i) (epoch+i*period) (patch i) (fresh i))
    (by intro i; change epoch+i*period < epoch+i*period+353800; omega)
    (separated data ancilla epoch period fits)
    (by intro i; change (inputs width base count).length+629 ≤ width+count+629
        rw [input_count])

theorem bound (globals : Bindings) (width base count epoch period n : Nat)
    (data ancilla : Nat → Nat) (fits : 353800 ≤ period)
    (patch : ∀ i, data i+729 ≤ width) (fresh : ∀ i, base+count ≤ ancilla i) :
    (certificate globals width base count epoch period n data ancilla fits patch fresh).final.peak ≤
      width+count+629 :=
  (boundary_closed (inputs width base count) (summaries data ancilla epoch period)
    (width+count+629) (by rw [input_count]; omega)
    (fun i ↦ scope width base count (data i) (ancilla i) (epoch+i*period) (patch i) (fresh i))
    (separated data ancilla epoch period fits)
    (by intro i; change (inputs width base count).length+629 ≤ width+count+629
        rw [input_count]) n).peak

theorem retained (globals : Bindings) (width base count epoch period n : Nat)
    (data ancilla : Nat → Nat) (fits : 353800 ≤ period)
    (patch : ∀ i, data i+729 ≤ width) (fresh : ∀ i, base+count ≤ ancilla i) :
    let result := certificate globals width base count epoch period n data ancilla fits patch fresh
    result.final.outside.live.map Lease.key = inputs width base count :=
  (boundary_closed (inputs width base count) (summaries data ancilla epoch period)
    (width+count+629) (by rw [input_count]; omega)
    (fun i ↦ scope width base count (data i) (ancilla i) (epoch+i*period) (patch i) (fresh i))
    (separated data ancilla epoch period fits)
    (by intro i; change (inputs width base count).length+629 ≤ width+count+629
        rw [input_count]) n).keys

theorem positive_peak (globals : Bindings) (width base count epoch period n : Nat)
    (data ancilla : Nat → Nat) (fits : 353800 ≤ period)
    (patch : ∀ i, data i+729 ≤ width) (fresh : ∀ i, base+count ≤ ancilla i) (positive : 0 < n) :
    (certificate globals width base count epoch period n data ancilla fits patch fresh).final.peak =
      width+count+629 := by
  cases n with
  | zero => omega
  | succ n =>
      have prior := bound globals width base count epoch period n data ancilla fits patch fresh
      have keys := retained globals width base count epoch period n data ancilla fits patch fresh
      have size := congrArg List.length keys
      simp only [List.length_map, input_count] at size
      change (boundary (inputs width base count) (summaries data ancilla epoch period) n
        ).outside.live.length = width+count at size
      change max (boundary (inputs width base count) (summaries data ancilla epoch period) n).peak
        ((boundary (inputs width base count) (summaries data ancilla epoch period) n).outside.live.length
          +629) = width+count+629
      rw [size]
      exact max_eq_right prior

/-- The VM control visits all three resident patches and keeps 55 caller-owned ancillas. -/
noncomputable def control (n : Nat) := certificate Input.program.witness 2187 0 55 3200 365800 n
  (fun i ↦ (i%3)*729) (fun i ↦ 55+i*728) (by decide)
  (by intro i; dsimp only; have limit := Nat.mod_lt i (by decide : 0 < 3); omega)
  (by intro i; dsimp only; omega)

theorem control_peak (n : Nat) : (control n).final.peak ≤ 2871 := bound _ _ _ _ _ _ _ _ _ _ _ _

theorem control_exact (n : Nat) (positive : 0 < n) : (control n).final.peak = 2871 :=
  positive_peak _ _ _ _ _ _ _ _ _ _ _ _ positive

theorem control_refuses_2870 (n : Nat) (positive : 0 < n) : ¬ (control n).final.peak ≤ 2870 := by
  rw [control_exact n positive]
  decide

theorem control_retains (n : Nat) : (control n).final.outside.live.length = 2242 := by
  have keys := retained Input.program.witness 2187 0 55 3200 365800 n
    (fun i ↦ (i%3)*729) (fun i ↦ 55+i*728) (by decide)
    (by intro i; dsimp only; have limit := Nat.mod_lt i (by decide : 0 < 3); omega)
    (by intro i; dsimp only; omega)
  have size := congrArg List.length keys
  simpa only [List.length_map, input_count] using size

#verify_clean input_count
#verify_clean input_unique
#verify_clean scope
#verify_clean separated
#verify_clean certificate
#verify_clean bound
#verify_clean retained
#verify_clean positive_peak
#verify_clean control
#verify_clean control_peak
#verify_clean control_exact
#verify_clean control_refuses_2870
#verify_clean control_retains
end FormalRV.Examples.GE2021Readout.ExtractionLoopMemory
