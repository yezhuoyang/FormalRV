import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25DecoderGroup
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25PrivateKeys
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25CallerKeys
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25BorrowedInputs
import FormalRV.QParamSpecSys.ClosedCallerAssembly

/-! Caller-sized memory data and execution evidence, independent of opaque local-proof runtime
constructors. The source-bound consumer must prove equality with these candidate identities and
actions before transporting this existing canonical memory certificate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25CallerData
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalSource
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def borrowed := Surface25CallerKeys.borrowed
def summary : CallMemory.Summary := ⟨0, 202175, borrowed, Surface25PrivateKeys.keys, 508, []⟩
def actions : List CallMemory.Action := [.call summary,
  .primitive (Materialize.instantiateOp program.witness 0 decoder)]

theorem borrowed_exact : borrowed = Surface25BorrowedInputs.inputs := by rfl

theorem ports : summary.borrowed.Perm Surface25Memory.inputs := by
  change borrowed.Perm Surface25Memory.inputs
  rw [borrowed_exact]
  exact Surface25BorrowedInputs.input_permutation

theorem private_exact : summary.privateKeys =
    (List.range 624).map (fun i ↦ (Reg.anc, i)) := by rfl

theorem scope : CallMemoryClosedFamily.Scope Surface25Memory.inputs summary := by
  apply ClosedCallerAssembly.full_scope (VerifiedResources.dataInputs_unique 625) ports
  · rw [private_exact]
    apply decide_eq_true
    exact List.Nodup.map (fun _ _ same ↦ (Prod.mk.inj same).2) (List.nodup_range)
  · intro key member inside
    rw [private_exact] at member
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    obtain ⟨other, _, equal⟩ := List.mem_map.mp inside
    cases (Prod.mk.inj equal).1
  · exact Nat.zero_le _
  · rfl

def initial := CallMemory.initial Surface25Memory.inputs
def afterCall := CallMemoryClosedFamily.returned initial summary
def actualDecoder := Materialize.instantiateOp program.witness 0 decoder
def final := ClosedCallerAssembly.passiveAfter program.env afterCall actualDecoder

theorem roundtrip : CallMemory.run timing program.env [.enter 0 summary, .leave 0 summary]
    initial = some afterCall :=
  CallMemoryClosedFamily.roundtrip timing program.env 0
    (CallMemoryClosedFamily.initial_closed Surface25Memory.inputs 1133 (by change 625 ≤ 1133; omega))
    scope (Nat.zero_le _)

theorem decoder_step : CallMemory.step timing program.env afterCall (.primitive actualDecoder) =
    some final := by
  apply ClosedCallerAssembly.passive_step
  · rfl
  · change (CallMemoryClosedFamily.locked initial summary).length ≤
      max initial.outside.peak initial.outside.live.length
    rw [CallMemoryClosedFamily.locked_length]
    exact Nat.le_max_right _ _
  · change max initial.outside.peak initial.outside.live.length ≤
      max initial.peak (initial.outside.live.length + summary.privateSlots)
    change max Surface25Memory.inputs.length Surface25Memory.inputs.length ≤
      max Surface25Memory.inputs.length (Surface25Memory.inputs.length + summary.privateSlots)
    rw [Nat.max_self]
    exact Nat.le_max_left _ _
  · apply Surface25LocalMemory.tail_empty
    rw [tail_shape]
    exact List.mem_singleton_self _
  · rfl
  · exact Nat.le_refl _
  · rfl

theorem order : CallMemory.events program.env actions =
    [.enter 0 summary, .leave 0 summary, .primitive actualDecoder] := by rfl

def memory : CallMemory.Certificate timing program.env actions Surface25Memory.inputs where
  final := final
  executed := ClosedCallerAssembly.execute_events (timing := timing) (env := program.env)
    (actions := actions) (events := [.enter 0 summary, .leave 0 summary, .primitive actualDecoder])
    (before := initial) (after := final) order
    (ClosedCallerAssembly.append_step (timing := timing) (env := program.env)
      (front := [.enter 0 summary, .leave 0 summary]) (event := .primitive actualDecoder)
      (before := initial) (middle := afterCall) (after := final) roundtrip decoder_step)
  uniqueInputs := VerifiedResources.dataInputs_unique 625
  closed := rfl

theorem peak : memory.final.peak = 1133 := by
  change max Surface25Memory.inputs.length (Surface25Memory.inputs.length + 508) = 1133
  rfl

theorem returned : memory.final.outside.live.map Lifetimes.Lease.key = Surface25Memory.inputs := by
  exact (CallMemoryClosedFamily.locked_keys initial summary).trans (by
    simp [initial, CallMemory.initial, Lifetimes.initial, List.map_map, Function.comp_def])

theorem locked : memory.final.outside.live.all
    (fun lease ↦ decide (lease.busyUntil = 202175)) = true := by
  change (CallMemoryClosedFamily.locked initial summary).all _ = true
  simp only [CallMemoryClosedFamily.locked, initial, CallMemory.initial, Lifetimes.initial,
    List.all_map, Function.comp_def]
  apply List.all_eq_true.mpr
  intro key member
  have contains : summary.borrowed.contains key = true := by
    simpa only [List.contains_iff_mem] using ports.mem_iff.mpr member
  simp only [contains, ↓reduceIte]
  rfl

#verify_clean borrowed_exact
#verify_clean ports
#verify_clean private_exact
#verify_clean scope
#verify_clean roundtrip
#verify_clean decoder_step
#verify_clean order
#verify_clean memory
#verify_clean peak
#verify_clean returned
#verify_clean locked
end FormalRV.Audit.SystemPaperInputs.Surface25CallerData
