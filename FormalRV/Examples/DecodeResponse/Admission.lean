import FormalRV.Examples.DecodeResponse.Artifacts

/-! Source-linked acceptance of the generated retimings, including every syndrome edge. -/
namespace FormalRV.Examples.DecodeResponse
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

open SourceScheduleBounds DecodeResponseBounds

def checked : Retiming Source.program.env Source.ops where
  order := List.finRange Source.ops.length
  complete := List.Perm.refl _
  starts i := [0, 1000, 2000, 3000][i.val]?.getD 0
  quantumOrder _ := rfl
  recordOrder _ := rfl

def parallel : Retiming Source.program.env Source.ops where
  order := [⟨0, by decide +kernel⟩, ⟨2, by decide +kernel⟩,
    ⟨1, by decide +kernel⟩, ⟨3, by decide +kernel⟩]
  complete := by decide +kernel
  starts i := [0, 1000, 0, 1000][i.val]?.getD 0
  quantumOrder key := by
    rcases key with ⟨reg, index⟩
    cases reg <;> rcases index with _ | (_ | index) <;> rfl
  recordOrder key := by
    rcases key with ⟨reg, index⟩
    cases reg <;> rcases index with _ | (_ | index) <;> rfl

def queuedEarly : Retiming Source.program.env Source.ops :=
  {parallel with starts := fun i ↦ [0, 1000, 0, 3000][i.val]?.getD 0}

theorem emitted : checked.ops = Queued.ops ∧ parallel.ops = Parallel.ops ∧
    queuedEarly.ops = Unsafe.ops := by decide +kernel

theorem checked_response :
    check Source.timing Source.program.env Source.ops
      (fun i ↦ finish Source.timing Source.program.env (checked.operation i)) = true ∧
    check Source.timing Source.program.env Source.ops
      (fun i ↦ finish Source.timing Source.program.env (parallel.operation i)) = true := by
  decide +kernel

theorem unsafe_response :
    check Source.timing Source.program.env Source.ops
      (fun i ↦ finish Source.timing Source.program.env (queuedEarly.operation i)) = false := by
  decide +kernel

theorem inherited (schedule : Retiming Source.program.env Source.ops)
    (accepted : check Source.timing Source.program.env Source.ops
      (fun i ↦ finish Source.timing Source.program.env (schedule.operation i)) = true)
    (a b : Fin Source.ops.length) (edge : linked Source.program.env
      (Source.ops.get a) (Source.ops.get b) = true) :
    finish Source.timing Source.program.env (schedule.operation a) ≤
      finish Source.timing Source.program.env (schedule.operation b) ∧
    finish Source.timing Source.program.env (schedule.operation b) -
      finish Source.timing Source.program.env (schedule.operation a) ≤ 2000 := by
  apply source_bound schedule accepted edge
  have bounds : ∀ a b : Fin Source.ops.length,
      linked Source.program.env (Source.ops.get a) (Source.ops.get b) = true →
      finish Source.timing Source.program.env (Source.ops.get b) -
        finish Source.timing Source.program.env (Source.ops.get a) ≤ 2000 := by decide +kernel
  exact bounds a b edge

#verify_clean checked
#verify_clean parallel
#verify_clean queuedEarly
#verify_clean emitted
#verify_clean checked_response
#verify_clean unsafe_response
#verify_clean inherited
end FormalRV.Examples.DecodeResponse
