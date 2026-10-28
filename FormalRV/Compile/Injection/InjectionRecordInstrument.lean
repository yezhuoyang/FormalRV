import FormalRV.Compile.Injection.Selected.SelectedTChannel

/-!
# Ideal injection instrument with all external outcomes

This module defines the ideal injection instrument `ideal`, which retains all external outcomes: each executed
quarter contributes four equally weighted branches (`quarter`, `weighted`), and the correction tail (`tail`,
`recordTail`, `corrected`) writes the repair records. `tail_weights` relates the tail to its record writes,
`skipped` shows that a skipped positive correction writes no records, and `length` counts the branches (40
with the repair, 10 without).
-/

namespace FormalRV.Compile.InjectionRecordInstrument

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk Instrument

variable {n : Nat}

noncomputable def weighted (first second : Nat) (state : State (Density (Fin (2 ^ n)))) :=
  [false, true].flatMap fun a ↦ [false, true].map fun b ↦
    (⟨(1 / 4 : ℂ) • state.quantum,
      ((state.write .m first a).write .m second b).records⟩ : State (Density (Fin (2 ^ n))))

noncomputable def quarter (negative : Bool) (C : Density (Fin (2 ^ n)))
    (first second : Nat) (state : State (Density (Fin (2 ^ n)))) :=
  weighted first second
    ⟨conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C) state.quantum,
      state.records⟩

noncomputable def tail (repair : Bool) (C : Density (Fin (2 ^ n)))
    (state : State (Density (Fin (2 ^ n)))) :=
  (if state.records .m 0 then quarter false C 2 3 state else [state]).flatMap fun next ↦
    if repair then quarter true C 4 5 next else [next]

noncomputable def recordTail (repair : Bool) (state : State (Density (Fin (2 ^ n)))) :=
  (if state.records .m 0 then weighted 2 3 state else [state]).flatMap fun next ↦
    if repair then weighted 4 5 next else [next]

noncomputable def corrected (repair : Bool) (C : Density (Fin (2 ^ n)))
    (state : State (Density (Fin (2 ^ n)))) :=
  let positive := ExternalInjectionBranches.guard (.m, 0) (rotOf (Real.pi / 4) C) state
  if repair then ExternalInjectionBranches.gate (rotOf (-(Real.pi / 4)) C) positive else positive

theorem tail_weights (repair : Bool) (C : Density (Fin (2 ^ n)))
    (state : State (Density (Fin (2 ^ n)))) :
    tail repair C state = recordTail repair (corrected repair C state) := by
  cases repair <;> cases hm : state.records .m 0 <;>
    simp [tail, quarter, weighted, recordTail, corrected, ExternalInjectionBranches.guard,
      ExternalInjectionBranches.gate, hm, State.write, conjBy, Matrix.mul_smul, Matrix.smul_mul]

noncomputable def idealPrefix (repair : Bool) (C : Density (Fin (2 ^ n)))
    (state : State (Density (Fin (2 ^ n)))) (a b : Bool) : State (Density (Fin (2 ^ n))) :=
  ⟨(1 / 4 : ℂ) • conjBy (rotOf (if repair then -(Real.pi / 8) else Real.pi / 8) C) state.quantum,
    ((state.write .m 0 a).write .m 1 b).records⟩

noncomputable def ideal (repair : Bool) (C : Density (Fin (2 ^ n)))
    (state : State (Density (Fin (2 ^ n)))) :=
  ([false, true].flatMap fun a ↦ [false, true].map fun b ↦ idealPrefix repair C state a b).flatMap
    (recordTail repair)

theorem length (repair : Bool) (C : Density (Fin (2 ^ n)))
    (state : State (Density (Fin (2 ^ n)))) :
    (ideal repair C state).length = if repair then 40 else 10 := by
  cases repair <;> simp [ideal, idealPrefix, recordTail, weighted, State.write]

theorem skipped (state : State (Density (Fin (2 ^ n)))) (h : state.records .m 0 = false) :
    recordTail false state = [state] := by
  simp [recordTail, h]

#verify_clean tail_weights
#verify_clean length
#verify_clean skipped

end FormalRV.Compile.InjectionRecordInstrument
