import FormalRV.Compile.System.Physical.EncoderExecution
import FormalRV.Compile.System.Physical.SystemPrimitiveChannels

/-! A check-ancilla reset may be scheduled before a disjoint encoder. These laws apply to
arbitrary incoming operators, including entangled states, and every local Kraus family.
The independent resource proof still determines whether such overlap is feasible. -/
namespace FormalRV.Compile.EncoderChannels

open Matrix FormalRV.Framework FormalRV.PauliRotation
open FormalRV.QParamSpec.Hoare SignedEncoderTableau

def operands {n : Nat} (a : Instruction n) : List (Fin (n + 2)) :=
  match a.gate with
  | .control _ => [a.control]
  | .target _ => [a.target]
  | .cnot => [a.control, a.target]

theorem primitive_pad_comm {n : Nat} (a : Instruction n) (q : Fin (n + 2))
    (outside : q ∉ operands a) :
    PadComm (n + 2) (n + 2 - q.val - 1) (EncoderExecution.operator a) := by
  rcases a with ⟨c, t, distinct, g⟩
  cases g with
  | control g =>
    change PadComm _ _ (pad_u (n + 2) (n + 2 - c.val - 1) _)
    apply PadComm.of_pad
    intro equal
    have hc := c.isLt
    have hq := q.isLt
    exact outside (by simp only [operands, List.mem_singleton]; apply Fin.ext; omega)
  | target g =>
    change PadComm _ _ (pad_u (n + 2) (n + 2 - t.val - 1) _)
    apply PadComm.of_pad
    intro equal
    have ht := t.isLt
    have hq := q.isLt
    exact outside (by simp only [operands, List.mem_singleton]; apply Fin.ext; omega)
  | cnot =>
    have hv : SystemPrimitiveIndependence.Valid (n + 2) (.controlled c.val t.val .x) :=
      ⟨fun h ↦ distinct (Fin.ext h), c.isLt, t.isLt⟩
    have ho : q.val ∉ SystemPrimitiveIndependence.operands (.controlled c.val t.val .x) := by
      simpa [SystemPrimitiveIndependence.operands, operands, Fin.ext_iff] using outside
    have h := SystemPrimitiveChannels.primitive_pad_comm (n + 2) _ hv q ho
    simpa only [SystemCheckPhase.Resolved.matrix,
      SystemPhasePrimitive.controlledMatrix_x_eq_applyMat _ _ _
        (fun h ↦ distinct (Fin.ext h)) c.isLt t.isLt] using h

theorem word_pad_comm {n : Nat} (gs : List (Instruction n)) (q : Fin (n + 2))
    (outside : ∀ a ∈ gs, q ∉ operands a) :
    PadComm (n + 2) (n + 2 - q.val - 1)
      (SystemControlled.chronologicalProduct (gs.map EncoderExecution.operator)) := by
  induction gs with
  | nil => exact PadComm.one
  | cons a gs ih =>
    rw [List.map_cons, EncoderConjugation.product_cons]
    exact (ih (fun b hb ↦ outside b (by simp [hb]))).mul
      (primitive_pad_comm a q (outside a (by simp)))

/-- This includes a retained readout branch or a complete reset, without separability premises. -/
theorem word_channel_commute {n : Nat} (gs : List (Instruction n)) (q : Fin (n + 2))
    (outside : ∀ a ∈ gs, q ∉ operands a)
    (singleWire : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    Function.Commute
      (krausApply [SystemControlled.chronologicalProduct (gs.map EncoderExecution.operator)])
      (krausApply (singleWire.map (pad_u (n + 2) (n + 2 - q.val - 1)))) := by
  apply KrausCommutation.pads_commute
  intro K hK
  rw [List.mem_singleton] at hK
  rw [hK]
  exact word_pad_comm gs q outside

theorem word_reset_commute {n : Nat} (gs : List (Instruction n)) (q : Fin (n + 2))
    (outside : ∀ a ∈ gs, q ∉ operands a) :
    Function.Commute
      (krausApply [SystemControlled.chronologicalProduct (gs.map EncoderExecution.operator)])
      (BaseCom.c_eval (FormalRV.QParamSpec.QParamSpec.Meaning.resetAt
        (n + 2) (n + 2 - q.val - 1))) := by
  intro ρ
  simpa only [krausApply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    using (c_eval_resetAt_conj_comm (word_pad_comm gs q outside) ρ).symm

#verify_clean primitive_pad_comm
#verify_clean word_pad_comm
#verify_clean word_channel_commute
#verify_clean word_reset_commute

end FormalRV.Compile.EncoderChannels
