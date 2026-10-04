import FormalRV.Compile.System.Physical.SystemPreparationCommutation

/-! A strict mixed allocation/gate reader. A preparation may occur after a gate only when
its declared wires are disjoint from that gate. The resulting reset inventory and signed
gate word describe the original execution, not a replacement physical schedule. -/
namespace FormalRV.Compile.SystemInterleavedPreparation

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalInstrument SystemInstrument SystemInstrumentQuantum SystemControlled
open SystemInstrumentTransport SignedEncoderTableau

structure View (n : Nat) where
  prepared : List (Fin (n + 2))
  gates : List (Instruction n)

def separated {n : Nat} (g : Instruction n) (qs : List (Fin (n + 2))) : Bool :=
  qs.all (fun q ↦ decide (q ∉ EncoderChannels.operands g))

theorem separated_sound {n : Nat} (g : Instruction n) (qs : List (Fin (n + 2)))
    (checked : separated g qs = true) : ∀ q ∈ qs, q ∉ EncoderChannels.operands g := by
  intro q member
  exact of_decide_eq_true (List.all_eq_true.mp checked q member)

def read {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n) :
    List SysOp → Option (View n)
  | [] => some ⟨[], []⟩
  | op :: ops => do
    let tail ← read env block ops
    match ← SystemPhysicalInstrument.read env block op with
    | .prepare qs => some ⟨qs ++ tail.prepared, tail.gates⟩
    | .gate g =>
      if separated g tail.prepared then
        some ⟨tail.prepared, g :: tail.gates⟩
      else none
    | .service => some tail
    | _ => none

noncomputable def View.operator {n : Nat} (view : View n) :=
  chronologicalProduct (view.gates.map EncoderExecution.operator)

theorem read_run {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) (view : View n) (accepted : read env block ops = some view)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram ops) state =
      unitary view.operator ⟨resetWires view.prepared state.quantum, state.records⟩ := by
  induction ops generalizing view state with
  | nil =>
    cases Option.some.inj accepted
    simp [Materialize.asProgram, run, pureStep, SystemInstrumentQuantum.unitary,
      View.operator, chronologicalProduct, resetWires]
  | cons op ops ih =>
    obtain ⟨tail, ht, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨action, ha, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases action with
    | prepare qs =>
      cases Option.some.inj rest
      change follow (leaf block env offset op state)
        (run (leaf block) calls env offset (Materialize.asProgram ops)) = _
      simp only [leaf, ha, Action.step, channel, follow, collect]
      rw [ih tail ht]
      simp only [SystemInstrumentQuantum.unitary, List.append_nil,
        SystemPreparationPlan.resets_append]
      rfl
    | gate g =>
      dsimp only at rest
      split at rest
      next separate =>
        cases Option.some.inj rest
        change follow (leaf block env offset op state)
          (run (leaf block) calls env offset (Materialize.asProgram ops)) = _
        simp only [leaf, ha, Action.step, SystemInstrumentQuantum.unitary, follow, collect]
        rw [ih tail ht]
        simp only [SystemInstrumentQuantum.unitary, List.append_nil]
        rw [SystemPreparationCommutation.gate_resets g tail.prepared
          (separated_sound g tail.prepared separate)]
        simp only [View.operator, List.map_cons, EncoderConjugation.product_cons,
          Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · cases rest
    | service =>
      have same : view = tail := (Option.some.inj rest).symm
      subst view
      change follow (leaf block env offset op state)
        (run (leaf block) calls env offset (Materialize.asProgram ops)) = _
      simp only [leaf, ha, Action.step, pureStep, follow, collect]
      rw [ih tail ht]
      simp only [SystemInstrumentQuantum.unitary, List.append_nil]
    | retire qs => cases rest
    | measure q reg index => cases rest

#verify_clean separated_sound
#verify_clean read_run

end FormalRV.Compile.SystemInterleavedPreparation
