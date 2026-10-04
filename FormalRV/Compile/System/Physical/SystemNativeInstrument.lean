import FormalRV.Compile.System.Physical.SystemNativeChannels

/-! The existing executor acting on native declared addresses. The leaf reader is unchanged;
checked chart transport proves equality to framed execution, retaining records and failures. -/
namespace FormalRV.Compile.SystemNativeInstrument

set_option autoImplicit false

open Matrix FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument FormalRV.System.SysProg
open SystemPhysicalArena SystemPhysicalInstrument SystemInstrumentTransport SystemInstrumentQuantum
open scoped Kronecker

variable {n : Nat} {space : Space} {arena : SystemEncoder.Block n}

def coordinates (c : Certificate space arena)
    (ρ : Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ) :=
  ρ.submatrix c.chart.index c.chart.index

theorem coordinates_injective (c : Certificate space arena) :
    Function.Injective (coordinates c) := by
  intro ρ σ h
  have back := congrArg (fun M ↦ M.submatrix c.chart.index.symm c.chart.index.symm) h
  simpa [coordinates] using back

theorem result_injective (c : Certificate space arena) :
    Function.Injective (resultMap (coordinates c)) := by
  intro x y same
  exact SystemInstrumentJoint.result_ext (fun _ : Unit ↦ coordinates c)
    (fun a b h ↦ coordinates_injective c (h ())) x y (fun _ ↦ same)

theorem result_roundtrip (c : Certificate space arena)
    (result : Result (Matrix
      (Fin (2 ^ (space.width - c.start - (n + 2)) * 2 ^ c.start) × Fin (2 ^ (n + 2)))
      (Fin (2 ^ (space.width - c.start - (n + 2)) * 2 ^ c.start) × Fin (2 ^ (n + 2))) ℂ)) :
    resultMap (coordinates c)
      (resultMap (fun M ↦ M.submatrix c.chart.index.symm c.chart.index.symm) result) = result := by
  cases result <;> simp [resultMap, List.map_map, stateMap, coordinates, Function.comp_def]
  change List.map id _ = _
  exact List.map_id _

noncomputable def step (c : Certificate space arena) : Action n →
    Step (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ)
  | .gate instruction => unitary (SystemNativeChannels.operator c instruction)
  | .prepare qs | .retire qs => channel (resetWires (qs.map c.ports))
  | .measure q reg index => measure
      (FormalRV.PauliRotation.axisMat space.width [⟨(c.ports q).val, .z⟩]) reg index
  | .service => pureStep

theorem measurement_coordinates {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (e : P ≃ Q) (observable : Matrix Q Q ℂ)
    (reg : FormalRV.QParamPPM.CReg) (index : Nat) :
    Transports (fun ρ ↦ ρ.submatrix e e) (measure observable reg index)
      (measure (observable.submatrix e e) reg index) := by
  intro state
  simp only [SystemInstrumentQuantum.measure, resultMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro bit _
  dsimp only [Function.comp_apply, stateMap, measuredState, State.write]
  congr 1
  exact SystemSurgeryTransport.reindex_projectorBranch e.symm observable state.quantum bit

theorem step_chart (c : Certificate space arena) (action : Action n) :
    Transports (coordinates c) (step c action) (SystemFramedInstrument.step action) := by
  cases action with
  | gate instruction =>
    exact channel_map (coordinates c)
      (fun ρ ↦ SystemNativeChannels.operator c instruction * ρ *
        (SystemNativeChannels.operator c instruction)ᴴ)
      (fun ρ ↦ (1 ⊗ₖ EncoderExecution.operator instruction) * ρ *
        (1 ⊗ₖ EncoderExecution.operator instruction)ᴴ) (by
          intro ρ
          dsimp only [coordinates]
          rw [SystemNativeChannels.conjugation, SystemNativeChannels.operator_chart])
  | prepare qs | retire qs => exact channel_map _ _ _ (SystemNativeChannels.resets_chart c qs)
  | measure q reg index =>
    have h := measurement_coordinates c.chart.index
      (FormalRV.PauliRotation.axisMat space.width [⟨(c.ports q).val, .z⟩]) reg index
    rw [c.axis q .z] at h
    exact h
  | service => exact SystemInstrumentTransport.pure _

noncomputable def leaf (c : Certificate space arena) :
    SystemInstrument.Leaf (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ) :=
  fun env _ op ↦ match SystemPhysicalInstrument.read env arena op with
    | none => fun _ ↦ .error .unsupportedLeaf
    | some action => step c action

theorem leaf_chart (c : Certificate space arena) (env : String → Nat) (offset : Nat) (op : SysOp) :
    Transports (coordinates c) (leaf c env offset op)
      (SystemFramedInstrument.leaf arena env offset op) := by
  unfold leaf SystemFramedInstrument.leaf
  cases found : SystemPhysicalInstrument.read env arena op with
  | none => exact SystemInstrumentTransport.error _ _
  | some action => exact step_chart c action

/-- All control constructors and lexical calls use the original common executor. -/
theorem execute_chart (c : Certificate space arena) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : String → Nat) (offset : Nat)
    (program : SysProg) :
    Transports (coordinates c)
      (SystemInstrument.execute (leaf c) gadgets globals fuel env offset program)
      (SystemInstrument.execute (SystemFramedInstrument.leaf arena) gadgets globals fuel
        env offset program) :=
  execute_all _ _ _ _ _ (leaf_chart c) fuel env offset program

#verify_clean measurement_coordinates
#verify_clean coordinates_injective
#verify_clean result_injective
#verify_clean result_roundtrip
#verify_clean step_chart
#verify_clean leaf_chart
#verify_clean execute_chart

end FormalRV.Compile.SystemNativeInstrument
