import FormalRV.Compile.System.Physical.SystemFrameNativeWord
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Actual QEC exports with a caller loop and a parameterized callee loop. The caller's `k`
is evaluated before binding the callee's `k`. Native expansion and complete primitive success
are proved with the new universal frame-substitution rule. Machine budgets remain explicit. -/
namespace FormalRV.Examples.FrameMaterialization.Certificate

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument SystemPhysicalArena
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Slow
sys_certify_scheduled_resources from "FormalRV/Examples/FrameMaterialization/slow.sysprog"
end Slow
namespace Fast
sys_certify_scheduled_resources from "FormalRV/Examples/FrameMaterialization/fast.sysprog"
end Fast

artifact_text_def sourceText from "FormalRV/Examples/FrameMaterialization/slow.qec"
artifact_qec_def source := ArtifactRead.target sourceText

theorem source_surface : ArtifactSurface.significantLines sourceText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound sourceText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta sourceText
    rw [String.toList_ofList]
    decide +kernel)

theorem source_structure :
    source.body.spine = [.forRange "k" (.lit 0) (.var "n")
      (.call "pulse" [.var "k", .add (.var "k") (.lit 1), .var "LogicData"])] ∧
    (source.gadgets.map (fun gadget ↦ gadget.gbody.spine)) =
      [[.forRange "j" (.lit 0) (.var "k") (.stmt (.frame
        [⟨"LogicData", .var "p", .lit 0, .x, 0⟩]))]] ∧
    CodeInterpretation.checkCode (source.codes[0]'(by decide +kernel)) = true ∧
    CodeInterpretation.selectedLogical (source.codes[0]'(by decide +kernel)) .x 0 =
      some ⟨.plus, [.X]⟩ := by decide +kernel

def space : Space := ⟨0, 3⟩
def arena : SystemEncoder.Block 1 := ⟨.data, 0⟩
def coordinates : SystemPhysicalArena.Certificate space arena :=
  (SystemPhysicalArena.certify space arena).get (by decide +kernel)
noncomputable def fallback := SystemNativeInstrument.leaf coordinates
def fallbackCheck (env : Environment) (op : SysOp) :=
  (SystemNativeIdentity.read coordinates env op).isSome
noncomputable def backend := SystemFrameNative.leaf space fallback

def program (faster : Bool) := if faster then Fast.program else Slow.program
def raw (faster : Bool) := if faster then Fast.raw else Slow.raw
def bindings : Materialize.Bindings := [("n", 3)]
def env : Environment := Materialize.envOf bindings

theorem expanded (faster : Bool) : Materialize.materialize 32 bindings (program faster).gadgets
    (program faster).body = some (raw faster) := by
  cases faster <;> decide +kernel

theorem read_checked (faster : Bool) :
    (raw faster).all (SystemFrameNative.check space fallbackCheck env) = true := by
  cases faster <;> decide +kernel

theorem full_expansion (faster : Bool) (calls : Calls (AddressedPauliMatrix.Density 3)) :
    execute backend (program faster).gadgets bindings 32 env 0 (program faster).body =
      run backend calls env 0 (Materialize.asProgram (raw faster)) :=
  SystemFrameNative.materialized space fallback fallbackCheck
    (SystemFrameNative.physical_succeeds coordinates) env
    (SystemNativeSubstitution.compatible coordinates env) (program faster).gadgets bindings
    32 32 (by omega) (program faster).body (raw faster) (expanded faster)
    (read_checked faster) calls

theorem successful (faster : Bool) (state : State (AddressedPauliMatrix.Density 3)) :
    ∃ outputs, execute backend (program faster).gadgets bindings 32 env 0
      (program faster).body state = .ok outputs := by
  rw [full_expansion faster (fun _ _ _ _ ↦ .error .unsupportedLeaf)]
  exact SystemInstrumentSequence.program_succeeds backend _ env 0 (raw faster)
    (fun op member ↦ SystemFrameNative.succeeds space fallback fallbackCheck
      (SystemFrameNative.physical_succeeds coordinates) env op
      (List.all_eq_true.mp (read_checked faster) op member)) state

def words (faster : Bool) :=
  (SystemFrameNativeWord.read space env (raw faster)).get (by cases faster <;> decide +kernel)

theorem word_widths (faster : Bool) :
    ∀ word ∈ words faster, word.ops.length = space.width := by
  have checked : (words faster).all (fun word ↦ word.ops.length == space.width) = true := by
    cases faster <;> decide +kernel
  intro word member
  exact of_decide_eq_true (List.all_eq_true.mp checked word member)

theorem word_product (faster : Bool) :
    (words faster).foldl (fun accumulated next ↦ next.mul accumulated)
      (FormalRV.Framework.PauliSem.PauliString.identity space.width) =
        ⟨.plus, [.X, .I, .X]⟩ := by cases faster <;> decide +kernel

/-- Six source frames act as X on data 0 and 2, retaining every input classical record. -/
theorem full_quantum (faster : Bool) (state : State (AddressedPauliMatrix.Density 3)) :
    execute backend (program faster).gadgets bindings 32 env 0 (program faster).body state =
      .ok [{state with quantum := DirectFrame.action 3 ⟨.plus, [.X, .I, .X]⟩ state.quantum}] := by
  rw [full_expansion faster (fun _ _ _ _ ↦ .error .unsupportedLeaf)]
  have executed := SystemFrameNativeWord.execute_signed space env (raw faster) (words faster)
    (by cases faster <;> decide +kernel) (word_widths faster) fallback
    (fun _ _ _ _ ↦ .error .unsupportedLeaf) 0 state
  rw [word_product] at executed
  exact executed

theorem exact_scopes_and_times :
    Slow.raw.map (fun op ↦ Lifetimes.keysOf Slow.program.env 1 op.qubits) =
      [[(.data, 0)], [(.data, 1)], [(.data, 1)], [(.data, 2)], [(.data, 2)], [(.data, 2)]] ∧
    Slow.raw.map (fun op ↦ op.startAt.toNs Slow.program.env) = [0, 2100, 2800, 4200, 4900, 5600] ∧
    Fast.raw.map (fun op ↦ op.startAt.toNs Fast.program.env) =
      [0, 750, 1000, 1500, 1750, 2000] := by
  decide +kernel

theorem resource_witnesses :
    TextResourceAudit.ScheduledMatches Slow.certificate 3 6300 ∧
    TextResourceAudit.ScheduledMatches Fast.certificate 3 2250 := by decide +kernel

def shifted : Space := ⟨1, 3⟩
def frame (q : Nat) : SysOp :=
  {kind := .pauliFrameUpdate, qubits := [⟨.data, .lit q, none, some 0⟩],
    startAt := ⟨.lit 0, .ns⟩}

/-- Nonzero ancilla capacity shifts data coordinates and never enlarges the data namespace. -/
theorem native_origin :
    SystemFrameNative.read shifted env (frame 1) = some ⟨.plus, [.I, .I, .X, .I]⟩ ∧
    SystemFrameNative.read shifted env (frame 3) = none := by decide +kernel

#verify_clean source_surface
#verify_clean source_structure
#verify_clean expanded
#verify_clean read_checked
#verify_clean full_expansion
#verify_clean successful
#verify_clean word_widths
#verify_clean word_product
#verify_clean full_quantum
#verify_clean exact_scopes_and_times
#verify_clean resource_witnesses
#verify_clean native_origin

end FormalRV.Examples.FrameMaterialization.Certificate
