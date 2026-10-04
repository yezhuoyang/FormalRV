import FormalRV.Compile.System.Physical.QecSystemControl
import FormalRV.Compile.System.Physical.SystemFrameGuard

/-! Instantiate source-control composition with the existing source-linked frame receipts.
The source action reads the declared logical Pauli row. The target action is decoded from
actual physical annotations. The independent local receipt proves their equality, including
conditional grouped parity, without assuming the caller's quantum execution succeeds.
The density space is one explicitly selected physical code block; other blocks require the
existing spectator/embedding rules before applying a whole-machine quantum claim.
-/
namespace FormalRV.Compile.QecFrameControl
open FormalRV.QParamQEC.Syntax FormalRV.QParamPPM.Instrument
open FormalRV.QParamSpecSys FormalRV.System.SysProg SystemInstrument

noncomputable def applyFactor (code : CodeBlock) (env : Environment) (factor : LFactor) :
    Step (AddressedPauliMatrix.Density code.n) := fun state ↦
  match CodeInterpretation.selectedLogical code factor.lkind (factor.logical.eval env) with
  | none => .error .unsupportedLeaf
  | some word => .ok [{state with quantum := DirectFrame.action code.n word state.quantum}]

noncomputable def leaf (code : CodeBlock) :
    QecSystemControl.SourceLeaf (AddressedPauliMatrix.Density code.n) := fun env instruction state ↦
  match instruction with
  | .frame [factor] => applyFactor code env factor state
  | .condFrame selectors [factor] =>
      match SystemSelectors.expectedGroups env none selectors with
      | none => .error .unsupportedLeaf
      | some groups => if SystemSelectors.observed state.records groups then
          applyFactor code env factor state else pureStep state
  | _ => .error .unsupportedLeaf

theorem unconditional {code : CodeBlock} {env : Environment} {source : Prog}
    {ops : List SysOp} (receipt : DirectFrame.Receipt code env source ops)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n))
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (calls : Calls (AddressedPauliMatrix.Density code.n)) (offset : Nat) (timing : SysParams)
    (target : SysProg) (flat : Lifetimes.flatten target = some ops) :
    QecSystemControl.Refines (leaf code) sourceCalls
      (SystemFrameExecution.leaf code.n (receipt.factor.patch.eval env * code.n) fallback)
      calls none timing env offset (.stmt (.frame [receipt.factor])) target := by
  apply QecSystemControl.Refines.statement
  funext state
  rw [SystemFrameExecution.receipt_run receipt fallback offset calls target flat]
  simp only [leaf, applyFactor, receipt.selected]

theorem conditional {code : CodeBlock} {env : Environment} {source : Prog}
    {ops : List SysOp} (receipt : DirectFrame.Receipt code env source ops)
    (selectors : List CSel) (bands : List RecordBand)
    (valid : Protocol.bandsValid env bands = true)
    (accepted : SystemSelectors.check env none selectors bands = true)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n))
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (calls : Calls (AddressedPauliMatrix.Density code.n)) (offset : Nat) (timing : SysParams) :
    QecSystemControl.Refines (leaf code) sourceCalls
      (SystemFrameExecution.leaf code.n (receipt.factor.patch.eval env * code.n) fallback)
      calls none timing env offset (.stmt (.condFrame selectors [receipt.factor]))
        (.op {receipt.operation with reads := bands}) := by
  apply QecSystemControl.Refines.statement
  funext state
  have resolved := SystemSelectors.check_sound env none selectors bands accepted
  rw [SystemInstrument.run,
    SystemFrameExecution.receipt_conditional receipt bands valid none selectors _
      accepted resolved fallback offset state]
  simp only [leaf, resolved, applyFactor, receipt.selected, pureStep]

#verify_clean unconditional
#verify_clean conditional
end FormalRV.Compile.QecFrameControl
