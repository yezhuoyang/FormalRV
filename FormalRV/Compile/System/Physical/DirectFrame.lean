import FormalRV.Compile.System.Protocol.SystemConsumer
import FormalRV.Compile.Code.SignedPauliMatrix
import FormalRV.Compile.Code.AddressedPauliMatrix

/-! Source-linked unconditional frame lowering, using actual physical annotations.
The whole local QEC spine and system list must each contain exactly one frame. Global Pauli
phase cancels in its density-matrix action; unlike extraction, it does not change a syndrome.
Timing, caller placement and whole-program resource admission remain separate obligations.
-/
namespace FormalRV.Compile.DirectFrame
open FormalRV.QParamQEC.Syntax FormalRV.Framework.PauliSem
open FormalRV.System.SysProg FormalRV.QParamSpecSys SignedPauliMatrix
set_option autoImplicit false

noncomputable def action (width : Nat) (word : PauliString)
    (state : AddressedPauliMatrix.Density width) :=
  signedMatrix width word * state * (signedMatrix width word).conjTranspose

theorem phase_irrelevant (width : Nat) (phase : Phase) (ops : List Pauli)
    (state : AddressedPauliMatrix.Density width) :
    action width ⟨phase, ops⟩ state = action width ⟨.plus, ops⟩ state := by
  cases phase <;>
    simp [action, signedMatrix, phaseScalar, pauliAt, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul] <;> ext i j <;> simp

def clean (op : SysOp) : Bool :=
  op.kind == .pauliFrameUpdate && !op.adaptive && op.reads.isEmpty && op.writes.isEmpty &&
    op.work.isEmpty && op.consumes.isEmpty

structure Receipt (code : CodeBlock) (env : String → Nat) (source : Prog) (ops : List SysOp) where
  factor : LFactor
  operation : SysOp
  expected : PauliString
  actual : PauliString
  sourceShape : source.spine = [.stmt (.frame [factor])]
  systemShape : ops = [operation]
  declared : CodeInterpretation.checkCode code = true
  dataFamily : factor.lfam = "LogicData"
  closedDepth : factor.boundDepth = 0
  selected : CodeInterpretation.selectedLogical code factor.lkind
    (factor.logical.eval env) = some expected
  physical : SystemConsumer.frameWord code.n (factor.patch.eval env * code.n)
    env operation = some actual
  metadata : clean operation = true
  sameAxes : actual.ops = expected.ops

def certify (code : CodeBlock) (env : String → Nat) (source : Prog) (ops : List SysOp) :
    Option (Receipt code env source ops) :=
  match hs : source.spine, ops with
  | [.stmt (.frame [factor])], [operation] =>
      match expected : CodeInterpretation.selectedLogical code factor.lkind
          (factor.logical.eval env),
        actual : SystemConsumer.frameWord code.n (factor.patch.eval env * code.n) env operation with
      | some logical, some physical =>
          if valid : CodeInterpretation.checkCode code = true ∧ factor.lfam = "LogicData" ∧
              factor.boundDepth = 0 ∧ clean operation = true ∧ physical.ops = logical.ops then
            some ⟨factor, operation, logical, physical, hs, rfl, valid.1, valid.2.1,
              valid.2.2.1, expected, actual, valid.2.2.2.1, valid.2.2.2.2⟩
          else none
      | _, _ => none
  | _, _ => none

theorem Receipt.correct {code : CodeBlock} {env : String → Nat} {source : Prog}
    {ops : List SysOp} (receipt : Receipt code env source ops)
    (state : AddressedPauliMatrix.Density code.n) :
    action code.n receipt.actual state = action code.n receipt.expected state := by
  calc
    _ = action code.n ⟨.plus, receipt.actual.ops⟩ state :=
      phase_irrelevant code.n receipt.actual.phase receipt.actual.ops state
    _ = action code.n ⟨.plus, receipt.expected.ops⟩ state := by rw [receipt.sameAxes]
    _ = _ := (phase_irrelevant code.n receipt.expected.phase receipt.expected.ops state).symm

#verify_clean phase_irrelevant
#verify_clean certify
#verify_clean Receipt.correct
end FormalRV.Compile.DirectFrame
