import FormalRV.Examples.EncoderPhase.Strict
import FormalRV.Compile.System.Physical.EncoderMaintenance
import FormalRV.Compile.System.Physical.EncoderChannels

/-! The encoder output supplies the maintenance input invariant, rather than assuming it.
The maintenance view uses canonical data/check roles; its explicit reconstruction below is
not yet a general scheduling or register-renaming simulation theorem for the whole listing.
The disjoint reset theorem separately justifies crossing this actual encoder in three wires.
-/
namespace FormalRV.Examples.EncoderPhase.Maintained

open Matrix FormalRV.Compile FormalRV.System.SysProg
open FormalRV.QParamSpec.Hoare FormalRV.Framework
open scoped ComplexOrder

def tokens := (SystemEncoder.tokenize Strict.env Strict.block
  (Strict.segment Baseline.ops)).get (by decide +kernel)

theorem encoder_checked : EncoderCodeContract.check code
    (tokens.flatMap SystemEncoder.Token.instructions) = true := by decide +kernel

/-- Canonical check roles for this two-wire block. The check itself stays ancilla[2]. -/
def role (s : Site) : Site :=
  if s.reg = .anc ∧ s.idx.eval Strict.env < 2 then {s with reg := .data} else s

def checkView (ops : List SysOp) : List SysOp :=
  ([1, 6, 7, 8, 10, 11].filterMap (fun i ↦ ops[i]?)).map fun op ↦
    {op with qubits := op.qubits.map role}

theorem views_checked :
    MaintenanceQuantum.check code 2 0 1 Strict.env (checkView Baseline.ops) = true ∧
    MaintenanceQuantum.check code 2 0 1 Strict.env (checkView SlowRoute.ops) = true ∧
    MaintenanceQuantum.check code 2 0 1 Strict.env (checkView SlowDecode.ops) = true ∧
    MaintenanceQuantum.check code 2 0 1 Strict.env (checkView SlowPrepare.ops) = true := by
  decide +kernel

/-- The six selected operations exist in every listing; a missing index cannot be filtered away. -/
theorem view_complete :
    [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops].all
      (fun ops ↦ [1, 6, 7, 8, 10, 11].all (fun i ↦ (ops[i]?).isSome)) = true := by
  decide +kernel

theorem density_valid : trace (EncoderMaintenance.density tokens) = 1 ∧
    (EncoderMaintenance.density tokens).PosSemidef ∧
    MaintenanceQuantum.InCode code 2 0 (EncoderMaintenance.density tokens) :=
  ⟨(EncoderMaintenance.normalized code tokens encoder_checked).1,
    (EncoderMaintenance.normalized code tokens encoder_checked).2,
    EncoderMaintenance.in_code code tokens encoder_checked⟩

theorem every_branch (outcomes : List Bool) (hlen : outcomes.length = 1) :
    MaintenanceQuantum.run 2 1 Strict.env (checkView Baseline.ops) outcomes
        (EncoderMaintenance.density tokens) =
      some (if outcomes.any id then 0 else EncoderMaintenance.density tokens) :=
  (EncoderMaintenance.maintained code tokens encoder_checked 1 Strict.env _
    views_checked.1 outcomes hlen).2.2

theorem zero_branch : MaintenanceQuantum.run 2 1 Strict.env (checkView Baseline.ops)
    [false] (EncoderMaintenance.density tokens) = some (EncoderMaintenance.density tokens) :=
  every_branch [false] rfl

theorem nonzero_branch : MaintenanceQuantum.run 2 1 Strict.env (checkView Baseline.ops)
    [true] (EncoderMaintenance.density tokens) = some 0 := every_branch [true] rfl

def ambientTokens := (SystemEncoder.tokenize Strict.env (SystemEncoder.Block.mk .anc 0 :
  SystemEncoder.Block 1) (Strict.segment Baseline.ops)).get (by decide +kernel)

def ambientWord := ambientTokens.flatMap SystemEncoder.Token.instructions

theorem check_wire_disjoint : ambientWord.all
    (fun a ↦ decide ((2 : Fin 3) ∉ EncoderChannels.operands a)) = true := by decide +kernel

/-- The complete actual three-wire encoder channel commutes with the check-wire reset. -/
theorem early_reset : Function.Commute
    (krausApply [SystemControlled.chronologicalProduct
      (ambientWord.map EncoderExecution.operator)])
    (BaseCom.c_eval (FormalRV.QParamSpec.QParamSpec.Meaning.resetAt 3 0)) := by
  apply EncoderChannels.word_reset_commute ambientWord (2 : Fin 3)
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp check_wire_disjoint a ha)

#verify_clean encoder_checked
#verify_clean views_checked
#verify_clean view_complete
#verify_clean density_valid
#verify_clean every_branch
#verify_clean zero_branch
#verify_clean nonzero_branch
#verify_clean check_wire_disjoint
#verify_clean early_reset

end FormalRV.Examples.EncoderPhase.Maintained
