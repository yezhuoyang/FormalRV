import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackPlacement
import FormalRV.QParamSpec.Hoare.Record.RecordMeasurement

/-!
# Add-back as a classical record mixture

This module proves that the actual persistent-record add-back command reconstructs as a classical
record mixture (`command_classical`, and for the parsed call `parsed_classical`). The last
read-and-reset gives this for every incoming matrix, with no fact about the conditional adder's
internal records; the conditional source post-state is separate.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackRecord

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open HoareModAddBackPlacement (Layout command)
open ModAddBackRow (flagW releaseCell)
open ResourceProof (gGadgets)

theorem command_classical (dim off bits p cb rOff : Nat) (h : Layout dim off bits cb rOff)
    (rho : DensityMat dim) :
    RecordPartition.ClassicalOn dim (cb + rOff) 1
      (c_eval (command dim off bits p cb rOff) rho) := by
  have hd := h.records_after
  have hf := h.records_fit
  have hneq : cb + rOff ≠ off + flagW bits := by unfold flagW; omega
  unfold command releaseCell
  change RecordPartition.ClassicalOn dim (cb + rOff) 1
    (c_eval (.meas (cb + rOff) (.embedU (BaseUCom.X (off + flagW bits))) .cskip) _)
  exact RecordPartition.meas_classical (dim := dim) (q := cb + rOff) (by omega)
    (.embedU _ ((BaseUCom.fresh_X _ _).mp hneq)) .cskip _

theorem parsed_classical (G dim off bits p cb rOff : Nat)
    (h : Layout dim off bits cb rOff) (env : VarEnv) (aenv : ArrEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [bits, p, rOff, cb]) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets aenv (G + 26) env
        (.call HoareModAddBackSource.row.unit args .idM)).toBaseCom aenv dim env off = some C ∧
      ∀ rho, RecordPartition.ClassicalOn dim (cb + rOff) 1 (c_eval C rho) := by
  exact ⟨_, HoareModAddBackPlacement.call_lower G dim off bits p cb rOff env aenv args he,
    command_classical dim off bits p cb rOff h⟩

#verify_clean command_classical
#verify_clean parsed_classical

end FormalRV.Audit.Gidney2025.HoareModAddBackRecord
