import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3Geometry
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeCells

/-!
# Copy arguments and placement of the third step

This module gives the copy call's arguments and placement, independent of the source prefix and suffix pins:
`values` are the copy's call values, `copyC` is the copy cascade at those values, `argument_values`
evaluates the arguments and `geometry` proves the copy's geometry.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3CopyContract

open FormalRV.Shor.Program.GateLang
open HoareLoop3AdderReadout (callEnv)
open HoareLoop3LookupContract (StepLayout)
open HoareCascadeContract (Geometry)

def values (v : String → Nat) (high : Bool) : String → Nat
  | "n" => v "w3"
  | "cStride" => 3
  | "tStride" => 1
  | "cBase" => if high then v "dlogBase" + 3 * (v "j" * v "w3") + 1
      else v "resBase" + 3 * (v "k" * v "w3") + 1
  | "tBase" => if high then v "addrBase" + v "w3" else v "addrBase"
  | s => v s

/-- The copy cascade at the copy's call values. -/
noncomputable def copyC (v : String → Nat) (high : Bool) : FormalRV.Framework.BaseCom (v "dim") :=
  HoareCascadeContract.command (values v high)

theorem argument_values (v : String → Nat) (high : Bool) (aenv : ArrEnv) :
    (args high).map (fun e ↦ e.eval (callEnv v) aenv) =
      [values v high "n", values v high "cStride", values v high "cBase",
        values v high "tStride", values v high "tBase"] := by
  cases high <;> simp [args, values, callEnv, nexpr_eval]

theorem geometry (v : String → Nat) (h : StepLayout v) (high : Bool) :
    Geometry (values v high) := by
  have hdr := h.dlog_residue
  have hrh := h.residue_helper
  have hha := h.helper_address
  have hap := h.address_product
  have hpc := h.product_records
  have hf := h.arithmetic.pair.records_fit
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  simp only [Nat.add_mul, Nat.one_mul] at hdr hrh
  unfold HoareLoop3AdderReadout.recordBase at hf
  cases high <;>
    refine ⟨by change 0 < 3; decide, by change 0 < 1; decide, ?_, ?_, ?_⟩
  all_goals simp [values]
  all_goals intros; omega

#verify_clean argument_values
#verify_clean geometry

end FormalRV.Audit.Gidney2025.HoareLoop3CopyContract
