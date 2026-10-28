import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Lowering
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfMiddleConsume

/-!
# Parameter identities joining the A2 body to the coherent middle

This module gives the parameter and command identities joining the actual candidate body to the coherent
middle theorem. The record and helper bases agree with the parent layout (`sub_base`, `read_base`,
`release_base`, `back_base`, `old_back_base`, `back_layout`, `persistent`), the cleanup is the existing
one (`cleanup_eq`), and `command_eval` evaluates the candidate's command as the copies around the
`middle` command. Physical allocation follows the parent layout.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Parameters

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.QParamSpec.Hoare
open HoareLoop3A2Lowering
open HoareLoop3CopyContract (copyC)
open HoareLoop3LookupContract (StepLayout)

theorem sub_base (v : String → Nat) :
    HoareLoop1AdderContract.recordBase (values v) 0 = v "cb" := by
  simp [HoareLoop1AdderContract.recordBase, values, HoareLoop3A2VentLowering.values]

theorem read_base (v : String → Nat) :
    HoareLoop1Lowering.mxBase (values v) 0 = v "cb" + v "ell" :=
  HoareLoop3A2VentLowering.record_base v

theorem release_base (v : String → Nat) :
    HoareLoop1Lowering.relBase (values v) 0 = v "cb" + 2 * v "ell" + 1 := by
  rw [HoareLoop1Lowering.relBase, sub_base]
  change v "cb" + (2 * (v "ell" + 1) - 1) = _
  omega

theorem back_base (v : String → Nat) :
    HoareAnfAddBackConsume.backBase (values v) 0 = backBase v := by
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold HoareAnfAddBackConsume.backBase HoareProductReleaseConsume.endRecord
  change HoareLoop1Lowering.relBase (values v) 0 +
    (2 ^ (2 * v "w3") - 2 * v "w3" - 1) = _
  rw [release_base]
  unfold backBase
  omega

theorem old_back_base (v : String → Nat) : HoareLoop3AddBackHandoff.backBase v = backBase v :=
  HoareLoop3AddBackHandoff.back_base_value v

theorem back_layout (v : String → Nat) (h : StepLayout v) :
    HoareModAddBackPlacement.Layout (v "dim") (v "helpBase") (v "ell")
      (backBase v) (v "rslot" - backBase v) := by
  have he := h.arithmetic.pair.width
  have hs := h.arithmetic.scratch_before_slot
  have hf := h.arithmetic.slot_fit
  have hd := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hh := Nat.lt_two_pow_self (n := 2 * v "w3")
  rw [old_back_base] at hs
  have hb : v "cb" ≤ backBase v := by unfold backBase; omega
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem persistent (v : String → Nat) (h : StepLayout v) :
    backBase v + (v "rslot" - backBase v) = v "rslot" := by
  have hs := h.arithmetic.scratch_before_slot
  rw [old_back_base] at hs
  omega

theorem cleanup_eq (v : String → Nat) (aenv : ArrEnv) :
    HoareAnfSubCleanup.cleanup (values v) 0 aenv =
      .useq (.useq (readoutC v) (ventC v aenv)) (releaseC v) := by
  unfold HoareAnfSubCleanup.cleanup HoareLoop1Lowering.mxCommand
    HoareLoop1Lowering.releaseCommand
  rw [read_base, release_base]
  rfl

noncomputable def middle (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (.useq (productC v) (tableC v aenv))
    (.useq (.useq (subtractC v) (HoareAnfSubCleanup.cleanup (values v) 0 aenv)) (backC v))

theorem command_eval (v : String → Nat) (aenv : ArrEnv) (rho : DensityMat (v "dim")) :
    c_eval (command v aenv) rho =
      c_eval (.useq (copyC v false) (copyC v true))
        (c_eval (middle v aenv) (c_eval (.useq (copyC v true) (copyC v false)) rho)) := by
  simp only [command, middle]
  rw [cleanup_eq]
  simp only [c_eval_useq]
  rfl

#verify_clean sub_base
#verify_clean read_base
#verify_clean release_base
#verify_clean back_base
#verify_clean old_back_base
#verify_clean back_layout
#verify_clean persistent
#verify_clean cleanup_eq
#verify_clean command_eval

end FormalRV.Audit.Gidney2025.HoareLoop3A2Parameters
