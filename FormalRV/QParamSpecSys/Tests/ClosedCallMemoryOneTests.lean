import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryOne
import FormalRV.Verifier.ProofSharing

namespace FormalRV.QParamSpecSys.ClosedCallMemoryOneTests
open FormalRV.System.SysProg CallMemory ClosedCallMemoryOne
set_option autoImplicit false

def timing : SysParams := ⟨40, 80, 700, 400, 1500, 12000, 135000, 40⟩
def env : String → Nat := fun _ ↦ 0
def summary : Summary := ⟨0, 120, [(.data, 0)], [], 0, []⟩

/-- Retained physical registers can vary without replaying their individual leases. -/
def family (n : Nat) : Certificate timing env [.call summary]
    (VerifiedResources.dataInputs (n + 1)) :=
  certificate timing env (n + 1) summary (by decide +kernel)
    (by simp [summary, inData]) (by rfl) (by rfl)

theorem family_peak (n : Nat) : (family n).final.peak = n + 1 := by
  exact peak timing env (n + 1) summary _ _ _ _

theorem large : (family 1000000000000000000).final.peak = 1000000000000000001 :=
  family_peak _

theorem foreign_borrow_rejected :
    ({summary with borrowed := [(.data, 3)]}).borrowed.all (inData 3) = false := by
  decide +kernel

theorem private_alias_rejected :
    ([((.data, 0) : Lifetimes.Key)].all (fun key ↦ !inData 3 key)) = false := by
  decide +kernel

#verify_clean family
#verify_clean family_peak
#verify_clean large
#verify_clean foreign_borrow_rejected
#verify_clean private_alias_rejected
#verify_shared large via family_peak within 12
end FormalRV.QParamSpecSys.ClosedCallMemoryOneTests
