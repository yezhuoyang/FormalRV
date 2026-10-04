import FormalRV.QParamSpecSys.Composition.ResourceTransport

/-! Place a borrowed data block and a gadget's private ancillas in disjoint parts of the
physical ancilla namespace. The map is injective on all keys, including unused data addresses.
Disjointness is a caller obligation; it cannot be replaced by a bound on the peak alone. -/
namespace FormalRV.QParamSpecSys.BorrowedAncillaPlacement
open FormalRV.System.SysProg
set_option autoImplicit false

def key (width dataBase privateBase : Nat) : Lifetimes.Key → Lifetimes.Key
  | (.data, i) => if i < width then (.anc, dataBase + i) else (.data, i - width)
  | (.anc, i) => (.anc, privateBase + i)
  | (.patch, i) => (.patch, i)
  | (.syn, i) => (.syn, i)

theorem injective (width dataBase privateBase : Nat)
    (separate : dataBase + width ≤ privateBase) :
    Function.Injective (key width dataBase privateBase) := by
  rintro ⟨r, i⟩ ⟨s, j⟩ equal
  cases r <;> cases s <;>
    simp only [key] at equal <;>
    (try split_ifs at equal) <;> simp_all <;> omega

def placement (width dataBase privateBase : Nat)
    (separate : dataBase + width ≤ privateBase) : ResourceTransport.Renaming where
  qubit := key width dataBase privateBase
  classical := id
  qubit_injective := injective width dataBase privateBase separate
  classical_injective := Function.injective_id
  classical_register _ := rfl

theorem borrowed (width dataBase privateBase i : Nat) (inside : i < width) :
    key width dataBase privateBase (.data, i) = (.anc, dataBase + i) := by
  simp only [key, if_pos inside]

theorem workspace (width dataBase privateBase i : Nat) :
    key width dataBase privateBase (.anc, i) = (.anc, privateBase + i) := rfl

theorem collision (width dataBase privateBase : Nat)
    (overlap : privateBase < dataBase + width) (afterBase : dataBase ≤ privateBase) :
    ¬ Function.Injective (key width dataBase privateBase) := by
  intro accepted
  have same : key width dataBase privateBase (.data, privateBase - dataBase) =
      key width dataBase privateBase (.anc, 0) := by
    rw [borrowed _ _ _ _ (by omega), workspace]
    congr 1
    omega
  have impossible := accepted same
  cases impossible

#verify_clean injective
#verify_clean placement
#verify_clean borrowed
#verify_clean workspace
#verify_clean collision
end FormalRV.QParamSpecSys.BorrowedAncillaPlacement
