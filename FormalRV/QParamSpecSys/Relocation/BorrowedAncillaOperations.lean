import FormalRV.QParamSpecSys.Relocation.BorrowedAncillaPlacement
import FormalRV.QParamSpecSys.Relocation.QuantumRegisterImages

/-! Every bounded physical gadget can be placed into disjoint borrowed/private ancilla bands.
The body-bound check is performed once at the seed; all future bases use this symbolic rule. -/
namespace FormalRV.QParamSpecSys.BorrowedAncillaOperations
open FormalRV.System.SysProg
set_option autoImplicit false

def register : Reg → Reg | .data => .anc | r => r
def quantum (data ancilla : Nat) : Reg → Nat | .anc => ancilla | _ => data
def classical (syndrome : Nat) : CReg → Nat := fun _ ↦ syndrome

def permitted (width : Nat) (key : Lifetimes.Key) : Bool :=
  (key.1 == .data && decide (key.2 < width)) || key.1 == .anc

def bounded (env : String → Nat) (width : Nat) (op : SysOp) : Bool :=
  (QuantumRegisterImages.footprint env op).all (permitted width)

def placement (width data ancilla syndrome : Nat) (separate : data + width ≤ ancilla) :
    ResourceTransport.Renaming where
  qubit := BorrowedAncillaPlacement.key width data ancilla
  qubit_injective := BorrowedAncillaPlacement.injective width data ancilla separate
  classical key := (key.1, key.2 + syndrome)
  classical_injective := by
    rintro ⟨r, i⟩ ⟨s, j⟩ equal
    obtain ⟨rfl, same⟩ := Prod.mk.inj equal
    exact congrArg (Prod.mk r) (Nat.add_right_cancel same)
  classical_register _ := rfl

def operation (env : String → Nat) (data ancilla syndrome : Nat) :=
  QuantumRegisterImages.operation env register (quantum data ancilla) (classical syndrome)

theorem key_agrees (width data ancilla : Nat) (key : Lifetimes.Key)
    (inside : permitted width key = true) :
    QuantumRegisterImages.key register (quantum data ancilla) key =
      BorrowedAncillaPlacement.key width data ancilla key := by
  rcases key with ⟨reg, i⟩
  cases reg <;> simp only [permitted, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false] at inside <;>
    simp_all [QuantumRegisterImages.key, register, quantum, BorrowedAncillaPlacement.key,
      Nat.add_comm]

theorem image (env : String → Nat) (width data ancilla syndrome : Nat)
    (separate : data + width ≤ ancilla) (op : SysOp) (inside : bounded env width op = true) :
    ResourceTransport.OpImage (placement width data ancilla syndrome separate) env env op
      (operation env data ancilla syndrome op) := by
  apply QuantumRegisterImages.image
  · intro key member
    exact key_agrees width data ancilla key (List.all_eq_true.mp inside key member)
  · intro key
    rfl

theorem images (env : String → Nat) (width data ancilla syndrome : Nat)
    (separate : data + width ≤ ancilla) (ops : List SysOp)
    (inside : ops.all (bounded env width) = true) :
    List.Forall₂ (ResourceTransport.OpImage (placement width data ancilla syndrome separate) env env)
      ops (ops.map (operation env data ancilla syndrome)) := by
  induction ops with
  | nil => exact .nil
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at inside
    exact .cons (image env width data ancilla syndrome separate op inside.1) (ih inside.2)

#verify_clean placement
#verify_clean key_agrees
#verify_clean image
#verify_clean images
end FormalRV.QParamSpecSys.BorrowedAncillaOperations
