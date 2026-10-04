import FormalRV.QParamSpecSys.Normalization.RegisterBoundsTransport
import FormalRV.QParamSpecSys.Normalization.NormalizedExecution

/-! Reuse declared-register bounds through sequences, loops, offsets and normalization.
These bounds concern virtual identities; the lifetime certificate proves physical capacity. -/
namespace FormalRV.QParamSpecSys.RegisterBoundsComposition
open FormalRV.System.SysProg
set_option autoImplicit false

def Valid (env : String → Nat) (totals : Totals) (ops : List SysOp) : Prop :=
  ops.all (VerifiedResources.withinDeclarations env totals) = true

def widths (data ancilla classical syndrome : Nat) : Totals :=
  ⟨.lit data, .lit ancilla, .lit classical, .lit syndrome⟩

variable {env : String → Nat} {totals : Totals} {a b : List SysOp}

theorem append (first : Valid env totals a) (second : Valid env totals b) :
    Valid env totals (a ++ b) := by
  simp only [Valid, List.all_append, Bool.and_eq_true]
  exact ⟨first, second⟩

theorem iterations (body : Nat → List SysOp) (n : Nat)
    (each : ∀ i, i < n → Valid env totals (body i)) :
    Valid env totals ((List.range n).flatMap body) := by
  apply List.all_eq_true.mpr
  intro op member
  obtain ⟨i, index, inside⟩ := List.mem_flatMap.mp member
  exact List.all_eq_true.mp (each i (List.mem_range.mp index)) op inside

theorem shift (saved : Valid env totals a) (epoch : Nat) :
    Valid env totals (a.map (ClockTranslation.operation env epoch)) := by
  simpa only [Valid, List.all_map, Function.comp_def, RegisterBoundsTransport.clock] using saved

theorem relocate {old new : Totals} (saved : Valid env old a)
    (quantum : Reg → Nat) (classical : CReg → Nat)
    (data : old.data.eval env + quantum .data ≤ new.data.eval env)
    (ancilla : old.ancilla.eval env + quantum .anc ≤ new.ancilla.eval env)
    (records : old.c.eval env + classical .c ≤ new.c.eval env)
    (syndromes : old.syndrome.eval env + classical .syndrome ≤ new.syndrome.eval env) :
    Valid env new (a.map (RegisterOffset.operation env quantum classical)) := by
  apply List.all_eq_true.mpr
  intro op member
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
  apply RegisterBoundsTransport.image (RegisterOffset.image env quantum classical original)
    old new ?_ ?_ (List.all_eq_true.mp saved original inside)
  · rintro ⟨reg, index⟩ good
    cases reg <;>
      simp [RegisterBoundsTransport.quantum, RegisterOffset.frameRenaming,
        IdentityTransport.Renaming.ofIndices] at good ⊢ <;> omega
  · rintro ⟨reg, index⟩ good
    cases reg <;>
      simp [RegisterBoundsTransport.classical, RegisterOffset.frameRenaming,
        IdentityTransport.Renaming.ofIndices] at good ⊢ <;> omega

theorem normalized {source target : List SysOp}
    (coordinates : NormalizedExecution.operations env source = target)
    (saved : Valid env totals target) : Valid env totals source := by
  have payload (op : SysOp) : VerifiedResources.withinDeclarations env totals
      (PayloadNormalization.operation env op) =
        VerifiedResources.withinDeclarations env totals op := by
    simp only [VerifiedResources.withinDeclarations, PayloadNormalization.allocations,
      PayloadNormalization.releases, PayloadNormalization.uses]
    rfl
  apply List.all_eq_true.mpr
  intro op member
  apply RegisterBoundsTransport.normalized
  rw [← payload]
  apply List.all_eq_true.mp saved
  rw [← coordinates]
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨op, member, rfl⟩, rfl⟩

#verify_clean append
#verify_clean iterations
#verify_clean shift
#verify_clean relocate
#verify_clean normalized
end FormalRV.QParamSpecSys.RegisterBoundsComposition
