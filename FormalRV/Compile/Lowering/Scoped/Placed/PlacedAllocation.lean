import FormalRV.Compile.Lowering.Scoped.ScopedAllocationContext

/-!
# Allocation readiness at the actual placement

This module defines allocation readiness at the actual placement, including root-level continuations.
`Separated` says the bands of distinct reservations in a ledger are disjoint, and `Ready` says the ledger
covers the active ports and that every retained band is separated after relocation and ends below the next
allocation cursor. Unlike the nested-body import bound, readiness admits existing root bands at zero outer
offset: `of_scoped` derives it from a scoped allocation with imports and `root` at offset zero.
`Ready.prepare`, `Ready.write`, `Ready.writeFamily` and `Ready.allocated` keep readiness through preparations,
record writes and fresh allocations.
-/

namespace FormalRV.Compile.PlacedAllocation

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment disjoint)
open ScopedAllocationContext (State Allocated)
open OriginAllocationLedger (Reservation move Covers)

def Separated (env : Environment) (ledger : List Reservation) : Prop :=
  ∀ a ∈ ledger, ∀ b ∈ ledger, a.depth ≠ b.depth → disjoint (a.band.at env) (b.band.at env)

structure Ready (env : Environment) (base : IdxExpr) (above : Nat) (state : State) : Prop where
  covered : Covers env state.ledger state.ports
  separated : Separated env (state.ledger.map (move base above))
  room : ∀ r ∈ state.ledger.map (move base above),
    env.eval r.band.hi ≤ env.eval base + env.eval state.next

theorem of_scoped (valid : Allocated env above depth state)
    (imports : OriginAllocationLedger.Imports env above base state.ledger)
    (fresh : above < depth) : Ready env base above state := by
  refine ⟨valid.covered, ?_, ?_⟩
  · intro a ha b hb different
    apply OriginAllocationLedger.separated_move env base above (a.depth + b.depth)
      state.ledger valid.separated imports a ha b hb different
    omega
  · exact OriginAllocationLedger.ceiling_move env base state.next above state.ledger imports
      (fun r member shifted ↦ valid.room r member (by simp [fresh, shifted]))

theorem root (valid : Allocated env above above state)
    (depths : ∀ r ∈ state.ledger, r.depth ≤ above) : Ready env (.lit 0) above state := by
  refine ⟨valid.covered, ?_, ?_⟩
  · intro a ha b hb different
    obtain ⟨a, originalA, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, originalB, rfl⟩ := List.mem_map.mp hb
    have aFixed : ¬above < a.depth := by have h := depths a originalA; omega
    have bFixed : ¬above < b.depth := by have h := depths b originalB; omega
    simpa only [move, aFixed, bFixed, ↓reduceIte] using!
      valid.separated a originalA b originalB
        (by simpa only [OriginAllocationLedger.move_depth] using! different)
        (by simp [aFixed, bFixed])
  · intro r member
    obtain ⟨r, original, rfl⟩ := List.mem_map.mp member
    have fixed : ¬above < r.depth := by have h := depths r original; omega
    simpa only [move, fixed, ↓reduceIte, Environment.eval, nexpr_eval, Nat.zero_add] using!
      valid.room r original (by simp [fixed])

theorem Ready.prepare (valid : Ready env base above state) (depth : Nat)
    (fresh : above < depth) (certain : Bool) (species : FormalRV.QParamPPM.MagicSpecies)
    (source : IdxExpr) : Ready env base above (state.prepare depth certain species source) := by
  refine ⟨OriginAllocationLedger.covers_prepare env state.ledger state.ports valid.covered
    depth certain source state.next _, ?_, ?_⟩
  · intro a ha b hb different
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (different rfl)
    · apply Or.inr
      simpa only [move, OriginAllocationLedger.reserve, fresh, ↓reduceIte,
        FormalRV.QParamQEC.Syntax.Band.at, Environment.eval, nexpr_eval] using! valid.room b hb
    · apply Or.inl
      simpa only [move, OriginAllocationLedger.reserve, fresh, ↓reduceIte,
        FormalRV.QParamQEC.Syntax.Band.at, Environment.eval, nexpr_eval] using! valid.room a ha
    · exact valid.separated a ha b hb different
  · intro r member
    rcases List.mem_cons.mp member with rfl | member
    · simp [State.prepare, move, OriginAllocationLedger.reserve, fresh,
        Environment.eval, nexpr_eval]
    · have old := valid.room r member
      change env.eval r.band.hi ≤ env.eval base + (env.eval state.next + _)
      omega

theorem Ready.write (valid : Ready env base above state) (entry : SymbolicRecordLookup.Entry) :
    Ready env base above (state.write entry) :=
  ⟨valid.covered, valid.separated, valid.room⟩

theorem Ready.writeFamily (valid : Ready env base above state) (family : RecordFamilies.Family) :
    Ready env base above (state.writeFamily family) :=
  ⟨valid.covered, valid.separated, valid.room⟩

theorem Ready.allocated (valid : Ready env base above state) (fresh : above < depth) :
    Allocated env above depth state := by
  refine ⟨valid.covered, ?_, ?_⟩
  · intro a ha b hb different region
    have separated := valid.separated (move base above a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
      (move base above b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      (by simpa only [OriginAllocationLedger.move_depth] using! different)
    by_cases shifted : above < a.depth
    · have other := region.mp shifted
      simpa [move, shifted, other, disjoint, FormalRV.QParamQEC.Syntax.Band.at,
        Environment.eval, nexpr_eval] using! separated
    · have other : ¬above < b.depth := fun h ↦ shifted (region.mpr h)
      simpa only [move, shifted, other, ↓reduceIte] using! separated
  · intro r member region
    have shifted := region.mpr fresh
    have bound := valid.room (move base above r) (List.mem_map.mpr ⟨r, member, rfl⟩)
    simpa only [move, shifted, ↓reduceIte, Environment.eval, nexpr_eval,
      Nat.add_le_add_iff_left] using! bound

#verify_clean of_scoped
#verify_clean root
#verify_clean Ready.prepare
#verify_clean Ready.write
#verify_clean Ready.writeFamily
#verify_clean Ready.allocated

end FormalRV.Compile.PlacedAllocation
