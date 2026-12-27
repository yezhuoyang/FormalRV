import FormalRV.Compile.Lowering.Loops.LoopPortBarriers

/-!
# Compressing active-port histories into fixed loop barriers

This module compresses finite active-port histories into a fixed list of loop barriers: `pack` assigns each
write to the first matching barrier (`hit`), given that every write is `Supported`. `filter_source`,
`partition`, `shape`, `valid`, `remainder` and `apply` prove that regrouping disjoint source slots preserves
the exact active map, and `prepend` keeps the tracking of older exports, so the compiled barrier list need not
grow with the iteration count.
-/

namespace FormalRV.Compile.PortBarrierHistory

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open PortHistory (Write Map)
open SymbolicPorts (Export Represents Tracks)

def hit (env : Environment) : Option IdxExpr → Nat → Bool
  | none, _ => true
  | some key, source => decide (source = env.eval key)

def Supported (env : Environment) (markers : List (Option IdxExpr)) (writes : List Write) : Prop :=
  ∀ w ∈ writes, ∃ marker ∈ markers, hit env marker w.source = true

def pack (env : Environment) : List (Option IdxExpr) → List Write →
    List (Export × List Write)
  | [], _ => []
  | marker :: markers, writes =>
      (.barrier marker, writes.filter (fun w ↦ hit env marker w.source)) ::
        pack env markers (writes.filter (fun w ↦ !(hit env marker w.source)))

theorem filter_source (keep : Nat → Bool) (writes : List Write) (initial : Map) (i : Nat) :
    PortHistory.apply (writes.filter (fun w ↦ keep w.source)) initial i =
      if keep i then PortHistory.apply writes initial i else initial i := by
  induction writes with
  | nil => cases keep i <;> rfl
  | cons w rest ih =>
      by_cases same : i = w.source
      · subst i
        cases value : keep w.source <;>
          simp_all [PortHistory.apply, PortHistory.bind]
      · cases atIndex : keep i <;> cases atWrite : keep w.source <;>
          simp_all [PortHistory.apply, PortHistory.bind]

theorem apply_at (writes : List Write) (first second : Map) (i : Nat)
    (same : first i = second i) :
    PortHistory.apply writes first i = PortHistory.apply writes second i := by
  induction writes with
  | nil => exact same
  | cons w rest ih =>
      change (if i = w.source then some w.port else _) =
        (if i = w.source then some w.port else _)
      split
      · rfl
      · exact ih

theorem partition (keep : Nat → Bool) (writes : List Write) (initial : Map) :
    PortHistory.apply (writes.filter (fun w ↦ keep w.source))
      (PortHistory.apply (writes.filter (fun w ↦ !(keep w.source))) initial) =
        PortHistory.apply writes initial := by
  funext i
  rw [filter_source]
  cases atIndex : keep i with
  | false => simpa only [atIndex, Bool.not_false, ↓reduceIte] using!
      filter_source (fun j ↦ !(keep j)) writes initial i
  | true =>
      simp only [↓reduceIte]
      apply apply_at
      simpa only [atIndex, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using!
        filter_source (fun j ↦ !(keep j)) writes initial i

theorem shape (env : Environment) (markers : List (Option IdxExpr)) (writes : List Write) :
    (pack env markers writes).map Prod.fst = markers.map Export.barrier := by
  induction markers generalizing writes with
  | nil => rfl
  | cons marker markers ih => simp only [pack, List.map_cons, ih]

theorem valid (env : Environment) (family : String) (markers : List (Option IdxExpr))
    (writes : List Write) :
    ∀ item ∈ pack env markers writes, Represents env family item.1 item.2 := by
  induction markers generalizing writes with
  | nil => simp [pack]
  | cons marker markers ih =>
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · cases marker with
        | none => trivial
        | some key =>
            intro w member
            exact of_decide_eq_true (List.mem_filter.mp member).2
      · exact ih _ item member

theorem remainder (supported : Supported env (marker :: markers) writes) :
    Supported env markers (writes.filter (fun w ↦ !(hit env marker w.source))) := by
  intro w member
  obtain ⟨present, absent⟩ := List.mem_filter.mp member
  obtain ⟨m, member, hit⟩ := supported w present
  rcases List.mem_cons.mp member with rfl | member
  · simp [hit] at absent
  · exact ⟨m, member, hit⟩

theorem apply (env : Environment) (markers : List (Option IdxExpr)) (writes : List Write)
    (supported : Supported env markers writes) (initial : Map) :
    PortHistory.apply (SymbolicPorts.history (pack env markers writes)) initial =
      PortHistory.apply writes initial := by
  induction markers generalizing writes with
  | nil =>
      have empty : writes = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro w member
        obtain ⟨m, impossible, _⟩ := supported w member
        simp at impossible
      subst writes
      rfl
  | cons marker markers ih =>
      simp only [pack, SymbolicPorts.history, List.flatMap_cons, PortHistory.apply_append]
      simp only [SymbolicPorts.history] at ih
      rw [ih _ (remainder supported)]
      exact partition (hit env marker) writes initial

theorem prepend (tracked : Tracks env family older initial)
    (supported : Supported env markers writes) :
    Tracks env family (markers.map Export.barrier ++ older) (PortHistory.apply writes initial) := by
  have result := tracked.prepend env family older initial (pack env markers writes)
    (valid env family markers writes)
  rw [shape, apply env markers writes supported] at result
  exact result

theorem supported (actual : List (Export × List Write))
    (shape : actual.map Prod.fst = markers.map Export.barrier)
    (valid : ∀ item ∈ actual, Represents env family item.1 item.2) :
    Supported env markers (SymbolicPorts.history actual) := by
  intro w member
  obtain ⟨item, itemMember, writeMember⟩ := List.mem_flatMap.mp member
  have entryMember : item.1 ∈ markers.map Export.barrier :=
    shape ▸ List.mem_map.mpr ⟨item, itemMember, rfl⟩
  obtain ⟨marker, markerMember, entryShape⟩ := List.mem_map.mp entryMember
  have represented := valid item itemMember
  rw [← entryShape] at represented
  refine ⟨marker, markerMember, ?_⟩
  cases marker with
  | none => rfl
  | some key => exact decide_eq_true (represented w writeMember)

theorem Supported.append (a : Supported env markers left) (b : Supported env markers right) :
    Supported env markers (left ++ right) := by
  intro w member
  rcases List.mem_append.mp member with member | member
  · exact a w member
  · exact b w member

theorem absorb (tracked : Tracks env family (markers.map Export.barrier ++ older) ports)
    (newWrites : List Write) (newSupported : Supported env markers newWrites) :
    Tracks env family (markers.map Export.barrier ++ older) (PortHistory.apply newWrites ports) :=
      by
  obtain ⟨actual, initial, shape, valid, same⟩ := tracked
  let front := actual.take markers.length
  let tail := actual.drop markers.length
  have frontShape : front.map Prod.fst = markers.map Export.barrier := by
    simp [front, List.map_take, shape]
  have tailShape : tail.map Prod.fst = older := by simp [tail, List.map_drop, shape]
  have frontSupported : Supported env markers (SymbolicPorts.history front) :=
    supported front frontShape (fun item member ↦ valid item (List.mem_of_mem_take member))
  have tailTracked : Tracks env family older
      (PortHistory.apply (SymbolicPorts.history tail) initial) :=
    ⟨tail, initial, tailShape, fun item member ↦ valid item (List.mem_of_mem_drop member), rfl⟩
  have result := prepend tailTracked (newSupported.append frontSupported)
  have histories : SymbolicPorts.history actual =
      SymbolicPorts.history front ++ SymbolicPorts.history tail := by
    simp only [SymbolicPorts.history, ← List.flatMap_append]
    rw [List.take_append_drop]
  have active : PortHistory.apply newWrites ports =
      PortHistory.apply (newWrites ++ SymbolicPorts.history front)
        (PortHistory.apply (SymbolicPorts.history tail) initial) := by
    rw [same, histories, PortHistory.apply_append, PortHistory.apply_append]
  exact active.symm ▸ result

theorem initial (tracked : Tracks env family older ports) (markers : List (Option IdxExpr)) :
    Tracks env family (markers.map Export.barrier ++ older) ports := by
  have empty : Supported env markers [] := by intro w member; simp at member
  exact prepend tracked empty

#verify_clean filter_source
#verify_clean apply_at
#verify_clean partition
#verify_clean shape
#verify_clean valid
#verify_clean remainder
#verify_clean apply
#verify_clean prepend
#verify_clean supported
#verify_clean Supported.append
#verify_clean absorb
#verify_clean initial

end FormalRV.Compile.PortBarrierHistory
