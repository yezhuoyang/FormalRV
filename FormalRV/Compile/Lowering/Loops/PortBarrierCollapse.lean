import FormalRV.Compile.Lowering.Records.SymbolicPorts

/-!
# Collapsing finite port writes into uncertainty barriers

This module compresses arbitrary finite port writes into one set of uncertainty barriers: `pack` groups the
writes each barrier `accepts`, keeping all matching writes in their original newest-first order, so
overlapping barriers agree on the newest value. `pack_valid`, `pack_read` and `pack_exact` prove the packed
history reproduces the complete active map, not merely accepted lookups, and `collapse` applies this to port
exports.
-/

namespace FormalRV.Compile.PortBarrierCollapse

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open PortHistory (Write Map apply)
open SymbolicPorts (Export Represents Tracks history)

def accepts (env : Environment) : Option IdxExpr → Nat → Bool
  | none, _ => true
  | some index, source => decide (source = env.eval index)

def pack (env : Environment) (markers : List (Option IdxExpr)) (writes : List Write) :
    List (Export × List Write) :=
  markers.map (fun marker ↦ (.barrier marker,
    writes.filter (fun w ↦ accepts env marker w.source)))

theorem read_apply (writes : List Write) (initial : Map) (i : Nat) :
    apply writes initial i = (apply writes (fun _ ↦ none) i).or (initial i) := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      change (if i = w.source then some w.port else apply rest initial i) =
        (if i = w.source then some w.port else apply rest (fun _ ↦ none) i).or (initial i)
      by_cases same : i = w.source
      · simp only [ite_eq_left same, Option.some_or]
      · simpa only [ite_eq_right same] using! ih

theorem filter_apply (writes : List Write) (predicate : Nat → Bool) (initial : Map) (i : Nat) :
    apply (writes.filter (fun w ↦ predicate w.source)) initial i =
      if predicate i then apply writes initial i else initial i := by
  induction writes with
  | nil => simp [PortHistory.apply]
  | cons w rest ih =>
      by_cases same : i = w.source
      · subst i
        cases selected : predicate w.source <;>
          simp [selected, PortHistory.apply, PortHistory.bind] at ih ⊢
        exact ih
      · cases selected : predicate w.source <;>
          simp only [List.filter_cons, selected, Bool.false_eq_true, ite_false, ite_true,
            PortHistory.apply, List.foldr_cons, PortHistory.bind, ite_eq_right same] at ih ⊢ <;>
          exact ih

theorem pack_valid (env : Environment) (family : String) (markers : List (Option IdxExpr))
    (writes : List Write) : ∀ item ∈ pack env markers writes,
      Represents env family item.1 item.2 := by
  intro item member
  obtain ⟨marker, member, rfl⟩ := List.mem_map.mp member
  cases marker with
  | none => trivial
  | some index =>
      intro w member
      exact of_decide_eq_true (List.mem_filter.mp member).2

theorem pack_read (env : Environment) (markers : List (Option IdxExpr))
    (writes : List Write) (initial : Map) (i : Nat) :
    apply (history (pack env markers writes)) initial i =
      if markers.any (fun marker ↦ accepts env marker i) then apply writes initial i
      else initial i := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      change apply ((writes.filter (fun w ↦ accepts env marker w.source)) ++
        history (pack env rest writes)) initial i = _
      rw [PortHistory.apply_append, filter_apply]
      cases selected : accepts env marker i with
      | false => simpa only [selected, Bool.false_eq_true, ite_false, List.any_cons,
          Bool.false_or] using! ih
      | true =>
          simp only [selected, ite_true, List.any_cons, Bool.true_or]
          rw [read_apply, ih, read_apply writes initial i]
          cases apply writes (fun _ ↦ none) i <;>
            cases rest.any (fun m ↦ accepts env m i) <;> simp

theorem pack_exact (env : Environment) (markers : List (Option IdxExpr))
    (writes : List Write) (initial : Map)
    (covered : ∀ w ∈ writes, ∃ marker ∈ markers, accepts env marker w.source = true) :
    apply (history (pack env markers writes)) initial = apply writes initial := by
  funext i
  rw [pack_read]
  split
  · rfl
  · rename_i absent
    symm
    apply PortHistory.absent
    intro w member same
    obtain ⟨marker, present, selected⟩ := covered w member
    exact absent (List.any_eq_true.mpr ⟨marker, present, same ▸ selected⟩)

/-- Replace a prefix of barrier histories by one finite barrier summary, keeping older exports. -/
theorem collapse (env : Environment) (family : String) (markers : List (Option IdxExpr))
    (newer older : List Export) (ports : Map)
    (allowed : ∀ e ∈ newer, ∃ marker ∈ markers, e = .barrier marker)
    (tracked : Tracks env family (newer ++ older) ports) :
    Tracks env family (markers.map Export.barrier ++ older) ports := by
  obtain ⟨actual, initial, shape, valid, ledger⟩ := tracked
  let head := actual.take newer.length
  let tail := actual.drop newer.length
  have headShape : head.map Prod.fst = newer := by simp [head, List.map_take, shape]
  have tailShape : tail.map Prod.fst = older := by simp [tail, List.map_drop, shape]
  have headValid : ∀ item ∈ head, Represents env family item.1 item.2 :=
    fun item member ↦ valid item (List.mem_of_mem_take member)
  have covered : ∀ w ∈ history head, ∃ marker ∈ markers,
      accepts env marker w.source = true := by
    intro w member
    obtain ⟨item, present, written⟩ := List.mem_flatMap.mp member
    obtain ⟨marker, markerMember, equal⟩ := allowed item.1
      (headShape ▸ List.mem_map.mpr ⟨item, present, rfl⟩)
    refine ⟨marker, markerMember, ?_⟩
    have represented := headValid item present
    rw [equal] at represented
    cases marker with
    | none => rfl
    | some index => exact decide_eq_true (represented w written)
  have tailTracked : Tracks env family older (apply (history tail) initial) :=
    ⟨tail, initial, tailShape, fun item member ↦ valid item (List.mem_of_mem_drop member), rfl⟩
  have packed := tailTracked.prepend env family older _ (pack env markers (history head))
    (pack_valid env family markers (history head))
  have exactMap := pack_exact env markers (history head) (apply (history tail) initial) covered
  have joined : head ++ tail = actual := List.take_append_drop _ _
  rw [exactMap] at packed
  have same : apply (history head) (apply (history tail) initial) = ports := by
    rw [← PortHistory.apply_append]
    change apply (head.flatMap Prod.snd ++ tail.flatMap Prod.snd) initial = ports
    rw [← List.flatMap_append, joined]
    exact ledger.symm
  simpa only [pack, List.map_map, Function.comp_def, same] using! packed

#verify_clean read_apply
#verify_clean filter_apply
#verify_clean pack_valid
#verify_clean pack_read
#verify_clean pack_exact
#verify_clean collapse

end FormalRV.Compile.PortBarrierCollapse
