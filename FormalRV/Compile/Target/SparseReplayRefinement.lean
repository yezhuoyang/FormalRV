import FormalRV.Compile.Target.SparseReplayCoverage

/-!
# Exact-reservation matching reused for sparse cursors

This module reuses exact-reservation matching after a branch leaves unused allocation slots. The sparse
cursor is related to the dense one by `Below`: it has the same active ports and records, but may
reserve fewer slots. `atom_refinement`, `atoms_refinement`, `reserves_refinement` and
`selector_refinement` carry matching across this relation, `top` and `dense_ceiling` bound the
reservations, and `refine_dense` and `dense_accepted` construct the producer's canonical sparse
derivation from exact local matching. Advances remain exactly those computed at preparation leaves by
the executable producer.
-/

namespace FormalRV.Compile.SparseReplay

open FormalRV.QParamPPM
open GuardedPreparationCursor (Cursor)
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine cost Matched)

def Below (actual shadow : Cursor) : Prop :=
  actual.reserved ≤ shadow.reserved ∧ actual = { shadow with reserved := actual.reserved }

theorem Below.refl (cursor : Cursor) : Below cursor cursor := ⟨le_rfl, rfl⟩

theorem Below.records (related : Below actual shadow) : actual.records = shadow.records := by
  have same := congrArg Cursor.records related.2
  exact same

def top : List Action → Nat
  | [] => 0
  | head :: tail => max (ceiling head) (top tail)

theorem top_append (left right : List Action) :
    top (left ++ right) = max (top left) (top right) := by
  induction left with
  | nil => simp [top]
  | cons a rest ih => simp [top, ih, Nat.max_assoc]

theorem top_spine (tree : Action) : top (spine tree) = ceiling tree := by
  induction tree with
  | skip => rfl
  | atom action => simp [spine, top]
  | seq a b ha hb => simp [spine, top_append, ha, hb, ceiling]
  | guard pairs body ih => simp [spine, top]

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem atom_ceiling (matched : PreparationMatch.Atom code decls before source target after) :
    ceiling (.atom target) ≤ before.ports.next +
      GuardedExecutionSimulation.reservations (.atom target) := by
  cases matched with
  | ordinary h => cases h <;> exact Nat.zero_le _
  | preparation h => exact Nat.le_refl _

theorem dense_nonempty
    (d : DynamicPreparationMatch.Derivation code decls before source input after)
    (nonempty : before ≠ []) : after ≠ [] := by
  induction d with
  | skip => exact nonempty
  | leaf matched =>
      intro empty
      have length := matched.length_eq
      rw [empty, List.length_nil] at length
      exact nonempty (List.length_eq_zero_iff.mp length)
  | seq first second ih₁ ih₂ => exact ih₂ (ih₁ nonempty)
  | guard inside selector ih =>
      intro empty
      exact ih nonempty (List.append_eq_nil_iff.mp empty).1

theorem dense_ceiling (d : DynamicPreparationMatch.Derivation code decls before source input after)
    (nonempty : before ≠ []) (start : Nat) (reserved : ∀ c ∈ before, c.reserved = start) :
    top input ≤ start + cost input := by
  induction d generalizing start with
  | skip => exact Nat.zero_le _
  | @leaf before after source target matched =>
      cases before with
      | nil => exact False.elim (nonempty rfl)
      | cons c rest =>
          cases matched with
          | cons h hs =>
              have bound := atom_ceiling h
              have eq := reserved c (by simp)
              simpa [top, cost, GuardedPreparationCursor.Cursor.matching,
                GuardedPreparationCursor.Cursor.ports, eq] using! bound
  | seq first second ih₁ ih₂ =>
      have left := ih₁ nonempty start reserved
      have right := ih₂ (dense_nonempty first nonempty)
        (start + cost _) (first.reserved start reserved)
      rw [top_append]
      simp only [cost, List.map_append, List.sum_append] at left right ⊢
      omega
  | @guard before taken ctx site body target pair inside selector ih =>
      have bound := ih nonempty start reserved
      rw [top_spine, DynamicPreparationMatch.cost_spine] at bound
      simpa [top, ceiling, cost, GuardedExecutionSimulation.reservations] using! bound

theorem atom_refinement
    (matched : PreparationMatch.Atom code decls before source target after)
    (next : Nat) (bound : next ≤ before.ports.next) :
    ∃ result : Cursor,
      Matched code decls source target
        (advance (gap target) { DynamicPreparationMatch.Cursor.ofMatching before with
          reserved := next }) result ∧
      Below result (DynamicPreparationMatch.Cursor.ofMatching after) := by
  cases matched with
  | @ordinary source target records matched =>
      refine ⟨{ DynamicPreparationMatch.Cursor.ofMatching { before with records := records } with
        reserved := next }, ?_, bound, rfl⟩
      cases matched <;> apply PreparationMatch.Atom.ordinary <;> constructor <;> assumption
  | @preparation ctx species destination logical =>
      refine ⟨DynamicPreparationMatch.Cursor.ofMatching
        { before with ports := before.ports.bind species (ctx.index destination) }, ?_,
        Below.refl _⟩
      simpa [advance, gap, DynamicPreparationMatch.reserve,
        DynamicPreparationMatch.Cursor.ofMatching, GuardedPreparationCursor.Cursor.matching,
        GuardedPreparationCursor.Cursor.ports, PreparationExecution.Ports.band,
        Nat.add_sub_of_le bound] using!
          (PreparationMatch.Atom.preparation (before := before) (ctx := ctx)
            (species := species) (destination := destination) logical)

theorem atoms_refinement (matched : List.Forall₂ (Matched code decls source target) before after)
    (related : List.Forall₂ Below actual before) :
    ∃ result, List.Forall₂ (Matched code decls source target)
      (actual.map (advance (gap target))) result ∧ List.Forall₂ Below result after := by
  induction matched generalizing actual with
  | nil => cases related; exact ⟨[], .nil, .nil⟩
  | @cons shadow next before after matched rest ih =>
      obtain ⟨current, actual, headRelated, relations, rfl⟩ :=
        List.forall₂_cons_right_iff.mp related
      obtain ⟨head, matchHead, relateHead⟩ := atom_refinement matched current.reserved headRelated.1
      have initial : { DynamicPreparationMatch.Cursor.ofMatching shadow.matching with
          reserved := current.reserved } = current := headRelated.2.symm
      rw [initial] at matchHead
      obtain ⟨tail, matchTail, relateTail⟩ := ih relations
      exact ⟨head :: tail, .cons matchHead matchTail, .cons relateHead relateTail⟩

theorem Below.reserve (related : Below actual shadow) (limit count : Nat)
    (bound : limit ≤ shadow.reserved + count) :
    Below (advance (fun c ↦ limit - c.reserved) actual)
      (DynamicPreparationMatch.reserve shadow count) := by
  cases actual
  cases shadow
  simp_all only [Below, Cursor.mk.injEq, true_and]
  simp_all [advance, DynamicPreparationMatch.reserve]
  omega

theorem reserves_refinement (related : List.Forall₂ Below actual shadow) (limit count : Nat)
    (bounded : ∀ c ∈ shadow, limit ≤ c.reserved + count) :
    List.Forall₂ Below (actual.map (advance (fun c ↦ limit - c.reserved)))
      (shadow.map (fun c ↦ DynamicPreparationMatch.reserve c count)) := by
  induction related with
  | nil => exact .nil
  | @cons a b actual shadow related relations ih =>
      exact .cons (related.reserve limit count (bounded b (by simp)))
        (ih (fun c hc ↦ bounded c (by simp [hc])))

theorem selector_refinement (related : List.Forall₂ Below actual shadow)
    (selected : ∀ c ∈ shadow, c.records.lookup reg index = some pair) :
    ∀ c ∈ actual, c.records.lookup reg index = some pair := by
  induction related with
  | nil => simp
  | @cons a b actual shadow related relations ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [related.records]
        exact selected b (by simp)
      · exact ih (fun c hc ↦ selected c (by simp [hc])) c hc

/-- Construct the producer's canonical sparse derivation from exact local matching.
The returned history is generated by induction, including both outcomes of every guard. -/
theorem refine_dense
    (d : DynamicPreparationMatch.Derivation code decls before source input after)
    (nonempty : before ≠ []) (start : Nat) (reserved : ∀ c ∈ before, c.reserved = start)
    (related : List.Forall₂ Below actual before) :
    ∃ result, Derivation code decls actual source input result ∧
      List.Forall₂ Below result after := by
  induction d generalizing actual start with
  | skip => exact ⟨actual, .skip actual, related⟩
  | leaf matched =>
      obtain ⟨result, matchedResult, relates⟩ := atoms_refinement matched related
      exact ⟨result, .leaf matchedResult, relates⟩
  | seq first second ih₁ ih₂ =>
      obtain ⟨middle, left, relateMiddle⟩ := ih₁ nonempty start reserved related
      obtain ⟨result, right, relateResult⟩ := ih₂ (dense_nonempty first nonempty)
        (start + cost _) (first.reserved start reserved) relateMiddle
      exact ⟨result, .seq left right, relateResult⟩
  | @guard before taken ctx site body target pair inside selected ih =>
      obtain ⟨result, proof, relateResult⟩ := ih nonempty start reserved related
      have bound := dense_ceiling inside nonempty start reserved
      rw [top_spine, DynamicPreparationMatch.cost_spine] at bound
      refine ⟨result ++ actual.map (advance (fun c ↦ ceiling target - c.reserved)),
        .guard proof (selector_refinement related selected), ?_⟩
      apply List.rel_append relateResult
      apply reserves_refinement related
      intro c hc
      simpa only [reserved c hc] using! bound

theorem dense_accepted
    (d : DynamicPreparationMatch.Derivation code decls before source (spine target) after)
    (nonempty : before ≠ []) (start : Nat) (reserved : ∀ c ∈ before, c.reserved = start)
    (related : List.Forall₂ Below actual before) :
    (certifyAll code decls actual source target).isSome = true := by
  obtain ⟨result, proof, relation⟩ := refine_dense d nonempty start reserved related
  apply proof.accepted
  intro empty
  have length := related.length_eq
  rw [empty, List.length_nil] at length
  exact nonempty (List.length_eq_zero_iff.mp length.symm)

#verify_clean Below.refl
#verify_clean Below.records
#verify_clean top_append
#verify_clean top_spine
#verify_clean atom_ceiling
#verify_clean dense_nonempty
#verify_clean dense_ceiling
#verify_clean atom_refinement
#verify_clean atoms_refinement
#verify_clean Below.reserve
#verify_clean reserves_refinement
#verify_clean selector_refinement
#verify_clean refine_dense
#verify_clean dense_accepted

end FormalRV.Compile.SparseReplay
