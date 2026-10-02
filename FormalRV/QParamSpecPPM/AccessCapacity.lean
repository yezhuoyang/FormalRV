import FormalRV.QParamSpecPPM.AccessSummary

/-! Connect actual-path definite assignment to the reserved SSA windows. A capacity is an
explicit VM namespace limit, not an operation count or an implicit hardware allocation.
Quantum interpreter layout admission remains a separate checked interface. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AccessCapacity

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.AccessSummary
open FormalRV.QParamSpecPPM.SSAReservation (Register)

def creations (r : Register) (t : List (Handle ⊕ Handle)) : List Nat :=
  t.filterMap fun event ↦ match event with
    | .inl _ => none
    | .inr h => if h.1 = r then some h.2 else none

@[simp] theorem creations_append (r : Register) (a b : List (Handle ⊕ Handle)) :
    creations r (a ++ b) = creations r a ++ creations r b := by
  simp [creations]

theorem creations_flatMap {α : Type} (r : Register) (xs : List α)
    (f : α → List (Handle ⊕ Handle)) :
    creations r (xs.flatMap f) = xs.flatMap (fun x ↦ creations r (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem flatMap_sublist {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, List.Sublist (f x) (g x)) :
    List.Sublist (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (h x (by simp)).append (ih (fun x hx ↦ h x (by simp [hx])))

private theorem creations_leaf (r : Register) (env : VarEnv) (ae : ArrEnv)
    (p : QParamPPMAST) :
    creations r ((leaf env ae p).required.map Sum.inl ++ (leaf env ae p).provided.map Sum.inr) =
      (((SSAReservation.destination r p).map (GExpr.eval env ae)).toList) := by
  have hr (xs : List Handle) : creations r (xs.map Sum.inl) = [] := by
    induction xs with
    | nil => rfl
    | cons h t _ => simp [creations]
  rw [creations_append, hr, List.nil_append]
  cases p <;> cases r <;>
    simp [leaf, Summary.write, classicalHandle, creations, SSAReservation.destination]
  all_goals split <;> simp_all

/-- Each execution's creations are a sublist of the same reservation used by the existing
SSA theorem. This retains multiplicity and order, so uniqueness also transfers. -/
theorem trace_creations (r : Register) (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (choose : List Nat → Bool) :
    List.Sublist (creations r (trace choose env ae p)) (SSAReservation.writes r env ae p) := by
  induction p generalizing env choose with
  | app a b iha ihb =>
    simpa only [trace, creations_append, SSAReservation.writes] using
      (iha env _).append (ihb env _)
  | cond c b ih =>
    simp only [trace, creations, List.filterMap_cons, SSAReservation.writes]
    split
    · exact ih env _
    · simp
  | embed off b ih => exact ih env choose
  | ite c a b iha ihb =>
    simp only [trace, SSAReservation.writes]
    split
    · exact List.sublist_append_of_sublist_left (iha env _)
    · exact List.sublist_append_of_sublist_right (ihb env _)
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
    simp only [trace, creations_flatMap, SSAReservation.writes]
    exact flatMap_sublist _ _ _ (fun k _ ↦ ih _ _)
  | forRangeDown v hi b ih =>
    simp only [trace, creations_flatMap, SSAReservation.writes]
    exact flatMap_sublist _ _ _ (fun k _ ↦ ih _ _)
  | _ => simpa only [trace, creations_leaf, SSAReservation.writes] using
      List.Sublist.refl (((SSAReservation.destination r _).map (GExpr.eval env ae)).toList)

def handleOf : Handle ⊕ Handle → Handle := Sum.elim id id

theorem safe_bounded (capacity : Register → Nat) (available : List Handle)
    (t : List (Handle ⊕ Handle)) (hs : Safe available t)
    (ha : ∀ h ∈ available, h.2 < capacity h.1)
    (hw : ∀ r, ∀ x ∈ creations r t, x < capacity r) :
    ∀ event ∈ t, (handleOf event).2 < capacity (handleOf event).1 := by
  induction t generalizing available with
  | nil => simp
  | cons event t ih =>
    cases event with
    | inl h =>
      have tail := ih available hs.2 ha (by simpa [creations] using hw)
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ha h hs.1
      · exact tail e he
    | inr h =>
      have hh : h.2 < capacity h.1 := hw h.1 h.2 (by simp [creations])
      have ht : ∀ r, ∀ x ∈ creations r t, x < capacity r := by
        intro r x hx
        apply hw r x
        by_cases he : h.1 = r
        · simpa only [creations, List.filterMap_cons, he, ite_true, List.mem_cons] using
            (Or.inr hx : x = h.2 ∨ x ∈ creations r t)
        · simpa only [creations, List.filterMap_cons, he, ite_false] using hx
      have tail := ih (h :: available) hs
        (fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | hx; exact hh; exact ha x hx) ht
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hh
      · exact tail e he

/-- Explicit, zero-origin admission: unique reserved creations, definite assignment, and
declared capacity ceilings. No initial VM handle is silently assumed to exist. -/
def Admitted (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (capacity : Register → Nat) : Prop :=
  SSAReservation.Verified p env ae ∧ AccessSummary.Verified p env ae ∧
    ∀ r, (SSAReservation.width r p).eval env ae ≤ capacity r

/-- A gadget may be placed inside a caller's reserved windows. Origins are explicit and
are never reinterpreted as preexisting handles; definite assignment still starts empty. -/
def AdmittedAt (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (origin capacity : Register → Nat) : Prop :=
  AccessSummary.Verified p env ae ∧
    (∀ r, SSAReservation.conditions r env ae (origin r) p) ∧
    ∀ r, origin r + (SSAReservation.width r p).eval env ae ≤ capacity r

theorem AdmittedAt.execution {p : QParamPPMAST} {env : VarEnv} {ae : ArrEnv}
    {origin capacity : Register → Nat} (h : AdmittedAt p env ae origin capacity)
    (choose : List Nat → Bool) :
    Safe [] (trace choose env ae p) ∧
      (∀ r, (creations r (trace choose env ae p)).Nodup) ∧
      ∀ event ∈ trace choose env ae p,
        (handleOf event).2 < capacity (handleOf event).1 := by
  have hr := h.1.read_before_write choose
  have hs (r) := SSAReservation.conditions_sound r p env ae (origin r) (h.2.1 r)
  have hw : ∀ r, ∀ x ∈ creations r (trace choose env ae p), x < capacity r := by
    intro r x hx
    exact ((hs r).2 x ((trace_creations r p env ae choose).subset hx)).2.trans_le (h.2.2 r)
  exact ⟨hr, fun r ↦ (hs r).1.sublist (trace_creations r p env ae choose),
    safe_bounded capacity [] _ hr (by simp) hw⟩

theorem Admitted.execution {p : QParamPPMAST} {env : VarEnv} {ae : ArrEnv}
    {capacity : Register → Nat} (h : Admitted p env ae capacity) (choose : List Nat → Bool) :
    Safe [] (trace choose env ae p) ∧
      (∀ r, (creations r (trace choose env ae p)).Nodup) ∧
      ∀ event ∈ trace choose env ae p,
        (handleOf event).2 < capacity (handleOf event).1 := by
  have hr := h.2.1.read_before_write choose
  have hw : ∀ r, ∀ x ∈ creations r (trace choose env ae p), x < capacity r := by
    intro r x hx
    exact ((h.1.ssa r).2 x ((trace_creations r p env ae choose).subset hx)).trans_le (h.2.2 r)
  exact ⟨hr, fun r ↦ (h.1.ssa r).1.sublist (trace_creations r p env ae choose),
    safe_bounded capacity [] _ hr (by simp) hw⟩

#verify_clean creations_append
#verify_clean creations_flatMap
#verify_clean trace_creations
#verify_clean safe_bounded
#verify_clean Admitted.execution
#verify_clean AdmittedAt.execution

end FormalRV.QParamSpecPPM.AccessCapacity
