import FormalRV.QParamSpecPPM.AccessCapacity

/-! Once definite assignment is proved, any support bound on actual creations also
bounds every subsequent read, including reads by software frame updates. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AccessHandleSupport

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang AccessSummary AccessCapacity

theorem safe_support (P : Handle → Prop) (available : List Handle)
    (t : List (Handle ⊕ Handle)) (hs : Safe available t)
    (ha : ∀ h ∈ available, P h) (hw : ∀ h, Sum.inr h ∈ t → P h) :
    ∀ event ∈ t, P (handleOf event) := by
  induction t generalizing available with
  | nil => simp
  | cons event t ih =>
      cases event with
      | inl h =>
          have tail := ih available hs.2 ha (fun h hh ↦ hw h (List.mem_cons_of_mem _ hh))
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ha h hs.1
          · exact tail e he
      | inr h =>
          have hp := hw h (by simp)
          have tail := ih (h :: available) hs
            (fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | hx; exact hp; exact ha x hx)
            (fun h hh ↦ hw h (List.mem_cons_of_mem _ hh))
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hp
          · exact tail e he

theorem creation_mem (h : Handle) (t : List (Handle ⊕ Handle)) (hh : Sum.inr h ∈ t) :
    h.2 ∈ creations h.1 t := by
  apply List.mem_filterMap.mpr
  exact ⟨Sum.inr h, hh, by simp⟩

theorem verified_support {p : QParamPPMAST} {env : VarEnv} {ae : ArrEnv}
    (h : Verified p env ae) (P : Handle → Prop)
    (hw : ∀ r x, x ∈ SSAReservation.writes r env ae p → P (r,x))
    (choose : List Nat → Bool) : ∀ event ∈ trace choose env ae p, P (handleOf event) := by
  apply safe_support P [] _ (h.read_before_write choose) (by simp)
  intro x hx
  exact hw x.1 x.2 ((trace_creations x.1 p env ae choose).subset (creation_mem x _ hx))

#verify_clean safe_support
#verify_clean creation_mem
#verify_clean verified_support

end FormalRV.QParamSpecPPM.AccessHandleSupport
