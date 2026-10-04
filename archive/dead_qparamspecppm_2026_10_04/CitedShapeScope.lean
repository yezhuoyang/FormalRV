import FormalRV.QParamSpecPPM.CitedShapeAssociation

/-! Shallow reassociation of the actual scoper, without entering a gadget body. -/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.AllocatedAssociation
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ScopedCalls CitedCallSemantics

theorem inline_app_inv {gs fuel s0 s2 a b out}
    (h : inlineAt gs fuel (s0 : Scope).next s0.names (.app a b) =
      some (out, (s2 : Scope).next, s2.names)) :
    ∃ (s1 : Scope) (oa ob : QParamPPMAST),
      inlineAt gs fuel s0.next s0.names a = some (oa, s1.next, s1.names) ∧
      inlineAt gs fuel s1.next s1.names b = some (ob, s2.next, s2.names) ∧
      out = .app oa ob := by
  have hs := CertifiedFuel.inline_mono (Nat.le_succ fuel) h
  simp only [inlineAt, bind, Option.bind_eq_some_iff] at hs
  obtain ⟨⟨oa, next, names⟩, ha, ⟨⟨ob, last, names'⟩, hb, he⟩⟩ := hs
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, hn, ham⟩ := he
  rw [hn, ham] at hb
  exact ⟨⟨next, names⟩, oa, ob, ha, hb, rfl⟩

theorem inline_nop_inv {gs fuel s0 s1 out}
    (h : inlineAt gs fuel (s0 : Scope).next s0.names .nop =
      some (out, (s1 : Scope).next, s1.names)) : out = .nop ∧ s0 = s1 := by
  cases fuel with
  | zero => simp [inlineAt] at h
  | succ fuel =>
    cases s0
    cases s1
    simp_all [inlineAt]

theorem Shape.scopes {a b} (s : Shape a b) {gs fuel s0 s1 out}
    (h : inlineAt gs fuel (s0 : Scope).next s0.names a =
      some (out, (s1 : Scope).next, s1.names)) :
    ∃ out', inlineAt gs (fuel + s.cost) s0.next s0.names b =
      some (out', s1.next, s1.names) ∧ Nonempty (Shape out out') := by
  induction s generalizing fuel s0 s1 out with
  | refl => exact ⟨_, h, ⟨.refl _⟩⟩
  | @app a b x y sx sy ihx ihy =>
    obtain ⟨sm, oa, ob, ha, hb, rfl⟩ := inline_app_inv h
    obtain ⟨oa', ha', ⟨sa⟩⟩ := ihx ha
    obtain ⟨ob', hb', ⟨sb⟩⟩ := ihy hb
    have hA := CertifiedFuel.inline_mono
      (show fuel + sx.cost ≤ fuel + max sx.cost sy.cost by omega) ha'
    have hB := CertifiedFuel.inline_mono
      (show fuel + sy.cost ≤ fuel + max sx.cost sy.cost by omega) hb'
    refine ⟨.app oa' ob', ?_, ⟨.app sa sb⟩⟩
    simpa only [Shape.cost, Nat.add_assoc] using
      derives_app _ _ _ _ _ _ _ _ _ _ _ _ hA hB
  | assoc a b c =>
    obtain ⟨sm, oab, oc, hab, hc, rfl⟩ := inline_app_inv h
    obtain ⟨sn, oa, ob, ha, hb, rfl⟩ := inline_app_inv hab
    have hbc := derives_app _ _ _ _ _ _ _ _ _ _ _ _ hb hc
    have ha' := CertifiedFuel.inline_mono (Nat.le_succ fuel) ha
    have hr := derives_app _ _ _ _ _ _ _ _ _ _ _ _ ha' hbc
    exact ⟨_, CertifiedFuel.inline_mono (by simp [Shape.cost]) hr,
      ⟨.assoc oa ob oc⟩⟩
  | unassoc a b c =>
    obtain ⟨sm, oa, obc, ha, hbc, rfl⟩ := inline_app_inv h
    obtain ⟨sn, ob, oc, hb, hc, rfl⟩ := inline_app_inv hbc
    have hab := derives_app _ _ _ _ _ _ _ _ _ _ _ _ ha hb
    have hc' := CertifiedFuel.inline_mono (Nat.le_succ fuel) hc
    have hr := derives_app _ _ _ _ _ _ _ _ _ _ _ _ hab hc'
    exact ⟨_, CertifiedFuel.inline_mono (by simp [Shape.cost]) hr,
      ⟨.unassoc oa ob oc⟩⟩
  | dropLeft a =>
    obtain ⟨sm, oa, ob, ha, hb, rfl⟩ := inline_app_inv h
    obtain ⟨rfl, rfl⟩ := inline_nop_inv ha
    exact ⟨_, hb, ⟨.dropLeft _⟩⟩
  | dropRight a =>
    obtain ⟨sm, oa, ob, ha, hb, rfl⟩ := inline_app_inv h
    obtain ⟨rfl, rfl⟩ := inline_nop_inv hb
    exact ⟨_, ha, ⟨.dropRight _⟩⟩
  | addLeft a =>
    have hn : inlineAt gs (fuel + 1) s0.next s0.names .nop =
        some (.nop, s0.next, s0.names) := by simp [inlineAt]
    exact ⟨_, derives_app _ _ _ _ _ _ _ _ _ _ _ _ hn
      (CertifiedFuel.inline_mono (Nat.le_succ fuel) h), ⟨.addLeft _⟩⟩
  | addRight a =>
    have hn : inlineAt gs (fuel + 1) s1.next s1.names .nop =
        some (.nop, s1.next, s1.names) := by simp [inlineAt]
    exact ⟨_, derives_app _ _ _ _ _ _ _ _ _ _ _ _
      (CertifiedFuel.inline_mono (Nat.le_succ fuel) h) hn, ⟨.addRight _⟩⟩
  | trans x y ihx ihy =>
    obtain ⟨d, hd, ⟨sd⟩⟩ := ihx h
    obtain ⟨e, he, ⟨se⟩⟩ := ihy hd
    exact ⟨_, by simpa only [Shape.cost, Nat.add_assoc] using he, ⟨sd.trans se⟩⟩

#verify_clean inline_app_inv
#verify_clean inline_nop_inv
#verify_clean Shape.scopes
end FormalRV.QParamSpecPPM.AllocatedAssociation
