import FormalRV.QParamSpecPPM.AllocatedAssociation
import FormalRV.QParamSpecPPM.CitedAllocationSummary

/-! Association preserves unconditional allocator success, including zero-trip layouts. -/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.AllocatedAssociation
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ToCirc ContextualAllocation
open AllocatorStructure

theorem Shape.allocates {a b} (s : Shape a b) {cfg : Placement} {before after : Cursor}
    {c : Circ}
    (h : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      before.base before.cmap a = some (c, after.base, after.cmap)) :
    ∃ d, allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      before.base before.cmap b = some (d, after.base, after.cmap) := by
  induction s generalizing before after c with
  | refl => exact ⟨_, h⟩
  | app x y ihx ihy =>
    obtain ⟨ca, base, cm, cb, ha, hb, rfl⟩ := (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp h
    obtain ⟨da, hda⟩ := ihx (after := ⟨base, cm⟩) ha
    obtain ⟨db, hdb⟩ := ihy (before := ⟨base, cm⟩) hb
    exact ⟨.seq da db, by simp only [allocCircAt, hda, hdb, Option.map_some]⟩
  | assoc =>
    obtain ⟨cab, base2, cm2, cc, hab, hc, rfl⟩ :=
      (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp h
    obtain ⟨ca, base1, cm1, cb, ha, hb, rfl⟩ :=
      (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp hab
    exact ⟨.seq ca (.seq cb cc), by simp only [allocCircAt, ha, hb, hc, Option.map_some]⟩
  | unassoc =>
    obtain ⟨ca, base1, cm1, cbc, ha, hbc, rfl⟩ :=
      (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp h
    obtain ⟨cb, base2, cm2, cc, hb, hc, rfl⟩ :=
      (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp hbc
    exact ⟨.seq (.seq ca cb) cc, by simp only [allocCircAt, ha, hb, hc, Option.map_some]⟩
  | dropLeft =>
    obtain ⟨ca, base, cm, cb, ha, hb, rfl⟩ := (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp h
    simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    exact ⟨_, hb⟩
  | dropRight =>
    obtain ⟨ca, base, cm, cb, ha, hb, rfl⟩ := (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp h
    simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, hn, hm⟩ := hb
    rw [hn, hm] at ha
    exact ⟨_, ha⟩
  | addLeft =>
    exact ⟨.seq .skip c, by simp only [allocCircAt, h, Option.map_some]⟩
  | addRight =>
    exact ⟨.seq c .skip, by simp only [allocCircAt, h, Option.map_some]⟩
  | trans x y ihx ihy =>
    obtain ⟨d, hd⟩ := ihx h
    exact ihy hd

#verify_clean Shape.allocates
end FormalRV.QParamSpecPPM.AllocatedAssociation
