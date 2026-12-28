import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRotation

/-!
# Support lemmas for primitive rotations

This module proves two support facts for a primitive rotation of depth at most 3. `ideal_commutes`
shows that an ideal data rotation commutes with the junk of another rotation whose touched wires
avoid its data wires, and `preserves_clean` shows that the rotation keeps clean the wires that are
neither touched nor on its axis.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRotation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation

theorem ideal_commutes (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (dim : Nat) (s r : RotSym) (he : depth s ≤ 3)
    (hd : DataValid cfg env aenv dim r)
    (hfresh : ∀ w ∈ touched cfg st env aenv site s, w ∉ dataWires cfg env aenv r)
    (ρ : DensityMat dim) :
    idealRotations dim env aenv (cfg.dataOff.eval env aenv) [r]
      (junk cfg st env aenv site dim s ρ) =
    junk cfg st env aenv site dim s
      (idealRotations dim env aenv (cfg.dataOff.eval env aenv) [r] ρ) := by
  have hz : depth s = 0 ∨ depth s = 1 ∨ depth s = 2 ∨ depth s = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simp only [junk, hz, id_eq]
  · simp only [junk, hz, id_eq]
  · simp only [touched, hz] at hfresh
    simpa only [junk, hz] using GenericQuarterSupport.ideal_commutes_junk aenv dim env
      cfg.ancBase cfg.dataOff r hd.quantum hd.distinct hd.bounded
      (HCompilation.ancilla cfg env aenv site 0) (HCompilation.record cfg st env aenv 0)
      (HCompilation.record cfg st env aenv 1) (HCompilation.record cfg st env aenv 2) hfresh ρ
  · cases hn : s.neg with
    | false =>
      simp only [touched, hz, hn, Bool.false_eq_true, ite_false] at hfresh
      simpa only [junk, hz, hn, Bool.false_eq_true, ite_false] using
        GenericTSupport.ideal_commutes_positive aenv dim env cfg.ancBase cfg.dataOff r
          hd.quantum hd.distinct hd.bounded (HCompilation.ancilla cfg env aenv site 0)
          (HCompilation.record cfg st env aenv 0) (HCompilation.record cfg st env aenv 1)
            (HCompilation.record cfg st env aenv 2)
          (HCompilation.ancilla cfg env aenv site 1) (HCompilation.record cfg st env aenv 3)
          (HCompilation.record cfg st env aenv 4) (HCompilation.record cfg st env aenv 5) hfresh ρ
    | true =>
      simp only [touched, hz, hn, ite_true] at hfresh
      simpa only [junk, hz, hn, ite_true] using
        GenericTSupport.ideal_commutes_negative aenv dim env cfg.ancBase cfg.dataOff r
          hd.quantum hd.distinct hd.bounded (HCompilation.ancilla cfg env aenv site 0)
          (HCompilation.record cfg st env aenv 0) (HCompilation.record cfg st env aenv 1)
            (HCompilation.record cfg st env aenv 2)
          (HCompilation.ancilla cfg env aenv site 1) (HCompilation.record cfg st env aenv 3)
          (HCompilation.record cfg st env aenv 4) (HCompilation.record cfg st env aenv 5)
            (HCompilation.ancilla cfg env aenv site 2)
          (HCompilation.record cfg st env aenv 6) (HCompilation.record cfg st env aenv 7)
            (HCompilation.record cfg st env aenv 8) hfresh ρ

theorem preserves_clean (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (hc : closedE r.exp = true)
    (he : depth r ≤ 3) (hd : DataValid cfg env aenv dim r)
    (hr : ResourcesReady cfg st env aenv site dim r) (V : List Nat)
    (hv : ∀ w ∈ V, w < dim)
    (hfresh : ∀ w ∈ V, w ∉ touched cfg st env aenv site r)
    (haxis : ∀ w ∈ V, w ∉ dataWires cfg env aenv r)
    (ρ : DensityMat dim) (hρ : CleanOn dim (clean cfg st env aenv r) ρ)
    (hV : CleanOn dim V ρ) :
    CleanOn dim V (c_eval (command cfg st env aenv site dim r) ρ) := by
  have hcert := certificate cfg st env aenv site dim r hc he hd hr
  have hi := GenericQuarterSupport.ideal_preserves_clean aenv dim env cfg.ancBase cfg.dataOff
    r hd.quantum hd.distinct hd.bounded V haxis ρ hV
  rw [GenericQuarterSupport.exact_channel hcert ρ hρ]
  have hz : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 ∨ depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simpa only [junk, hz, id_eq] using hi
  · simpa only [junk, hz, id_eq] using hi
  · simp only [ResourcesReady, hz] at hr
    simp only [touched, hz] at hfresh
    simp only [junk, hz]
    apply QuarterRotEncapsulation.qrJunk_keeps_clean hr.1.r0_lt _ _ hi
    intro w hw
    exact ⟨hv w hw, by simpa only [List.mem_cons, List.mem_singleton, not_or,
      List.not_mem_nil, not_false_eq_true, and_true] using hfresh w hw⟩
  · cases hn : r.neg with
    | false =>
      simp only [ResourcesReady, hz, hn, Bool.false_eq_true, ite_false] at hr
      simp only [touched, hz, hn, Bool.false_eq_true, ite_false] at hfresh
      simp only [junk, hz, hn, Bool.false_eq_true, ite_false]
      apply TResourceComposition.positive_preserves_clean hr.1.r0_lt hr.2.1.r0_lt hv _ _ hi
      · intro w hw
        exact fun hm ↦ hfresh w hw (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto)
      · intro w hw
        exact fun hm ↦ hfresh w hw (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto)
    | true =>
      simp only [ResourcesReady, hz, hn, ite_true] at hr
      simp only [touched, hz, hn, ite_true] at hfresh
      simp only [junk, hz, hn, ite_true]
      apply TResourceComposition.negative_preserves_clean hr.1.r0_lt hr.2.1.r0_lt
        hr.2.2.2.1.r0_lt hv _ _ _ hi
      all_goals
        intro w hw
        exact fun hm ↦ hfresh w hw
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto)

#verify_clean FormalRV.QParamSpecPPM.PrimitiveRotation.ideal_commutes
#verify_clean FormalRV.QParamSpecPPM.PrimitiveRotation.preserves_clean

end FormalRV.QParamSpecPPM.PrimitiveRotation
