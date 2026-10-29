import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareAnfReadoutRelease
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubActionConsume

/-!
# Measured subtraction, then live-tree readout correction and release

This module composes the measured subtraction with the live-tree readout correction and release. The
subtraction is consumed through its canonical row (`subtraction_row_transport`); old records are transported
only as a marginal, and the explicit cleanup mixture `cleanup` is forgotten at its boundary
(`cleanup_avoids`, `branch_zero`, `bandOverW_id`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareAnfSubCleanup

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParam.Ex1W (bandOverW bandOverW_succ bandOverW_off)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Basis (mix)
open HoareLoop1Lowering (mxBase mxCommand ventCommand relBase releaseCommand)
open HoareLoop1AdderContract (recordBase)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareAddNoCarryLabels (addAct)
open HoareAnfReadoutRelease (cleared)
open PPRelease (wsum relW)
open LookupPP (relAct)
open ResourceProof (gDefs)

noncomputable def cleanup (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    BaseCom (v "dim") :=
  .useq (.useq (mxCommand v j) (ventCommand v j aenv)) (releaseCommand v j)

theorem bandOverW_id (f : Nat → Bool) (wire : Nat → Nat) (n m : Nat)
    (h : ∀ k < n, f (wire k) = m.testBit k) : bandOverW f wire n m = f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bandOverW_succ, ih (fun k hk ↦ h k (by omega))]
    funext q
    by_cases he : q = wire n
    · subst q
      simp [h n (by omega)]
    · simp [he]

theorem branch_zero (v : String → Nat) (j : Nat) (f : Nat → Bool)
    (hsep : v "dlogBase" + 3 * v "D" ≤ mxBase v j)
    (hr : ∀ k < v "D", f (mxBase v j + k) = false) :
    HoareXReadoutInstrument.branch (v "dlogBase") 3 (mxBase v j) (v "D") 0 f =
      cleared v f := by
  apply bandOverW_id
  intro k hk
  rw [bandOverW_off _ _ _ _ _ (fun i hi ↦ by omega), hr k hk, Nat.zero_testBit]

section Geometry
variable (v : String → Nat) (j : Nat) (aenv : ArrEnv)
  (hD : 2 ≤ v "D")
  (hd : v "dlogBase" + 3 * v "D" ≤ v "addrBase")
  (ha : v "addrBase" + v "w1" ≤ v "ppBase")
  (hp : v "ppBase" + 2 ^ v "w1" ≤ recordBase v j)
  (hfit : relBase v j + wsum (relW (v "w1")) (v "w1") ≤ v "dim")

include hd ha hp

theorem cleanup_avoids (q : Nat) (hq : recordBase v j ≤ q) (hend : q < mxBase v j) :
    ComAvoids q (cleanup v j aenv) := by
  have hpb : v "ppBase" ≤ recordBase v j := Nat.le_trans (Nat.le_add_right _ _) hp
  have hmx : mxBase v j ≤ relBase v j := by unfold mxBase relBase; omega
  refine .useq (.useq (HoareLoop1Coherent.mx_avoids v j q ?_ ?_)
    (HoareLoop1Coherent.vent_avoids v j aenv q ?_ ?_))
    (HoareLoop1Coherent.release_avoids v j q ?_ ?_ ?_)
  all_goals intro k hk; omega

include hD hfit


theorem subtraction_row_transport (F : Nat) (c : Ctx)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "dlogBase")
      (v "D" - 1) (recordBase v j))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hc : ∀ x ∈ S, ∀ k < v "D", f x (v "dlogBase" + (3 * k + 2)) = false)
    (hr : ∀ x ∈ S, ∀ k < v "D" - 1, f x (recordBase v j + k) = false)
    (C : BaseCom (v "dim"))
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") C))
    (rs : List Nat) (hcover : ∀ q, recordBase v j ≤ q → q < mxBase v j → q ∈ rs) :
    forgetRest (v "dim") rs
      (c_eval (.useq C (cleanup v j aenv)) (superOf (v "dim") S a f)) =
    forgetRest (v "dim") rs (c_eval (cleanup v j aenv)
      (superOf (v "dim") S a (fun x ↦ addAct (v "dlogBase") (v "D" - 2) (f x)))) := by
  let before := recs (recordBase v j) (v "D" - 1)
  have hpb : v "ppBase" ≤ recordBase v j := Nat.le_trans (Nat.le_add_right _ _) hp
  have hmx : mxBase v j ≤ relBase v j := by unfold mxBase relBase; omega
  have hm q (hq : q ∈ before) : recordBase v j ≤ q ∧ q < mxBase v j := by
    obtain ⟨k, hk, rfl⟩ := (mem_recs _ _ _).mp hq
    unfold mxBase
    constructor <;> omega
  have hs := HoareModAddSubActionConsume.row_on_action F c (v "dim") (v "dlogBase")
    (v "D" - 1) (recordBase v j) hv ⟨by omega, by omega, by unfold mxBase at hmx; omega⟩
    S a f (fun x hx k hk ↦ hc x hx k (by omega)) hr before (by
      intro q hlo hhi
      exact (mem_recs _ _ _).mpr ⟨q - recordBase v j, by omega, by omega⟩) C row
  have hav := fun q hq ↦ cleanup_avoids v j aenv hd ha hp q (hm q hq).1 (hm q hq).2
  have absorb := forgetRest_absorb_subset (v "dim") before rs
    (fun q hq ↦ hcover q (hm q hq).1 (hm q hq).2) (fun q hq ↦ by
      have := (hm q hq).2
      omega)
  have comm := c_eval_forgetRest_comm before hav
  rw [show v "D" - 1 - 1 = v "D" - 2 by omega] at hs
  rw [c_eval_useq, ← absorb, ← comm, hs, comm, absorb]

end Geometry

#verify_clean bandOverW_id
#verify_clean branch_zero
#verify_clean cleanup_avoids
#verify_clean subtraction_row_transport

end FormalRV.Audit.Gidney2025.HoareAnfSubCleanup
