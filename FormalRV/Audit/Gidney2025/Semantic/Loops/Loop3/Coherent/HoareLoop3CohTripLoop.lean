import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohTripRound

/-!
# Outer loop of the coherent gLoop3 row in closed form

This module gives the coherent `gLoop3` row's outer loop in closed form. The init chain's family is trip 0's
family with no record (`start_inv`); each trip (its steps, swap and readout, from their parsed rows) moves
trip `u`'s family to trip `u + 1`'s (`trip_stage`). After the loop the branch invariant holds on every record
the trips wrote, with the closed-form amplitudes `tripAmp` and labels `tripLab` (`trips_stage`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3A2InnerInvariant (accumulator)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareUnloop3Coherent (oldN)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

/-! ### The lowered loops as folds -/

/-- The first `k` steps of trip `u`. -/
noncomputable def stepsCmd (v : String → Nat) (aenv : ArrEnv) (u k : Nat) : BaseCom (v "dim") :=
  (List.range k).foldl
    (fun C k' ↦ .useq C (HoareLoop3A2Lowering.command (HoareLoop3Layout.values v (u + 2) k') aenv))
    .cskip

theorem stepsCmd_succ (v : String → Nat) (aenv : ArrEnv) (u k : Nat) :
    stepsCmd v aenv u (k + 1) =
      .useq (stepsCmd v aenv u k) (HoareLoop3A2Lowering.command (stepV v u k) aenv) := by
  simp [stepsCmd, List.range_succ, List.foldl_append]

theorem inner_eq (v : String → Nat) (aenv : ArrEnv) (u : Nat) :
    HoareLoop3A2InnerInvariant.command v (u + 2) aenv = stepsCmd v aenv u (v "W3b") := rfl

/-- The first `u` trips. -/
noncomputable def tripsCmd (v : String → Nat) (aenv : ArrEnv) (u : Nat) : BaseCom (v "dim") :=
  (List.range u).foldl
    (fun C u' ↦ .useq C (HoareLoop3A2OuterInvariant.iterationCommand v (u' + 2) aenv)) .cskip

theorem tripsCmd_succ (v : String → Nat) (aenv : ArrEnv) (u : Nat) :
    tripsCmd v aenv (u + 1) =
      .useq (tripsCmd v aenv u) (HoareLoop3A2OuterInvariant.iterationCommand v (u + 2) aenv) := by
  simp [tripsCmd, List.range_succ, List.foldl_append]

theorem outer_eq (v : String → Nat) (aenv : ArrEnv) :
    HoareLoop3A2OuterInvariant.command v aenv = tripsCmd v aenv (v "W3a" - 2) := rfl

/-- The bands forgotten after `k` steps of trip `u`, from `B0`. -/
def stepBands (v : String → Nat) (u : Nat) (B0 : List Nat) : Nat → List Nat
  | 0 => B0
  | k + 1 => HoareLoop3StepCells.band (stepV v u k) ++ stepBands v u B0 k

/-- The bands forgotten before trip `u`. -/
def tripBands (v : String → Nat) : Nat → List Nat
  | 0 => lkRecs v ++ []
  | u + 1 => stepBands v u (tripBands v u) (v "W3b")

#verify_clean stepsCmd_succ
#verify_clean inner_eq
#verify_clean tripsCmd_succ
#verify_clean outer_eq

/-! ### Trip by trip -/

section loop
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- The first `k` steps of trip `u`. -/
theorem steps_stage (u : Nat) (hu : u < v "W3a" - 2) (B0 : List Nat) (hB0 : BandOK v u 0 B0)
    (a : Idx → ℂ) (rho : DensityMat (v "dim"))
    (I : BrInv (recW v u 0) B0 (S0 v) (tripAmp T v (recW v u 0).length a) (tripLab T v u 0) rho) :
    ∀ k ≤ v "W3b",
      BrInv (recW v u k) (stepBands v u B0 k) (S0 v) (tripAmp T v (recW v u k).length a)
          (tripLab T v u k) (c_eval (stepsCmd v aenv u k) rho) ∧
        BandOK v u k (stepBands v u B0 k) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨I, hB0⟩
  | succ k ih =>
    intro hk
    obtain ⟨Ik, hBk⟩ := ih (by omega)
    rw [stepsCmd_succ]
    exact ⟨step_stage F c v hv h aenv ht T hT hold u k hu (by omega) _ hBk a _ Ik,
      band_next v h u k hu (by omega) _ hBk⟩

/-- Trip `u`: its steps, swap and readout. -/
theorem trip_stage (u : Nat) (hu : u < v "W3a" - 2) (B0 : List Nat) (hB0 : BandOK v u 0 B0)
    (a : Idx → ℂ) (rho : DensityMat (v "dim"))
    (I : BrInv (recW v u 0) B0 (S0 v) (tripAmp T v (recW v u 0).length a) (tripLab T v u 0) rho) :
    BrInv (recW v (u + 1) 0) (stepBands v u B0 (v "W3b")) (S0 v)
        (tripAmp T v (recW v (u + 1) 0).length a) (tripLab T v (u + 1) 0)
        (c_eval (HoareLoop3A2OuterInvariant.iterationCommand v (u + 2) aenv) rho) ∧
      BandOK v (u + 1) 0 (stepBands v u B0 (v "W3b")) := by
  obtain ⟨I1, hB1⟩ := steps_stage F c v hv h aenv ht T hT hold u hu B0 hB0 a rho I (v "W3b") le_rfl
  exact round_stage F c v hv h aenv ht T hT hold u hu _ hB1 a _ I1

/-- The first `u` trips. -/
theorem trips_stage (a : Idx → ℂ) (rho : DensityMat (v "dim"))
    (I : BrInv (recW v 0 0) (tripBands v 0) (S0 v) (tripAmp T v (recW v 0 0).length a)
      (tripLab T v 0 0) rho) (hB : BandOK v 0 0 (tripBands v 0)) :
    ∀ u ≤ v "W3a" - 2,
      BrInv (recW v u 0) (tripBands v u) (S0 v) (tripAmp T v (recW v u 0).length a)
          (tripLab T v u 0) (c_eval (tripsCmd v aenv u) rho) ∧
        BandOK v u 0 (tripBands v u) := by
  intro u
  induction u with
  | zero => intro _; exact ⟨I, hB⟩
  | succ u ih =>
    intro hu
    obtain ⟨Iu, hBu⟩ := ih (by omega)
    rw [tripsCmd_succ]
    exact trip_stage F c v hv h aenv ht T hT hold u (by omega) _ hBu a _ Iu

/-- The init chain's labels are trip 0's labels with no record. -/
theorem start_labels (M z d q : Nat) (hq : q < v "dim") :
    tripLab T v 0 0 M (z, d) q = labR v (oldN T (v "w3") (v "i") d 0) z d q := by
  obtain ⟨hmod, -⟩ := modulus_eq F c v hv h aenv ht T hT hold
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hs := h.local_before_persistent
  have hloc : v "cb" ≤ HoareLoop3Layout.localEnd v := by
    unfold HoareLoop3Layout.localEnd; omega
  have hres : residue T v 0 d = oldN T (v "w3") (v "i") d 0 := by
    unfold residue oldN; rw [hmod]
  have hnil : recW v 0 0 = [] := by simp [recW, tripsW, slotsW]
  unfold tripLab labAt
  rw [hnil]
  change writeBits (rail1W v) (accumulator T v 2 0 d (residue T v 0 d))
    (labR v (residue T v 0 d) z d) q = _
  rw [HoareLoop3A2InnerInvariant.accumulator_zero, hres, rail1W,
    HoareConstAddCoherent.writeBits_ite3]
  split_ifs with h1
  · rw [Nat.zero_testBit]
    unfold labR
    rw [HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), lab0_ite]
    split_ifs <;> first | rfl | omega
  · rfl

/-- The init chain's family is trip 0's family. -/
theorem start_inv (a : Idx → ℂ) (rho : DensityMat (v "dim"))
    (I : BrInv [] (lkRecs v ++ []) (S0 v) (fun _ ↦ a)
      (fun _ p ↦ labR v (oldN T (v "w3") (v "i") p.2 0) p.1 p.2) rho) :
    BrInv (recW v 0 0) (tripBands v 0) (S0 v) (tripAmp T v (recW v 0 0).length a)
        (tripLab T v 0 0) rho ∧ BandOK v 0 0 (tripBands v 0) := by
  have hnil : recW v 0 0 = [] := by simp [recW, tripsW, slotsW]
  refine ⟨?_, ?_⟩
  · rw [hnil]
    refine brInv_congr I (fun w hw ↦ absurd hw List.not_mem_nil) (fun m _ x _ ↦ ?_)
      (fun m _ x _ q hq ↦ (start_labels F c v hv h aenv ht T hT hold m x.1 x.2 q hq).symm)
    simp [tripAmp, ampAt, phaseAt]
  · intro w hw
    simp only [tripBands, List.append_nil, lkRecs, mem_recs] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    have hrec : HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v) =
        2 ^ (2 * v "w3") - 2 * v "w3" - 1 := rfl
    rw [hrec] at hk
    refine ⟨by omega, ?_, by rw [hnil]; exact List.not_mem_nil⟩
    unfold HoareLoop3Layout.stepBase HoareLoop3Layout.firstSize
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    omega

end loop

#verify_clean steps_stage
#verify_clean trip_stage
#verify_clean trips_stage
#verify_clean start_labels
#verify_clean start_inv

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
