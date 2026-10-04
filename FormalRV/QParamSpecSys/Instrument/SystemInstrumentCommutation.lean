import FormalRV.QParamSpecSys.Instrument.SystemInstrumentOutcomes
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTransport
import FormalRV.Compile.System.Physical.SystemReadoutRetirement

/-! Local instrument commutation, retaining complete outcome states. Independent measurements
may permute branch enumeration; distinct classical destinations and commuting observables are
both required. Channel/measurement swaps preserve the original branch order exactly. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentCommutation

set_option autoImplicit false

open Matrix FormalRV.QParamPPM.Instrument FormalRV.PauliRotation FormalRV.Compile
open SystemInstrumentQuantum SystemInstrumentTransport SystemInstrumentOutcomes
open FormalRV.QEC.Semantics.Instr

theorem channels {α : Type*} (F G : α → α) (commutes : Function.Commute F G) :
    SystemInstrumentOutcomes.Commutes (channel F) (channel G) := by
  intro state
  simp only [follow, collect, channel, unordered, List.append_nil]
  rw [(commutes state.quantum).symm]

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem channel_measure (F : Matrix d d ℂ → Matrix d d ℂ) (P : Matrix d d ℂ)
    (reg : FormalRV.QParamPPM.CReg) (index : Nat)
    (commutes : ∀ b ρ, SystemReadoutRetirement.branch P b (F ρ) =
      F (SystemReadoutRetirement.branch P b ρ)) (state : DensityState d) :
    follow (channel F state) (SystemInstrumentQuantum.measure P reg index) =
      follow (SystemInstrumentQuantum.measure P reg index state) (channel F) := by
  have h := fun b ↦ commutes b state.quantum
  dsimp only [SystemReadoutRetirement.branch] at h
  simp only [follow, collect, channel, SystemInstrumentQuantum.measure, List.map_cons,
    List.map_nil, measuredState, State.write, List.append_nil, List.cons_append, List.nil_append, h]

theorem projector_commute (P Q : Matrix d d ℂ) (commutes : Commute P Q) (a b : Bool) :
    Commute (projHalf P a) (projHalf Q b) := by
  have hp : Commute (projHalf P a) Q := by
    rw [projHalf_norm P a]
    exact ((Commute.one_left Q).smul_left _).add_left (commutes.smul_left _)
  rw [projHalf_norm Q b]
  exact ((Commute.one_right _).smul_right _).add_right (hp.smul_right _)

theorem branches_commute (P Q : Matrix d d ℂ) (commutes : Commute P Q) (a b : Bool)
    (ρ : Matrix d d ℂ) :
    SystemReadoutRetirement.branch Q b (SystemReadoutRetirement.branch P a ρ) =
      SystemReadoutRetirement.branch P a (SystemReadoutRetirement.branch Q b ρ) := by
  have h := (projector_commute P Q commutes a b).eq
  unfold SystemReadoutRetirement.branch
  calc
    _ = (projHalf Q b * projHalf P a) * ρ * (projHalf P a * projHalf Q b) := by
      simp only [Matrix.mul_assoc]
    _ = (projHalf P a * projHalf Q b) * ρ * (projHalf Q b * projHalf P a) := by rw [h]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem writes_commute {α : Type*} (state : State α) (r s : FormalRV.QParamPPM.CReg)
    (i j : Nat) (apart : (r, i) ≠ (s, j)) (a b : Bool) :
    (state.write r i a).write s j b = (state.write s j b).write r i a := by
  unfold State.write
  congr 1
  funext reg index
  have hab : ¬ (r = s ∧ i = j) := fun h ↦ apart (Prod.ext h.1 h.2)
  have hba : ¬ (s = r ∧ j = i) := fun h ↦ apart (Prod.ext h.1.symm h.2.symm)
  by_cases ha : reg = r ∧ index = i <;> by_cases hb : reg = s ∧ index = j
  · exact (apart (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2))).elim
  all_goals simp [ha, hb, hab, hba]

theorem measured_swap (P Q : Matrix d d ℂ) (commutes : Commute P Q)
    (r s : FormalRV.QParamPPM.CReg) (i j : Nat) (apart : (r, i) ≠ (s, j))
    (state : DensityState d) (a b : Bool) :
    measuredState (measuredState state r i a (SystemReadoutRetirement.branch P a state.quantum))
      s j b (SystemReadoutRetirement.branch Q b
        (SystemReadoutRetirement.branch P a state.quantum)) =
    measuredState (measuredState state s j b (SystemReadoutRetirement.branch Q b state.quantum))
      r i a (SystemReadoutRetirement.branch P a
        (SystemReadoutRetirement.branch Q b state.quantum)) := by
  have records := congrArg State.records (writes_commute state r s i j apart a b)
  dsimp only [measuredState]
  congr 1
  · exact branches_commute P Q commutes a b state.quantum

theorem measurements (P Q : Matrix d d ℂ) (commutes : Commute P Q)
    (r s : FormalRV.QParamPPM.CReg) (i j : Nat) (apart : (r, i) ≠ (s, j)) :
    SystemInstrumentOutcomes.Commutes (SystemInstrumentQuantum.measure P r i)
      (SystemInstrumentQuantum.measure Q s j) := by
  intro state
  simp only [follow, collect, SystemInstrumentQuantum.measure, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append]
  apply (unordered_ok_iff _ _).mpr
  let first := fun a b ↦ measuredState
    (measuredState state r i a (SystemReadoutRetirement.branch P a state.quantum)) s j b
    (SystemReadoutRetirement.branch Q b (SystemReadoutRetirement.branch P a state.quantum))
  let second := fun b a ↦ measuredState
    (measuredState state s j b (SystemReadoutRetirement.branch Q b state.quantum)) r i a
    (SystemReadoutRetirement.branch P a (SystemReadoutRetirement.branch Q b state.quantum))
  change [first false false, first false true, first true false, first true true].Perm
    [second false false, second false true, second true false, second true true]
  have swap : first = fun a b ↦ second b a :=
    funext fun a ↦ funext fun b ↦ measured_swap P Q commutes r s i j apart state a b
  rw [swap]
  exact List.Perm.cons _ (List.Perm.swap _ _ _)

#verify_clean channels
#verify_clean channel_measure
#verify_clean projector_commute
#verify_clean branches_commute
#verify_clean writes_commute
#verify_clean measured_swap
#verify_clean measurements

end FormalRV.QParamSpecSys.SystemInstrumentCommutation
