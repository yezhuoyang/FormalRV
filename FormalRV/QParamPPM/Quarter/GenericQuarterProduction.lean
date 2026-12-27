import FormalRV.QParamPPM.Pauli.PauliMeasurementSupport
import FormalRV.QParamPPM.Quarter.GenericQuarterPhysical

/-!
# The arbitrary-axis production quarter gadget

The generic branch proof is instantiated with the actual measured-P commands. The syndrome
wire is shown clean between its two uses, and both outcome-controlled frames remain present.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericQuarterProduction

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.PauliRotation
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliProductResources
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamSpecPPM.Junk

structure Resources (dim A M rr r0 r1 : Nat) : Prop where
  a_lt : A < dim
  m_lt : M < dim
  rr_lt : rr < dim
  r0_lt : r0 < dim
  r1_lt : r1 < dim
  am : A ≠ M
  arr : A ≠ rr
  ar0 : A ≠ r0
  ar1 : A ≠ r1
  mrr : M ≠ rr
  mr0 : M ≠ r0
  mr1 : M ≠ r1
  rr0 : rr ≠ r0
  rr1 : rr ≠ r1
  r01 : r0 ≠ r1

noncomputable def quarterCommand (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (F : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.useq (mzIntoComC dim A rr) (prepYComC dim A))
    (Com.useq (measurementCom dim M r0 (P ++ [⟨A, .z⟩]))
      (Com.useq (measurementCom dim M r1 [⟨A, .x⟩])
        (Com.useq (Com.meas r0 F Com.cskip) (Com.meas r1 F Com.cskip))))

theorem frame_condition (dim r : Nat) (P : PauliProduct) (F : BaseCom dim)
    (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ) (ρ : DensityMat dim) :
    c_eval (Com.meas r F Com.cskip) ρ = corrected (paulis dim P) r ρ := by
  simp only [c_eval_meas, hF, c_eval_skip, corrected, conjBy,
    BaseUCom.proj_conjTranspose]

theorem quarterCommand_reduced (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (hr : Resources dim A M rr r0 r1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hA : A ∉ P.map PFactor.qubit) (hM : M ∉ P.map PFactor.qubit)
    (h0 : r0 ∉ P.map PFactor.qubit) (h1 : r1 ∉ P.map PFactor.qubit)
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρM : SuppAt dim M false ρ) :
    c_eval (quarterCommand dim A M rr r0 r1 P F) ρ =
      quarterReduced (paulis dim P) A rr r0 r1 ρ := by
  let τ := c_eval (prepYComC dim A) (c_eval (mzIntoComC dim A rr) ρ)
  have hτ : SuppAt dim M false τ :=
    suppAt_c_eval_of_fresh hr.m_lt _ (prepY_fresh (Ne.symm hr.am))
      (suppAt_c_eval_of_fresh hr.m_lt _ (mzInto_fresh (Ne.symm hr.am) hr.mrr) hρM)
  have hJd : ((P ++ [(⟨A, .z⟩ : PFactor)]).map PFactor.qubit).Nodup := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using! hd.append
      (List.nodup_singleton A) (by simpa using! hA)
  have hJv : ∀ f ∈ P ++ [⟨A, PKind.z⟩], f.qubit < dim := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hv f hf
    · obtain rfl := List.mem_singleton.mp hf
      exact hr.a_lt
  have hJM : M ∉ (P ++ [(⟨A, PKind.z⟩ : PFactor)]).map PFactor.qubit := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton, not_or]
    exact ⟨hM, Ne.symm hr.am⟩
  have hJ0 : r0 ∉ (P ++ [(⟨A, PKind.z⟩ : PFactor)]).map PFactor.qubit := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton, not_or]
    exact ⟨h0, Ne.symm hr.ar0⟩
  have hafterM : SuppAt dim M false
      (c_eval (measurementCom dim M r0 (P ++ [⟨A, .z⟩])) τ) :=
    measurement_preserves_resource dim M r0 M _ hr.m_lt hJd hJv hJM hJ0
      (Ne.symm hr.mr0) hJM (Ne.symm hr.mr0) τ hτ false hτ
  have hj := measurement_channel_clean dim M r0 (P ++ [⟨A, .z⟩]) hr.m_lt
    hJd hJv hJM hJ0 (Ne.symm hr.mr0) τ hτ
  have hXd : (([⟨A, .x⟩] : PauliProduct).map PFactor.qubit).Nodup := by simp
  have hXv : ∀ f ∈ ([⟨A, .x⟩] : PauliProduct), f.qubit < dim := by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact hr.a_lt
  have hXM : M ∉ ([⟨A, .x⟩] : PauliProduct).map PFactor.qubit := by
    simpa only [List.map_cons, List.map_nil, List.mem_singleton] using! Ne.symm hr.am
  have hXr : r1 ∉ ([⟨A, .x⟩] : PauliProduct).map PFactor.qubit := by
    simpa only [List.map_cons, List.map_nil, List.mem_singleton] using! Ne.symm hr.ar1
  have hx : ∀ σ : DensityMat dim, SuppAt dim M false σ →
      c_eval (measurementCom dim M r1 [⟨A, .x⟩]) σ =
        conjBy (pad_u dim r1 σx) (conjBy (halfProj dim (signOf true)
          (paulis dim [⟨A, .x⟩])) σ) +
        conjBy (halfProj dim (signOf false) (paulis dim [⟨A, .x⟩])) σ := by
    intro σ hσ
    exact measurement_channel_clean dim M r1 [⟨A, .x⟩] hr.m_lt hXd hXv hXM hXr
      (Ne.symm hr.mr1) σ hσ
  simp only [quarterCommand, c_eval_useq, frame_condition dim r0 P F hF,
    frame_condition dim r1 P F hF]
  rw [hx _ hafterM, hj]
  simp only [paulis_append_za, paulis_x, quarterReduced, recorded, jointProj, projX, τ]

/-- The actual production command has the exact generic quarter channel on its explicit clean pool. -/
theorem quarterCommand_channel (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (hr : Resources dim A M rr r0 r1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hA : A ∉ P.map PFactor.qubit) (hM : M ∉ P.map PFactor.qubit)
    (hrr : rr ∉ P.map PFactor.qubit) (h0 : r0 ∉ P.map PFactor.qubit)
    (h1 : r1 ∉ P.map PFactor.qubit)
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρ : CleanOn dim [M, rr, r0, r1] ρ) :
    c_eval (quarterCommand dim A M rr r0 r1 P F) ρ =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (Real.pi / 4) (paulis dim P)) ρ) := by
  rw [quarterCommand_reduced dim A M rr r0 r1 P hr hd hv hA hM h0 h1 F hF ρ
    (hρ M (by simp))]
  exact quarterReduced_eq_junk hr.a_lt hr.rr_lt hr.r0_lt hr.r1_lt
    hr.arr hr.ar0 hr.ar1 hr.rr0 hr.rr1 hr.r01 (paulis dim P) (paulis_squared dim P hd hv)
    (fun N ↦ paulis_comm_resource dim A P hA N)
    (fun N ↦ paulis_comm_resource dim rr P hrr N)
    (fun N ↦ paulis_comm_resource dim r0 P h0 N)
    (fun N ↦ paulis_comm_resource dim r1 P h1 N)
    ρ (hρ rr (by simp)) (hρ r0 (by simp)) (hρ r1 (by simp))

#verify_clean FormalRV.QParamPPM.GenericQuarterProduction.quarterCommand_reduced
#verify_clean FormalRV.QParamPPM.GenericQuarterProduction.quarterCommand_channel

end FormalRV.QParamPPM.GenericQuarterProduction
