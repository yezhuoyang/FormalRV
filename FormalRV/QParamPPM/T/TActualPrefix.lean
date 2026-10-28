import FormalRV.QParamPPM.Quarter.GenericQuarterProduction
import FormalRV.QParamPPM.T.TPreparation

/-!
# The emitted T injection prefix

Both recorded Pauli measurements are the production commands, including their reused syndrome
wire. The final outcome-controlled data frame is applied here. Fresh wires remain clean at
the boundary where the conditional quarter gadget begins.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.TActualPrefix

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.PauliRotation
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliProductResources
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.GenericQuarterProduction FormalRV.QParamPPM.TPreparation

noncomputable def prefixCom (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (F : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.useq (mzIntoComC dim A rr) (prepTCom dim A))
    (Com.useq (measurementCom dim M r0 (P ++ [⟨A, .z⟩]))
      (Com.useq (measurementCom dim M r1 [⟨A, .x⟩]) (Com.meas r1 F Com.cskip)))

theorem prepT_fresh {dim A w : Nat} (hwA : w ≠ A) : ComFresh w (prepTCom dim A) := by
  simp only [prepTCom, ComFresh, BaseUCom.H, BaseUCom.Rz, BaseUCom.is_fresh]
  exact ⟨hwA, hwA, hwA, hwA⟩

private theorem joint_distinct (P : PauliProduct) (A : Nat)
    (hd : (P.map PFactor.qubit).Nodup) (hA : A ∉ P.map PFactor.qubit) :
    ((P ++ [(⟨A, .z⟩ : PFactor)]).map PFactor.qubit).Nodup := by
  simpa only [List.map_append, List.map_cons, List.map_nil] using
    hd.append (List.nodup_singleton A) (by simpa using hA)

private theorem joint_valid (dim A : Nat) (P : PauliProduct) (hA : A < dim)
    (hv : ∀ f ∈ P, f.qubit < dim) :
    ∀ f ∈ P ++ [⟨A, PKind.z⟩], f.qubit < dim := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hv f hf
  · obtain rfl := List.mem_singleton.mp hf
    exact hA

private theorem joint_fresh (P : PauliProduct) (A w : Nat)
    (hw : w ∉ P.map PFactor.qubit) (hwA : w ≠ A) :
    w ∉ (P ++ [(⟨A, PKind.z⟩ : PFactor)]).map PFactor.qubit := by
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton, not_or]
  exact ⟨hw, hwA⟩

private theorem x_valid (dim A : Nat) (hA : A < dim) :
    ∀ f ∈ ([⟨A, .x⟩] : PauliProduct), f.qubit < dim := by
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact hA

private theorem x_fresh (A w : Nat) (hwA : w ≠ A) :
    w ∉ ([⟨A, .x⟩] : PauliProduct).map PFactor.qubit := by
  simpa only [List.map_cons, List.map_nil, List.mem_singleton] using hwA

theorem corrected_preserves_clean {dim r w : Nat} (D : Square dim)
    (hD : CommutesAt D w) (hrw : r ≠ w) {ρ : DensityMat dim}
    (hρ : SuppAt dim w false ρ) : SuppAt dim w false (corrected D r ρ) := by
  have hp (b : Bool) : SuppAt dim w false (conjBy (BaseUCom.proj r dim b) ρ) := by
    simpa only [conjBy, BaseUCom.proj_conjTranspose] using suppAt_proj_other hrw b hρ
  unfold corrected
  exact suppAt_add (suppAt_conjBy D (hD.proj false) (hp true)) (hp false)

/-- The exact actual prefix channel, on any density with a clean reusable syndrome wire. -/
theorem prefix_channel (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (hr : Resources dim A M rr r0 r1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hA : A ∉ P.map PFactor.qubit) (hM : M ∉ P.map PFactor.qubit)
    (h0 : r0 ∉ P.map PFactor.qubit) (h1 : r1 ∉ P.map PFactor.qubit)
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρM : SuppAt dim M false ρ) :
    c_eval (prefixCom dim A M rr r0 r1 P F) ρ =
      corrected (paulis dim P) r1
        (recorded r1 (projX dim A) (recorded r0 (jointProj (paulis dim P) A)
          (c_eval (prepTCom dim A) (c_eval (mzIntoComC dim A rr) ρ)))) := by
  let τ := c_eval (prepTCom dim A) (c_eval (mzIntoComC dim A rr) ρ)
  have hτ : SuppAt dim M false τ :=
    suppAt_c_eval_of_fresh hr.m_lt _ (prepT_fresh (Ne.symm hr.am))
      (suppAt_c_eval_of_fresh hr.m_lt _ (mzInto_fresh (Ne.symm hr.am) hr.mrr) hρM)
  have hJd := joint_distinct P A hd hA
  have hJv := joint_valid dim A P hr.a_lt hv
  have hJM := joint_fresh P A M hM (Ne.symm hr.am)
  have hJ0 := joint_fresh P A r0 h0 (Ne.symm hr.ar0)
  have hafterM : SuppAt dim M false
      (c_eval (measurementCom dim M r0 (P ++ [⟨A, .z⟩])) τ) :=
    measurement_preserves_resource dim M r0 M _ hr.m_lt hJd hJv hJM hJ0
      (Ne.symm hr.mr0) hJM (Ne.symm hr.mr0) τ hτ false hτ
  have hj := measurement_channel_clean dim M r0 (P ++ [⟨A, .z⟩]) hr.m_lt
    hJd hJv hJM hJ0 (Ne.symm hr.mr0) τ hτ
  have hx := measurement_channel_clean dim M r1 [⟨A, .x⟩] hr.m_lt (by simp)
    (x_valid dim A hr.a_lt) (x_fresh A M (Ne.symm hr.am))
    (x_fresh A r1 (Ne.symm hr.ar1)) (Ne.symm hr.mr1) _ hafterM
  simp only [prefixCom, c_eval_useq_rw, frame_condition dim r1 P F hF]
  rw [hx, hj]
  simp only [paulis_append_za, paulis_x, recorded, jointProj, projX, τ]

/-- Every untouched wire stays clean, including the syndrome wire reused by both measurements. -/
theorem prefix_preserves_clean (dim A M rr r0 r1 w : Nat) (P : PauliProduct)
    (hr : Resources dim A M rr r0 r1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hA : A ∉ P.map PFactor.qubit) (hM : M ∉ P.map PFactor.qubit)
    (h0 : r0 ∉ P.map PFactor.qubit) (h1 : r1 ∉ P.map PFactor.qubit)
    (hw : w < dim) (hwP : w ∉ P.map PFactor.qubit)
    (hwA : w ≠ A) (hwrr : w ≠ rr) (hw0 : w ≠ r0) (hw1 : w ≠ r1)
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρM : SuppAt dim M false ρ) (hρw : SuppAt dim w false ρ) :
    SuppAt dim w false (c_eval (prefixCom dim A M rr r0 r1 P F) ρ) := by
  let τ := c_eval (prepTCom dim A) (c_eval (mzIntoComC dim A rr) ρ)
  have hτM : SuppAt dim M false τ :=
    suppAt_c_eval_of_fresh hr.m_lt _ (prepT_fresh (Ne.symm hr.am))
      (suppAt_c_eval_of_fresh hr.m_lt _ (mzInto_fresh (Ne.symm hr.am) hr.mrr) hρM)
  have hτw : SuppAt dim w false τ :=
    suppAt_c_eval_of_fresh hw _ (prepT_fresh hwA)
      (suppAt_c_eval_of_fresh hw _ (mzInto_fresh hwA hwrr) hρw)
  have hJd := joint_distinct P A hd hA
  have hJv := joint_valid dim A P hr.a_lt hv
  have hJM := joint_fresh P A M hM (Ne.symm hr.am)
  have hJ0 := joint_fresh P A r0 h0 (Ne.symm hr.ar0)
  have hJw := joint_fresh P A w hwP hwA
  have hafterM : SuppAt dim M false
      (c_eval (measurementCom dim M r0 (P ++ [⟨A, .z⟩])) τ) :=
    measurement_preserves_resource dim M r0 M _ hr.m_lt hJd hJv hJM hJ0
      (Ne.symm hr.mr0) hJM (Ne.symm hr.mr0) τ hτM false hτM
  have hafterw : SuppAt dim w false
      (c_eval (measurementCom dim M r0 (P ++ [⟨A, .z⟩])) τ) :=
    measurement_preserves_resource dim M r0 w _ hr.m_lt hJd hJv hJM hJ0
      (Ne.symm hr.mr0) hJw (Ne.symm hw0) τ hτM false hτw
  have hsecond : SuppAt dim w false
      (c_eval (measurementCom dim M r1 [⟨A, .x⟩])
        (c_eval (measurementCom dim M r0 (P ++ [⟨A, .z⟩])) τ)) :=
    measurement_preserves_resource dim M r1 w _ hr.m_lt (by simp)
      (x_valid dim A hr.a_lt) (x_fresh A M (Ne.symm hr.am))
      (x_fresh A r1 (Ne.symm hr.ar1)) (Ne.symm hr.mr1) (x_fresh A w hwA)
      (Ne.symm hw1) _ hafterM false hafterw
  dsimp only [τ] at hsecond
  simp only [prefixCom, c_eval_useq_rw, frame_condition dim r1 P F hF]
  exact corrected_preserves_clean (paulis dim P)
    (fun N ↦ paulis_comm_resource dim w P hwP N) (Ne.symm hw1) hsecond

#verify_clean FormalRV.QParamPPM.TActualPrefix.prefix_channel
#verify_clean FormalRV.QParamPPM.TActualPrefix.prefix_preserves_clean

end FormalRV.QParamPPM.TActualPrefix
