import FormalRV.QParamSpecPPM.Capsules.CXCompilerSyntax
import FormalRV.QParamSpecPPM.Capsules.HCompilerCertificate
import FormalRV.QParamPPM.T.TRecordAllocation

/-!
# Production CX certificate from three quarter leaves

This module assembles the production CX certificate from its three exact quarter leaves, keeping the
symbolic allocation cursor and its classical name map. It defines the layout (`stage`, `ancilla`,
`record`, `pool`, `privateWires`), the side condition `Valid` (`valid_of_regions`) and the composite
`command` and `junk`, and proves `allocated`, the leaf lemmas `leaf_certificate`, `leaf_commutes`
and `leaf_preserves`, `capsule` and `closed`. `nonvacuous` exhibits a concrete valid placement.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CXCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation FormalRV.QParamSpecPPM.GenericQuarterSupport

def stage (cfg : Placement) (st : Cursor) : Nat → Cursor
  | 0 => st
  | k + 1 => TInjectionPin.quarterCursor cfg (stage cfg st k) 0 1

def ancilla (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (site : GExpr) (k : Nat) : Nat :=
  cfg.ancBase.eval env aenv + (GExpr.add site (.lit k)).eval env aenv

def record (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv) (k j : Nat) : Nat :=
  (TInjectionPin.record cfg (stage cfg st k).base j).eval env aenv

def pool (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv) (k : Nat) : List Nat :=
  [cfg.measAnc.eval env aenv, record cfg st env aenv k 0,
    record cfg st env aenv k 1, record cfg st env aenv k 2]

def privateWires (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (k : Nat) : List Nat :=
  [ancilla cfg env aenv site k, record cfg st env aenv k 0,
    record cfg st env aenv k 1, record cfg st env aenv k 2]

/-- These are exclusively arithmetic and finite-list side conditions on actual evaluated
addresses. Rotation ancillas may start dirty; all reset and outcome records are fresh. -/
structure Valid (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) : Prop where
  control_lt : cfg.dataOff.eval env aenv + c.eval env aenv < dim
  target_lt : cfg.dataOff.eval env aenv + t.eval env aenv < dim
  distinct : c.eval env aenv ≠ t.eval env aenv
  resources : ∀ k < 3, Resources dim (ancilla cfg env aenv site k) (cfg.measAnc.eval env aenv)
    (record cfg st env aenv k 0) (record cfg st env aenv k 1) (record cfg st env aenv k 2)
  data_separate : ∀ k < 3, ∀ w ∈ cfg.measAnc.eval env aenv :: privateWires cfg st env aenv site k,
    w ≠ cfg.dataOff.eval env aenv + c.eval env aenv ∧
      w ≠ cfg.dataOff.eval env aenv + t.eval env aenv
  future : ∀ i < 3, ∀ j < 3, i < j → ∀ w ∈ pool cfg st env aenv j,
    w ∉ privateWires cfg st env aenv site i
  ancilla_fresh : ∀ i < 3, ∀ j < 3, i < j →
    ancilla cfg env aenv site j ∉ privateWires cfg st env aenv site i

theorem stage_base (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv) (k : Nat) :
    (stage cfg st k).base.eval env aenv = st.base.eval env aenv + 3*k := by
  induction k with
  | zero => simp [stage]
  | succ k ih => simp only [stage, TInjectionPin.quarterCursor, TInjectionPin.advance_eval, ih]; omega

theorem record_value (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv) (k j : Nat) :
    record cfg st env aenv k j = cfg.mBase.eval env aenv + st.base.eval env aenv + 3*k+j := by
  simp only [record, TInjectionPin.record_eval, stage_base, Nat.add_assoc]

/-- A common contiguous VM placement discharges the finite side-condition bundle. All
expressions remain symbolic; this lemma evaluates them only at the arbitrary input environment. -/
theorem valid_of_regions (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr)
    (hC : cfg.dataOff.eval env aenv + c.eval env aenv < cfg.ancBase.eval env aenv +
    site.eval env aenv)
    (hT : cfg.dataOff.eval env aenv + t.eval env aenv < cfg.ancBase.eval env aenv +
    site.eval env aenv) (hct : c.eval env aenv ≠ t.eval env aenv)
    (hAR : cfg.ancBase.eval env aenv + site.eval env aenv + 3 ≤ cfg.mBase.eval env aenv +
    st.base.eval env aenv)
    (hRM : cfg.mBase.eval env aenv + st.base.eval env aenv + 9 ≤ cfg.measAnc.eval env aenv)
    (hM : cfg.measAnc.eval env aenv < dim) : Valid cfg st env aenv dim site c t := by
  refine ⟨by omega, by omega, hct, ?_, ?_, ?_, ?_⟩
  · intro k hk
    constructor <;> (try simp only [ancilla, nexpr_eval, record_value]) <;> omega
  · intro k hk w hw
    simp only [privateWires, ancilla, nexpr_eval, record_value, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    omega
  · intro i hi j hj hij w hw
    simp only [pool, record_value, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [privateWires, ancilla, nexpr_eval, record_value, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    omega
  · intro i hi j hj hij
    simp only [privateWires, ancilla, nexpr_eval, record_value, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    omega

noncomputable def leafCommand (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site : GExpr) (k : Nat) (r : RotSym) : BaseCom dim :=
  GenericQuarterCapsule.signedQuarter cfg (stage cfg st k) aenv dim env (.add site (.lit k)) r

noncomputable def leafJunk (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site : GExpr) (k : Nat) : DensityMat dim → DensityMat dim :=
  qrJunk dim (ancilla cfg env aenv site k) (record cfg st env aenv k 0)
    (record cfg st env aenv k 1) (record cfg st env aenv k 2)

def clean (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv) : List Nat :=
  pool cfg st env aenv 0 ++ pool cfg st env aenv 1 ++ pool cfg st env aenv 2

noncomputable def command (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) : BaseCom dim :=
  Com.useq (Com.useq (leafCommand cfg st env aenv dim site 0 (joint c t))
    (leafCommand cfg st env aenv dim site 1 (control c)))
    (leafCommand cfg st env aenv dim site 2 (target t))

noncomputable def junk (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site : GExpr) : DensityMat dim → DensityMat dim :=
  leafJunk cfg st env aenv dim site 2 ∘
    (leafJunk cfg st env aenv dim site 1 ∘ leafJunk cfg st env aenv dim site 0)

theorem allocated (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) :
    AllocatedAs cfg st (stage cfg st 3) aenv dim env (axisBlock site c t)
      (command cfg st env aenv dim site c t) := by
  have h0 := GenericQuarterCapsule.quarter_allocated cfg st aenv dim env (.add site (.lit 0))
    (joint c t) rfl rfl
  have h1 := GenericQuarterCapsule.quarter_allocated cfg (stage cfg st 1) aenv dim env
    (.add site (.lit 1)) (control c) rfl rfl
  have h2 := GenericQuarterCapsule.quarter_allocated cfg (stage cfg st 2) aenv dim env
    (.add site (.lit 2)) (target t) rfl rfl
  have h := h0.app (h1.app h2)
  change AllocatedAs cfg st (stage cfg st 3) aenv dim env (axisBlock site c t)
    (Com.useq (leafCommand cfg st env aenv dim site 0 (joint c t))
      (Com.useq (leafCommand cfg st env aenv dim site 1 (control c))
        (leafCommand cfg st env aenv dim site 2 (target t)))) at h
  exact h.congr (fun ρ ↦ (HCompilerCertificate.seq_assoc_eval _ _ _ ρ).symm)

theorem Valid.pool_bounds {cfg : Placement} {st : Cursor} {env : VarEnv} {aenv : ArrEnv}
    {dim : Nat} {site c t : GExpr} (h : Valid cfg st env aenv dim site c t) (k : Nat) (hk : k < 3) :
    ∀ w ∈ pool cfg st env aenv k, w < dim := by
  obtain hr := h.resources k hk
  intro w hw
  simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact hr.m_lt
  · exact hr.rr_lt
  · exact hr.r0_lt
  · exact hr.r1_lt

theorem Valid.axis_separate {cfg : Placement} {st : Cursor} {env : VarEnv} {aenv : ArrEnv}
    {dim : Nat} {site c t : GExpr} (h : Valid cfg st env aenv dim site c t)
    (k : Nat) (hk : k < 3) (P : List PFactorS) (hP : Axis c t P)
    (w : Nat) (hw : w ∈ cfg.measAnc.eval env aenv :: privateWires cfg st env aenv site k) :
    w ∉ P.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv) := by
  intro hf
  rcases axis_wires env aenv _ c t P hP w hf with he | he
  · exact (h.data_separate k hk w hw).1 he
  · exact (h.data_separate k hk w hw).2 he

theorem leaf_certificate (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t)
    (k : Nat) (hk : k < 3) (r : RotSym) (hP : Axis c t r.axis) (he : r.exp.eval env aenv = 2) :
    FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) [r]
      (pool cfg st env aenv k) (leafCommand cfg st env aenv dim site k r)
      (leafJunk cfg st env aenv dim site k) 0 := by
  have hs : ∀ w ∈ [ancilla cfg env aenv site k, cfg.measAnc.eval env aenv,
      record cfg st env aenv k 0, record cfg st env aenv k 1, record cfg st env aenv k 2],
      w ∉ r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv) := by
    intro w hw
    apply h.axis_separate k hk r.axis hP w
    simpa only [privateWires, List.mem_cons, List.not_mem_nil, or_false, or_left_comm] using hw
  have hh := GenericQuarterCapsule.quarter cfg (stage cfg st k) aenv dim env
    (.add site (.lit k)) r he (axis_data c t _ hP)
    (axis_valid dim env aenv _ c t h.control_lt h.target_lt h.distinct _ hP).1
    (axis_valid dim env aenv _ c t h.control_lt h.target_lt h.distinct _ hP).2
  exact hh (h.resources k hk) hs

theorem leaf_commutes (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t)
    (k : Nat) (hk : k < 3) (r : RotSym) (hP : Axis c t r.axis) (ρ : DensityMat dim) :
    idealRotations dim env aenv (cfg.dataOff.eval env aenv) [r]
    (leafJunk cfg st env aenv dim site k ρ) =
      leafJunk cfg st env aenv dim site k
      (idealRotations dim env aenv (cfg.dataOff.eval env aenv) [r] ρ) := by
  apply ideal_commutes_junk aenv dim env cfg.ancBase cfg.dataOff r (axis_data c t _ hP)
    (axis_valid dim env aenv _ c t h.control_lt h.target_lt h.distinct _ hP).1
    (axis_valid dim env aenv _ c t h.control_lt h.target_lt h.distinct _ hP).2
  intro w hw
  exact h.axis_separate k hk r.axis hP w (List.mem_cons_of_mem _ hw)

theorem leaf_preserves (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t)
    (i j : Nat) (hi : i < 3) (hj : j < 3) (hij : i < j)
    (r : RotSym) (hP : Axis c t r.axis) (he : r.exp.eval env aenv = 2)
    (ρ : DensityMat dim) (hρ : CleanOn dim (pool cfg st env aenv i) ρ)
    (hV : CleanOn dim (pool cfg st env aenv j) ρ) :
    CleanOn dim (pool cfg st env aenv j) (c_eval (leafCommand cfg st env aenv dim site i r) ρ) := by
  apply quarter_preserves_clean aenv dim env cfg.ancBase cfg.dataOff r (axis_data c t _ hP)
    (axis_valid dim env aenv _ c t h.control_lt h.target_lt h.distinct _ hP).1
    (axis_valid dim env aenv _ c t h.control_lt h.target_lt h.distinct _ hP).2
    _ _ _ _ _ _ _ (leaf_certificate cfg st env aenv dim site c t h i hi r hP he)
    (h.resources i hi).r0_lt ?_ ?_ ρ hρ hV
  · intro w hw
    refine ⟨h.pool_bounds j hj w hw, ?_⟩
    simpa only [privateWires, List.mem_cons, List.not_mem_nil, or_false, not_or] using
      h.future i hi j hj hij w hw
  · intro w hw
    apply h.axis_separate j hj r.axis hP w
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [privateWires, List.mem_cons, List.not_mem_nil, or_false]
    rcases hw with hw | hw | hw | hw
    · exact Or.inl hw
    · exact Or.inr (Or.inr (Or.inl hw))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hw)))

theorem clean_sub {dim : Nat} (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (k : Nat) (hk : k < 3) (ρ : DensityMat dim) (hρ : CleanOn dim (clean cfg st env aenv) ρ) :
    CleanOn dim (pool cfg st env aenv k) ρ := by
  apply cleanOn_mono ?_ hρ
  intro w hw
  interval_cases k <;> simp only [clean, List.mem_append] <;> tauto

theorem capsule (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t) :
    FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) (cxRotsSym c t)
      (clean cfg st env aenv) (command cfg st env aenv dim site c t)
      (junk cfg st env aenv dim site) 0 := by
  have p0 : Axis c t (joint c t).axis := Or.inl rfl
  have p1 : Axis c t (control c).axis := Or.inr (Or.inl rfl)
  have p2 : Axis c t (target t).axis := Or.inr (Or.inr rfl)
  have h0 := leaf_certificate cfg st env aenv dim site c t h 0 (by decide) (joint c t) p0 rfl
  have h1 := leaf_certificate cfg st env aenv dim site c t h 1 (by decide) (control c) p1 rfl
  have h2 := leaf_certificate cfg st env aenv dim site c t h 2 (by decide) (target t) p2 rfl
  have h01 := FlushCertificate.Certificate.snoc_exact (W := clean cfg st env aenv) (control c) h0 h1
    (leaf_commutes cfg st env aenv dim site c t h 0 (by decide) (control c) p1)
    (clean_sub cfg st env aenv 0 (by decide))
    (fun ρ hρ ↦ leaf_preserves cfg st env aenv dim site c t h 0 1 (by decide) (by decide)
      (by decide) (joint c t) p0 rfl ρ (clean_sub cfg st env aenv 0 (by decide) ρ hρ)
      (clean_sub cfg st env aenv 1 (by decide) ρ hρ))
  have h02 := leaf_preserves cfg st env aenv dim site c t h 0 2 (by decide) (by decide)
    (by decide) (joint c t) p0 rfl
  have h12 := leaf_preserves cfg st env aenv dim site c t h 1 2 (by decide) (by decide)
    (by decide) (control c) p1 rfl
  have hc0 := leaf_commutes cfg st env aenv dim site c t h 0 (by decide) (target t) p2
  have hc1 := leaf_commutes cfg st env aenv dim site c t h 1 (by decide) (target t) p2
  exact FlushCertificate.Certificate.snoc_exact (W := clean cfg st env aenv) (target t) h01 h2
    (fun ρ ↦ by simp only [Function.comp_apply, hc1, hc0]) (fun _ hρ ↦ hρ)
    (fun ρ hρ ↦ by
      rw [c_eval_useq]
      exact h12 _ (leaf_preserves cfg st env aenv dim site c t h 0 1 (by decide) (by decide)
        (by decide) (joint c t) p0 rfl ρ (clean_sub cfg st env aenv 0 (by decide) ρ hρ)
        (clean_sub cfg st env aenv 1 (by decide) ρ hρ))
        (h02 ρ (clean_sub cfg st env aenv 0 (by decide) ρ hρ)
          (clean_sub cfg st env aenv 2 (by decide) ρ hρ)))

theorem closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site c t : GExpr) (h : Valid cfg st env aenv dim site c t) :
    PendingCertificate.Certificate dim aenv (.closed site ⟨cxRotsSym c t, [(c,t)], site⟩)
      env (cfg.dataOff.eval env aenv) (.CX c t) (axisBlock site c t) (clean cfg st env aenv)
      (command cfg st env aenv dim site c t)
      (Com.embedU (BaseUCom.CNOT (cfg.dataOff.eval env aenv + c.eval env aenv)
        (cfg.dataOff.eval env aenv + t.eval env aenv))) (junk cfg st env aenv dim site) 0 := by
  have hs : RunDictionary.Certificate dim env aenv (cfg.dataOff.eval env aenv) (.CX c t)
      (cxRotsSym c t) [(c,t)] (Com.embedU (BaseUCom.CNOT
        (cfg.dataOff.eval env aenv + c.eval env aenv)
        (cfg.dataOff.eval env aenv + t.eval env aenv))) :=
    .leaf _ _ _ rfl rfl (GateDictionary.ideal_cx dim env aenv _ c t h.control_lt h.target_lt
      h.distinct)
  have hf : PendingCertificate.Flush dim env aenv (cfg.dataOff.eval env aenv)
      ⟨cxRotsSym c t, [(c,t)], site⟩ (clean cfg st env aenv)
      (command cfg st env aenv dim site c t) (junk cfg st env aenv dim site) 0 := by
    refine ⟨Axis c t, ?_, ?_, axes_commute dim env aenv _ c t h.control_lt h.target_lt h.distinct _⟩
    · change FlushCertificate.Certificate dim env aenv _ (RotMerge.mergeCliffords _ _) _ _ _ 0
      rw [merge_cx]
      exact capsule cfg st env aenv dim site c t h
    · intro r hr
      simp only [cxRotsSym, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  simpa only [PendingRun.flush, PendingRun.flushAt, merge_cx, axisBlock] using
    PendingCertificate.Certificate.run_close hs hf

#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.allocated
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.capsule
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.closed

theorem nonvacuous : Valid ⟨.lit 2, .lit 5, .lit 14, .lit 0⟩ ⟨.lit 0, []⟩ [] []
    15 (.lit 0) (.lit 0) (.lit 1) :=
  valid_of_regions _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.valid_of_regions
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.nonvacuous

end FormalRV.QParamSpecPPM.CXCompilerCertificate
