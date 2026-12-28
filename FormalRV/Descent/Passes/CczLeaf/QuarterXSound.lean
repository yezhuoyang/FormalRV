import FormalRV.QParamPPM.Quarter.GenericQuarterX
import FormalRV.Descent.Passes.CczLeaf.Sound

/-!
# The `X`-coupled quarter template (rule `S-HX`) is a capsule for its rotation

`quarterXAt` (`Tmpl.quarterX`, OCaml `Ppmc.quarter_rot_x`) instantiates to the instruction list
`qxList` (`inst_quarterX`), which the scoper gives the next fresh site (`scopeL_quarterX`) and
which allocates to `signedQuarterX` (`quarterX_allocated`): the gadget `quarterXCommand` of
`QParamPPM/Quarter/GenericQuarterX` at the placed wires, with the frame after it for a positive
rotation.  `rotsSound_quarterX`: from any scoper and allocator state the template is one
observable capsule, with error zero, for its own rotation (one site, three records).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool)
open FormalRV.QParamSpecPPM.FrameDictionary (frameCom frameCom_channel)
open FormalRV.QParamSpecPPM.GenericRotationAllocation (frame_allocated cond_frame_allocated
  prep_y_allocated afterPrep)
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax (axis_data axis_anc frame_inline)
open FormalRV.QParamPPM.PauliBasisPin (groundAxis measurementCom meas_pauli_allocated)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt pad_commutesAt)
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.MeasureResetCore (SuppAt)
open FormalRV.QParamPPM.PauliBasisConjugation (paulis)
open FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.PauliRotation (rotOf)
open Matrix

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-! ## The instruction list -/

/-- **The ground `X`-coupled quarter template**: a `|Y+⟩` at `site`, the joint measurement with
the ancilla's `X` into `m0`, the ancilla's `Z` into `m1`, the two guarded frames, and the frame of
a positive rotation. -/
def qxList (site m0 m1 : GExpr) (r : RotSym) : List QParamPPMAST :=
  [.prepMagic .yState site, .measP (r.axis ++ [⟨site, .x, .anc⟩]) ⟨m0, .m⟩,
    .measP [⟨site, .z, .anc⟩] ⟨m1, .m⟩, .cond ⟨m0, .m⟩ (.frameP r.axis),
    .cond ⟨m1, .m⟩ (.frameP r.axis)] ++ if r.neg then [] else [.frameP r.axis]

/-- **The template at a parameter point** is the instruction list at the evaluated site and keys,
with the rotation's axis evaluated. -/
theorem inst_quarterX (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) (f : Nat)
    (a mb : GExpr) (r : RotSym) :
    inst genv ae (f + 16) env (quarterXAt a mb r) =
      some (qxList (litE env ae a) (litE env ae (.add mb (.lit 0)))
        (litE env ae (.add mb (.lit 1))) (groundRot env ae r)) := by
  cases hn : r.neg <;>
    simp [quarterXAt, qxList, mAt, hn, QParamPPMAST.seqAll, inst, groundRot, litF, litC,
      List.map_append]

theorem free_quarterX (site m0 m1 : GExpr) (r : RotSym) :
    ∀ x ∈ qxList site m0 m1 r, ReqFree x = true := by
  cases hn : r.neg <;> simp [qxList, hn, ReqFree]

theorem measNorm_quarterX (site m0 m1 : GExpr) (r : RotSym) :
    (qxList site m0 m1 r).map measNorm = qxList site m0 m1 r := by
  cases hn : r.neg <;> simp [qxList, hn, measNorm]

theorem axis_jointX (am : AMap) (a base : GExpr) (P : List PFactorS)
    (hq : ∀ f ∈ P, f.reg = .q) :
    axis ((a, base) :: am) (P ++ [⟨a, .x, .anc⟩]) = some (P ++ [⟨base, .x, .anc⟩]) := by
  have hp := axis_data ((a, base) :: am) P hq
  change P.mapM (factor ((a, base) :: am)) = some P at hp
  simp [axis, List.mapM_append, hp, factor]

/-- **The scoper on the template**: its site becomes the next fresh one. -/
theorem scopeL_quarterX (genv : PPMGadgetEnv) (F bb : Nat) (am : AMap) (a m0 m1 : GExpr)
    (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q) :
    scopeL genv (F + 17) (.lit bb) am (qxList a m0 m1 r) =
      some (qxList (.lit bb) m0 m1 r, .lit (bb + 1), []) := by
  have e1 : inlineAt genv (F + 17) (.lit bb) am (.prepMagic .yState a) =
      some (.prepMagic .yState (.lit bb), .lit (bb + 1), (a, .lit bb) :: am) := by
    rw [← addIndex_lit]; exact sc_prep genv (F + 16) (.lit bb) am .yState a rfl
  have e2 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
      (.measP (r.axis ++ [⟨a, .x, .anc⟩]) ⟨m0, .m⟩) = _ :=
    sc_measP genv (F + 16) (.lit (bb + 1)) ((a, .lit bb) :: am)
      (r.axis ++ [⟨a, .x, .anc⟩]) _ ⟨m0, .m⟩ (axis_jointX am a (.lit bb) r.axis hq)
  have e3 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
      (.measP [⟨a, .z, .anc⟩] ⟨m1, .m⟩) = _ :=
    sc_measP genv (F + 16) (.lit (bb + 1)) ((a, .lit bb) :: am)
      [⟨a, .z, .anc⟩] _ ⟨m1, .m⟩ (axis_anc am a (.lit bb) .z)
  have e4 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
      (.cond ⟨m0, .m⟩ (.frameP r.axis)) = _ :=
    sc_condFrame genv (F + 15) (.lit (bb + 1)) ((a, .lit bb) :: am) ⟨m0, .m⟩ r.axis hq
  have e5 : inlineAt genv (F + 17) (.lit (bb + 1)) [] (.cond ⟨m1, .m⟩ (.frameP r.axis)) = _ :=
    sc_condFrame genv (F + 15) (.lit (bb + 1)) [] ⟨m1, .m⟩ r.axis hq
  have e6 : inlineAt genv (F + 17) (.lit (bb + 1)) [] (.frameP r.axis) = _ :=
    frame_inline genv (F + 16) (.lit (bb + 1)) [] r.axis hq
  cases hn : r.neg <;>
    simp only [qxList, hn, List.cons_append, List.nil_append,
      List.append_nil, ite_true, ite_false, Bool.false_eq_true, scopeL_cons genv _ _ e1,
      scopeL_cons genv _ _ e2, scopeL_cons genv _ _ e3, scopeL_cons genv _ _ e4,
      scopeL_cons genv _ _ e5, scopeL_cons genv _ _ e6, scopeL_nil, Option.map_some]

/-! ## Its allocation -/

section Alloc

variable (cfg : Placement) (st : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv) (site : GExpr)

/-- The command the template's unsigned part allocates to. -/
noncomputable def quarterXCom (P : List PFactorS) : BaseCom dim :=
  let A := cfg.ancBase.eval env ae + site.eval env ae
  let M := cfg.measAnc.eval env ae
  let rr := cfg.mBase.eval env ae + st.base.eval env ae
  let r0 := cfg.mBase.eval env ae + (st.base.eval env ae + 1)
  let r1 := cfg.mBase.eval env ae + ((st.base.eval env ae + 1) + 1)
  let F := frameCom ae dim env cfg.ancBase cfg.dataOff P
  Com.useq (Com.useq (mzIntoComC dim A rr) (prepYComC dim A))
    (Com.useq (measurementCom dim M r0 (groundAxis cfg.ancBase cfg.dataOff ae env
      (P ++ [⟨site, .x, .anc⟩])))
      (Com.useq (measurementCom dim M r1 (groundAxis cfg.ancBase cfg.dataOff ae env
        [⟨site, .z, .anc⟩]))
        (Com.useq (Com.meas r0 F Com.cskip) (Com.meas r1 F Com.cskip))))

/-- The command the template allocates to: the frame after it for a positive rotation. -/
noncomputable def signedQuarterX (r : RotSym) : BaseCom dim :=
  if r.neg then quarterXCom cfg st ae dim env site r.axis
  else Com.useq (quarterXCom cfg st ae dim env site r.axis)
    (frameCom ae dim env cfg.ancBase cfg.dataOff r.axis)

/-- **The template allocates to `signedQuarterX`**, for distinct keys. -/
theorem quarterX_allocated (m0 m1 : GExpr) (hm : m0 ≠ m1) (r : RotSym) :
    AllocatedAs cfg st (NamedQuarterAllocation.after cfg st m0 m1) ae dim env
      (QParamPPMAST.seqAll (qxList site m0 m1 r)) (signedQuarterX cfg st ae dim env site r) := by
  have hp := prep_y_allocated cfg st ae dim env site
  have hj := meas_pauli_allocated cfg (afterPrep st) ae dim env
    (r.axis ++ [⟨site, .x, .anc⟩]) m0
  have hx := meas_pauli_allocated cfg (NamedQuarterAllocation.afterJoint cfg st m0) ae dim env
    [⟨site, .z, .anc⟩] m1
  have h0 := cond_frame_allocated cfg (NamedQuarterAllocation.after cfg st m0 m1) ae dim env
    r.axis m0 (.add cfg.mBase (afterPrep st).base)
    (by simp [NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint, Ne.symm hm])
  have h1 := cond_frame_allocated cfg (NamedQuarterAllocation.after cfg st m0 m1) ae dim env
    r.axis m1 (.add cfg.mBase (NamedQuarterAllocation.afterJoint cfg st m0).base)
    (by simp [NamedQuarterAllocation.after])
  cases hn : r.neg with
  | true =>
    simpa only [qxList, hn, ite_true, List.append_nil,
      QParamPPMAST.seqAll, signedQuarterX, quarterXCom,
      afterPrep, NamedQuarterAllocation.afterJoint, NamedQuarterAllocation.after,
      nexpr_eval] using hp.app (hj.app (hx.app (h0.app h1)))
  | false =>
    have hf := frame_allocated cfg (NamedQuarterAllocation.after cfg st m0 m1) ae dim env r.axis
    have h := hp.app (hj.app (hx.app (h0.app (h1.app hf))))
    simp only [qxList, hn, Bool.false_eq_true, ite_false, List.cons_append,
      List.nil_append, QParamPPMAST.seqAll]
    apply h.congr
    intro ρ
    simpa only [signedQuarterX, hn, Bool.false_eq_true, ite_false,
      quarterXCom, afterPrep, NamedQuarterAllocation.afterJoint, NamedQuarterAllocation.after,
      nexpr_eval] using NamedQuarterAllocation.append_frame_channel _ _ _ _ _ _ ρ

/-- The allocated command is the gadget `quarterXCommand` at its wires. -/
theorem quarterXCom_eq (P : List PFactorS) :
    quarterXCom cfg st ae dim env site P =
      quarterXCommand dim (cfg.ancBase.eval env ae + site.eval env ae)
        (cfg.measAnc.eval env ae) (cfg.mBase.eval env ae + st.base.eval env ae)
        (cfg.mBase.eval env ae + (st.base.eval env ae + 1))
        (cfg.mBase.eval env ae + ((st.base.eval env ae + 1) + 1))
        (groundAxis cfg.ancBase cfg.dataOff ae env P)
        (frameCom ae dim env cfg.ancBase cfg.dataOff P) := by
  simp [quarterXCom, quarterXCommand, groundAxis, List.map_append, wireOf, nexpr_eval]

end Alloc

/-! ## Its junk -/

section Junk

variable {dim D : Nat}

theorem qxJunk_eq_c_eval (A rr r0 r1 : Nat) (σ : DensityMat dim) :
    qxJunk dim A rr r0 r1 σ =
      c_eval (Com.useq (Com.embedU (BaseUCom.X A)) (Com.embedU (BaseUCom.H A)))
        (qrJunk dim A rr r0 r1 σ) := by
  simp only [qxJunk, c_eval_useq, c_eval_embedU_conj, uc_eval_X_eq, uc_eval_H_eq]

/-- **The `X`-coupled gadget's junk is invisible to data observables.** -/
theorem invis_qxJunk {A rr r0 r1 : Nat} (h : ResWires D dim [A, rr, r0, r1]) :
    Invis D (qxJunk dim A rr r0 r1) := by
  have hA := h A (by simp)
  have e : qxJunk dim A rr r0 r1 =
      c_eval (Com.useq (Com.embedU (BaseUCom.X A)) (Com.embedU (BaseUCom.H A))) ∘
        qrJunk dim A rr r0 r1 := funext (qxJunk_eq_c_eval A rr r0 r1)
  rw [e]
  refine (invis_c_eval (.useq (.embedU (UCom.WellTyped.app1 hA.2))
    (.embedU (UCom.WellTyped.app1 hA.2))) (fun w hw ↦ ?_)).comp (invis_qrJunk h)
  simp only [ComFresh, BaseUCom.is_fresh]
  omega

/-- The junk keeps every wire it does not touch clean. -/
theorem qxJunk_supp {A rr r0 r1 w : Nat} (hw : w ∉ [A, rr, r0, r1]) {σ : DensityMat dim}
    (hσ : SuppAt dim w false σ) : SuppAt dim w false (qxJunk dim A rr r0 r1 σ) := by
  have hwA : A ≠ w := fun e ↦ hw (by simp [e])
  have h1 := (FormalRV.QParamPPM.CczTeleport.localJ_qrJunk (dim := dim) A rr r0 r1).supp hw
    false hσ
  exact suppAt_conjBy _ ((pad_commutesAt hwA hMatrix).proj false)
    (suppAt_conjBy _ ((pad_commutesAt hwA σx).proj false) h1)

end Junk

/-! ## One capsule for its rotation -/

theorem ideal_groundRot (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat) (r : RotSym)
    (hc : closedE r.exp = true) (ρ : DensityMat dim) :
    idealRotations dim [] ae off [groundRot env ae r] ρ = idealRotations dim env ae off [r] ρ := by
  have he : r.exp.eval [] ae = r.exp.eval env ae := by
    rw [closedE_eval _ hc, closedE_eval _ hc env]
  simp [idealRotations, RotSym.eval, groundRot, litF, litE, he, List.map_map, Function.comp_def,
    nexpr_eval]

theorem groundRot_wires (env : VarEnv) (ae : ArrEnv) (o : Nat) (r : RotSym)
    (hq : ∀ f ∈ r.axis, f.reg = .q) :
    (groundRot env ae r).axis.map (fun f ↦ o + f.qubit.eval [] ae) =
    r.axis.map (wire env ae o) := by
  simp only [groundRot, List.map_map]
  refine List.map_congr_left (fun f hf ↦ ?_)
  simp [litF, litE, wire, hq f hf, PReg.offset, nexpr_eval]

variable {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
variable {eps : Synthesis.Request → ℝ}


/-- **The `X`-coupled quarter template is one capsule for its rotation**, with error zero, from
any scoper base and allocator state: one site, three records. -/
theorem rotsSound_quarterX (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (s mb : GExpr) (r : RotSym) (hc : closedE r.exp = true) (he : r.exp.eval [] [] = 2)
    (hax : DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) :
    RotsSound genv ae dim D Bmax Rmax eps cfg env
      (qxList (litE env ae s) (litE env ae (.add mb (.lit 0))) (litE env ae (.add mb (.lit 1)))
        (groundRot env ae r))
      (qxList (litE env ae s) (litE env ae (.add mb (.lit 0))) (litE env ae (.add mb (.lit 1)))
        (groundRot env ae r)) [r] := by
  intro st bb am hst
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hm : litE env ae (.add mb (.lit 0)) ≠ litE env ae (.add mb (.lit 1)) := by
    simp [litE, nexpr_eval]
  have hq : ∀ f ∈ r.axis, f.reg = .q := hax.quantum
  have hgq := groundRot_q env ae r hq
  have hall := quarterX_allocated cfg st ae dim [] (.lit bb) _ _ hm (groundRot env ae r)
  have hbase : (NamedQuarterAllocation.after cfg st (litE env ae (.add mb (.lit 0)))
      (litE env ae (.add mb (.lit 1)))).base.eval [] ae = st.base.eval [] ae + 3 := by
    simp [NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint, afterPrep, nexpr_eval]
  have hclosed : ClosedE ae (NamedQuarterAllocation.after cfg st (litE env ae (.add mb (.lit 0)))
      (litE env ae (.add mb (.lit 1)))).base := fun e ↦ by
    simp [NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint, afterPrep, nexpr_eval,
      hst e]
  refine ⟨qxList (.lit bb) (litE env ae (.add mb (.lit 0))) (litE env ae (.add mb (.lit 1)))
      (groundRot env ae r), bb + 1, [], _, ⟨17, fun F hF ↦ ?_⟩, hclosed, by omega,
    by rw [hbase]; omega, ⟨_, hall⟩, fun hB hR ↦ ?_⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 17 := ⟨F - 17, by omega⟩
    exact scopeL_quarterX genv F bb am _ _ _ _ hgq
  · rw [hbase] at hR
    have hdata := hL.data
    have hanc := hL.anc
    have hrecs := hL.recs
    have hmeas := hL.meas
    have hD : D ≤ dim := by omega
    have hok : ReqOK D ae (cfg.dataOff.eval [] ae) (groundReq env ae r) :=
      reqOK_groundReq (hoff ▸ hax)
    -- the evaluated axis: on distinct data wires below `D`
    set o := cfg.dataOff.eval [] ae with ho
    have hw : (groundRot env ae r).axis.map (fun f ↦ o + f.qubit.eval [] ae) =
        r.axis.map (wire env ae (cfg.dataOff.eval env ae)) := by
      rw [groundRot_wires env ae o r hq, ho, hoff]
    have hd' : ((groundRot env ae r).axis.map (fun f ↦ o + f.qubit.eval [] ae)).Nodup := by
      rw [hw]; exact hax.distinct
    have hbD : ∀ f ∈ (groundRot env ae r).axis, o + f.qubit.eval [] ae < D := by
      intro f hf
      have hm' : o + f.qubit.eval [] ae ∈ (groundRot env ae r).axis.map
          (fun f ↦ o + f.qubit.eval [] ae) := List.mem_map_of_mem hf
      rw [hw] at hm'
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp hm'
      rw [← hge]
      exact hax.bounded g hg
    have hP := FormalRV.QParamSpecPPM.GenericQuarterCapsule.ground_data ae [] cfg.ancBase
      cfg.dataOff (groundRot env ae r).axis hgq
    set P := groundAxis cfg.ancBase cfg.dataOff ae [] (groundRot env ae r).axis with hPd
    have hPq : P.map FormalRV.PPM.Prog.PFactor.qubit = (groundRot env ae r).axis.map
      (fun f ↦ o + f.qubit.eval [] ae) := by
      rw [hP, List.map_map]; rfl
    have hPd' : (P.map FormalRV.PPM.Prog.PFactor.qubit).Nodup := by rw [hPq]; exact hd'
    have hPb : ∀ w ∈ P.map FormalRV.PPM.Prog.PFactor.qubit, w < D := by
      intro w hw'
      rw [hPq] at hw'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw'
      exact hbD f hf
    have hPv : ∀ f ∈ P, f.qubit < dim := fun f hf ↦ by
      have := hPb f.qubit (List.mem_map_of_mem hf); omega
    have hnot : ∀ w, D ≤ w → w ∉ P.map FormalRV.PPM.Prog.PFactor.qubit := fun w hw' hm' ↦ by
      have := hPb w hm'; omega
    -- the wires of the gadget
    set A := cfg.ancBase.eval [] ae + bb with hA
    set M := cfg.measAnc.eval [] ae with hM
    set rr := cfg.mBase.eval [] ae + st.base.eval [] ae with hrr
    have hres : Resources dim A M rr (cfg.mBase.eval [] ae + (st.base.eval [] ae + 1))
        (cfg.mBase.eval [] ae + ((st.base.eval [] ae + 1) + 1)) := by
      constructor <;> omega
    have hF : ∀ ρ, c_eval (frameCom ae dim [] cfg.ancBase cfg.dataOff (groundRot env ae r).axis) ρ =
        conjBy (paulis dim P) ρ := fun ρ ↦ by
      rw [frameCom_channel, hPd, FormalRV.QParamSpecPPM.GenericQuarterCapsule.paulis_ground]
      rfl
    -- the rotation's unitary is the ideal of the rotation
    have hU : ∀ ρ, reqU dim ae o (groundReq env ae r) * ρ *
        (reqU dim ae o (groundReq env ae r))ᴴ =
        conjBy (rotOf (if r.neg then -(Real.pi / 4) else Real.pi / 4) (paulis dim P)) ρ :=
      fun ρ ↦ by
        rw [← ideal_eq_conj, ideal_groundReq, ← ideal_groundRot dim env ae _ r hc,
          show o = cfg.dataOff.eval [] ae from rfl,
          FormalRV.QParamSpecPPM.GenericQuarterCapsule.ideal_quarter ae dim [] cfg.ancBase
            cfg.dataOff (groundRot env ae r)
            (by simp only [groundRot]; rw [closedE_eval _ hc, he]) hgq hd'
            (fun f hf ↦ by have := hbD f hf; omega)]
        rfl
    refine ⟨_, 0, by rw [budget_free eps _ (free_quarterX _ _ _ _)], hall, ?_⟩
    rw [hbase, ← Nat.add_assoc]
    refine (OCapsule.of_unitary
      (J := qxJunk dim A rr (cfg.mBase.eval [] ae + (st.base.eval [] ae + 1))
        (cfg.mBase.eval [] ae + ((st.base.eval [] ae + 1) + 1)))
      (reqU dim ae o (groundReq env ae r)) (ideal_unitary hD hok.axis)
      (ideal_commutes hD hok.axis) (Nat.le_add_right _ _) (by omega) (by omega) hmeas
      (fun ρ hρ ↦ ?_) (invis_qxJunk (fun w hw' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl <;> constructor <;> omega))
      (fun a b ha hb ρ hρ w hw' ↦ qxJunk_supp (by
        rw [mem_pool] at hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega) (hρ w hw'))).ideal_congr (fun ρ ↦ by rw [← ideal_groundReq]; rfl)
    have hclean : CleanOn dim [M, rr, cfg.mBase.eval [] ae + (st.base.eval [] ae + 1),
        cfg.mBase.eval [] ae + ((st.base.eval [] ae + 1) + 1)] ρ := fun w hw' ↦ hρ w (by
      rw [mem_pool]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      omega)
    rw [hU]
    have hgn : (groundRot env ae r).neg = r.neg := rfl
    cases hn : r.neg with
    | true =>
      simp only [signedQuarterX, hgn, hn, ite_true, quarterXCom_eq, nexpr_eval, ← hPd]
      exact quarterXCommand_channel dim A M rr _ _ P hres hPd' hPv (hnot A (by omega))
        (hnot M (by omega)) (hnot rr (by omega)) (hnot _ (by omega)) (hnot _ (by omega)) _ hF ρ
        hclean
    | false =>
      simp only [signedQuarterX, hgn, hn, Bool.false_eq_true, ite_false, quarterXCom_eq, nexpr_eval,
        ← hPd]
      exact quarterXCommand_frame_channel dim A M rr _ _ P hres hPd' hPv (hnot A (by omega))
        (hnot M (by omega)) (hnot rr (by omega)) (hnot _ (by omega)) (hnot _ (by omega)) _ hF ρ
        hclean

#verify_clean rotsSound_quarterX

end FormalRV.Descent.Passes
