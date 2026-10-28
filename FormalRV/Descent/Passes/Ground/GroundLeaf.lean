import FormalRV.Descent.Passes.Ground.GroundPacket
import FormalRV.Descent.Passes.ScopedLeaf
import FormalRV.Descent.Passes.Observable.ObsLeaves

/-!
# The run leaf at one parameter point

A P6 block, instantiated at a parameter point and scoped by the VM, is a flat list of ground
template instructions.  This module computes that list (`inst_tmpl`, `scopeL_tmpl`), allocates it
(`tmpl_allocated`), and relates its command to the existing checked run command — at a different
environment, with symbolic axes — by relocation (`PrimitiveRelocation.command`).  The run leaf
packet reuses the existing run packet's source and region columns (`run_gp`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax (next next_eval axis_data axis_joint axis_anc)

/-! ## One template, as an instruction list -/

/-- The record keys a template instance writes, from its record base `mb`. -/
def keyOf (mb : GExpr) : Nat → GExpr
  | 0 => .add mb (.lit 0)
  | 1 => .add mb (.lit 1)
  | 2 => .add (.add mb (.lit 2)) (.lit 0)
  | 3 => .add (.add mb (.lit 2)) (.lit 1)
  | 4 => .add (.add mb (.lit 4)) (.lit 0)
  | _ => .add (.add mb (.lit 4)) (.lit 1)

/-- A template instance as a list: sites `a b c`, keys `m`. -/
def tmplList (a b c : GExpr) (m : Nat → GExpr) (r : RotSym) : List QParamPPMAST :=
  match PrimitiveRotation.depth r with
  | 1 => [.frameP r.axis]
  | 2 => NamedQuarterAllocation.instructions a (m 0) (m 1) r
  | 3 => NamedTAllocation.instructions a b c (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) r
  | _ => []

/-- The P6 template text IS the instruction list. -/
theorem inst_eq_tmplList (a mb : GExpr) (r : RotSym) (hc : closedE r.exp = true)
    (hd : PrimitiveRotation.depth r ≤ 3) :
    (select r).inst a mb =
      QParamPPMAST.seqAll (tmplList a (.add a (.lit 1)) (.add a (.lit 2)) (keyOf mb) r) := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · have hs : select r = .phase := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]; simp [Tmpl.inst, tmplList, hz, QParamPPMAST.seqAll]
  · have hs : select r = .frame r.axis := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]; simp [Tmpl.inst, tmplList, hz, QParamPPMAST.seqAll]
  · have hs : select r = .quarter r := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]; simp [Tmpl.inst, tmplList, hz, quarterAt_eq, keyOf]
  · have hs : select r = .inject r := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]; simp [Tmpl.inst, tmplList, hz, injectAt_eq, keyOf]

/-! ## At a parameter point -/

/-- A rotation with its axis evaluated. -/
def groundRot (env : VarEnv) (ae : ArrEnv) (r : RotSym) : RotSym :=
  ⟨r.neg, r.exp, r.axis.map (litF env ae)⟩

theorem groundRot_depth (env : VarEnv) (ae : ArrEnv) (r : RotSym) :
    PrimitiveRotation.depth (groundRot env ae r) = PrimitiveRotation.depth r := rfl

theorem prep_groundRot (env : VarEnv) (ae : ArrEnv) (r : RotSym) :
    ScopedPrimitiveRotation.preparationCount (groundRot env ae r) =
      ScopedPrimitiveRotation.preparationCount r := rfl

theorem groundRot_q (env : VarEnv) (ae : ArrEnv) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q) :
    ∀ f ∈ (groundRot env ae r).axis, f.reg = .q := by
  intro f hf
  simp only [groundRot, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact hq g hg

/-- **A template at a parameter point** is the same template, every index evaluated. -/
theorem inst_tmpl (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) (f : Nat)
    (a b c : GExpr) (m : Nat → GExpr) (r : RotSym) (hd : PrimitiveRotation.depth r ≤ 3) :
    inst genv ae (f + 16) env (QParamPPMAST.seqAll (tmplList a b c m r)) =
      some (tmplList (litE env ae a) (litE env ae b) (litE env ae c) (fun k ↦ litE env ae (m k))
        (groundRot env ae r)) := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz <;>
    simp only [tmplList, groundRot_depth, hz]
  · rfl
  · simp [QParamPPMAST.seqAll, inst, groundRot]
  · cases hn : r.neg <;>
      simp [NamedQuarterAllocation.instructions, hn, QParamPPMAST.seqAll, inst, groundRot, litF,
        litC, List.map_append]
  · cases hn : r.neg <;>
      simp [NamedTAllocation.instructions, NamedQuarterAllocation.instructions, hn,
        QParamPPMAST.seqAll, inst, groundRot, litF, litC, List.map_append]

theorem addIndex_lit (a c : Nat) : addIndex (.lit a) (.lit c) = .lit (a + c) := by
  unfold addIndex
  split <;> simp_all

theorem next_lit (a : Nat) : next (.lit a) = .lit (a + 1) := addIndex_lit a 1

section Elements

variable (genv : PPMGadgetEnv) (f : Nat) (base : GExpr) (am : AMap)

theorem sc_prep (sp : MagicSpecies) (a : GExpr) (hs : (sp == MagicSpecies.cczState) = false) :
    inlineAt genv (f + 1) base am (.prepMagic sp a) =
      some (.prepMagic sp base, addIndex base (.lit 1), (a, base) :: am) := by
  simp [inlineAt, hs]

theorem sc_measP (P P' : List PFactorS) (d : CSite) (h : axis am P = some P') :
    inlineAt genv (f + 1) base am (.measP P d) = some (.measP P' d, base, am) := by
  simp [inlineAt, h]

theorem sc_frameP (P : List PFactorS) (hq : ∀ x ∈ P, x.reg = .q) :
    inlineAt genv (f + 1) base am (.frameP P) = some (.frameP P, base, am) := by
  simp [inlineAt, axis_data am P hq]

theorem sc_condFrame (c : CSite) (P : List PFactorS) (hq : ∀ x ∈ P, x.reg = .q) :
    inlineAt genv (f + 2) base am (.cond c (.frameP P)) = some (.cond c (.frameP P), base, []) := by
  simp [inlineAt, axis_data am P hq, readsAnc_frameP_data hq]

theorem sc_condQuarter (c : CSite) (b m2 m3 : GExpr) (q : RotSym)
    (hq : ∀ x ∈ q.axis, x.reg = .q) :
    inlineAt genv (f + 17) base am
        (.cond c (QParamPPMAST.seqAll (NamedQuarterAllocation.instructions b m2 m3 q))) =
      some (.cond c (QParamPPMAST.seqAll (NamedQuarterAllocation.instructions base m2 m3 q)),
        next base, []) := by
  have h := namedQuarter_inline genv f base b m2 m3 am q hq
  show (inlineAt genv (f + 16) base am _).bind _ = _
  rw [h]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, next]
  rw [addIndex_lit_beq base one_ne_zero]
  rfl

theorem scopeL_cons {F : Nat} {p p' : QParamPPMAST} {ps : List QParamPPMAST} {b1 : GExpr}
    {am1 : AMap} (h : inlineAt genv F base am p = some (p', b1, am1)) :
    scopeL genv F base am (p :: ps) =
      (scopeL genv F b1 am1 ps).map (fun r ↦ (p' :: r.1, r.2.1, r.2.2)) := by
  simp only [scopeL, Option.bind_eq_bind, h, Option.bind_some]
  cases scopeL genv F b1 am1 ps <;> rfl

end Elements

theorem scopeL_nil (genv : PPMGadgetEnv) (F : Nat) (base : GExpr) (am : AMap) :
    scopeL genv F base am [] = some ([], base, am) := rfl

/-- The scoper on a named quarter, one instruction at a time. -/
theorem scopeL_quarter (genv : PPMGadgetEnv) (F bb : Nat) (am : AMap) (a m0 m1 : GExpr)
    (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q) :
    scopeL genv (F + 17) (.lit bb) am (NamedQuarterAllocation.instructions a m0 m1 r) =
      some (NamedQuarterAllocation.instructions (.lit bb) m0 m1 r, .lit (bb + 1), []) := by
  have e1 : inlineAt genv (F + 17) (.lit bb) am (.prepMagic .yState a) =
      some (.prepMagic .yState (.lit bb), .lit (bb + 1), (a, .lit bb) :: am) := by
    rw [← addIndex_lit]; exact sc_prep genv (F + 16) (.lit bb) am .yState a rfl
  have e2 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
      (.measP (r.axis ++ [⟨a, .z, .anc⟩]) ⟨m0, .m⟩) = _ :=
    sc_measP genv (F + 16) (.lit (bb + 1)) ((a, .lit bb) :: am)
      (r.axis ++ [⟨a, .z, .anc⟩]) _ ⟨m0, .m⟩ (axis_joint am a (.lit bb) r.axis hq)
  have e3 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
      (.measP [⟨a, .x, .anc⟩] ⟨m1, .m⟩) = _ :=
    sc_measP genv (F + 16) (.lit (bb + 1)) ((a, .lit bb) :: am)
      [⟨a, .x, .anc⟩] _ ⟨m1, .m⟩ (axis_anc am a (.lit bb) .x)
  have e4 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
      (.cond ⟨m0, .m⟩ (.frameP r.axis)) = _ :=
    sc_condFrame genv (F + 15) (.lit (bb + 1)) ((a, .lit bb) :: am) ⟨m0, .m⟩ r.axis hq
  have e5 : inlineAt genv (F + 17) (.lit (bb + 1)) [] (.cond ⟨m1, .m⟩ (.frameP r.axis)) = _ :=
    sc_condFrame genv (F + 15) (.lit (bb + 1)) [] ⟨m1, .m⟩ r.axis hq
  have e6 : inlineAt genv (F + 17) (.lit (bb + 1)) [] (.frameP r.axis) = _ :=
    sc_frameP genv (F + 16) (.lit (bb + 1)) [] r.axis hq
  cases hn : r.neg <;>
    simp only [NamedQuarterAllocation.instructions, hn, List.cons_append, List.nil_append,
      List.append_nil, if_true, if_false, Bool.false_eq_true, scopeL_cons genv _ _ e1,
      scopeL_cons genv _ _ e2, scopeL_cons genv _ _ e3, scopeL_cons genv _ _ e4,
      scopeL_cons genv _ _ e5, scopeL_cons genv _ _ e6, scopeL_nil, Option.map_some]

/-- **The scoper on a ground template**: the preparations take the scoper's sites `bb, bb+1, …`;
nothing else changes. -/
theorem scopeL_tmpl (genv : PPMGadgetEnv) (F bb : Nat) (am : AMap) (a b c : GExpr)
    (m : Nat → GExpr) (r : RotSym) (hd : PrimitiveRotation.depth r ≤ 3)
    (hq : ∀ f ∈ r.axis, f.reg = .q) :
    scopeL genv (F + 17) (.lit bb) am (tmplList a b c m r) =
      some (tmplList (.lit bb) (.lit (bb + 1)) (.lit (bb + 2)) m r,
        .lit (bb + ScopedPrimitiveRotation.preparationCount r),
        ScopedPrimitiveRotation.nextMap am r) := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz <;>
    simp only [tmplList, ScopedPrimitiveRotation.preparationCount,
      ScopedPrimitiveRotation.nextMap, hz]
  · rfl
  · have e : inlineAt genv (F + 17) (.lit bb) am (.frameP r.axis) = _ :=
      sc_frameP genv (F + 16) (.lit bb) am r.axis hq
    simp only [scopeL_cons genv _ _ e, scopeL_nil, Option.map_some, Nat.add_zero]
  · exact scopeL_quarter genv F bb am a (m 0) (m 1) r hq
  · have e1 : inlineAt genv (F + 17) (.lit bb) am (.prepMagic .tState a) =
        some (.prepMagic .tState (.lit bb), .lit (bb + 1), (a, .lit bb) :: am) := by
      rw [← addIndex_lit]; exact sc_prep genv (F + 16) (.lit bb) am .tState a rfl
    have e2 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
        (.measP (r.axis ++ [⟨a, .z, .anc⟩]) ⟨m 0, .m⟩) = _ :=
      sc_measP genv (F + 16) (.lit (bb + 1)) ((a, .lit bb) :: am)
        (r.axis ++ [⟨a, .z, .anc⟩]) _ ⟨m 0, .m⟩ (axis_joint am a (.lit bb) r.axis hq)
    have e3 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
        (.measP [⟨a, .x, .anc⟩] ⟨m 1, .m⟩) = _ :=
      sc_measP genv (F + 16) (.lit (bb + 1)) ((a, .lit bb) :: am)
        [⟨a, .x, .anc⟩] _ ⟨m 1, .m⟩ (axis_anc am a (.lit bb) .x)
    have e4 : inlineAt genv (F + 17) (.lit (bb + 1)) ((a, .lit bb) :: am)
        (.cond ⟨m 1, .m⟩ (.frameP r.axis)) = _ :=
      sc_condFrame genv (F + 15) (.lit (bb + 1)) ((a, .lit bb) :: am) ⟨m 1, .m⟩ r.axis hq
    have e5 : inlineAt genv (F + 17) (.lit (bb + 1)) []
        (.cond ⟨m 0, .m⟩ (QParamPPMAST.seqAll
          (NamedQuarterAllocation.instructions b (m 2) (m 3) ⟨false, .lit 2, r.axis⟩))) =
        some (.cond ⟨m 0, .m⟩ (QParamPPMAST.seqAll (NamedQuarterAllocation.instructions
          (.lit (bb + 1)) (m 2) (m 3) ⟨false, .lit 2, r.axis⟩)), .lit (bb + 2), []) := by
      rw [sc_condQuarter genv F (.lit (bb + 1)) [] ⟨m 0, .m⟩ b (m 2) (m 3)
        ⟨false, .lit 2, r.axis⟩ hq, next_lit]
    have tail := scopeL_quarter genv F (bb + 2) [] c (m 4) (m 5) ⟨true, .lit 2, r.axis⟩ hq
    cases hn : r.neg <;>
      simp only [NamedTAllocation.instructions, hn, List.cons_append, List.nil_append,
        List.append_nil, if_true, if_false, Bool.false_eq_true, scopeL_cons genv _ _ e1,
        scopeL_cons genv _ _ e2, scopeL_cons genv _ _ e3, scopeL_cons genv _ _ e4,
        scopeL_cons genv _ _ e5, scopeL_nil, Option.map_some, tail, Nat.add_assoc]

section Alloc

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamPPM.PauliBasisPin (groundAxis)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- The allocator state after a template instance with keys `m`. -/
def tmplAfter (cfg : Placement) (st : ACursor) (m : Nat → GExpr) (r : RotSym) : ACursor :=
  match PrimitiveRotation.depth r with
  | 2 => NamedQuarterAllocation.after cfg st (m 0) (m 1)
  | 3 => NamedTAllocation.after cfg st (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) r.neg
  | _ => st

/-- **A scoped template means the primitive command at its first site**, for any keys whose
paired writes are distinct. -/
theorem tmpl_allocated (cfg : Placement) (st : ACursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (bb : Nat) (m : Nat → GExpr) (r : RotSym)
    (hd : PrimitiveRotation.depth r ≤ 3)
    (h01 : m 0 ≠ m 1) (h23 : m 2 ≠ m 3) (h45 : m 4 ≠ m 5) :
    AllocatedAs cfg st (tmplAfter cfg st m r) ae dim env
      (QParamPPMAST.seqAll (tmplList (.lit bb) (.lit (bb + 1)) (.lit (bb + 2)) m r))
      (PrimitiveRotation.command cfg st env ae (.lit bb) dim r) := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simp only [tmplList, tmplAfter, PrimitiveRotation.command, hz, QParamPPMAST.seqAll]
    exact AllocatedAs.nop cfg st ae dim env
  · simp only [tmplList, tmplAfter, PrimitiveRotation.command, hz, QParamPPMAST.seqAll]
    exact GenericRotationAllocation.frame_allocated cfg st ae dim env r.axis
  · simp only [tmplList, tmplAfter, PrimitiveRotation.command, hz]
    exact NamedQuarterAllocation.allocated cfg st ae dim env (.lit bb) _ _ h01 r
  · have ha := NamedTAllocation.allocated cfg st ae dim env (.lit bb) (.lit (bb + 1))
      (.lit (bb + 2)) _ _ _ _ _ _ h01 h23 h45 r
    have hh := ha.congr (fun ρ ↦ (PrimitiveRelocation.injection cfg cfg st st ae ae dim env
      env (.lit bb) (.lit (bb + 1)) (.lit (bb + 2)) (.lit bb) (.add (.lit bb) (.lit 1))
      (.add (.lit bb) (.lit 2)) r r rfl rfl rfl
      (by simp only [nexpr_eval])
      (fun _ ↦ by simp only [nexpr_eval]) rfl rfl ρ).symm)
    simpa only [tmplList, tmplAfter, PrimitiveRotation.command, hz] using hh

theorem tmplAfter_base (cfg : Placement) (st : ACursor) (ae : ArrEnv) (env : VarEnv)
    (m : Nat → GExpr) (r : RotSym) (hd : PrimitiveRotation.depth r ≤ 3) :
    (tmplAfter cfg st m r).base.eval env ae =
      st.base.eval env ae + 3 * ScopedPrimitiveRotation.preparationCount r := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz <;>
    simp only [tmplAfter, ScopedPrimitiveRotation.preparationCount, hz]
  · simp
  · simp
  · simp [NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
      GenericRotationAllocation.afterPrep, nexpr_eval]
  · rw [NamedTAllocation.after_base]
    cases r.neg <;> simp

theorem primAfter_base (cfg : Placement) (st : ACursor) (ae : ArrEnv) (env : VarEnv)
    (r : RotSym) (hd : PrimitiveRotation.depth r ≤ 3) :
    (PrimitiveRotation.after cfg st r).base.eval env ae =
      st.base.eval env ae + 3 * ScopedPrimitiveRotation.preparationCount r := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz <;>
    simp only [PrimitiveRotation.after, ScopedPrimitiveRotation.preparationCount, hz]
  · simp
  · simp
  · simp [TInjectionPin.quarterCursor, TInjectionPin.advance, nexpr_eval]
  · cases r.neg <;> simp [TInjectionPin.injectionCursor, TInjectionPin.prefixCursor,
      TInjectionPin.quarterCursor, TInjectionPin.advance, nexpr_eval]

/-- An index that no parameter reaches. -/
def ClosedE (ae : ArrEnv) (e : GExpr) : Prop := ∀ env : VarEnv, e.eval env ae = e.eval [] ae

/-- A placement that no parameter reaches. -/
structure ClosedCfg (cfg : Placement) (ae : ArrEnv) : Prop where
  anc : ClosedE ae cfg.ancBase
  mrec : ClosedE ae cfg.mBase
  meas : ClosedE ae cfg.measAnc
  data : ClosedE ae cfg.dataOff

theorem groundAxis_ground (cfg : Placement) (ae : ArrEnv) (env : VarEnv)
    (hc : ClosedCfg cfg ae) (P : List PFactorS) :
    groundAxis cfg.ancBase cfg.dataOff ae [] (P.map (litF env ae)) =
      groundAxis cfg.ancBase cfg.dataOff ae env P := by
  simp only [groundAxis, List.map_map]
  refine List.map_congr_left (fun f _ ↦ ?_)
  simp only [Function.comp, litF, litE, FormalRV.QParamPPM.ToCirc.wireOf]
  cases f.reg <;> simp [nexpr_eval, (hc.anc env).symm, (hc.data env).symm]

/-- **The ground command is the checked command**, relocated across environment and axis
spelling. -/
theorem ground_command (cfg : Placement) (ae : ArrEnv) (hc : ClosedCfg cfg ae)
    (stN stL : ACursor) (dim : Nat) (env : VarEnv) (bb : Nat) (site : GExpr) (r : RotSym)
    (hsite : site.eval env ae = bb)
    (hst : cfg.mBase.eval [] ae + stN.base.eval [] ae =
      cfg.mBase.eval env ae + stL.base.eval env ae) (ρ : DensityMat dim) :
    c_eval (PrimitiveRotation.command cfg stN [] ae (.lit bb) dim (groundRot env ae r)) ρ =
      c_eval (PrimitiveRotation.command cfg stL env ae site dim r) ρ :=
  PrimitiveRelocation.command cfg cfg stN stL ae ae dim [] env (.lit bb) site
    (groundRot env ae r) r rfl rfl (groundAxis_ground cfg ae env hc r.axis)
    (by simp only [nexpr_eval, hsite, hc.anc env]) hst (hc.meas env).symm ρ

end Alloc

/-! ## A whole block -/

theorem Inst.nop_inv {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {B : List QParamPPMAST}
    (h : Inst genv ae env .nop B) : B = [] :=
  Inst.unique h ⟨1, rfl⟩

theorem Inst.seqAll_cons {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {x : QParamPPMAST}
    {L A B : List QParamPPMAST} (hx : Inst genv ae env x A)
    (hL : Inst genv ae env (QParamPPMAST.seqAll L) B) :
    Inst genv ae env (QParamPPMAST.seqAll (x :: L)) (A ++ B) := by
  cases L with
  | nil =>
    rw [Inst.nop_inv hL, List.append_nil]
    simpa [QParamPPMAST.seqAll] using hx
  | cons y L =>
    obtain ⟨f, hf⟩ := hx
    obtain ⟨g, hg⟩ := hL
    refine ⟨max f g + 1, ?_⟩
    show inst genv ae (max f g + 1) env (.app x (QParamPPMAST.seqAll (y :: L))) = _
    simp only [inst, Option.bind_eq_bind,
      inst_mono genv ae f env x A hf _ (le_max_left _ _),
      inst_mono genv ae g env _ B hg _ (le_max_right _ _), Option.bind_some, Option.pure_def]

section Block

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.ExactRunComposition (commandFrom)
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (stages rightCommand)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable (env : VarEnv) (ae : ArrEnv)

/-- The ground keys of the template at record offset `mn`. -/
def gkeys (recd : GExpr) (mn : Nat) : Nat → GExpr :=
  fun k ↦ litE env ae (keyOf (.add recd (.lit mn)) k)

theorem gkeys_distinct (recd : GExpr) (mn : Nat) :
    gkeys env ae recd mn 0 ≠ gkeys env ae recd mn 1 ∧
    gkeys env ae recd mn 2 ≠ gkeys env ae recd mn 3 ∧
    gkeys env ae recd mn 4 ≠ gkeys env ae recd mn 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [gkeys, litE, keyOf, nexpr_eval]

/-- A P6 block at a parameter point. -/
def groundBlock (σ : Cursor) : Nat → Nat → List RotSym → List QParamPPMAST
  | _, _, [] => []
  | n, mn, r :: rs =>
      tmplList (litE env ae (.add σ.anc (.lit n))) (litE env ae (.add (.add σ.anc (.lit n)) (.lit 1)))
        (litE env ae (.add (.add σ.anc (.lit n)) (.lit 2))) (gkeys env ae σ.recd mn)
        (groundRot env ae r) ++
      groundBlock σ (n + (select r).anc) (mn + (select r).recs) rs

/-- The scoped block: the preparations at the scoper's sites. -/
def scopedBlock (recd : GExpr) : Nat → Nat → List RotSym → List QParamPPMAST
  | _, _, [] => []
  | bb, mn, r :: rs =>
      tmplList (.lit bb) (.lit (bb + 1)) (.lit (bb + 2)) (gkeys env ae recd mn)
        (groundRot env ae r) ++
      scopedBlock recd (bb + ScopedPrimitiveRotation.preparationCount r) (mn + (select r).recs) rs

/-- The allocator state after a scoped block. -/
def blockAfter (cfg : Placement) (recd : GExpr) : ACursor → Nat → List RotSym → ACursor
  | st, _, [] => st
  | st, mn, r :: rs =>
      blockAfter cfg recd (tmplAfter cfg st (gkeys env ae recd mn) (groundRot env ae r))
        (mn + (select r).recs) rs

/-- **A P6 block at a parameter point** is its templates, every index evaluated. -/
theorem inst_block (genv : PPMGadgetEnv) (σ : Cursor) :
    ∀ (rs : List RotSym) (n mn : Nat),
      (∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) →
      Inst genv ae env (QParamPPMAST.seqAll (blockList σ n mn (rs.map select)))
        (groundBlock env ae σ n mn rs)
  | [], _, _, _ => ⟨1, rfl⟩
  | r :: rs, n, mn, hp => by
      have hr := hp r (by simp)
      simp only [List.map_cons, blockList, groundBlock]
      refine Inst.seqAll_cons ?_ (inst_block genv σ rs _ _ (fun x hx ↦ hp x (by simp [hx])))
      rw [inst_eq_tmplList _ _ r hr.1 hr.2]
      exact ⟨16, by simpa [gkeys] using inst_tmpl genv ae env 0 _ _ _ (keyOf _) r hr.2⟩

/-- **The scoper on a ground block.** -/
theorem scopeL_block (genv : PPMGadgetEnv) (F : Nat) (σ : Cursor) :
    ∀ (rs : List RotSym) (n mn bb : Nat) (am : AMap),
      (∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) →
      (∀ r ∈ rs, ∀ f ∈ r.axis, f.reg = .q) →
      scopeL genv (F + 17) (.lit bb) am (groundBlock env ae σ n mn rs) =
        some (scopedBlock env ae σ.recd bb mn rs,
          .lit (bb + ScopedRunAllocation.preparationCount rs), ScopedRunAllocation.finalMap am rs)
  | [], _, _, bb, am, _, _ => by simp [groundBlock, scopedBlock, scopeL_nil,
      ScopedRunAllocation.preparationCount, ScopedRunAllocation.finalMap]
  | r :: rs, n, mn, bb, am, hp, hq => by
      have hr := hp r (by simp)
      have h1 := scopeL_tmpl genv F bb am (litE env ae (.add σ.anc (.lit n)))
        (litE env ae (.add (.add σ.anc (.lit n)) (.lit 1)))
        (litE env ae (.add (.add σ.anc (.lit n)) (.lit 2))) (gkeys env ae σ.recd mn)
        (groundRot env ae r) hr.2 (groundRot_q env ae r (hq r (by simp)))
      have h2 := scopeL_block genv F σ rs (n + (select r).anc) (mn + (select r).recs)
        (bb + ScopedPrimitiveRotation.preparationCount r)
        (ScopedPrimitiveRotation.nextMap am r) (fun x hx ↦ hp x (by simp [hx]))
        (fun x hx ↦ hq x (by simp [hx]))
      have h := scopeL_append genv (F + 17) _ _ _ _ _ _ _ _ _ _ h1 h2
      simpa [groundBlock, scopedBlock, ScopedRunAllocation.preparationCount,
        ScopedRunAllocation.finalMap, Nat.add_assoc] using h

theorem blockAfter_base (cfg : Placement) (recd : GExpr) (e : VarEnv) :
    ∀ (rs : List RotSym) (st : ACursor) (mn : Nat),
      (∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) →
      (blockAfter env ae cfg recd st mn rs).base.eval e ae =
        st.base.eval e ae + 3 * ScopedRunAllocation.preparationCount rs
  | [], st, _, _ => by simp [blockAfter, ScopedRunAllocation.preparationCount]
  | r :: rs, st, mn, hp => by
      have hr := hp r (by simp)
      simp only [blockAfter]
      rw [blockAfter_base cfg recd e rs _ _ (fun x hx ↦ hp x (by simp [hx])),
        tmplAfter_base cfg st ae e _ (groundRot env ae r) hr.2, prep_groundRot]
      simp [ScopedRunAllocation.preparationCount, ScopedPrimitiveRotation.preparationCount,
        Nat.mul_add, Nat.add_assoc]

/-- **A scoped ground block denotes the checked run command**, relocated from the empty
environment with evaluated axes to the parameter point with symbolic ones. -/
theorem groundBlock_allocated (cfg : Placement) (hc : ClosedCfg cfg ae) (dim : Nat)
    (recd : GExpr) :
    ∀ (rs : List RotSym) (bb mn : Nat) (stN stL : ACursor) (site : GExpr),
      (∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) →
      site.eval env ae = bb →
      cfg.mBase.eval [] ae + stN.base.eval [] ae = cfg.mBase.eval env ae + stL.base.eval env ae →
      AllocatedAs cfg stN (blockAfter env ae cfg recd stN mn rs) ae dim []
        (QParamPPMAST.seqAll (scopedBlock env ae recd bb mn rs))
        (rightCommand (stages cfg env ae dim (ScopedRunAllocation.items cfg site stL rs)))
  | [], _, _, stN, _, _, _, _, _ => by
      simpa [scopedBlock, blockAfter, ScopedRunAllocation.items, stages, rightCommand,
        QParamPPMAST.seqAll] using AllocatedAs.nop cfg stN ae dim []
  | r :: rs, bb, mn, stN, stL, site, hp, hsite, hst => by
      have hr := hp r (by simp)
      obtain ⟨h01, h23, h45⟩ := gkeys_distinct env ae recd mn
      have hhead := (tmpl_allocated cfg stN ae dim [] bb (gkeys env ae recd mn) (groundRot env ae r)
        hr.2 h01 h23 h45).congr (fun ρ ↦
          (ground_command cfg ae hc stN stL dim env bb site r hsite hst ρ).symm)
      have htail := groundBlock_allocated cfg hc dim recd rs
        (bb + ScopedPrimitiveRotation.preparationCount r) (mn + (select r).recs)
        (tmplAfter cfg stN (gkeys env ae recd mn) (groundRot env ae r))
        (PrimitiveRotation.after cfg stL r) (ScopedPrimitiveRotation.nextBase site r)
        (fun x hx ↦ hp x (by simp [hx]))
        (by rw [ScopedPrimitiveRotation.nextBase_eval, hsite])
        (by rw [tmplAfter_base cfg stN ae [] _ (groundRot env ae r) hr.2,
              primAfter_base cfg stL ae env r hr.2, prep_groundRot]
            omega)
      have happ := QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hhead htail
      simp only [scopedBlock, blockAfter]
      cases rs with
      | nil =>
          refine happ.congr (fun ρ ↦ ?_)
          simp [ScopedRunAllocation.items, stages, rightCommand, PrimitiveRotation.step]
      | cons s ss =>
          simpa [ScopedRunAllocation.items, stages, rightCommand, PrimitiveRotation.step]
            using happ

end Block

/-! ## The run leaf -/

section RunLeaf

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.QParam (depth)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged command junk runFactor)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (ancStart recordStart)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount finalMap)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- A checked run executes to the same channel at every sufficient fuel. -/
theorem run_gat (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (c : Circ)
    (Cs : BaseCom dim) (hc : check dim env ae off c = true)
    (h : SourceExecution.At gs (depth c) ae dim env off c Cs) :
    GAt gs ae dim env off c Cs := by
  have hadmit := RunCertificateProducer.checked dim env ae off c hc
  have hsrc : c.toBaseCom ae dim env off = some Cs :=
    (hadmit.source_uniform gs (depth c) le_rfl env).symm.trans (h env)
  exact ⟨depth c, fun g hg reader ↦ (hadmit.source_uniform gs g hg reader).trans hsrc⟩

/-- **The run leaf at a parameter point.**  A maximal source run `c`, compiled by P3–P6,
instantiated at the parameter point and scoped by the VM, is a ground packet.  The admission is
the existing run packet's: the run check, the backend check, and four scalar layout bounds. -/
theorem run_gp (gs : GadgetEnv) (genv : PPMGadgetEnv) (cfg : Placement) (ae : ArrEnv)
    (hcfg : ClosedCfg cfg ae) (st : ACursor) (hst : ClosedE ae st.base) (dim D : Nat)
    (env : VarEnv) (bb : Nat) (σ : Cursor) (n mn : Nat) (am : AMap) (c : Circ) (F : Nat)
    (hcheck : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hb : ScopedCheckedRunIntervals.backendCheck c = true)
    (hda : D ≤ ancStart cfg env ae (.lit bb))
    (har : ancStart cfg env ae (.lit bb) + preparationCount (merged c) ≤
      recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤
      cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae < dim) :
    Inst genv ae env (QParamPPMAST.seqAll (blockList σ n mn ((merged c).map select)))
        (groundBlock env ae σ n mn (merged c)) ∧
      scopeL genv (F + 17) (.lit bb) am (groundBlock env ae σ n mn (merged c)) =
        some (scopedBlock env ae σ.recd bb mn (merged c),
          .lit (bb + preparationCount (merged c)), finalMap am (merged c)) ∧
      ∃ Cs, GP gs cfg st (blockAfter env ae cfg σ.recd st mn (merged c)) ae dim env
        (cfg.dataOff.eval env ae) D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
        (recordStart cfg st env ae + 3 * preparationCount (merged c)) c
        (scopedBlock env ae σ.recd bb mn (merged c))
        (command cfg st env ae dim (.lit bb) c) Cs 0 := by
  have hl := ScopedCheckedRunIntervals.layout cfg st env ae dim D (.lit bb) c hcheck hb hda har
    hrm hm
  obtain ⟨Cs, _, _, pk⟩ := ScopedCheckedRun.packet gs (depth c) [] ((merged c).length + 16)
    cfg st env ae dim D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
    (recordStart cfg st env ae + 3 * preparationCount (merged c)) (.lit bb) (.lit 0) [] c
    (List.range D) le_rfl le_rfl hcheck hl.ready (by omega) (by omega) hrm hm hl.clean
    hl.touched
  have hp := ScopedCheckedRun.rotation_property cfg st (.lit bb) c
    (fun r ↦ closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) hl.ready.primitive
  have hq := ScopedCheckedRun.rotation_property cfg st (.lit bb) c
    (fun r ↦ ∀ f ∈ r.axis, f.reg = .q) (fun i hi ↦ (hl.ready.valid i hi).quantum)
  have hdim := CheckedRunFreshness.check_mono (show D ≤ dim by
    unfold ancStart at hda har; omega) hcheck
  have hadmit := RunCertificateProducer.checked dim env ae _ c hdim
  have hsrc : c.toBaseCom ae dim env (cfg.dataOff.eval env ae) = some Cs :=
    (hadmit.source_uniform gs (depth c) le_rfl env).symm.trans (pk.source env)
  have hinv : Invis D (junk cfg st env ae dim (.lit bb) c) :=
    invis_runJunk cfg st env ae (.lit bb) c (fun i hi w hw ↦ by
      have := hl.touched i hi w hw
      exact ⟨this.1, by omega⟩)
  refine ⟨inst_block env ae genv σ (merged c) n mn hp,
    scopeL_block env ae genv F σ (merged c) n mn bb am hp hq, Cs,
    run_gat gs ae dim env _ c Cs hdim pk.source, ?_,
    OCapsule.of_exact pk.region.to_exact hinv (comOK_admitted le_rfl hadmit hsrc)⟩
  have ha := groundBlock_allocated env ae cfg hcfg dim σ.recd (merged c) bb mn st st (.lit bb) hp
    rfl (by rw [hcfg.mrec env, hst env])
  exact ha.congr fun ρ ↦ PrimitiveRunAllocation.commandFrom_channel _ Com.cskip ρ

end RunLeaf

end FormalRV.Descent.Passes
