import FormalRV.Descent.Passes.Ground.GroundBudget
import FormalRV.Descent.Passes.Kernel
import FormalRV.Descent.Passes.Ground.GroundParity

/-!
# The pass chain is sound at every parameter point

The main theorem of the channel semantics of P3–P6, for the fragment of straight-line runs,
measurements, placements (`embed`), compile-time branches and the three loop forms: at every
parameter point where the source is admitted, the printed compilation, instantiated and scoped by
the VM, and the source are the three columns of one ground packet — up to junk on fresh
resources, within the synthesis budget of the instantiated program (`budget`).  Synthesis
requests are resolved at the parameter point by the policy (`rsv`).  Calls enter through a call
rule (`CallSound`); retained-record branches (`cond`) are outside this fragment, their admission
is `False`, so the theorem makes no claim about them.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-! ## The template IR of a rotation IR -/

/-- P5 ∘ P4 on one run. -/
def tir (r : Run) : Block := (mergeRun r).rots.map select

theorem tir_faithful {r : Run} (h : r.Faithful) : tir r = (merged r.src).map select := by
  simp only [tir, mergeRun, merged, h.1, h.2]

theorem mapLeaves_comp {L L' L'' : Type} (f : L → L') (g : L' → L'') :
    (∀ i : Item L, (i.mapLeaves f).mapLeaves g = i.mapLeaves (g ∘ f)) ∧
    (∀ is : List (Item L), Item.mapLeavesList g (Item.mapLeavesList f is) =
      Item.mapLeavesList (g ∘ f) is) := by
  constructor
  · intro i
    induction i using Item.rec
      (motive_2 := fun is ↦ Item.mapLeavesList g (Item.mapLeavesList f is) =
        Item.mapLeavesList (g ∘ f) is) with
    | leaf l => rfl
    | meas q k => rfl
    | call g as m => rfl
    | cond s b ih => simp [Item.mapLeaves, ih]
    | embed o b ih => simp [Item.mapLeaves, ih]
    | loop κ v lo hi b ih => simp [Item.mapLeaves, ih]
    | ite p x y ihx ihy => simp [Item.mapLeaves, ihx, ihy]
    | condPar v n s q b ih => simp [Item.mapLeaves, ih]
    | nil => rfl
    | cons i is ih ihs => simp [ih, ihs]
  · intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [Item.mapLeavesList_cons, ih]
      congr 1
      induction i using Item.rec
        (motive_2 := fun is ↦ Item.mapLeavesList g (Item.mapLeavesList f is) =
          Item.mapLeavesList (g ∘ f) is) with
      | leaf l => rfl
      | meas q k => rfl
      | call g as m => rfl
      | cond s b ih => simp [Item.mapLeaves, ih]
      | embed o b ih => simp [Item.mapLeaves, ih]
      | loop κ v lo hi b ih => simp [Item.mapLeaves, ih]
      | ite p x y ihx ihy => simp [Item.mapLeaves, ihx, ihy]
      | condPar v n s q b ih => simp [Item.mapLeaves, ih]
      | nil => rfl
      | cons i is ih ihs => simp [ih, ihs]

theorem selectIR_merge (R : RotIR) : selectIR (merge R) = Item.mapLeavesList tir R :=
  (mapLeaves_comp mergeRun (fun r ↦ r.rots.map select)).2 R

theorem rotsOf_append (ps qs : List Run) : rotsOf (ps ++ qs) = rotsOf ps ++ rotsOf qs := by
  simp [rotsOf]

/-! ## Instantiating structure -/

theorem Inst.app {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {a b : QParamPPMAST}
    {A B : List QParamPPMAST} (ha : Inst genv ae env a A) (hb : Inst genv ae env b B) :
    Inst genv ae env (.app a b) (A ++ B) := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine ⟨max f g + 1, ?_⟩
  simp only [inst, Option.bind_eq_bind, inst_mono genv ae f env a A hf _ (le_max_left _ _),
    inst_mono genv ae g env b B hg _ (le_max_right _ _), Option.bind_some, Option.pure_def]

theorem Inst.embed {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {o : GExpr}
    {b : QParamPPMAST} {B : List QParamPPMAST} (hb : Inst genv ae env b B) :
    Inst genv ae env (.embed o b) [.embed (litE env ae o) (QParamPPMAST.seqAll B)] := by
  obtain ⟨f, hf⟩ := hb
  exact ⟨f + 1, by simp [inst, hf]⟩

theorem Inst.cond {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {c : CSite}
    {b : QParamPPMAST} {B : List QParamPPMAST} (hb : Inst genv ae env b B) :
    Inst genv ae env (.cond c b) [.cond (litC env ae c) (QParamPPMAST.seqAll B)] := by
  obtain ⟨f, hf⟩ := hb
  exact ⟨f + 1, by simp [inst, hf]⟩

theorem Inst.condNot {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {c : CSite}
    {b : QParamPPMAST} {B : List QParamPPMAST} (hb : Inst genv ae env b B) :
    Inst genv ae env (.condNot c b) [.condNot (litC env ae c) (QParamPPMAST.seqAll B)] := by
  obtain ⟨f, hf⟩ := hb
  exact ⟨f + 1, by simp [inst, hf]⟩

theorem Inst.ite {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {p : GPred}
    {x y : QParamPPMAST} {L : List QParamPPMAST}
    (h : Inst genv ae env (if p.eval env ae then x else y) L) :
    Inst genv ae env (.ite p x y) L := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f + 1, ?_⟩
  simp only [inst]
  cases hp : p.eval env ae <;> simp_all

theorem instOver_of (genv : PPMGadgetEnv) (ae : ArrEnv) (f : Nat) (envOf : Nat → VarEnv)
    (b : QParamPPMAST) (L : Nat → List QParamPPMAST) :
    ∀ (ks : List Nat), (∀ k ∈ ks, inst genv ae f (envOf k) b = some (L k)) →
      instOver ks (fun k ↦ inst genv ae f (envOf k) b) = some (ks.flatMap L)
  | [], _ => rfl
  | k :: ks, h => by
      simp only [instOver, h k (by simp), Option.bind_eq_bind, Option.bind_some,
        instOver_of genv ae f envOf b L ks (fun j hj ↦ h j (by simp [hj])), Option.pure_def,
        List.flatMap_cons]

/-- Finitely many instantiations share one fuel. -/
theorem inst_uniform (genv : PPMGadgetEnv) (ae : ArrEnv) (envOf : Nat → VarEnv)
    (b : QParamPPMAST) (L : Nat → List QParamPPMAST) (ks : List Nat)
    (h : ∀ k ∈ ks, Inst genv ae (envOf k) b (L k)) :
    ∃ f, ∀ k ∈ ks, inst genv ae f (envOf k) b = some (L k) := by
  induction ks with
  | nil => exact ⟨0, by simp⟩
  | cons k ks ih =>
    obtain ⟨f, hf⟩ := ih (fun j hj ↦ h j (by simp [hj]))
    obtain ⟨g, hg⟩ := h k (by simp)
    refine ⟨max f g, fun j hj ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact inst_mono genv ae g _ b _ hg _ (le_max_right _ _)
    · exact inst_mono genv ae f _ b _ (hf j hj) _ (le_max_left _ _)

theorem Inst.forRange {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {v : String}
    {lo hi : GExpr} {b : QParamPPMAST} {L : Nat → List QParamPPMAST}
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      Inst genv ae ((v, lo.eval env ae + k) :: env) b (L k)) :
    Inst genv ae env (.forRange v lo hi b)
      ((List.range (hi.eval env ae - lo.eval env ae)).flatMap L) := by
  obtain ⟨f, hf⟩ := inst_uniform genv ae (fun k ↦ (v, lo.eval env ae + k) :: env) b L _
    (fun k hk ↦ h k (List.mem_range.mp hk))
  exact ⟨f + 1, instOver_of genv ae f _ b L _ hf⟩

theorem Inst.forRangeH {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {v : String}
    {lo hi : GExpr} {b : QParamPPMAST} {L : Nat → List QParamPPMAST}
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      Inst genv ae ((v, lo.eval env ae + k) :: env) b (L k)) :
    Inst genv ae env (.forRangeH v lo hi b)
      ((List.range (hi.eval env ae - lo.eval env ae)).flatMap L) := by
  obtain ⟨f, hf⟩ := inst_uniform genv ae (fun k ↦ (v, lo.eval env ae + k) :: env) b L _
    (fun k hk ↦ h k (List.mem_range.mp hk))
  exact ⟨f + 1, instOver_of genv ae f _ b L _ hf⟩

theorem Inst.forRangeDown {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {v : String}
    {hi : GExpr} {b : QParamPPMAST} {L : Nat → List QParamPPMAST}
    (h : ∀ k < hi.eval env ae, Inst genv ae ((v, k) :: env) b (L k)) :
    Inst genv ae env (.forRangeDown v hi b) ((List.range (hi.eval env ae)).reverse.flatMap L) := by
  obtain ⟨f, hf⟩ := inst_uniform genv ae (fun k ↦ (v, k) :: env) b L _
    (fun k hk ↦ h k (List.mem_range.mp (List.mem_reverse.mp hk)))
  exact ⟨f + 1, instOver_of genv ae f _ b L _ hf⟩

/-! ## Scoping a placement -/

theorem scopeL_embed (genv : PPMGadgetEnv) (F : Nat) (base : GExpr) (am : AMap) (o : Nat)
    (B B' : List QParamPPMAST) (b' : GExpr) (am' : AMap)
    (h : scopeL genv F base am B = some (B', b', am')) :
    scopeL genv (F + B.length + 2) base am [.embed (.lit o) (QParamPPMAST.seqAll B)] =
      some ([.embed (.lit o) (QParamPPMAST.seqAll B')], b', am') := by
  have hs := inlineAt_seqAll genv F B B' base b' am am' h
  have he : inlineAt genv (F + B.length + 2) base am (.embed (.lit o) (QParamPPMAST.seqAll B)) =
      some (.embed (.lit o) (QParamPPMAST.seqAll B'), b', am') := by
    show (inlineAt genv (F + B.length + 1) base am
      ((QParamPPMAST.seqAll B).substEWithAvoid ((GExpr.lit o).freeVars []) [])).bind _ = _
    rw [show (GExpr.lit o).freeVars [] = [] from rfl, substEWithAvoid_nil, hs]
    rfl
  simp only [scopeL_cons genv base am he, scopeL_nil, Option.map_some]

theorem scopeL_cond (genv : PPMGadgetEnv) (F : Nat) (base : GExpr) (am : AMap) (c : CSite)
    (B B' : List QParamPPMAST) (b' : GExpr) (am' : AMap)
    (h : scopeL genv F base am B = some (B', b', am')) :
    scopeL genv (F + B.length + 2) base am [.cond c (QParamPPMAST.seqAll B)] =
      some ([.cond c (QParamPPMAST.seqAll B')], b',
        if b' == base && readsAnc (QParamPPMAST.seqAll B) then am else []) := by
  have hs := inlineAt_seqAll genv F B B' base b' am am' h
  have he : inlineAt genv (F + B.length + 2) base am (.cond c (QParamPPMAST.seqAll B)) =
      some (.cond c (QParamPPMAST.seqAll B'), b',
        if b' == base && readsAnc (QParamPPMAST.seqAll B) then am else []) := by
    show (inlineAt genv (F + B.length + 1) base am (QParamPPMAST.seqAll B)).bind _ = _
    rw [hs]; rfl
  simp only [scopeL_cons genv base am he, scopeL_nil, Option.map_some]

/-! ## The layout and the claim -/

/-- The global layout at a parameter point: data below the ancilla band, the ancilla band (of
`Bmax` preparation sites) below the record band (of `Rmax` records), the parity workspace last. -/
structure GLayout (cfg : Placement) (ae : ArrEnv) (dim D Bmax Rmax : Nat) : Prop where
  closed : ClosedCfg cfg ae
  data : D ≤ cfg.ancBase.eval [] ae
  anc : cfg.ancBase.eval [] ae + Bmax ≤ cfg.mBase.eval [] ae
  recs : cfg.mBase.eval [] ae + Rmax ≤ cfg.measAnc.eval [] ae
  meas : cfg.measAnc.eval [] ae < dim

theorem GLayout.embed {cfg : Placement} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
    (h : GLayout cfg ae dim D Bmax Rmax) (o : Nat) :
    GLayout { cfg with dataOff := .add cfg.dataOff (.lit o) } ae dim D Bmax Rmax :=
  ⟨⟨h.closed.anc, h.closed.mrec, h.closed.meas, fun e ↦ by
      simp only [nexpr_eval, h.closed.data e]⟩, h.data, h.anc, h.recs, h.meas⟩

variable (gs : GadgetEnv) (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
variable (pol : Synthesis.Policy) (eps : Synthesis.Request → ℝ)

/-- **The claim for one fragment** at a parameter point, from a scoper base `bb` and an
allocator state `st`: the compiled fragment instantiates to a ground list `G`; its printed form's
synthesis requests resolve (`rsv`) and the result scopes; and once the fragment's end state fits
the layout, source and target are one ground packet within the synthesis budget of `G`.  The
allocation itself needs no layout, so it is stated outside that implication: it pins the end state
`st'`, and the fit becomes a computation. -/
def SoundR (L : VarEnv → Nat → Circ → BaseCom dim → Prop) (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap) (src : Circ)
    (out : QParamPPMAST) : Prop :=
  ∃ G, Inst genv ae env out G ∧ ∃ G', rsv pol (G.map measNorm) = some G' ∧
    ∃ (outs : List QParamPPMAST) (bb' : Nat) (am' : AMap) (st' : ACursor),
    (∃ F0, ∀ F, F0 ≤ F → scopeL genv F (.lit bb) am G' = some (outs, .lit bb', am')) ∧
    ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
    (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
    (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax → ∃ (Cp Cs : BaseCom dim) (ε : ℝ),
      ε ≤ budget eps G ∧
      GPR cfg st st' ae dim L env (cfg.dataOff.eval env ae) D (cfg.measAnc.eval [] ae)
        (cfg.mBase.eval [] ae + st.base.eval [] ae) (cfg.mBase.eval [] ae + st'.base.eval [] ae)
        src outs Cp Cs ε)

/-- **The claim for one fragment against the source's own execution**: `SoundR` at the relation
`GAt gs ae dim`. -/
abbrev Sound (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap) (src : Circ)
    (out : QParamPPMAST) : Prop :=
  SoundR genv ae dim D Bmax Rmax pol eps (GAt gs ae dim) cfg env st bb am src out

variable {L : VarEnv → Nat → Circ → BaseCom dim → Prop} [Lowers gs ae dim L]
include gs

/-- **The claim for the source's own execution is the claim for every lowering relation.**  A
leaf rule proved for `GAt` serves every form of the chain. -/
theorem SoundR.of_gat {cfg : Placement} {env : VarEnv} {st : ACursor} {bb : Nat} {am : AMap}
    {src : Circ} {out : QParamPPMAST}
    (h : Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am src out) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am src out := by
  obtain ⟨G, hi, G', hv, outs, b', a', s', hs, hc, hb, hr, ha, hg⟩ := h
  refine ⟨G, hi, G', hv, outs, b', a', s', hs, hc, hb, hr, ha, fun hB hR ↦ ?_⟩
  obtain ⟨P, S, ε, hε, g⟩ := hg hB hR
  exact ⟨P, S, ε, hε, GPR.of_gat g⟩

/-- Sequence: the budgets add. -/
theorem Sound.seq {cfg : Placement} {env : VarEnv} {st : ACursor} {bb : Nat} {am : AMap}
    {x y : Circ} {ox oy : QParamPPMAST}
    (h1 : SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am x ox)
    (h2 : ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am y oy) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.seq x y) (.app ox oy) := by
  obtain ⟨G1, hi1, G1', hv1, o1, b1, a1, s1, ⟨F1, hs1⟩, hc1, hb1, hr1, ⟨Q1, hq1⟩, hg1⟩ := h1
  obtain ⟨G2, hi2, G2', hv2, o2, b2, a2, s2, ⟨F2, hs2⟩, hc2, hb2, hr2, ⟨Q2, hq2⟩, hg2⟩ := h2 s1 b1 a1 hc1
  refine ⟨G1 ++ G2, hi1.app hi2, G1' ++ G2', by simpa using! rsv_append pol hv1 hv2,
    o1 ++ o2, b2, a2, s2, ⟨max F1 F2, fun F hF ↦ ?_⟩, hc2, by omega, by omega,
    ⟨_, QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hq1 hq2⟩, fun hB hR ↦ ?_⟩
  · simpa using! scopeL_append genv F _ _ _ _ _ _ _ _ _ _ (hs1 F (le_of_max_le_left hF))
      (hs2 F (le_of_max_le_right hF))
  · obtain ⟨P1, S1, e1, he1, g1⟩ := hg1 (by omega) (by omega)
    obtain ⟨P2, S2, e2, he2, g2⟩ := hg2 hB hR
    exact ⟨_, _, e1 + e2, by rw [budget_append]; linarith, g1.seq g2⟩

/-- A source equal up to association and `skip` units. -/
theorem Sound.source_congr {cfg : Placement} {env : VarEnv} {st : ACursor} {bb : Nat}
    {am : AMap} {x x' : Circ} {o : QParamPPMAST} (hx : SrcEquiv x x')
    (h : SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am x o) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am x' o := by
  obtain ⟨G, hi, G', hv, outs, b', a', s', hs, hc, hb, hr, ha, hg⟩ := h
  refine ⟨G, hi, G', hv, outs, b', a', s', hs, hc, hb, hr, ha, fun hB hR ↦ ?_⟩
  obtain ⟨P, S, ε, hε, g⟩ := hg hB hR
  obtain ⟨S', h', rel⟩ := Lowers.congr hx env _ S g.source
  exact ⟨P, S', ε, hε, g.source_congr h' rel⟩

/-- Pending exact runs, flushed, at block offsets `n mn`. -/
theorem pend_sound (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (σ : Cursor) (ps : List Run) (n mn : Nat) (st : ACursor) (bb : Nat) (am : AMap)
    (hst : ClosedE ae st.base)
    (hok : ∀ r ∈ ps, RunOK D env ae (cfg.dataOff.eval env ae) r.src) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL (ps.map .leaf))
      (QParamPPMAST.seqAll (blockList σ n mn ((rotsOf ps).map select))) := by
  have hp : ∀ x ∈ rotsOf ps, closedE x.exp = true ∧ PrimitiveRotation.depth x ≤ 3 := by
    intro x hx
    simp only [rotsOf, List.mem_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ScopedCheckedRunIntervals.backend_checked y.src (hok y hy).2 x hxy
  have hq : ∀ x ∈ rotsOf ps, ∀ f ∈ x.axis, f.reg = .q := by
    intro x hx
    simp only [rotsOf, List.mem_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact (ScopedCheckedRunIntervals.merged_axes D env ae _ y.src (hok y hy).1 x hxy).quantum
  have hb := blockAfter_base env ae cfg σ.recd [] (rotsOf ps) st mn hp
  have hfree := free_groundBlock env ae σ n mn (rotsOf ps)
  refine ⟨groundBlock env ae σ n mn (rotsOf ps), inst_block env ae genv σ _ n mn hp,
    groundBlock env ae σ n mn (rotsOf ps),
    by rw [measNorm_groundBlock]; exact rsv_free pol _ hfree,
    scopedBlock env ae σ.recd bb mn (rotsOf ps), bb + ScopedRunAllocation.preparationCount (rotsOf ps),
    ScopedRunAllocation.finalMap am (rotsOf ps), blockAfter env ae cfg σ.recd st mn (rotsOf ps),
    ⟨17, fun F hF ↦ ?_⟩, blockAfter_closed env ae cfg σ.recd _ st mn hp hst, by omega,
    by omega, ⟨_, groundBlock_allocated env ae cfg hL.closed dim σ.recd (rotsOf ps) bb mn st st
      (.lit bb) hp rfl (by rw [hL.closed.mrec env, hst env])⟩, fun hB hR ↦ ?_⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 17 := ⟨F - 17, by omega⟩
    exact scopeL_block env ae genv F σ _ n mn bb am hp hq
  · rw [hb] at hR
    obtain ⟨-, -, -, -, Cp, Cs, g⟩ := pend_gp gs genv cfg ae hL.closed dim D env σ 0 ps n mn bb
      st am hst hok hL.data (by have := hL.anc; omega) (by have := hL.recs; omega) hL.meas
    rw [hb]
    refine ⟨Cp, Cs, 0, by rw [budget_free eps _ hfree], ?_⟩
    simpa [Nat.add_assoc] using! GPR.of_gat (L := L) g

/-- `skip`. -/
theorem skip_sound (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am .skip .nop :=
  ⟨[], ⟨1, rfl⟩, [], rfl, [], bb, am, st, ⟨0, fun _ _ ↦ rfl⟩, hst, le_rfl, le_rfl,
    ⟨Com.cskip, AllocatedAs.nop cfg st ae dim []⟩, fun _ hR ↦ ⟨Com.cskip, Com.cskip, 0, by simp,
      GPR.skip st _ (by have := hL.data; have := hL.anc; omega) (by have := hL.recs; omega)
        hL.meas⟩⟩

/-- Sequence, for targets that are flat lists. -/
theorem Sound.seqAll {cfg : Placement} {env : VarEnv} {st : ACursor} {bb : Nat} {am : AMap}
    {x y : Circ} {A B : List QParamPPMAST}
    (h1 : SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am x (QParamPPMAST.seqAll A))
    (h2 : ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am y (QParamPPMAST.seqAll B)) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.seq x y)
      (QParamPPMAST.seqAll (A ++ B)) := by
  obtain ⟨G, hi, rest⟩ := Sound.seq gs genv ae dim D Bmax Rmax pol eps h1 h2
  obtain ⟨A', B', ha, hb, rfl⟩ := Inst.app_inv hi
  exact ⟨A' ++ B', Inst.seqAll_append ha hb, rest⟩

/-- **The synthesised-run rule, as a hypothesis**: every admitted synthesised run, at any
block offsets and from any state, is sound.  It is discharged from a certified synthesis policy
(`GroundSynth.synthSound_of_cert`). -/
def SynthSoundR (L : VarEnv → Nat → Circ → BaseCom dim → Prop)
    (admS : Circ → VarEnv → Nat → Prop) : Prop :=
  ∀ (cfg : Placement) (env : VarEnv) (σ : Cursor) (n mn : Nat) (c : Circ) (st : ACursor)
    (bb : Nat) (am : AMap), GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
    admS c env (cfg.dataOff.eval env ae) →
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn ((merged c).map select)))

/-- The synthesised-run rule for the source's own execution. -/
abbrev SynthSound (admS : Circ → VarEnv → Nat → Prop) : Prop :=
  SynthSoundR genv ae dim D Bmax Rmax pol eps (GAt gs ae dim) admS

/-- One pending run, exact or synthesised, at block offsets `n mn`. -/
theorem pend1_sound (admS : Circ → VarEnv → Nat → Prop)
    (hsynth : SynthSoundR genv ae dim D Bmax Rmax pol eps L admS) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (r : Run) (n mn : Nat)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base)
    (h : RunOK D env ae (cfg.dataOff.eval env ae) r.src ∨ admS r.src env (cfg.dataOff.eval env ae)) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am r.src
      (QParamPPMAST.seqAll (blockList σ n mn ((merged r.src).map select))) := by
  rcases h with h | h
  · simpa [rotsOf, srcL] using! pend_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env σ [r] n mn
      st bb am hst (fun x hx ↦ by simp only [List.mem_singleton] at hx; rw [hx]; exact h)
  · exact hsynth cfg env σ n mn r.src st bb am hL hst h

/-- **Pending runs, each exact or synthesised**, flushed at block offsets `n mn`. -/
theorem pendL_sound (admS : Circ → VarEnv → Nat → Prop)
    (hsynth : SynthSoundR genv ae dim D Bmax Rmax pol eps L admS) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) :
    ∀ (ps : List Run) (n mn : Nat) (st : ACursor) (bb : Nat) (am : AMap),
      ClosedE ae st.base →
      (∀ r ∈ ps, RunOK D env ae (cfg.dataOff.eval env ae) r.src ∨
        admS r.src env (cfg.dataOff.eval env ae)) →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL (ps.map .leaf))
        (QParamPPMAST.seqAll (blockList σ n mn ((rotsOf ps).map select)))
  | [], _, _, st, bb, am, hst, _ => by
      simpa [rotsOf, blockList, srcL, QParamPPMAST.seqAll] using!
        skip_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst
  | [r], n, mn, st, bb, am, hst, hok => by
      simpa [rotsOf, srcL] using! pend1_sound gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL
        env σ r n mn st bb am hst (hok r (by simp))
  | r :: r' :: ps, n, mn, st, bb, am, hst, hok => by
      have h := Sound.seqAll gs genv ae dim D Bmax Rmax pol eps
        (pend1_sound gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ r n mn st bb am
          hst (hok r (by simp)))
        (fun st bb am hst ↦ pendL_sound admS hsynth cfg hL env σ (r' :: ps)
          (n + ancOf (merged r.src)) (mn + recsOf (merged r.src)) st bb am hst
          (fun x hx ↦ hok x (List.mem_cons_of_mem _ hx)))
      rw [← blockList_append] at h
      simpa [rotsOf, srcL] using! h

/-- A measurement. -/
theorem meas_sound (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) (q k : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : k.eval env ae < D)
    (hqr : k.eval env ae ≠ cfg.dataOff.eval env ae + q.eval env ae) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.measure q k) (.meas q k) := by
  refine ⟨[.meas (litE env ae q) (litE env ae k)], ⟨1, rfl⟩,
    [SingleZMeasurement.target (litE env ae q) (litE env ae k)],
    rsv_free pol _ (fun x hx ↦ by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx; subst hx; rfl),
    [SingleZMeasurement.target (litE env ae q) (litE env ae k)], bb, am, st,
    ⟨1, fun F hF ↦ ?_⟩, hst, le_rfl, le_rfl,
    ⟨_, by simpa [QParamPPMAST.seqAll, SingleZMeasurement.target] using!
      SingleZMeasurement.allocated cfg st ae dim [] (litE env ae q) (litE env ae k)⟩, fun _ hR ↦ ?_⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    exact scopeL_meas genv F _ am _ _
  · have := hL.anc; have := hL.recs; have := hL.data
    obtain ⟨Cp, Cs, g⟩ := meas_gp gs cfg ae hL.closed st dim D (cfg.measAnc.eval [] ae)
      (cfg.mBase.eval [] ae + st.base.eval [] ae) env q k hq hr hqr (by omega) (by omega)
      hL.meas rfl
    exact ⟨Cp, Cs, 0, by simp [budget, reqBudget], GPR.of_gat g⟩

/-- A placement. -/
theorem embed_sound (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap)
    (o : GExpr) (b : Circ) (ob : QParamPPMAST)
    (h : SoundR genv ae dim D Bmax Rmax pol eps L
      { cfg with dataOff := .add cfg.dataOff (.lit (o.eval env ae)) } env st bb am b ob) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.embed o b) (.embed o ob) := by
  obtain ⟨G, hi, G', hv, outs, b', a', s', ⟨F0, hs⟩, hc, hb, hr, ⟨Q, hq⟩, hg⟩ := h
  refine ⟨[.embed (litE env ae o) (QParamPPMAST.seqAll G)], hi.embed,
    [.embed (.lit (o.eval env ae)) (QParamPPMAST.seqAll G')], ?_,
    [.embed (.lit (o.eval env ae)) (QParamPPMAST.seqAll outs)], b', a', s',
    ⟨F0 + G'.length + 2, fun F hF ↦ ?_⟩, hc, hb, hr,
    ⟨Q, by simpa [QParamPPMAST.seqAll] using! hq.embed _⟩, fun hB hR ↦ ?_⟩
  · simpa [litE, measNorm_seqAll, measNorm] using! rsv_embed pol (.lit (o.eval env ae)) _ _ hv
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + G'.length + 2 := ⟨F - (G'.length + 2), by omega⟩
    exact scopeL_embed genv F' (.lit bb) am (o.eval env ae) G' outs _ _ (hs F' (by omega))
  · obtain ⟨P, S, ε, hε, g⟩ := hg hB hR
    have g' : GPR { cfg with dataOff := .add cfg.dataOff (.lit (o.eval env ae)) } st s' ae dim L
        env (cfg.dataOff.eval env ae + o.eval env ae) D (cfg.measAnc.eval [] ae)
        (cfg.mBase.eval [] ae + st.base.eval [] ae) (cfg.mBase.eval [] ae + s'.base.eval [] ae)
        b outs P S ε := by simpa [nexpr_eval] using! g
    refine ⟨P, S, ε, ?_, g'.embed⟩
    simpa [budget, reqBudget, reqBudget_seqAll] using! hε

/-- A decided branch. -/
theorem ite_sound (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap)
    (p : GPred) (x y : Circ) (ox oy : QParamPPMAST)
    (h : SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am
      (if p.eval env ae then x else y) (if p.eval env ae then ox else oy)) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.ite p x y) (.ite p ox oy) := by
  obtain ⟨G, hi, G', hv, outs, b', a', s', hs, hc, hb, hr, ha, hg⟩ := h
  refine ⟨G, Inst.ite (by cases hp : p.eval env ae <;> simp_all), G', hv, outs, b', a', s', hs,
    hc, hb, hr, ha, fun hB hR ↦ ?_⟩
  obtain ⟨P, S, ε, hε, g⟩ := hg hB hR
  exact ⟨P, S, ε, hε, g.ite⟩

/-- **A retained-record branch.**  The record is a data wire below `D`; the body is sound; the
branch is sound with the body's budget. -/
theorem cond_sound (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap)
    (s : CSite) (hs : s.reg = .c) (hr : s.idx.eval env ae < D) (b : Circ) (ob : QParamPPMAST)
    (h : SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am b ob) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.cif s.idx b) (.cond s ob) := by
  obtain ⟨G, hi, G', hv, outs, b', a', s', ⟨F0, hsc⟩, hc, hb, hrr, ⟨Q, hq⟩, hg⟩ := h
  have hlit : litC env ae s = ⟨.lit (s.idx.eval env ae), .c⟩ := by
    cases s with
    | mk idx reg => simp only at hs; subst hs; rfl
  refine ⟨[.cond (litC env ae s) (QParamPPMAST.seqAll G)], hi.cond,
    [.cond (litC env ae s) (QParamPPMAST.seqAll G')], ?_,
    [.cond (litC env ae s) (QParamPPMAST.seqAll outs)], b',
    (if GExpr.lit b' == GExpr.lit bb && readsAnc (QParamPPMAST.seqAll G') then am else []), s',
    ⟨F0 + G'.length + 2, fun F hF ↦ ?_⟩, hc, hb, hrr,
    ⟨_, by rw [hlit]; simpa [QParamPPMAST.seqAll] using! allocated_cond hq⟩, fun hB hR ↦ ?_⟩
  · simpa [measNorm_seqAll, measNorm] using! rsv_cond pol (litC env ae s) _ _ hv
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + G'.length + 2 := ⟨F - (G'.length + 2), by omega⟩
    exact scopeL_cond genv F' (.lit bb) am _ G' outs _ _ (hsc F' (by omega))
  · obtain ⟨P, S, ε, hε, g⟩ := hg hB hR
    refine ⟨Com.meas (s.idx.eval env ae) P Com.cskip, Com.meas (s.idx.eval env ae) S Com.cskip, ε,
      by simpa [budget, reqBudget, reqBudget_seqAll] using! hε, ?_⟩
    rw [hlit]
    exact g.cond hr

/-- **A record-parity branch.**  The records are data wires below `D`; the body is an admitted
leaf that is sound laid past the parity record; the branch is sound with the body's budget. -/
theorem condPar_sound (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) (v : String) (n k : GExpr)
    (q : GPred) (dst : CSite) (hdst : dst.reg = .m) (b : Circ) (ob : QParamPPMAST)
    (hrs : ∀ r ∈ paritySel env ae v n ⟨k, .c⟩ q, r < D)
    (hpb : parBodyOK D ae env (cfg.dataOff.eval env ae) v b (paritySel env ae v n ⟨k, .c⟩ q) = true)
    (h : ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am b ob) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.cifPar v n k q b)
      (.app (.parityC v n ⟨k, .c⟩ q dst) (.cond dst ob)) := by
  obtain ⟨hleaf, hvfree, hwD, hnd, hdis⟩ := parBodyOK_spec hpb
  set rs := paritySel env ae v n ⟨k, .c⟩ q
  set d := dst.idx.eval env ae
  have hlit : litC env ae dst = ⟨.lit d, .m⟩ := by
    obtain ⟨idx, reg⟩ := dst
    simp only at hdst
    subst hdst
    rfl
  set st1 : ACursor := ⟨.add st.base (.lit 1), (.lit d, .add cfg.mBase st.base) :: st.cmap⟩
  have hst1 : ClosedE ae st1.base := fun e ↦ by simp only [st1, nexpr_eval, hst e]
  obtain ⟨Gb, hib, Gb', hvb, outsb, bbb, amb, stb, ⟨Fb, hsb⟩, hcb, hbbb, hrb, ⟨Qb, hqb⟩, hgb⟩ :=
    h st1 bb am hst1
  set P := QParamPPMAST.parityC v (.lit rs.length) ⟨litTable v 0 rs, .c⟩ (.nonzero (.lit 1))
    ⟨.lit d, .m⟩
  have hP : ReqFree P = true := rfl
  have hinstP : Inst genv ae env (.parityC v n ⟨k, .c⟩ q dst) [P] :=
    ⟨1, by simp [inst, hlit, P, rs]⟩
  have hA : AllocatedAs cfg st stb ae dim []
      (QParamPPMAST.seqAll ([P] ++ [.cond ⟨.lit d, .m⟩ (QParamPPMAST.seqAll outsb)]))
      (ParityMat.parCom ((GExpr.add cfg.mBase st.base).eval [] ae) rs Qb) := by
    simpa only [QParamPPMAST.seqAll, List.singleton_append, P]
      using! allocated_parity (v := v) (rs := rs) (d := d) hqb
  refine ⟨[P] ++ [.cond ⟨.lit d, .m⟩ (QParamPPMAST.seqAll Gb)], hinstP.app (hlit ▸ hib.cond),
    [P] ++ [.cond ⟨.lit d, .m⟩ (QParamPPMAST.seqAll Gb')], ?_,
    [P] ++ [.cond ⟨.lit d, .m⟩ (QParamPPMAST.seqAll outsb)], bbb,
    (if GExpr.lit bbb == GExpr.lit bb && readsAnc (QParamPPMAST.seqAll Gb') then am else []), stb,
    ⟨Fb + Gb'.length + 3, fun F hF ↦ ?_⟩, hcb, hbbb, ?_, ⟨_, hA⟩, fun hB hR ↦ ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    exact rsv_append pol (rsv_free pol [P] (fun x hx ↦ by simp at hx; subst hx; exact hP))
      (by simpa [measNorm_seqAll, measNorm] using! rsv_cond pol ⟨.lit d, .m⟩ _ _ hvb)
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + Gb'.length + 2 + 1 := ⟨F - (Gb'.length + 3), by omega⟩
    have hPs : scopeL genv (F' + Gb'.length + 2 + 1) (.lit bb) am [P] =
        some ([P], .lit bb, am) := by
      rw [scopeL_cons genv (.lit bb) am (p' := P) (b1 := .lit bb) (am1 := am) (by rfl), scopeL_nil]
      rfl
    have hc := scopeL_cond genv F' (.lit bb) am ⟨.lit d, .m⟩ Gb' outsb _ _ (hsb F' (by omega))
    have hc' := scopeL_mono genv _ (F' + Gb'.length + 2 + 1) (by omega) _ _ _ _ hc
    exact scopeL_append genv _ [P] _ [P] _ _ _ _ _ _ _ hPs hc'
  · have := hrb
    simp only [st1, nexpr_eval] at this
    omega
  · obtain ⟨Pb, Sb, εb, hεb, gb⟩ := hgb hB hR
    have hSb : Sb = leafCom ae env (cfg.dataOff.eval env ae) b :=
      GAt.unique (Lowers.gat_of_leaf b hleaf gb.source) (GAt_leaf b hleaf)
    subst hSb
    have hdim : D ≤ dim := by
      have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
    have hlo : D ≤ cfg.mBase.eval [] ae + st.base.eval [] ae := by
      have := hL.data; have := hL.anc; omega
    have hbase : (GExpr.add cfg.mBase st.base).eval [] ae
        = cfg.mBase.eval [] ae + st.base.eval [] ae := by simp [nexpr_eval]
    obtain ⟨Cs, gp⟩ := GP.parity (gs := gs) (cfg := cfg) (ae := ae) (env := env)
      (off := cfg.dataOff.eval env ae) (D := D) (M := cfg.measAnc.eval [] ae) (s0 := st)
      (s2 := stb) (hi := cfg.mBase.eval [] ae + stb.base.eval [] ae) (v := v) (n := n) (k := k)
      (q := q) (b := b) (T := outsb) (Cp := Pb) (ε := εb) d hbase
      (by simpa [st1, nexpr_eval, Nat.add_assoc] using!
        (⟨GAt_leaf b hleaf, gb.allocated, gb.region⟩ : GP gs cfg st1 stb ae dim env _ D _ _ _ b
          outsb Pb _ εb))
      (fun j ↦ by
        rw [← (leaf_binder (ae := ae) (env := env) (off := cfg.dataOff.eval env ae) v j b
          hvfree).1]
        exact GAt_leaf b hleaf)
      hlo hrs (leaf_invol b hleaf (fun x hx ↦ by have := hwD x hx; omega) hnd)
      (fun r hr ↦ leaf_fresh b hleaf r (hdis r hr))
      (leaf_fresh b hleaf _ (fun hm ↦ by have := hwD _ hm; omega))
    exact ⟨_, Cs, εb, by simpa [budget, reqBudget, reqBudget_seqAll, P] using! hεb, GPR.of_gat gp⟩

/-! ## Loops -/

omit gs in
theorem choose_fn {α : Type} [Inhabited α] {n : Nat} {P : Nat → α → Prop}
    (h : ∀ k < n, ∃ a, P k a) : ∃ f : Nat → α, ∀ k < n, P k (f k) := by
  classical
  refine ⟨fun k ↦ if hk : k < n then Classical.choose (h k hk) else default, fun k hk ↦ ?_⟩
  simp only [hk, dite_eq_left]
  exact Classical.choose_spec (h k hk)

omit gs in
theorem rel_foldr_foldl {dim : Nat} (X : Nat → BaseCom dim) (ks : List Nat) :
    Related (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
      (ks.foldl (fun C k ↦ Com.useq C (X k)) Com.cskip) :=
  rel_symm (rel_trans (rel_foldl_foldr X ks Com.cskip) (rel_skipL _))

/-- The trips of a loop at the parameter point, over the ordinals `ks` in execution order. -/
theorem trips_sound (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (envOf : Nat → VarEnv) (ks : List Nat) (hnd : ks.Nodup) (body : Circ) (ob : QParamPPMAST)
    (G G' : Nat → List QParamPPMAST) (hG : ∀ k ∈ ks, Inst genv ae (envOf k) ob (G k))
    (hG' : ∀ k ∈ ks, rsv pol ((G k).map measNorm) = some (G' k))
    (trips : ∀ k ∈ ks, ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg (envOf k) st bb am body ob)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) :
    ∃ (outs : List QParamPPMAST) (bb' : Nat) (am' : AMap) (st' : ACursor),
      (∃ F0, ∀ F, F0 ≤ F → scopeL genv F (.lit bb) am (ks.flatMap G') =
        some (outs, .lit bb', am')) ∧
      ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
      (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
      (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax →
        ∃ (Cp : BaseCom dim) (X : Nat → BaseCom dim) (ε : ℝ), ε ≤ budget eps (ks.flatMap G) ∧
          AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp ∧
          OCapsule dim D (cfg.measAnc.eval [] ae) (cfg.mBase.eval [] ae + st.base.eval [] ae)
            (cfg.mBase.eval [] ae + st'.base.eval [] ae) Cp
            (c_eval (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)) ε ∧
          ∀ k ∈ ks, L (envOf k) (cfg.dataOff.eval env ae) body (X k)) := by
  have hdata : ∀ e : VarEnv, cfg.dataOff.eval e ae = cfg.dataOff.eval env ae := fun e ↦ by
    rw [hL.closed.data e, hL.closed.data env]
  have hacc := loop_acc gs genv cfg ae dim D (cfg.measAnc.eval [] ae) (cfg.dataOff.eval env ae)
    body envOf G' (fun k ↦ budget eps (G k)) Bmax Rmax
    (by have := hL.data; have := hL.anc; omega) hL.recs hL.meas ks hnd
    (fun k hk st bb am hst ↦ by
      obtain ⟨G1, hi', G1', hv, outs, b', a', s', hs, hc, hb, hr, ha, hg⟩ := trips k hk st bb am hst
      rw [Inst.unique hi' (hG k hk), hG' k hk, Option.some.injEq] at hv
      subst hv
      refine ⟨outs, b', a', s', hs, hc, hb, hr, ha, fun hB hR ↦ ?_⟩
      obtain ⟨P, S, ε, hε, g⟩ := hg hB hR
      rw [hdata] at g
      rw [Inst.unique hi' (hG k hk)] at hε
      exact ⟨P, S, ε, hε, g⟩)
    st bb am hst
  obtain ⟨outs, b', a', s', hs, hc, hb, hr, ha, hg⟩ := hacc
  refine ⟨outs, b', a', s', hs, hc, hb, hr, ha, fun hB hR ↦ ?_⟩
  obtain ⟨P, X, ε, hε, ha, hcap, hsrc⟩ := hg hB hR
  exact ⟨P, X, ε, by rw [budget_flatMap]; exact hε, ha, hcap, hsrc⟩

set_option linter.unusedSectionVars false in
/-- The instantiation and resolution of every trip, chosen once. -/
theorem choose_trips (cfg : Placement) (envOf : Nat → VarEnv) (n : Nat) (body : Circ)
    (ob : QParamPPMAST) (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base)
    (trips : ∀ k < n, ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg (envOf k) st bb am body ob) :
    ∃ G G' : Nat → List QParamPPMAST, ∀ k < n,
      Inst genv ae (envOf k) ob (G k) ∧ rsv pol ((G k).map measNorm) = some (G' k) := by
  obtain ⟨f, hf⟩ := choose_fn (P := fun k (x : List QParamPPMAST × List QParamPPMAST) ↦
      Inst genv ae (envOf k) ob x.1 ∧ rsv pol (x.1.map measNorm) = some x.2)
    (fun k hk ↦ let ⟨G, hi, G', hv, _⟩ := trips k hk st bb am hst; ⟨(G, G'), hi, hv⟩)
  exact ⟨fun k ↦ (f k).1, fun k ↦ (f k).2, hf⟩

/-- **An ascending loop, unrolled at the parameter point.** -/
theorem forRange_sound (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) (v : String) (lo hi : GExpr)
    (body : Circ) (ob : QParamPPMAST)
    (trips : ∀ k < hi.eval env ae - lo.eval env ae, ∀ (st : ACursor) (bb : Nat) (am : AMap),
      ClosedE ae st.base →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg ((v, lo.eval env ae + k) :: env) st bb am
        body ob) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.forRange v lo hi body)
      (.forRange v lo hi ob) := by
  obtain ⟨G, G', hG⟩ := choose_trips gs genv ae dim D Bmax Rmax pol eps cfg _ _ body ob st bb am
    hst trips
  obtain ⟨outs, b', a', s', hs, hc, hb, hr, ha0, hg⟩ := trips_sound gs genv ae dim D Bmax Rmax pol eps
    cfg hL env (fun k ↦ (v, lo.eval env ae + k) :: env)
    (List.range (hi.eval env ae - lo.eval env ae)) List.nodup_range body ob G G'
    (fun k hk ↦ (hG k (List.mem_range.mp hk)).1) (fun k hk ↦ (hG k (List.mem_range.mp hk)).2)
    (fun k hk ↦ trips k (List.mem_range.mp hk)) st bb am hst
  have hv := rsv_flatMap pol (fun k ↦ (G k).map measNorm) G' _ (fun k hk ↦ (hG k (List.mem_range.mp hk)).2)
  rw [← List.map_flatMap] at hv
  refine ⟨_, Inst.forRange (fun k hk ↦ (hG k hk).1), _, hv,
    outs, b', a', s', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
  obtain ⟨P, X, ε, hε, ha, hcap, hsrc⟩ := hg hB hR
  exact ⟨P, _, ε, hε,
    ⟨Lowers.forRange X (fun k hk ↦ hsrc k (List.mem_range.mpr hk)), ha,
      hcap.source_congr (rel_foldr_foldl X _)⟩⟩

/-- A head-first loop. -/
theorem forRangeH_sound (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) (v : String) (lo hi : GExpr)
    (body : Circ) (ob : QParamPPMAST)
    (trips : ∀ k < hi.eval env ae - lo.eval env ae, ∀ (st : ACursor) (bb : Nat) (am : AMap),
      ClosedE ae st.base →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg ((v, lo.eval env ae + k) :: env) st bb am
        body ob) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.forRangeH v lo hi body)
      (.forRangeH v lo hi ob) := by
  obtain ⟨G, G', hG⟩ := choose_trips gs genv ae dim D Bmax Rmax pol eps cfg _ _ body ob st bb am
    hst trips
  obtain ⟨outs, b', a', s', hs, hc, hb, hr, ha0, hg⟩ := trips_sound gs genv ae dim D Bmax Rmax pol eps
    cfg hL env (fun k ↦ (v, lo.eval env ae + k) :: env)
    (List.range (hi.eval env ae - lo.eval env ae)) List.nodup_range body ob G G'
    (fun k hk ↦ (hG k (List.mem_range.mp hk)).1) (fun k hk ↦ (hG k (List.mem_range.mp hk)).2)
    (fun k hk ↦ trips k (List.mem_range.mp hk)) st bb am hst
  have hv := rsv_flatMap pol (fun k ↦ (G k).map measNorm) G' _ (fun k hk ↦ (hG k (List.mem_range.mp hk)).2)
  rw [← List.map_flatMap] at hv
  refine ⟨_, Inst.forRangeH (fun k hk ↦ (hG k hk).1), _, hv,
    outs, b', a', s', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
  obtain ⟨P, X, ε, hε, ha, hcap, hsrc⟩ := hg hB hR
  exact ⟨P, _, ε, hε,
    ⟨Lowers.forRangeH X (fun k hk ↦ hsrc k (List.mem_range.mpr hk)), ha, hcap⟩⟩

/-- A descending loop. -/
theorem forRangeDown_sound (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) (v : String) (hi : GExpr)
    (body : Circ) (ob : QParamPPMAST)
    (trips : ∀ k < hi.eval env ae, ∀ (st : ACursor) (bb : Nat) (am : AMap),
      ClosedE ae st.base →
      SoundR genv ae dim D Bmax Rmax pol eps L cfg ((v, k) :: env) st bb am body ob) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (.forRangeDown v hi body)
      (.forRangeDown v hi ob) := by
  obtain ⟨G, G', hG⟩ := choose_trips gs genv ae dim D Bmax Rmax pol eps cfg _ _ body ob st bb am
    hst trips
  have hmem : ∀ k ∈ (List.range (hi.eval env ae)).reverse, k < hi.eval env ae :=
    fun k hk ↦ List.mem_range.mp (List.mem_reverse.mp hk)
  obtain ⟨outs, b', a', s', hs, hc, hb, hr, ha0, hg⟩ := trips_sound gs genv ae dim D Bmax Rmax pol eps
    cfg hL env (fun k ↦ (v, k) :: env) (List.range (hi.eval env ae)).reverse
    (List.nodup_reverse.mpr List.nodup_range) body ob G G'
    (fun k hk ↦ (hG k (hmem k hk)).1) (fun k hk ↦ (hG k (hmem k hk)).2)
    (fun k hk ↦ trips k (hmem k hk)) st bb am hst
  have hv := rsv_flatMap pol (fun k ↦ (G k).map measNorm) G' _ (fun k hk ↦ (hG k (hmem k hk)).2)
  rw [← List.map_flatMap] at hv
  refine ⟨_, Inst.forRangeDown (fun k hk ↦ (hG k hk).1), _, hv,
    outs, b', a', s', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
  obtain ⟨P, X, ε, hε, ha, hcap, hsrc⟩ := hg hB hR
  exact ⟨P, _, ε, hε,
    ⟨Lowers.forRangeDown X (fun k hk ↦ hsrc k (by simpa using! hk)), ha,
      hcap.source_congr (rel_foldr_foldl X _)⟩⟩

/-! ## Admission at a parameter point -/

mutual
/-- **What the source must satisfy at a parameter point** for the channel theorem: every run
passes the run and backend checks, or is an admitted synthesised run (`admS`); every measurement
names a data qubit and a distinct record in range; every trip, every placed body and every branch body is admitted;
a branch conditions on a retained record, a data wire below `D`; a call is admitted by `admC`. -/
def AdmitI (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (admS : Circ → VarEnv → Nat → Prop) (D : Nat) (ae : ArrEnv) :
    VarEnv → Nat → Item Run → Prop
  | env, off, .leaf r => RunOK D env ae off r.src ∨ admS r.src env off
  | env, off, .meas q k =>
      off + q.eval env ae < D ∧ k.eval env ae < D ∧ k.eval env ae ≠ off + q.eval env ae
  | env, off, .embed o b => AdmitL admC admS D ae env (off + o.eval env ae) b
  | env, off, .loop .asc v lo hi b =>
      ∀ k < hi.eval env ae - lo.eval env ae,
        AdmitL admC admS D ae ((v, lo.eval env ae + k) :: env) off b
  | env, off, .loop .head v lo hi b =>
      ∀ k < hi.eval env ae - lo.eval env ae,
        AdmitL admC admS D ae ((v, lo.eval env ae + k) :: env) off b
  | env, off, .loop .desc v _ hi b => ∀ k < hi.eval env ae, AdmitL admC admS D ae ((v, k) :: env) off b
  | env, off, .ite p x y =>
      (p.eval env ae = true → AdmitL admC admS D ae env off x) ∧
        (p.eval env ae = false → AdmitL admC admS D ae env off y)
  | env, off, .cond s b =>
      s.reg = .c ∧ s.idx.eval env ae < D ∧ AdmitL admC admS D ae env off b
  | env, off, .call g as m => admC g as m env off
  -- a record-parity branch reads retained records (data wires below `D`); its body is an
  --   admitted leaf on other data wires that does not read the binder (`parBodyOK`)
  | env, off, .condPar v n s q b =>
      s.reg = .c ∧ (∀ r ∈ paritySel env ae v n s q, r < D) ∧
        parBodyOK D ae env off v (srcL b) (paritySel env ae v n s q) = true ∧
        AdmitL admC admS D ae env off b

def AdmitL (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (admS : Circ → VarEnv → Nat → Prop) (D : Nat) (ae : ArrEnv) :
    VarEnv → Nat → List (Item Run) → Prop
  | _, _, [] => True
  | env, off, i :: is => AdmitI admC admS D ae env off i ∧ AdmitL admC admS D ae env off is
end

/-- **The call rule, as a hypothesis**: every admitted call site, from any state, is sound.
It is discharged by induction on the call depth (`GroundCall`). -/
def CallSoundR (L : VarEnv → Nat → Circ → BaseCom dim → Prop)
    (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) : Prop :=
  ∀ (g : String) (as : List GExpr) (m : MapExpr) (cfg : Placement) (env : VarEnv) (st : ACursor)
    (bb : Nat) (am : AMap), GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
    admC g as m env (cfg.dataOff.eval env ae) →
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (callSrc g as m) (.call g as m)

/-- The call rule for the source's own execution. -/
abbrev CallSound (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) : Prop :=
  CallSoundR genv ae dim D Bmax Rmax pol eps (GAt gs ae dim) admC

omit gs in
theorem allocL_barrier (σ : Cursor) (pend : Block) (it : Item Block) (rest : TmplIR)
    (hnl : ∀ ts, it ≠ .leaf ts) :
    allocL σ pend (it :: rest) =
      match allocI (blockAt σ pend).2 it with
      | none => none
      | some r₁ => (allocL r₁.2 [] rest).map fun r =>
          (.app (blockAt σ pend).1 (.app r₁.1 r.1), r.2) := by
  cases it with
  | leaf ts => exact absurd rfl (hnl ts)
  | _ => rfl

/-- One barrier item after pending runs, then the rest of the body. -/
theorem barrier_step (admS : Circ → VarEnv → Nat → Prop)
    (hsynth : SynthSoundR genv ae dim D Bmax Rmax pol eps L admS)
    (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (σ : Cursor) (ps : List Run) (it : Item Run) (rest : List (Item Run)) (out : QParamPPMAST)
    (σ' : Cursor) (hnl : ∀ ts, it.mapLeaves tir ≠ .leaf ts)
    (halloc : allocL σ ((rotsOf ps).map select)
      (it.mapLeaves tir :: Item.mapLeavesList tir rest) = some (out, σ'))
    (hps : ∀ r ∈ ps, RunOK D env ae (cfg.dataOff.eval env ae) r.src ∨
      admS r.src env (cfg.dataOff.eval env ae))
    (hit : ∀ out₁ σ₁, allocI (blockAt σ ((rotsOf ps).map select)).2 (it.mapLeaves tir) =
        some (out₁, σ₁) → ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
        SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcI it) out₁)
    (hrest : ∀ σ₁ out₂ σ₂, allocL σ₁ [] (Item.mapLeavesList tir rest) = some (out₂, σ₂) →
        ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
        SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL rest) out₂)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL (ps.map .leaf ++ it :: rest)) out := by
  rw [allocL_barrier _ _ _ _ hnl] at halloc
  split at halloc
  · simp at halloc
  · rename_i r₁ h₁
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp halloc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h := Sound.seq gs genv ae dim D Bmax Rmax pol eps
      (pendL_sound gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ps 0 0 st bb am
        hst hps)
      (fun st bb am hst ↦ Sound.seq gs genv ae dim D Bmax Rmax pol eps
        (hit r₁.1 r₁.2 h₁ st bb am hst)
        (fun st bb am hst ↦ hrest r₁.2 r.1 r.2 hr st bb am hst))
    refine Sound.source_congr gs genv ae dim D Bmax Rmax pol eps (equiv_of_flat ?_) h
    simp [flat, flat_srcL, List.flatMap_append]

variable (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
variable (hcall : CallSoundR genv ae dim D Bmax Rmax pol eps L admC)
variable (admS : Circ → VarEnv → Nat → Prop)
variable (hsynth : SynthSoundR genv ae dim D Bmax Rmax pol eps L admS)
include hcall hsynth

set_option linter.unusedSectionVars false in -- the other half of the pair uses it
mutual
/-- **The pass chain is sound at every parameter point** (list form, with pending runs). -/
theorem level_sound :
    ∀ (is : List (Item Run)) (σ : Cursor) (ps : List Run) (out : QParamPPMAST) (σ' : Cursor),
      (∀ r ∈ ps, r.Faithful) → (∀ r ∈ leavesL is, r.Faithful) →
      allocL σ ((rotsOf ps).map select) (Item.mapLeavesList tir is) = some (out, σ') →
      ∀ (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap),
        GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
        (∀ r ∈ ps, RunOK D env ae (cfg.dataOff.eval env ae) r.src ∨
          admS r.src env (cfg.dataOff.eval env ae)) →
        AdmitL admC admS D ae env (cfg.dataOff.eval env ae) is →
        SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcL (ps.map .leaf ++ is)) out
  | [], σ, ps, out, σ', _, _, halloc, cfg, env, st, bb, am, hL, hst, hps, _ => by
      simp only [Item.mapLeavesList_nil, allocL, Option.some.injEq] at halloc
      have hout : out = (blockAt σ ((rotsOf ps).map select)).1 := by rw [halloc]
      subst hout
      simpa [blockAt] using! pendL_sound gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env
        σ ps 0 0 st bb am hst hps
  | .leaf r :: rest, σ, ps, out, σ', hfp, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm => by
      have hr : r.Faithful := hfi r (by simp [leavesL, leavesI])
      have h' : allocL σ ((rotsOf (ps ++ [r])).map select) (Item.mapLeavesList tir rest) =
          some (out, σ') := by
        simpa [allocL, Item.mapLeaves, tir_faithful hr, rotsOf_append, rotsOf] using! halloc
      have := level_sound rest σ (ps ++ [r]) out σ'
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hfp x hx
          · simp at hx; subst hx; exact hr)
        (fun x hx ↦ hfi x (by simp [leavesL, hx]))
        h' cfg env st bb am hL hst
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hps x hx
          · simp at hx; subst hx; exact hadm.1)
        hadm.2
      simpa [List.map_append, List.append_assoc] using! this
  | .meas q k :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ps (.meas q k) rest out σ'
        (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound (.meas q k) _ out₁ σ₁ (by simp [leavesI]) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using! level_sound rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using! h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .embed o b :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ps (.embed o b) rest out σ'
        (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound (.embed o b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using! level_sound rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using! h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .loop κ v lo hi b :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst,
      hps, hadm =>
      barrier_step gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ps (.loop κ v lo hi b) rest out σ'
        (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound (.loop κ v lo hi b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using! level_sound rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using! h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .ite p x y :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ps (.ite p x y) rest out σ'
        (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound (.ite p x y) _ out₁ σ₁
          (fun z hz ↦ hfi z (by simp [leavesL, leavesI] at hz ⊢; tauto)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using! level_sound rest σ₁ [] out₂ σ₂ (by simp)
            (fun z hz ↦ hfi z (by simp [leavesL, leavesI, hz])) (by simpa [rotsOf] using! h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .cond s b :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ps (.cond s b) rest
        out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound (.cond s b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using! level_sound rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using! h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .condPar v n s q b :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst,
      hps, hadm =>
      barrier_step gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ps
        (.condPar v n s q b) rest out σ' (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound (.condPar v n s q b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h cfg env
          st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using! level_sound rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using! h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst
  | .call g as m :: rest, σ, ps, out, σ', _, hfi, halloc, cfg, env, st, bb, am, hL, hst, hps,
      hadm =>
      barrier_step gs genv ae dim D Bmax Rmax pol eps admS hsynth cfg hL env σ ps (.call g as m) rest out σ'
        (fun _ h ↦ by cases h) halloc hps
        (fun out₁ σ₁ h st bb am hst ↦ item_sound (.call g as m) _ out₁ σ₁ (by simp [leavesI]) h
          cfg env st bb am hL hst hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ by
          intro st bb am hst
          simpa using! level_sound rest σ₁ [] out₂ σ₂ (by simp)
            (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using! h)
            cfg env st bb am hL hst (by simp) hadm.2) st bb am hst

/-- **The pass chain is sound at every parameter point** (item form). -/
theorem item_sound :
    ∀ (it : Item Run) (σ : Cursor) (out : QParamPPMAST) (σ' : Cursor),
      (∀ r ∈ leavesI it, r.Faithful) →
      allocI σ (it.mapLeaves tir) = some (out, σ') →
      ∀ (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap),
        GLayout cfg ae dim D Bmax Rmax → ClosedE ae st.base →
        AdmitI admC admS D ae env (cfg.dataOff.eval env ae) it →
        SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am (srcI it) out
  | .leaf _, _, _, _, _, halloc, _, _, _, _, _, _, _, _ => by
      simp [Item.mapLeaves, allocI] at halloc
  | .meas q k, σ, out, σ', _, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl⟩ := halloc
      exact meas_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst q k hadm.1 hadm.2.1
        hadm.2.2
  | .cond s b, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb := level_sound b σ [] rb.1 rb.2 (by simp) (fun x hx ↦ hf x (by simpa [leavesI] using! hx))
        (by simpa [rotsOf] using! hrb) cfg env st bb am hL hst (by simp) hadm.2.2
      exact cond_sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am s hadm.1 hadm.2.1
        (srcL b) rb.1 (by simpa using! hb)
  | .call g as m, σ, out, σ', _, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl⟩ := halloc
      exact hcall g as m cfg env st bb am hL hst hadm
  | .condPar v n s q b, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hsc, hrs, hpb, hbadm⟩ := hadm
      obtain ⟨k, reg⟩ := s
      simp only at hsc
      subst hsc
      exact condPar_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst v n k q
        (mAt σ.recd 0) rfl (srcL b) rb.1 hrs hpb (fun st bb am hst ↦ by
          simpa using! level_sound b ⟨σ.anc, .add σ.recd (.lit 1)⟩ [] rb.1 rb.2 (by simp)
            (fun x hx ↦ hf x (by simpa [leavesI] using! hx)) (by simpa [rotsOf] using! hrb)
            cfg env st bb am hL hst (by simp) hbadm)
  | .embed o b, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb := level_sound b σ [] rb.1 rb.2 (by simp) (fun x hx ↦ hf x (by simpa [leavesI] using! hx))
        (by simpa [rotsOf] using! hrb) { cfg with dataOff := .add cfg.dataOff (.lit (o.eval env ae)) }
        env st bb am (hL.embed _) hst (by simp)
        (by simpa [nexpr_eval, AdmitI] using! hadm)
      exact embed_sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am o (srcL b) rb.1
        (by simpa using! hb)
  | .ite p x y, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI] at halloc
      split at halloc
      · rename_i rx ry hx hy
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        obtain ⟨rfl, rfl⟩ := halloc
        apply ite_sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am p
        cases hp : p.eval env ae
        · simpa [hp] using! level_sound y σ [] ry.1 ry.2 (by simp)
            (fun z hz ↦ hf z (by simp [leavesI, hz])) (by simpa [rotsOf] using! hy)
            cfg env st bb am hL hst (by simp) (hadm.2 hp)
        · simpa [hp] using! level_sound x σ [] rx.1 rx.2 (by simp)
            (fun z hz ↦ hf z (by simp [leavesI, hz])) (by simpa [rotsOf] using! hx)
            cfg env st bb am hL hst (by simp) (hadm.1 hp)
      · simp at halloc
  | .loop κ v lo hi b, σ, out, σ', hf, halloc, cfg, env, st, bb, am, hL, hst, hadm => by
      simp only [Item.mapLeaves, allocI] at halloc
      split at halloc
      · simp at halloc
      · rename_i rf _
        split at halloc
        · rename_i Wa Wm _ _
          split at halloc
          · obtain ⟨rb, hrb, he⟩ := Option.map_eq_some_iff.mp halloc
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            have hdata : ∀ e : VarEnv, cfg.dataOff.eval e ae = cfg.dataOff.eval env ae :=
              fun e ↦ by rw [hL.closed.data e, hL.closed.data env]
            have trip := fun (e : VarEnv) (hadm' : AdmitL admC admS D ae e (cfg.dataOff.eval env ae) b)
                (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) ↦ by
              have := level_sound b (σ.trip v lo Wa Wm) [] rb.1 rb.2 (by simp)
                (fun x hx ↦ hf x (by simpa [leavesI] using! hx)) (by simpa [rotsOf] using! hrb)
                cfg e st bb am hL hst (by simp) (by rwa [hdata e])
              simpa using! this
            cases κ with
            | asc =>
                exact forRange_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst v lo hi
                  (srcL b) rb.1 (fun k hk st bb am hst ↦ trip _ (hadm k hk) st bb am hst)
            | head =>
                exact forRangeH_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst v lo hi
                  (srcL b) rb.1 (fun k hk st bb am hst ↦ trip _ (hadm k hk) st bb am hst)
            | desc =>
                exact forRangeDown_sound gs genv ae dim D Bmax Rmax pol eps cfg hL env st bb am hst v hi
                  (srcL b) rb.1 (fun k hk st bb am hst ↦ trip _ (hadm k hk) st bb am hst)
          · simp at halloc
        · simp at halloc
end

#verify_clean level_sound
#verify_clean item_sound
#verify_clean Sound.seq
#verify_clean pend_sound
#verify_clean forRange_sound
#verify_clean forRangeDown_sound

omit hcall hsynth

/-! ## The compiler -/

/-- The allocator's state at the start of a program body. -/
def rootCursor : ACursor := ⟨.lit 0, []⟩

omit gs in
theorem rootCursor_closed (ae : ArrEnv) : ClosedE ae rootCursor.base := fun _ ↦ rfl

/-- **The pass chain is sound**, from any scoper base and allocator state.  If P3–P6
compile a source body `c` to `T`, then at every parameter point where the source's IR is
admitted, the source and the printed ground scoping of `T` are one ground packet, exact up to junk
on fresh resources — once the program's preparations and records fit the layout. -/
theorem compile_sound_at (hcall : CallSoundR genv ae dim D Bmax Rmax pol eps L admC)
    (hsynth : SynthSoundR genv ae dim D Bmax Rmax pol eps L admS)
    (c : Circ) (T : QParamPPMAST) (hT : compileK c = some T)
    (hshift : rawShiftFree c = true) (cfg : Placement) (env : VarEnv) (st : ACursor) (bb : Nat)
    (am : AMap) (hst : ClosedE ae st.base) (hL : GLayout cfg ae dim D Bmax Rmax)
    (hadm : ∀ R, dict c = some R → AdmitL admC admS D ae env (cfg.dataOff.eval env ae) R) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env st bb am c T := by
  simp only [compileK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hT
  obtain ⟨R, hR, ⟨T', σ'⟩, ha, rfl⟩ := hT
  have hD := Dict_of_dict hR
  rw [selectIR_merge] at ha
  have h := level_sound gs genv ae dim D Bmax Rmax pol eps admC hcall admS hsynth R origin [] T' σ'
    (by simp)
    (dict_faithful hD) (by simpa [rotsOf] using! ha) cfg env st bb am hL hst (by simp) (hadm R hR)
  exact Sound.source_congr gs genv ae dim D Bmax Rmax pol eps (dict_regroup hD hshift) (by simpa using! h)

/-- The same, for a program body at the root state. -/
theorem compile_sound (hcall : CallSoundR genv ae dim D Bmax Rmax pol eps L admC)
    (hsynth : SynthSoundR genv ae dim D Bmax Rmax pol eps L admS)
    (c : Circ) (T : QParamPPMAST) (hT : compileK c = some T)
    (hshift : rawShiftFree c = true) (cfg : Placement) (env : VarEnv)
    (hL : GLayout cfg ae dim D Bmax Rmax)
    (hadm : ∀ R, dict c = some R → AdmitL admC admS D ae env (cfg.dataOff.eval env ae) R) :
    SoundR genv ae dim D Bmax Rmax pol eps L cfg env rootCursor 0 [] c T :=
  compile_sound_at gs genv ae dim D Bmax Rmax pol eps admC admS hcall hsynth c T hT hshift cfg env
    rootCursor 0 []
    (rootCursor_closed ae) hL hadm

#verify_clean compile_sound

end FormalRV.Descent.Passes
