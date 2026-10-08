import FormalRV.Descent.Passes.Semantics
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProductionCore

/-!
# The VM's resource scoper on a P6 block, and the run leaf packet

The `.qppm` semantics the specification endpoints use (`ScopedInterpretation.denote`) first runs
the VM's resource scoper `inlineAt`: every `prepare` receives the scoper's next fresh site, and
every ancilla reference is re-bound to it.  P6's ancilla numbering therefore does not reach the
channel; it is the resource ACCOUNT, whose soundness is `Alloc.fits`.  P6's record keys do reach
the allocator, where only their distinctness inside one template matters.

This module computes the scoper's image of a P6 block (`blockList_inline`), proves that the image
allocates to the existing run command (`scopedList_allocated`), and assembles the run leaf
`Packet`: the source and region columns are the existing checked-run packet's, the allocation
column is this module's (`run_packet`, `run_produced`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax (next next_eval axis_data axis_joint axis_anc)

/-! ## One template instance through the scoper -/

/-- The scoper's image of one P6 template instance: each preparation takes the scoper's next
fresh site, starting at `base`; the record keys are P6's. -/
def scopedInst (base mb : GExpr) (r : RotSym) : QParamPPMAST :=
  match PrimitiveRotation.depth r with
  | 1 => .frameP r.axis
  | 2 => quarterAt base mb r
  | 3 => QParamPPMAST.seqAll (NamedTAllocation.instructions base (next base) (next (next base))
      (.add mb (.lit 0)) (.add mb (.lit 1))
      (.add (.add mb (.lit 2)) (.lit 0)) (.add (.add mb (.lit 2)) (.lit 1))
      (.add (.add mb (.lit 4)) (.lit 0)) (.add (.add mb (.lit 4)) (.lit 1)) r)
  | _ => .nop

theorem namedQuarter_inline (gs : PPMGadgetEnv) (fuel : Nat) (base a m0 m1 : GExpr) (am : AMap)
    (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q) :
    inlineAt gs (fuel + 16) base am
        (QParamPPMAST.seqAll (NamedQuarterAllocation.instructions a m0 m1 r)) =
      some (QParamPPMAST.seqAll (NamedQuarterAllocation.instructions base m0 m1 r),
        next base, []) := by
  have hp := fun am' ↦ axis_data am' r.axis hq
  have hj := axis_joint am a base r.axis hq
  have hx := axis_anc am a base .x
  have hy : (MagicSpecies.yState == MagicSpecies.cczState) = false := rfl
  cases hn : r.neg <;>
    simp only [NamedQuarterAllocation.instructions, hn, Bool.false_eq_true, if_false, if_true,
      List.append_nil, List.cons_append, List.nil_append, QParamPPMAST.seqAll,
      inlineAt, hy, hp, hj, hx, Option.bind_eq_bind, Option.pure_def, Option.bind_some, next,
      addIndex_lit_beq, ne_eq, one_ne_zero, not_false_eq_true, readsAnc_frameP_data hq,
      beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.and_false, if_false]

theorem namedT_inline (gs : PPMGadgetEnv) (fuel : Nat) (base a b c m0 m1 m2 m3 m4 m5 : GExpr)
    (am : AMap) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q) :
    inlineAt gs (fuel + 16) base am
        (QParamPPMAST.seqAll (NamedTAllocation.instructions a b c m0 m1 m2 m3 m4 m5 r)) =
      some (QParamPPMAST.seqAll (NamedTAllocation.instructions base (next base)
          (next (next base)) m0 m1 m2 m3 m4 m5 r),
        (if r.neg then next (next (next base)) else next (next base)), []) := by
  have hp := fun am' ↦ axis_data am' r.axis hq
  have hj := axis_joint am a base r.axis hq
  have hx := axis_anc am a base .x
  have hjAll := fun am' a' base' ↦ axis_joint am' a' base' r.axis hq
  have hy : (MagicSpecies.yState == MagicSpecies.cczState) = false := rfl
  have ht : (MagicSpecies.tState == MagicSpecies.cczState) = false := rfl
  cases hn : r.neg <;>
    simp only [NamedTAllocation.instructions, NamedQuarterAllocation.instructions, hn,
      Bool.false_eq_true, if_false, if_true,
      List.append_nil, List.cons_append, List.nil_append, QParamPPMAST.seqAll,
      inlineAt, hy, ht, hp, hj, hx, hjAll, axis_anc,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some, next,
      addIndex_lit_beq, ne_eq, one_ne_zero, not_false_eq_true, readsAnc_frameP_data hq,
      beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.and_false, if_false]

/-- ★ **The scoper on one P6 template instance**: P6's ancilla site `a` is discarded. -/
theorem inst_inline (gs : PPMGadgetEnv) (fuel : Nat) (base a mb : GExpr) (am : AMap)
    (r : RotSym) (hc : closedE r.exp = true) (hd : PrimitiveRotation.depth r ≤ 3)
    (hq : ∀ f ∈ r.axis, f.reg = .q) :
    inlineAt gs (fuel + 16) base am ((select r).inst a mb) =
      some (scopedInst base mb r, ScopedPrimitiveRotation.nextBase base r,
        ScopedPrimitiveRotation.nextMap am r) := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · have hs : select r = .phase := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]
    simp only [Tmpl.inst, scopedInst, ScopedPrimitiveRotation.nextBase,
      ScopedPrimitiveRotation.nextMap, hz]
    rfl
  · have hs : select r = .frame r.axis := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]
    simpa only [Tmpl.inst, scopedInst, ScopedPrimitiveRotation.nextBase,
      ScopedPrimitiveRotation.nextMap, hz] using
      ScopedPrimitiveSyntax.frame_inline gs (fuel + 15) base am r.axis hq
  · have hs : select r = .quarter r := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]
    simpa only [Tmpl.inst, scopedInst, ScopedPrimitiveRotation.nextBase,
      ScopedPrimitiveRotation.nextMap, hz, quarterAt_eq] using
      namedQuarter_inline gs fuel base a _ _ am r hq
  · have hs : select r = .inject r := by
      simp only [PrimitiveRotation.depth] at hz
      simp [select, hc, hz]
    rw [hs]
    simpa only [Tmpl.inst, scopedInst, ScopedPrimitiveRotation.nextBase,
      ScopedPrimitiveRotation.nextMap, hz, injectAt_eq] using
      namedT_inline gs fuel base a _ _ _ _ _ _ _ _ am r hq

section Scoped

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- ★ **A scoped template instance means the existing primitive command at the scoper's site.** -/
theorem scopedInst_allocated (cfg : Placement) (st : ACursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (base mb : GExpr) (r : RotSym) (hd : PrimitiveRotation.depth r ≤ 3) :
    AllocatedAs cfg st (namedAfter cfg st mb r) aenv dim env (scopedInst base mb r)
      (PrimitiveRotation.command cfg st env aenv base dim r) := by
  have hz : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  obtain ⟨h01, h23, h45⟩ := keys_distinct mb
  rcases hz with hz | hz | hz | hz
  · simp only [scopedInst, namedAfter, PrimitiveRotation.command, hz]
    exact AllocatedAs.nop cfg st aenv dim env
  · simp only [scopedInst, namedAfter, PrimitiveRotation.command, hz]
    exact GenericRotationAllocation.frame_allocated cfg st aenv dim env r.axis
  · simp only [scopedInst, namedAfter, PrimitiveRotation.command, hz, quarterAt_eq]
    exact NamedQuarterAllocation.allocated cfg st aenv dim env base _ _ h01 r
  · have ha := NamedTAllocation.allocated cfg st aenv dim env base (next base) (next (next base))
      _ _ _ _ _ _ h01 h23 h45 r
    have hh := ha.congr (fun ρ ↦ (PrimitiveRelocation.injection cfg cfg st st aenv aenv dim env
      env base (next base) (next (next base)) base (.add base (.lit 1)) (.add base (.lit 2))
      r r rfl rfl rfl
      (by simp only [next_eval, nexpr_eval])
      (fun _ ↦ by simp only [next_eval, nexpr_eval]) rfl rfl ρ).symm)
    simpa only [scopedInst, namedAfter, PrimitiveRotation.command, hz] using hh

/-! ## A whole block through the scoper -/

/-- The scoper's image of a P6 block, instance by instance. -/
def scopedList (recd : GExpr) : GExpr → Nat → List RotSym → List QParamPPMAST
  | _, _, [] => []
  | base, mn, r :: rs => scopedInst base (.add recd (.lit mn)) r ::
      scopedList recd (ScopedPrimitiveRotation.nextBase base r) (mn + (select r).recs) rs

/-- The allocator state after a scoped block. -/
def namedAfterList (cfg : Placement) (recd : GExpr) : ACursor → Nat → List RotSym → ACursor
  | st, _, [] => st
  | st, mn, r :: rs =>
      namedAfterList cfg recd (namedAfter cfg st (.add recd (.lit mn)) r) (mn + (select r).recs) rs

/-- ★ **The scoper on a whole P6 block** is the instance-wise image, and it threads its fresh
base exactly as it does through the existing compiler's run (`ScopedRunAllocation.finalBase`). -/
theorem blockList_inline (gs : PPMGadgetEnv) (σ : Cursor) (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hq : ∀ r ∈ rs, ∀ f ∈ r.axis, f.reg = .q) :
    ∀ (base : GExpr) (n mn : Nat) (am : AMap) (fuel : Nat), rs.length + 16 ≤ fuel →
      inlineAt gs fuel base am (QParamPPMAST.seqAll (blockList σ n mn (rs.map select))) =
      some (QParamPPMAST.seqAll (scopedList σ.recd base mn rs),
        ScopedRunAllocation.finalBase base rs, ScopedRunAllocation.finalMap am rs) := by
  induction rs with
  | nil =>
    intro base n mn am fuel hf
    cases fuel with
    | zero => simp at hf
    | succ fuel => rfl
  | cons r rs ih =>
    intro base n mn am fuel hf
    have hr := hp r (by simp)
    have hqr := hq r (by simp)
    have hleaf := fun f (h : 16 ≤ f) ↦ by
      have hh := inst_inline gs (f - 16) base (.add σ.anc (.lit n)) (.add σ.recd (.lit mn)) am r
        hr.1 hr.2 hqr
      rwa [Nat.sub_add_cancel h] at hh
    cases rs with
    | nil =>
      simpa only [List.map_cons, List.map_nil, blockList, scopedList, QParamPPMAST.seqAll,
        ScopedRunAllocation.finalBase, ScopedRunAllocation.finalMap] using
        hleaf fuel (by simp only [List.length_cons, List.length_nil] at hf; omega)
    | cons s ss =>
      cases fuel with
      | zero => simp at hf
      | succ fuel =>
        have hh := hleaf fuel (by simp only [List.length_cons] at hf; omega)
        have ht := ih (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hq x (List.mem_cons_of_mem _ hx))
          (ScopedPrimitiveRotation.nextBase base r) (n + (select r).anc) (mn + (select r).recs)
          (ScopedPrimitiveRotation.nextMap am r) fuel
          (by simp only [List.length_cons] at hf ⊢; omega)
        simp only [List.map_cons, blockList, scopedList, QParamPPMAST.seqAll,
          ScopedRunAllocation.finalBase, ScopedRunAllocation.finalMap] at ht ⊢
        exact ScopedCalls.derives_app gs fuel base _ _ am _ _ _ _ _ _ hh ht

theorem block_inline (gs : PPMGadgetEnv) (σ : Cursor) (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hq : ∀ r ∈ rs, ∀ f ∈ r.axis, f.reg = .q) (base : GExpr) (am : AMap) (fuel : Nat)
    (hf : rs.length + 16 ≤ fuel) :
    inlineAt gs fuel base am (blockAt σ (rs.map select)).1 =
      some (QParamPPMAST.seqAll (scopedList σ.recd base 0 rs),
        ScopedRunAllocation.finalBase base rs, ScopedRunAllocation.finalMap am rs) :=
  blockList_inline gs σ rs hp hq base 0 0 am fuel hf

open FormalRV.QParamSpecPPM.ExactRunComposition (Step commandFrom cleanPool junkFrom)
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (stages rightCommand)

theorem namedAfterList_base (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (recd : GExpr) :
    ∀ (rs : List RotSym) (mn : Nat) (stN stL : ACursor),
      stN.base.eval env aenv = stL.base.eval env aenv →
      (namedAfterList cfg recd stN mn rs).base.eval env aenv =
        (PrimitiveRunAllocation.after cfg stL rs).base.eval env aenv
  | [], _, _, _, hb => hb
  | r :: rs, _, stN, stL, hb =>
      namedAfterList_base cfg env aenv recd rs _ _ _ (namedAfter_base cfg stN stL aenv env _ r hb)

/-- Right-associated: a scoped block denotes the existing run's command, from the existing
compiler's cursor chain `stL`, which differs from the actual chain `stN` only in record keys. -/
theorem scopedList_allocated (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (dim : Nat)
    (recd : GExpr) :
    ∀ (rs : List RotSym) (base : GExpr) (mn : Nat) (stN stL : ACursor),
      (∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) →
      stN.base.eval env aenv = stL.base.eval env aenv →
      AllocatedAs cfg stN (namedAfterList cfg recd stN mn rs) aenv dim env
        (QParamPPMAST.seqAll (scopedList recd base mn rs))
        (rightCommand (stages cfg env aenv dim (ScopedRunAllocation.items cfg base stL rs)))
  | [], _, _, stN, _, _, _ => by
      simpa [scopedList, namedAfterList, ScopedRunAllocation.items, stages, rightCommand,
        QParamPPMAST.seqAll] using AllocatedAs.nop cfg stN aenv dim env
  | r :: rs, base, mn, stN, stL, hprim, hb => by
      have hr := hprim r (by simp)
      have hleaf := scopedInst_allocated cfg stN aenv dim env base (.add recd (.lit mn)) r hr.2
      have hleaf' := hleaf.congr
        (fun ρ => (command_congr cfg stN stL aenv dim env base r hb ρ).symm)
      have hrest := scopedList_allocated cfg env aenv dim recd rs
        (ScopedPrimitiveRotation.nextBase base r) (mn + (select r).recs)
        (namedAfter cfg stN (.add recd (.lit mn)) r) (PrimitiveRotation.after cfg stL r)
        (fun x hx => hprim x (by simp [hx])) (namedAfter_base cfg stN stL aenv env _ r hb)
      cases rs with
      | nil =>
          simpa [scopedList, namedAfterList, ScopedRunAllocation.items, stages, rightCommand,
            QParamPPMAST.seqAll, PrimitiveRotation.step] using hleaf'
      | cons s ss =>
          have happ := hleaf'.app hrest
          simp only [scopedList, namedAfterList] at happ ⊢
          simpa [ScopedRunAllocation.items, stages, rightCommand, QParamPPMAST.seqAll,
            PrimitiveRotation.step] using happ

/-- ★ **A scoped P6 block denotes the existing run command.** -/
theorem scopedBlock_allocated (cfg : Placement) (st : ACursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (recd base : GExpr) (rs : List RotSym)
    (hprim : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) :
    AllocatedAs cfg st (namedAfterList cfg recd st 0 rs) aenv dim env
      (QParamPPMAST.seqAll (scopedList recd base 0 rs))
      (commandFrom (stages cfg env aenv dim (ScopedRunAllocation.items cfg base st rs))
        Com.cskip) :=
  (scopedList_allocated cfg env aenv dim recd rs base 0 st st hprim rfl).congr fun ρ =>
    PrimitiveRunAllocation.commandFrom_channel _ Com.cskip ρ

/-! ## The run leaf packet -/

open FormalRV.QParamSpecPPM.ScopedProgramComposition (Packet)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.QParam (depth)
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged items command junk runFactor Ready)

/-- ★★ **The run leaf.**  A maximal source run `c`, compiled by P3–P6 and scoped by the VM, is a
composable compilation packet.  Source execution and the region contract are the existing
checked-run packet's; the allocation column is `scopedBlock_allocated`.  The premises are the
existing run packet's, verbatim. -/
theorem run_packet (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (cfg : Placement) (st : ACursor) (env : VarEnv) (ae : ArrEnv)
    (dim D M lo hi : Nat) (base : GExpr) (σ : Cursor) (am : AMap) (c : Circ)
    (data : List Nat)
    (hsf : depth c ≤ sf) (htf : (merged c).length + 16 ≤ tf)
    (hc : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hr : Ready cfg st env ae dim base c data)
    (hlo : lo ≤ hi) (hD : D ≤ lo) (hhi : hi ≤ M) (hM : M < dim)
    (hpool : ∀ i ∈ items cfg st base c,
      ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation, w ∈ pool M lo hi)
    (ht : ∀ i ∈ items cfg st base c,
      ∀ w ∈ PrimitiveRotation.touched cfg i.before env ae i.site i.rotation, D ≤ w ∧ w < hi) :
    ∃ Cs : BaseCom dim,
      inlineAt pgs tf base am (blockAt σ ((merged c).map select)).1 =
        some (QParamPPMAST.seqAll (scopedList σ.recd base 0 (merged c)),
          ScopedRunAllocation.finalBase base (merged c),
          ScopedRunAllocation.finalMap am (merged c)) ∧
      Packet gs sf cfg st (namedAfterList cfg σ.recd st 0 (merged c)) ae dim env
        (cfg.dataOff.eval env ae) D M lo hi c
        (QParamPPMAST.seqAll (scopedList σ.recd base 0 (merged c)))
        (command cfg st env ae dim base c) Cs (junk cfg st env ae dim base c) 0
        (ExactChannelBounds.factor (command cfg st env ae dim base c))
        (runFactor cfg st env ae dim base c * ExactChannelBounds.factor Cs)
        (runFactor cfg st env ae dim base c) := by
  obtain ⟨Cs, _, _, pk⟩ := ScopedCheckedRun.packet gs sf pgs tf cfg st env ae dim D M lo hi
    base (.lit 0) am c data hsf htf hc hr hlo hD hhi hM hpool ht
  have hp := ScopedCheckedRun.rotation_property cfg st base c
    (fun r ↦ closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) hr.primitive
  have hq := ScopedCheckedRun.rotation_property cfg st base c
    (fun r ↦ ∀ f ∈ r.axis, f.reg = .q) (fun i hi ↦ (hr.valid i hi).quantum)
  exact ⟨Cs, block_inline pgs σ (merged c) hp hq base am tf htf,
    pk.source, scopedBlock_allocated cfg st env ae dim σ.recd base (merged c) hp, pk.region⟩

open FormalRV.QParamSpecPPM.ScopedProductionCore (Produced runBounds source_eq)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (ancStart recordStart)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)

/-- The same leaf from the four scalar layout inequalities, in the shared `Produced` form. -/
theorem run_produced (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (cfg : Placement) (st : ACursor) (ae : ArrEnv)
    (dim D : Nat) (env : VarEnv) (base : GExpr) (σ : Cursor) (am : AMap) (c : Circ)
    (hf : depth c ≤ sf) (htf : (merged c).length + 16 ≤ tf)
    (hc : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hb : ScopedCheckedRunIntervals.backendCheck c = true)
    (hda : D ≤ ancStart cfg env ae base)
    (har : ancStart cfg env ae base + preparationCount (merged c) ≤ recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤
      cfg.measAnc.eval env ae) (hm : cfg.measAnc.eval env ae < dim) :
    inlineAt pgs tf base am (blockAt σ ((merged c).map select)).1 =
        some (QParamPPMAST.seqAll (scopedList σ.recd base 0 (merged c)),
          ScopedRunAllocation.finalBase base (merged c),
          ScopedRunAllocation.finalMap am (merged c)) ∧
      Produced gs sf cfg st (namedAfterList cfg σ.recd st 0 (merged c)) ae dim env
        (cfg.dataOff.eval env ae) D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
        (recordStart cfg st env ae + 3 * preparationCount (merged c)) c
        (QParamPPMAST.seqAll (scopedList σ.recd base 0 (merged c)))
        (runBounds gs sf cfg st ae dim env base c) := by
  have hl := ScopedCheckedRunIntervals.layout cfg st env ae dim D base c hc hb hda har hrm hm
  obtain ⟨S, hs, pk⟩ := run_packet gs sf pgs tf cfg st env ae dim D (cfg.measAnc.eval env ae)
    (recordStart cfg st env ae) (recordStart cfg st env ae + 3 * preparationCount (merged c))
    base σ am c (List.range D) hf htf hc hl.ready (by omega) (by omega) hrm hm hl.clean
    hl.touched
  refine ⟨hs, command cfg st env ae dim base c, S, junk cfg st env ae dim base c, ?_⟩
  simpa only [runBounds, source_eq pk.source] using pk

end Scoped

#verify_clean namedQuarter_inline
#verify_clean namedT_inline
#verify_clean inst_inline
#verify_clean scopedInst_allocated
#verify_clean blockList_inline
#verify_clean scopedList_allocated
#verify_clean scopedBlock_allocated
#verify_clean run_packet
#verify_clean run_produced

end FormalRV.Descent.Passes
