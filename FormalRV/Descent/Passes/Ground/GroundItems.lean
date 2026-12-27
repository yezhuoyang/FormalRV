import FormalRV.Descent.Passes.MapInline.MapInlineAt
import FormalRV.Descent.Passes.Ground.GroundLeaf
import FormalRV.QParamSpecPPM.ScopedPackets.SingleZMeasurement

/-!
# Ground packets for the items of the rotation IR

The printer spells a source measurement as a single-`Z` Pauli measurement (`measNorm`); it
changes nothing else a template emits (`measNorm_tmpl`).  This module gives each item of the IR
its ground packet: a run of pending source runs (`pend_gp`), a measurement (`meas_gp`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax (axis_data)

/-! ## The printer's measurement spelling -/

theorem measNorm_seqAll : ∀ L : List QParamPPMAST,
    measNorm (QParamPPMAST.seqAll L) = QParamPPMAST.seqAll (L.map measNorm)
  | [] => rfl
  | [x] => by simp [QParamPPMAST.seqAll]
  | x :: y :: L => by
      simp only [QParamPPMAST.seqAll, List.map_cons]
      rw [show measNorm (.app x (QParamPPMAST.seqAll (y :: L))) =
          .app (measNorm x) (measNorm (QParamPPMAST.seqAll (y :: L))) from rfl,
        measNorm_seqAll (y :: L)]
      rfl

theorem measNorm_quarter (a m0 m1 : GExpr) (r : RotSym) :
    (NamedQuarterAllocation.instructions a m0 m1 r).map measNorm =
      NamedQuarterAllocation.instructions a m0 m1 r := by
  cases h : r.neg <;> simp [NamedQuarterAllocation.instructions, h, measNorm]

/-- The printer's measurement spelling does not touch a template. -/
theorem measNorm_tmpl (a b c : GExpr) (m : Nat → GExpr) (r : RotSym) :
    (tmplList a b c m r).map measNorm = tmplList a b c m r := by
  unfold tmplList
  split
  · simp [measNorm]
  · exact measNorm_quarter _ _ _ r
  · cases h : r.neg <;>
      simp [NamedTAllocation.instructions, h, measNorm, measNorm_seqAll, measNorm_quarter]
  · rfl

theorem measNorm_groundBlock (env : VarEnv) (ae : ArrEnv) (σ : Cursor) :
    ∀ (n mn : Nat) (rs : List RotSym),
      (groundBlock env ae σ n mn rs).map measNorm = groundBlock env ae σ n mn rs
  | _, _, [] => rfl
  | n, mn, r :: rs => by
      simp only [groundBlock, List.map_append, measNorm_tmpl, measNorm_groundBlock]

/-! ## Blocks over concatenated runs -/

/-- The site and record offsets a list of rotations' templates consume in P6. -/
def ancOf (rs : List RotSym) : Nat := (rs.map (fun r ↦ (select r).anc)).sum
def recsOf (rs : List RotSym) : Nat := (rs.map (fun r ↦ (select r).recs)).sum

theorem blockList_append (σ : Cursor) :
    ∀ (A B : List RotSym) (n mn : Nat),
      blockList σ n mn ((A ++ B).map select) =
        blockList σ n mn (A.map select) ++ blockList σ (n + ancOf A) (mn + recsOf A) (B.map select)
  | [], B, n, mn => by simp [blockList, ancOf, recsOf]
  | r :: A, B, n, mn => by
      simp only [List.cons_append, List.map_cons, blockList, blockList_append σ A B,
        ancOf, recsOf, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem groundBlock_append (env : VarEnv) (ae : ArrEnv) (σ : Cursor) :
    ∀ (A B : List RotSym) (n mn : Nat),
      groundBlock env ae σ n mn (A ++ B) =
        groundBlock env ae σ n mn A ++ groundBlock env ae σ (n + ancOf A) (mn + recsOf A) B
  | [], B, n, mn => by simp [groundBlock, ancOf, recsOf]
  | r :: A, B, n, mn => by
      simp only [List.cons_append, groundBlock, groundBlock_append env ae σ A B, ancOf, recsOf,
        List.map_cons, List.sum_cons, List.append_assoc, Nat.add_assoc]

theorem scopedBlock_append (env : VarEnv) (ae : ArrEnv) (recd : GExpr) :
    ∀ (A B : List RotSym) (bb mn : Nat),
      scopedBlock env ae recd bb mn (A ++ B) =
        scopedBlock env ae recd bb mn A ++
          scopedBlock env ae recd (bb + ScopedRunAllocation.preparationCount A) (mn + recsOf A) B
  | [], B, bb, mn => by simp [scopedBlock, recsOf, ScopedRunAllocation.preparationCount]
  | r :: A, B, bb, mn => by
      simp only [List.cons_append, scopedBlock, scopedBlock_append env ae recd A B, recsOf,
        ScopedRunAllocation.preparationCount, List.map_cons, List.sum_cons, List.append_assoc,
        Nat.add_assoc]

theorem blockAfter_append (env : VarEnv) (ae : ArrEnv)
    (cfg : FormalRV.QParamSpecPPM.ContextualAllocation.Placement) (recd : GExpr) :
    ∀ (A B : List RotSym) (st : FormalRV.QParamSpecPPM.ContextualAllocation.Cursor) (mn : Nat),
      blockAfter env ae cfg recd st mn (A ++ B) =
        blockAfter env ae cfg recd (blockAfter env ae cfg recd st mn A) (mn + recsOf A) B
  | [], B, st, mn => by simp [blockAfter, recsOf]
  | r :: A, B, st, mn => by
      simp only [List.cons_append, blockAfter, blockAfter_append env ae cfg recd A B, recsOf,
        List.map_cons, List.sum_cons, Nat.add_assoc]

theorem finalMap_append (am : AMap) :
    ∀ (A B : List RotSym), ScopedRunAllocation.finalMap am (A ++ B) =
      ScopedRunAllocation.finalMap (ScopedRunAllocation.finalMap am A) B
  | [], _ => rfl
  | r :: A, B => by
      simp only [List.cons_append, ScopedRunAllocation.finalMap]
      exact finalMap_append _ A B

theorem prep_append (A B : List RotSym) :
    ScopedRunAllocation.preparationCount (A ++ B) =
      ScopedRunAllocation.preparationCount A + ScopedRunAllocation.preparationCount B := by
  simp [ScopedRunAllocation.preparationCount]

/-! ## Pending runs -/

section Pend

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount finalMap)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

theorem Inst.app_inv {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} {a b : QParamPPMAST}
    {L : List QParamPPMAST} (h : Inst genv ae env (.app a b) L) :
    ∃ A B, Inst genv ae env a A ∧ Inst genv ae env b B ∧ L = A ++ B := by
  obtain ⟨f, hf⟩ := h
  cases f with
  | zero => simp [inst] at hf
  | succ f =>
    simp only [inst, Option.bind_eq_bind] at hf
    obtain ⟨A, ha, hf⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨B, hb, hf⟩ := Option.bind_eq_some_iff.mp hf
    simp only [Option.pure_def, Option.some.injEq] at hf
    exact ⟨A, B, ⟨f, ha⟩, ⟨f, hb⟩, hf.symm⟩

theorem Inst.seqAll_append {genv : PPMGadgetEnv} {ae : ArrEnv} {env : VarEnv} :
    ∀ {X Y A B : List QParamPPMAST}, Inst genv ae env (QParamPPMAST.seqAll X) A →
      Inst genv ae env (QParamPPMAST.seqAll Y) B →
      Inst genv ae env (QParamPPMAST.seqAll (X ++ Y)) (A ++ B)
  | [], Y, A, B, hA, hB => by
      rw [Inst.nop_inv hA]; simpa using! hB
  | [x], Y, A, B, hA, hB => Inst.seqAll_cons (by simpa [QParamPPMAST.seqAll] using! hA) hB
  | x :: x' :: X, Y, A, B, hA, hB => by
      obtain ⟨A1, A2, h1, h2, rfl⟩ := Inst.app_inv (a := x)
        (b := QParamPPMAST.seqAll (x' :: X)) hA
      have := Inst.seqAll_cons h1 (Inst.seqAll_append h2 hB)
      simpa [List.append_assoc] using! this

/-- The rotations P4 leaves for a list of source runs. -/
def rotsOf (ps : List Run) : List RotSym := ps.flatMap (fun r ↦ merged r.src)

theorem rotsOf_cons (r : Run) (ps : List Run) : rotsOf (r :: ps) = merged r.src ++ rotsOf ps := by
  simp [rotsOf]

/-- The run check, the backend check. -/
def RunOK (D : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat) (c : Circ) : Prop :=
  check D env ae off c = true ∧ ScopedCheckedRunIntervals.backendCheck c = true

theorem blockAfter_closed (env : VarEnv) (ae : ArrEnv) (cfg : Placement) (recd : GExpr)
    (rs : List RotSym) (st : ACursor) (mn : Nat)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hst : ClosedE ae st.base) : ClosedE ae (blockAfter env ae cfg recd st mn rs).base := by
  intro e
  rw [blockAfter_base env ae cfg recd e rs st mn hp, blockAfter_base env ae cfg recd [] rs st mn hp,
    hst e]

/-- **Pending source runs**, each a checked maximal run, flushed as one P6 block. -/
theorem pend_gp (gs : GadgetEnv) (genv : PPMGadgetEnv) (cfg : Placement) (ae : ArrEnv)
    (hcfg : ClosedCfg cfg ae) (dim D : Nat) (env : VarEnv) (σ : Cursor) (F : Nat) :
    ∀ (ps : List Run) (n mn bb : Nat) (st : ACursor) (am : AMap),
      ClosedE ae st.base →
      (∀ r ∈ ps, RunOK D env ae (cfg.dataOff.eval env ae) r.src) →
      D ≤ cfg.ancBase.eval [] ae →
      cfg.ancBase.eval [] ae + (bb + preparationCount (rotsOf ps)) ≤ cfg.mBase.eval [] ae →
      cfg.mBase.eval [] ae + (st.base.eval [] ae + 3 * preparationCount (rotsOf ps)) ≤
        cfg.measAnc.eval [] ae →
      cfg.measAnc.eval [] ae < dim →
      Inst genv ae env (QParamPPMAST.seqAll (blockList σ n mn ((rotsOf ps).map select)))
          (groundBlock env ae σ n mn (rotsOf ps)) ∧
        scopeL genv (F + 17) (.lit bb) am (groundBlock env ae σ n mn (rotsOf ps)) =
          some (scopedBlock env ae σ.recd bb mn (rotsOf ps),
            .lit (bb + preparationCount (rotsOf ps)), finalMap am (rotsOf ps)) ∧
        ClosedE ae (blockAfter env ae cfg σ.recd st mn (rotsOf ps)).base ∧
        (blockAfter env ae cfg σ.recd st mn (rotsOf ps)).base.eval [] ae =
          st.base.eval [] ae + 3 * preparationCount (rotsOf ps) ∧
        ∃ Cp Cs, GP gs cfg st (blockAfter env ae cfg σ.recd st mn (rotsOf ps)) ae dim env
          (cfg.dataOff.eval env ae) D (cfg.measAnc.eval [] ae)
          (cfg.mBase.eval [] ae + st.base.eval [] ae)
          (cfg.mBase.eval [] ae + (st.base.eval [] ae + 3 * preparationCount (rotsOf ps)))
          (srcL (ps.map .leaf)) (scopedBlock env ae σ.recd bb mn (rotsOf ps)) Cp Cs 0
  | [], n, mn, bb, st, am, hst, _, hD, _, hrm, hM => by
      have hr : rotsOf [] = [] := rfl
      simp only [hr, List.map_nil, groundBlock, scopedBlock, blockAfter,
        ScopedRunAllocation.preparationCount, List.sum_nil, Nat.mul_zero, Nat.add_zero, blockList,
        srcL]
      exact ⟨⟨1, rfl⟩, by first | rfl | trivial, hst, by first | rfl | trivial, _, _,
        GPR.skip st _ (by omega) (by omega) hM⟩
  | r :: ps, n, mn, bb, st, am, hst, hok, hD, har, hrm, hM => by
      obtain ⟨hc, hb⟩ := hok r (by simp)
      have hp := ScopedCheckedRunIntervals.backend_checked r.src hb
      rw [rotsOf_cons, prep_append] at har hrm
      obtain ⟨hi1, hs1, G1⟩ := run_gp gs genv cfg ae hcfg st hst dim D env bb σ n mn am r.src F
        hc hb (by simp only [ScopedRunIntervals.ancStart, nexpr_eval, hcfg.anc env]; omega)
        (by simp only [ScopedRunIntervals.ancStart, ScopedRunIntervals.recordStart, nexpr_eval,
              hcfg.anc env, hcfg.mrec env, hst env]; omega)
        (by simp only [ScopedRunIntervals.recordStart, hcfg.mrec env, hst env, hcfg.meas env]
            omega)
        (by rw [hcfg.meas env]; exact hM)
      obtain ⟨Cs, g1⟩ := G1
      have hst1 := blockAfter_closed env ae cfg σ.recd (merged r.src) st mn hp hst
      have hb1 := blockAfter_base env ae cfg σ.recd [] (merged r.src) st mn hp
      simp only [ScopedRunIntervals.recordStart, hcfg.mrec env, hst env, hcfg.meas env] at g1
      cases ps with
      | nil =>
          simp only [rotsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
            List.map_nil, srcL] at *
          rw [show cfg.mBase.eval [] ae + st.base.eval [] ae + 3 * preparationCount (merged r.src) =
            cfg.mBase.eval [] ae + (st.base.eval [] ae + 3 * preparationCount (merged r.src)) from
            Nat.add_assoc _ _ _] at g1
          exact ⟨hi1, hs1, hst1, hb1, _, _, g1⟩
      | cons r' ps' =>
          obtain ⟨hi2, hs2, hst2, hb2, Cp2, Cs2, g2⟩ :=
            pend_gp gs genv cfg ae hcfg dim D env σ F (r' :: ps') (n + ancOf (merged r.src))
              (mn + recsOf (merged r.src)) (bb + preparationCount (merged r.src))
              (blockAfter env ae cfg σ.recd st mn (merged r.src))
              (finalMap am (merged r.src)) hst1 (fun x hx ↦ hok x (by simp [hx])) hD
              (by omega) (by rw [hb1]; omega) hM
          have hp2 : ∀ x ∈ rotsOf (r' :: ps'), closedE x.exp = true ∧
              PrimitiveRotation.depth x ≤ 3 := by
            intro x hx
            simp only [rotsOf, List.mem_flatMap] at hx
            obtain ⟨y, hy, hxy⟩ := hx
            exact ScopedCheckedRunIntervals.backend_checked y.src
              (hok y (List.mem_cons_of_mem _ hy)).2 x hxy
          have hbase2 := blockAfter_base env ae cfg σ.recd [] (rotsOf (r' :: ps'))
            (blockAfter env ae cfg σ.recd st mn (merged r.src)) (mn + recsOf (merged r.src)) hp2
          rw [hb1] at g2 hb2
          rw [show cfg.mBase.eval [] ae + st.base.eval [] ae + 3 * preparationCount (merged r.src) =
            cfg.mBase.eval [] ae + (st.base.eval [] ae + 3 * preparationCount (merged r.src)) from
            Nat.add_assoc _ _ _] at g1
          have g := g1.seq g2
          simp only [add_zero] at g
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [rotsOf_cons, blockList_append, groundBlock_append]
            exact Inst.seqAll_append hi1 hi2
          · rw [rotsOf_cons, groundBlock_append, scopedBlock_append, prep_append, finalMap_append]
            have := scopeL_append genv (F + 17) _ _ _ _ _ _ _ _ _ _ hs1 hs2
            simpa [Nat.add_assoc] using! this
          · rw [rotsOf_cons, blockAfter_append]; exact hst2
          · rw [rotsOf_cons, blockAfter_append, hb2, prep_append]; ring
          · rw [rotsOf_cons, blockAfter_append, scopedBlock_append, prep_append]
            rw [show cfg.mBase.eval [] ae + (st.base.eval [] ae +
                3 * (preparationCount (merged r.src) + preparationCount (rotsOf (r' :: ps')))) =
                cfg.mBase.eval [] ae + (st.base.eval [] ae + 3 * preparationCount (merged r.src) +
                  3 * preparationCount (rotsOf (r' :: ps'))) by ring]
            simp only [List.map_cons, srcL] at g ⊢
            exact ⟨_, _, g⟩

end Pend

/-! ## A measurement -/

section Meas

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

theorem measNorm_meas (a b : GExpr) :
    measNorm (.meas a b) = SingleZMeasurement.target a b := rfl

/-- The scoper passes a data-only measurement through. -/
theorem scopeL_meas (genv : PPMGadgetEnv) (F : Nat) (base : GExpr) (am : AMap) (a b : GExpr) :
    scopeL genv (F + 1) base am [SingleZMeasurement.target a b] =
      some ([SingleZMeasurement.target a b], base, am) := by
  have h := sc_measP genv F base am [⟨a, .z, .q⟩] _ ⟨b, .c⟩
    (axis_data am [⟨a, .z, .q⟩] (by simp))
  simp only [SingleZMeasurement.target, scopeL_cons genv base am h, scopeL_nil, Option.map_some]

/-- **A source measurement, printed as a single-`Z` Pauli measurement.** -/
theorem meas_gp (gs : GadgetEnv) (cfg : Placement) (ae : ArrEnv) (hcfg : ClosedCfg cfg ae)
    (st : ACursor) (dim D M cursor : Nat) (env : VarEnv) (q k : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : k.eval env ae < D)
    (hqr : k.eval env ae ≠ cfg.dataOff.eval env ae + q.eval env ae)
    (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim) (hm : cfg.measAnc.eval [] ae = M) :
    ∃ Cp Cs, GP gs cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      (.measure q k) [SingleZMeasurement.target (litE env ae q) (litE env ae k)]
      Cp Cs 0 := by
  have hm' : cfg.measAnc.eval env ae = M := by rw [hcfg.meas env, hm]
  have pk := fun sf ↦ SingleZMeasurement.packet gs sf cfg st ae dim env D M cursor q k hq hr hqr
    hD hc hM hm'
  have ha := SingleZMeasurement.allocated cfg st ae dim [] (litE env ae q) (litE env ae k)
  simp only [litE, nexpr_eval, hm, (hcfg.data env).symm] at ha
  have hok := comOK_measurement (dim := dim) (cfg.dataOff.eval env ae + q.eval env ae)
    (k.eval env ae) (by omega) (by omega)
  exact ⟨_, _, ⟨1, fun g hg ↦ by
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      exact (pk g).source⟩,
    by simpa [QParamPPMAST.seqAll, litE] using! ha,
    OCapsule.of_exact (pk 0).region.to_exact invis_id hok⟩

end Meas

/-! ## Substitution by nothing -/

theorem gpred_subst_nil (p : GPred) : p.subst [] = p := by
  cases p <;> simp [GPred.subst, MapInline.subst_nil]

theorem csite_subst_nil (c : CSite) : c.subst [] = c := by
  cases c; simp [CSite.subst, MapInline.subst_nil]

theorem map_subst_nil (m : MapExpr) : m.subst [] = m := by
  cases m <;> simp [MapExpr.subst, MapInline.subst_nil]

/-- The scoper's hygiene renaming, with nothing to avoid and nothing to substitute, is the
identity. -/
theorem substEWithAvoid_nil : ∀ p : QParamPPMAST, p.substEWithAvoid [] [] = p := by
  intro p
  induction p with
  | gate g => cases g <;> simp [QParamPPMAST.substEWithAvoid, MapInline.subst_nil]
  | rot r => simp [QParamPPMAST.substEWithAvoid, MapInline.subst_nil]
  | frameC r => simp [QParamPPMAST.substEWithAvoid, MapInline.subst_nil]
  | forRange v l h b ih =>
      simp [QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder, MapInline.subst_nil, ih]
  | forRangeH v l h b ih =>
      simp [QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder, MapInline.subst_nil, ih]
  | forRangeDown v h b ih =>
      simp [QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder, MapInline.subst_nil, ih]
  | parityC v n s q d =>
      simp [QParamPPMAST.substEWithAvoid, QParamPPMAST.underBinder, MapInline.subst_nil,
        gpred_subst_nil, csite_subst_nil]
  | _ => simp_all [QParamPPMAST.substEWithAvoid, MapInline.subst_nil, gpred_subst_nil,
      map_subst_nil, csite_subst_nil]

/-! ## A stream of loop trips -/

section Loop

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

theorem foldr_useq_congr {dim : Nat} (X Y : Nat → BaseCom dim) :
    ∀ (ks : List Nat), (∀ j ∈ ks, X j = Y j) →
      ks.foldr (fun j acc ↦ Com.useq (X j) acc) Com.cskip =
        ks.foldr (fun j acc ↦ Com.useq (Y j) acc) Com.cskip
  | [], _ => rfl
  | j :: js, h => by
      simp only [List.foldr_cons, h j (by simp),
        foldr_useq_congr X Y js (fun i hi ↦ h i (by simp [hi]))]

/-- **Trips, threaded.**  Each trip, from whatever state the previous one left, scopes and
allocates; once the stream's final state is known to fit, every trip is a ground packet, and the
stream is one: its target is the trips' targets in order, its source channel the trips' channels
composed head first, its error at most the sum of the trips' bounds `E`. -/
theorem loop_acc (gs : GadgetEnv) (genv : PPMGadgetEnv) (cfg : Placement) (ae : ArrEnv)
    (dim D M off : Nat) {L : VarEnv → Nat → Circ → BaseCom dim → Prop} [Lowers gs ae dim L]
    (body : Circ) (envOf : Nat → VarEnv) (Lk : Nat → List QParamPPMAST)
    (E : Nat → ℝ) (Bmax Rmax : Nat) (hD : D ≤ cfg.mBase.eval [] ae)
    (hRM : cfg.mBase.eval [] ae + Rmax ≤ M) (hM : M < dim) :
    ∀ (ks : List Nat), ks.Nodup →
    (∀ k ∈ ks, ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
      ∃ outs bb' am' st', (∃ F0, ∀ F, F0 ≤ F →
          scopeL genv F (.lit bb) am (Lk k) = some (outs, .lit bb', am')) ∧
        ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
        (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
        (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax → ∃ Cp Cs ε, ε ≤ E k ∧
          GPR cfg st st' ae dim L (envOf k) off D M (cfg.mBase.eval [] ae + st.base.eval [] ae)
            (cfg.mBase.eval [] ae + st'.base.eval [] ae) body outs Cp Cs ε)) →
    ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
      ∃ outs bb' am' st', (∃ F0, ∀ F, F0 ≤ F →
          scopeL genv F (.lit bb) am (ks.flatMap Lk) = some (outs, .lit bb', am')) ∧
        ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
        (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
        (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax →
          ∃ (Cp : BaseCom dim) (X : Nat → BaseCom dim) (ε : ℝ), ε ≤ (ks.map E).sum ∧
            AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp ∧
            OCapsule dim D M (cfg.mBase.eval [] ae + st.base.eval [] ae)
              (cfg.mBase.eval [] ae + st'.base.eval [] ae) Cp
              (c_eval (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)) ε ∧
            ∀ k ∈ ks, L (envOf k) off body (X k))
  | [], _, _, st, bb, am, hst =>
      ⟨[], bb, am, st, ⟨0, fun _ _ ↦ rfl⟩, hst, le_rfl, le_rfl,
        ⟨Com.cskip, AllocatedAs.nop cfg st ae dim []⟩, fun _ hR ↦
        ⟨Com.cskip, fun _ ↦ Com.cskip, 0, by simp, AllocatedAs.nop cfg st ae dim [],
          OCapsule.skip _ (by omega) (by omega) hM, by simp⟩⟩
  | k :: ks, hnd, trip, st, bb, am, hst => by
      have hk : k ∉ ks := (List.nodup_cons.mp hnd).1
      obtain ⟨o1, b1, a1, s1, h1s, hc1, hb1, hr1, ⟨Q1, hq1⟩, hg1⟩ := trip k (by simp) st bb am hst
      obtain ⟨o2, b2, a2, s2, h2s, hc2, hb2, hr2, ⟨Q2, hq2⟩, hg2⟩ := loop_acc gs genv cfg ae dim D M off body
        envOf Lk E Bmax Rmax hD hRM hM ks (List.nodup_cons.mp hnd).2
        (fun j hj ↦ trip j (List.mem_cons_of_mem k hj)) s1 b1 a1 hc1
      refine ⟨o1 ++ o2, b2, a2, s2, ?_, hc2, by omega, by omega,
        ⟨_, QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hq1 hq2⟩, fun hB hR ↦ ?_⟩
      · obtain ⟨F1, h1⟩ := h1s
        obtain ⟨F2, h2⟩ := h2s
        exact ⟨max F1 F2, fun F hF ↦ by
          simpa using! scopeL_append genv F _ _ _ _ _ _ _ _ _ _ (h1 F (le_of_max_le_left hF))
            (h2 F (le_of_max_le_right hF))⟩
      obtain ⟨P1, S1, e1, he1, g1⟩ := hg1 (by omega) (by omega)
      obtain ⟨P2, X, e2, he2, ha2, hcap2, hsrc2⟩ := hg2 hB hR
      let X' : Nat → BaseCom dim := fun j ↦ if j = k then S1 else X j
      have hX : ks.foldr (fun j acc ↦ Com.useq (X' j) acc) Com.cskip =
          ks.foldr (fun j acc ↦ Com.useq (X j) acc) Com.cskip :=
        foldr_useq_congr X' X ks (fun j hj ↦ by
          have : j ≠ k := fun e ↦ hk (e ▸ hj)
          simp [X', this])
      have hcap := g1.region.seq hcap2
      have e : (k :: ks).foldr (fun j acc ↦ Com.useq (X' j) acc) Com.cskip =
          Com.useq S1 (ks.foldr (fun j acc ↦ Com.useq (X j) acc) Com.cskip) := by
        simp only [List.foldr_cons, hX]
        simp [X']
      have hε : e1 + e2 ≤ ((k :: ks).map E).sum := by
        simp only [List.map_cons, List.sum_cons]; linarith
      refine ⟨Com.useq P1 P2, X', e1 + e2, hε, QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ g1.allocated ha2, ?_, ?_⟩
      · rw [e]; exact hcap.ideal_congr (c_eval_useq_fn _ _)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · simpa [X'] using! g1.source
        · have : j ≠ k := fun e ↦ hk (e ▸ hj)
          simpa [X', this] using! hsrc2 j hj

end Loop

end FormalRV.Descent.Passes
