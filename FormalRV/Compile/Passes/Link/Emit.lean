import FormalRV.Compile.Passes.Link.MeasureStep
import FormalRV.Compile.Passes.Link.PrepareStep
import FormalRV.Compile.Preparation.CanonicalPreparation
import FormalRV.QParamPPM.CczTeleport.Block
import FormalRV.QParamSpecPPM.Capsules.GenericQuarterCapsule
import FormalRV.Descent.Passes.Ground.GroundItems

/-!
# The command the first compiler emits simulates the instrument

`emit_sim` follows one unrolled program through the three steps that give it a channel meaning: the
scoper (`inlineAt`: every preparation gets a fresh site), the allocator (`allocCircAt`: every
measurement gets a fresh record wire) and the lowering (`Circ.toBaseCom`).  `Inv` says that the
scoper's and the allocator's tables agree with what the walk `link` knows; under it the emitted
command and the instrument keep the decomposition into branches (`Sim`), instruction by
instruction.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.PPM.Prog (PKind PFactor PauliProduct)
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamPPM.LadderConjugation (signOf)
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation (paulis)
open FormalRV.QParamPPM.PauliBasisPin (measurementCom groundAxis meas_pauli_pin)
open FormalRV.QParamPPM.PauliMeasurementChannel (measurement_channel_clean)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.FrameDictionary (frameCirc_lower frameCom_channel)
open FormalRV.QParamPPM.JunkForget (mzInto_on_clean)
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge (measure_toBaseCom)
open FormalRV.Compile
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.PreparationExecution (arity)
open FormalRV.Compile.CanonicalSourceExecution (product sourceWords)
open FormalRV.Compile.ExecutionMatch (ordinaryFactors)

variable (L : Layout) (ae : ArrEnv)

/-- The scoper's next site and bindings, and the allocator's next record and bindings, are the
walk's. -/
structure Inv (st : LinkSt) (base : GExpr) (am : AMap) (n : GExpr) (cm : CMap) : Prop where
  base : base = .lit st.site
  slot : n.eval [] ae = st.slot
  am : ∀ (j : Nat) (e : GExpr × GExpr), am.find? (fun e ↦ e.1 == .lit j) = some e →
    ∃ k, e.2 = .lit k ∧ st.pm j = some k
  cm : ∀ k w, st.rm k = some w →
    ∃ e, cm.find? (fun e ↦ e.1 == .lit k) = some e ∧ e.2.eval [] ae = L.mb + w

theorem inv_start : Inv L ae {} (.lit 0) [] (.lit 0) [] :=
  ⟨rfl, rfl, fun j e h ↦ by simp at h, fun k w h ↦ by simp at h⟩

variable {L ae}

theorem addIndex_lit (a b : Nat) : addIndex (.lit a) (.lit b) = .lit (a + b) := by
  cases a <;> cases b <;> simp [addIndex]

/-- **The emitted Pauli product is the one the walk resolved.** -/
theorem axis_ground {st : LinkSt} {base n offE : GExpr} {am : AMap} {cm : CMap} {off : Nat}
    (hI : Inv L ae st base am n cm) (ho : offE.eval [] ae = off) :
    ∀ (P P' : List PFactorS) (ws : List (PKind × Nat × Nat)), factorsAt L st off P = some ws →
      axis am P = some P' → groundAxis (.lit L.ab) offE ae [] P' = chanProduct ws
  | [], P', ws, h, h' => by
      simp only [factorsAt, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      simp only [axis, List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
      subst h h'; rfl
  | f :: P, P', ws, h, h' => by
      simp only [factorsAt, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
      simp only [axis, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h'
      obtain ⟨y, hy, h'⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨ys, hys, h'⟩ := Option.bind_eq_some_iff.mp h'
      cases Option.some.inj h'
      have ih := axis_ground hI ho P ys xs hxs hys
      simp only [groundAxis, chanProduct, List.map_cons] at ih ⊢
      refine congrArg₂ List.cons ?_ ih
      obtain ⟨q, kd, r⟩ := f
      rcases factorAt_some L hw with ⟨hr, i, hi, _, rfl⟩ | ⟨hr, j, k, hj, hpm, _, rfl⟩
      · simp only at hr hi; subst hr hi
        cases Option.some.inj hy
        simp [wireOf, nexpr_eval, ho]
      · simp only at hr hj; subst hr hj
        simp only [factor, Option.bind_eq_bind, Option.pure_def] at hy
        obtain ⟨⟨e1, e2⟩, he, hy⟩ := Option.bind_eq_some_iff.mp hy
        cases Option.some.inj hy
        obtain ⟨k', h1, h2⟩ := hI.am j _ he
        rw [hpm] at h2
        cases Option.some.inj h2
        simp only at h1
        simp [wireOf, nexpr_eval, h1]

/-- A direct `Z` measurement is the ladder measurement of the one-factor product. -/
theorem meas_direct (dim M w i : Nat) (hM : M < dim) (hw : w < dim) (hwM : M ≠ w) (hiw : i ≠ w)
    (hiM : i ≠ M) (τ : DensityMat dim) (hτ : SuppAt dim M false τ) :
    c_eval (Com.meas w (Com.embedU (BaseUCom.X i)) Com.cskip : BaseCom dim) τ =
      c_eval (measurementCom dim M i [⟨w, .z⟩]) τ := by
  rw [measurement_channel_clean dim M i [⟨w, .z⟩] hM (by simp) (by simpa using hw)
    (by simpa using hwM)
    (by simpa using hiw) hiM τ hτ, c_eval_meas_X_conj, proj_eq_halfProj dim w hw,
    proj_eq_halfProj dim w hw, FormalRV.QParamPPM.CczTeleport.paulis_z1]

/-! ## The instructions -/

variable (ca : CallAlgebra (Density L.lw))

/-- The instrument the second compiler starts from, read on a ground program. -/
noncomputable abbrev branches (L : Layout) (ae : ArrEnv) (ca : CallAlgebra (Density L.lw))
    (off : Nat) (p : QParamPPMAST) : Step (Density L.lw) :=
  evalBody (CanonicalPreparation.sourceLeaf L.dc L.lw) ca (groundCtx ae (placedAt off)) p

theorem branches_measP (hL : L.OK) {st : LinkSt} {off : Nat} {P : List PFactorS}
    {ws : List (PKind × Nat × Nat)} (h : factorsAt L st off P = some ws) (i : Nat) (r : CReg) :
    branches L ae ca off (.measP P ⟨.lit i, r⟩) =
      sourceMeasurement (sourcePlan (product L.lw (logicalWords ws))) r i := by
  funext s
  simp only [branches, evalBody, CanonicalPreparation.sourceLeaf,
    CanonicalSourceExecution.sourceLeaf, sourceWords_eq hL ae h]
  rfl

theorem branches_meas (hL : L.OK) {st : LinkSt} {off q : Nat} (i : Nat)
    (h : factorsAt L st off (ordinaryFactors (.lit q)) = some [(.z, off + q, off + q)]) :
    branches L ae ca off (.meas (.lit q) (.lit i)) =
      sourceMeasurement (sourcePlan (product L.lw (logicalWords [(.z, off + q, off + q)])))
      .c i := by
  funext s
  simp only [branches, evalBody, CanonicalPreparation.sourceLeaf,
    CanonicalSourceExecution.sourceLeaf, sourceWords_eq hL ae h]
  rfl

theorem branches_frameP (hL : L.OK) {st : LinkSt} {off : Nat} {P : List PFactorS}
    {ws : List (PKind × Nat × Nat)} (h : factorsAt L st off P = some ws) :
    branches L ae ca off (.frameP P) = fun s ↦ .ok
      [⟨product L.lw (logicalWords ws) * s.quantum * (product L.lw (logicalWords ws))ᴴ,
        s.records⟩] := by
  funext s
  simp only [branches, evalBody, CanonicalPreparation.sourceLeaf,
    CanonicalSourceExecution.sourceLeaf, sourceWords_eq hL ae h]

theorem branches_prep (off : Nat) (sp : MagicSpecies) (a : Nat)
    (h : L.dc + a + arity sp ≤ L.lw) :
    branches L ae ca off (.prepMagic sp (.lit a)) = fun s ↦ .ok
      [⟨WireView.prepW L.lw (CanonicalPreparationChart.boundedPorts L.lw (L.dc + a) (arity sp) h)
        (fun p ↦ PreparationExecution.ket sp (WireView.bits.symm p)) s.quantum, s.records⟩] := by
  funext s
  rw [← WireView.carrier_channel L.dc L.lw sp a h]
  have hc : CanonicalPreparation.carrier L.dc L.lw sp
    ((groundCtx ae (placedAt off)).index (.lit a)) =
      some ⟨_, CanonicalPreparation.partition L.lw (L.dc + a) (arity sp) h⟩ := dite_eq_left h
  simp only [branches, evalBody, CanonicalPreparation.sourceLeaf]
  rw [hc]

/-! ## The bindings after a preparation -/

theorem inv_prepare_one {st : LinkSt} {base n : GExpr} {am : AMap} {cm : CMap}
    (hI : Inv L ae st base am n cm) (a : Nat) :
    Inv L ae (st.prepare a 1) (addIndex base (.lit 1)) ((.lit a, base) :: am)
      (.add n (.lit 1)) cm := by
  have hb := hI.base
  subst hb
  refine ⟨addIndex_lit _ _, by simp [nexpr_eval, hI.slot, LinkSt.prepare], fun j e he ↦ ?_, hI.cm⟩
  rw [List.find?_cons] at he
  simp only [LinkSt.prepare]
  by_cases hj : a = j
  · subst hj
    simp only [beq_self_eq_true, Option.some.injEq] at he
    subst he
    exact ⟨st.site, rfl, by simp⟩
  · have hne : ((GExpr.lit a) == .lit j) = false := by simpa using hj
    simp only [hne] at he
    obtain ⟨k, h1, h2⟩ := hI.am j e he
    exact ⟨k, h1, by rw [ite_eq_right (by omega)]; exact h2⟩

theorem inv_prepare_three {st : LinkSt} {base n : GExpr} {am : AMap} {cm : CMap}
    (hI : Inv L ae st base am n cm) (a : Nat) :
    Inv L ae (st.prepare a 3) (addIndex base (.lit 3))
      ((addIndex (.lit a) (.lit 2), addIndex base (.lit 2)) ::
        (addIndex (.lit a) (.lit 1), addIndex base (.lit 1)) :: (.lit a, base) :: am)
      (.add n (.lit 3)) cm := by
  have hb := hI.base
  subst hb
  refine ⟨addIndex_lit _ _, by simp [nexpr_eval, hI.slot, LinkSt.prepare], fun j e he ↦ ?_, hI.cm⟩
  simp only [addIndex_lit, List.find?_cons] at he
  simp only [LinkSt.prepare]
  by_cases h2 : a + 2 = j
  · subst h2
    simp only [beq_self_eq_true, Option.some.injEq] at he
    subst he
    exact ⟨st.site + 2, rfl, by rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega⟩
  have h2' : ((GExpr.lit (a + 2)) == .lit j) = false := by simpa using h2
  simp only [h2'] at he
  by_cases h1 : a + 1 = j
  · subst h1
    simp only [beq_self_eq_true, Option.some.injEq] at he
    subst he
    exact ⟨st.site + 1, rfl, by rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega⟩
  have h1' : ((GExpr.lit (a + 1)) == .lit j) = false := by simpa using h1
  simp only [h1'] at he
  by_cases h0 : a = j
  · subst h0
    simp only [beq_self_eq_true, Option.some.injEq] at he
    subst he
    exact ⟨st.site, rfl, by rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega⟩
  have h0' : ((GExpr.lit a) == .lit j) = false := by simpa using h0
  simp only [h0'] at he
  obtain ⟨k, h3, h4⟩ := hI.am j e he
  exact ⟨k, h3, by rw [ite_eq_right (by omega)]; exact h4⟩

/-! ## The program -/

/-- **The emitted command simulates the instrument.** -/
theorem emit_sim (hL : L.OK) (genv : PPMGadgetEnv) : ∀ (p : QParamPPMAST) (F : Nat)
    (base : GExpr) (am : AMap) (p' : QParamPPMAST) (b1 : GExpr) (am1 : AMap) (offE n : GExpr)
    (cm : CMap) (c : Circ) (n1 : GExpr) (cm1 : CMap) (C : BaseCom L.dim) (st : LinkSt) (off : Nat)
    (st' : LinkSt), link L st off p = some st' → WF L st → Inv L ae st base am n cm →
      offE.eval [] ae = off → inlineAt genv F base am p = some (p', b1, am1) →
      allocCircAt (.lit L.ab) (.lit L.mb) (.lit L.ma) offE n cm p' = some (c, n1, cm1) →
      c.toBaseCom ae L.dim [] 0 = some C →
        Sim L st st' C (branches L ae ca off p) ∧ Inv L ae st' b1 am1 n1 cm1 := by
  have o0 := hL.data; have o1 := hL.records; have o2 := hL.sites; have o3 := hL.slots
  have o4 := hL.parity; have o5 := hL.fits
  intro p
  induction p with
  | nop =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h hw hI ho hi ha hc
    cases Option.some.inj h
    cases F with
    | zero => simp [inlineAt] at hi
    | succ F =>
      simp only [inlineAt, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      cases Option.some.inj hc
      exact ⟨Sim.skip st, hI⟩
  | app a b iha ihb =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h hw hI ho hi ha hc
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w1, _⟩ := link_wf L a st off s1 h1 hw
    cases F with
    | zero => simp [inlineAt] at hi
    | succ F =>
      simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at hi
      obtain ⟨⟨a', bb, aa⟩, hia, hi⟩ := Option.bind_eq_some_iff.mp hi
      obtain ⟨⟨b', bc, ac⟩, hib, hi⟩ := Option.bind_eq_some_iff.mp hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      simp only [allocCircAt] at ha
      cases haa : allocCircAt (.lit L.ab) (.lit L.mb) (.lit L.ma) offE n cm a' with
      | none => simp [haa] at ha
      | some r =>
        obtain ⟨ca', na, cma⟩ := r
        simp only [haa] at ha
        obtain ⟨⟨cb', nb, cmb⟩, hab, ha⟩ := Option.map_eq_some_iff.mp ha
        simp only [Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl, rfl⟩ := ha
        simp only [Circ.toBaseCom] at hc
        cases hca : ca'.toBaseCom ae L.dim [] 0 with
        | none => simp [hca] at hc
        | some A =>
          cases hcb : cb'.toBaseCom ae L.dim [] 0 with
          | none => simp [hca, hcb] at hc
          | some B =>
            simp only [hca, hcb, Option.some.injEq] at hc
            subst hc
            obtain ⟨sa, ia⟩ := iha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 hw hI ho hia haa hca
            obtain ⟨sb, ib⟩ := ihb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 w1 ia ho hib hab hcb
            exact ⟨sa.seq sb, ib⟩
  | embed o b ih =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h hw hI ho hi ha hc
    obtain ⟨m, rfl⟩ : ∃ m, o = .lit m := by
      cases o <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    cases F with
    | zero => simp [inlineAt] at hi
    | succ F =>
      have hfv : (GExpr.lit m).freeVars [] = [] := rfl
      simp only [inlineAt, Option.bind_eq_bind, Option.pure_def, hfv,
        FormalRV.Descent.Passes.substEWithAvoid_nil] at hi
      obtain ⟨⟨b', bb, aa⟩, hib, hi⟩ := Option.bind_eq_some_iff.mp hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      simp only [allocCircAt] at ha
      have := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hw hI (by simp [nexpr_eval, ho]) hib ha hc
      refine ⟨?_, this.2⟩
      have hctx : (groundCtx ae (placedAt off)).embedded (.lit m) =
          groundCtx ae (placedAt (off + m)) := by
        have hp : (fun i ↦ placedAt off (m + i)) = placedAt (off + m) :=
          funext fun i ↦ congrArg some (Nat.add_assoc off m i).symm
        rw [← hp]
        rfl
      have hb : branches L ae ca off (.embed (.lit m) b) = branches L ae ca (off + m) b := by
        funext s; simp only [branches, evalBody, hctx]
      rw [hb]
      exact this.1
  | frameP P =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h hw hI ho hi ha hc
    obtain ⟨ws, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hf := (resolve_some L hr).1
    cases F with
    | zero => simp [inlineAt] at hi
    | succ F =>
      simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at hi
      obtain ⟨P', hP, hi⟩ := Option.bind_eq_some_iff.mp hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [frameCirc_lower] at hc
      cases Option.some.inj hc
      refine ⟨?_, hI⟩
      rw [branches_frameP ca hL hf]
      refine Sim.frame hL hw hr fun τ ↦ ?_
      rw [frameCom_channel, ← FormalRV.QParamSpecPPM.GenericQuarterCapsule.paulis_ground,
        axis_ground hI ho P P' ws hf hP]
      rfl
  | meas q d =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h hw hI ho hi ha hc
    obtain ⟨m, rfl⟩ : ∃ m, q = .lit m := by
      cases q <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    obtain ⟨i, rfl⟩ : ∃ i, d = .lit i := by
      cases d <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    simp only [link] at h
    split at h
    · rename_i hg
      cases Option.some.inj h
      have hf : factorsAt L st off (ordinaryFactors (.lit m)) = some [(.z, off + m, off + m)] := by
        simp [factorsAt, ordinaryFactors, factorAt, hg.1]
      have hr : resolve L st off (ordinaryFactors (.lit m)) = some [(.z, off + m, off + m)] := by
        simp [resolve, hf]
      have hi12 := hg.2
      simp only [fresh, Bool.and_eq_true, decide_eq_true_eq] at hi12
      cases F with
      | zero => simp [inlineAt] at hi
      | succ F =>
        simp only [inlineAt, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl, rfl⟩ := ha
        rw [measure_toBaseCom] at hc
        cases Option.some.inj hc
        refine ⟨?_, ⟨hI.base, hI.slot, hI.am, hI.cm⟩⟩
        rw [branches_meas ca hL i hf]
        refine (Sim.measureProgram hL hw hr hg.2).congr fun s τ hs ↦ ?_
        have hw0 : 0 + (GExpr.add offE (.lit m)).eval [] ae = off + m := by simp [nexpr_eval, ho]
        rw [hw0]
        exact meas_direct L.dim L.ma (off + m) i hL.fits (by omega) (by omega) (by omega)
          (by omega) τ hs.parity
    · simp at h
  | measP P d =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h hw hI ho hi ha hc
    obtain ⟨i, r⟩ := d
    obtain ⟨m, rfl⟩ : ∃ m, i = .lit m := by
      cases i <;> first | exact ⟨_, rfl⟩ | (cases r <;> simp [link] at h)
    cases F with
    | zero => simp [inlineAt] at hi
    | succ F =>
      simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at hi
      obtain ⟨P', hP, hi⟩ := Option.bind_eq_some_iff.mp hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      cases r with
      | c =>
        simp only [link] at h
        split at h
        · rename_i hg
          cases Option.some.inj h
          obtain ⟨ws, hr⟩ := Option.isSome_iff_exists.mp hg.1
          have hf := (resolve_some L hr).1
          simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl, rfl⟩ := ha
          obtain ⟨C', hC1, hC2⟩ := meas_pauli_pin (.lit L.ab) offE (.lit L.ma)
            (recOf (.lit L.mb) ⟨.lit m, .c⟩) ae L.dim [] P'
          rw [measPCirc, hC1] at hc
          cases Option.some.inj hc
          refine ⟨?_, ⟨hI.base, hI.slot, hI.am, hI.cm⟩⟩
          rw [branches_measP ca hL hf]
          refine (Sim.measureProgram hL hw hr hg.2).congr fun s τ hs ↦ ?_
          rw [hC2, axis_ground hI ho P P' ws hf hP]
          rfl
        · simp at h
      | m =>
        simp only [link] at h
        split at h
        · rename_i hg
          cases Option.some.inj h
          obtain ⟨ws, hr⟩ := Option.isSome_iff_exists.mp hg.1
          have hf := (resolve_some L hr).1
          simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl, rfl⟩ := ha
          obtain ⟨C', hC1, hC2⟩ := meas_pauli_pin (.lit L.ab) offE (.lit L.ma)
            (.add (.lit L.mb) n) ae L.dim [] P'
          rw [hC1] at hc
          cases Option.some.inj hc
          have hwire : (GExpr.add (.lit L.mb) n).eval [] ae = L.mb + st.slot := by
            simp [nexpr_eval, hI.slot]
          refine ⟨?_, ⟨hI.base, by simp [nexpr_eval, hI.slot, LinkSt.record], hI.am, ?_⟩⟩
          · rw [branches_measP ca hL hf]
            refine (Sim.measureLocal hL hw hr m hg.2).congr fun s τ hs ↦ ?_
            rw [hC2, axis_ground hI ho P P' ws hf hP, hwire]
            rfl
          · intro k w hk
            simp only [LinkSt.record] at hk
            rw [List.find?_cons]
            by_cases hkm : k = m
            · subst hkm
              rw [ite_eq_left rfl] at hk
              cases Option.some.inj hk
              exact ⟨(.lit k, .add (.lit L.mb) n), by simp, hwire⟩
            · rw [ite_eq_right hkm] at hk
              have hne : ((GExpr.lit m) == .lit k) = false := by simpa using Ne.symm hkm
              simp only [hne]
              exact hI.cm k w hk
        · simp at h
  | prepMagic sp a =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h hw hI ho hi ha hc
    obtain ⟨m, rfl⟩ : ∃ m, a = .lit m := by
      cases a <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    simp only [link] at h
    split at h
    · rename_i hg
      cases Option.some.inj h
      obtain ⟨h1, h2, h3⟩ := hg
      have hb := hI.base
      have hn := hI.slot
      rw [branches_prep ca off sp m h1]
      cases F with
      | zero => simp [inlineAt] at hi
      | succ F =>
        cases sp with
        | tState =>
          simp only [inlineAt, show (MagicSpecies.tState == .cczState) = false from rfl,
            Bool.false_eq_true, ite_false, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl, rfl⟩ := hi
          simp only [allocCircAt, show (MagicSpecies.tState == .cczState) = false from rfl,
            Bool.false_eq_true, ite_false, prepCirc, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl, rfl⟩ := ha
          refine ⟨Sim.prepare hL hw .tState m h1 h2 h3 fun τ hs hr ↦ ?_, inv_prepare_one hI m⟩
          have hC : C = Com.useq (mzIntoComC L.dim (L.ab + st.site) (L.mb + st.slot))
              (prepOn L.dim (L.ab + st.site) .tState) := by
            simp only [tGate, tdgGate, sGate, sdgGate, zGate, Circ.mzInto, Circ.toBaseCom, hb,
              nexpr_eval, hn, Nat.zero_add, Option.some.injEq] at hc
            exact hc.symm
          rw [hC, c_eval_useq, mzInto_on_clean L.dim (L.ab + st.site) (L.mb + st.slot) τ
            (hs 0 one_pos) (hr 0 one_pos)]
        | yState =>
          simp only [inlineAt, show (MagicSpecies.yState == .cczState) = false from rfl,
            Bool.false_eq_true, ite_false, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl, rfl⟩ := hi
          simp only [allocCircAt, show (MagicSpecies.yState == .cczState) = false from rfl,
            Bool.false_eq_true, ite_false, prepCirc, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl, rfl⟩ := ha
          refine ⟨Sim.prepare hL hw .yState m h1 h2 h3 fun τ hs hr ↦ ?_, inv_prepare_one hI m⟩
          have hC : C = Com.useq (mzIntoComC L.dim (L.ab + st.site) (L.mb + st.slot))
              (prepOn L.dim (L.ab + st.site) .yState) := by
            simp only [sGate, sdgGate, zGate, Circ.mzInto, Circ.toBaseCom, hb,
              nexpr_eval, hn, Nat.zero_add, Option.some.injEq] at hc
            exact hc.symm
          rw [hC, c_eval_useq, mzInto_on_clean L.dim (L.ab + st.site) (L.mb + st.slot) τ
            (hs 0 one_pos) (hr 0 one_pos)]
        | cczState =>
          simp only [inlineAt, show (MagicSpecies.cczState == .cczState) = true from rfl,
            ite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl, rfl⟩ := hi
          simp only [allocCircAt, show (MagicSpecies.cczState == .cczState) = true from rfl,
            ite_true, prepCirc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl, rfl⟩ := ha
          refine ⟨Sim.prepare hL hw .cczState m h1 h2 h3 fun τ hs hr ↦ ?_, inv_prepare_three hI m⟩
          have hC : C = Com.useq (mzIntoComC L.dim (L.ab + st.site) (L.mb + st.slot))
              (Com.useq (mzIntoComC L.dim (L.ab + st.site + 1) (L.mb + st.slot + 1))
                (Com.useq (mzIntoComC L.dim (L.ab + st.site + 2) (L.mb + st.slot + 2))
                  (prepOn L.dim (L.ab + st.site) .cczState))) := by
            simp only [Circ.mzInto, Circ.toBaseCom, hb, nexpr_eval, hn, Nat.zero_add,
              ← Nat.add_assoc, Option.some.injEq] at hc
            exact hc.symm
          rw [hC, c_eval_useq, c_eval_useq, c_eval_useq,
            mzInto_on_clean L.dim (L.ab + st.site) (L.mb + st.slot) τ (hs 0 (by decide))
              (hr 0 (by decide)),
            mzInto_on_clean L.dim (L.ab + st.site + 1) (L.mb + st.slot + 1) τ (hs 1 (by decide))
              (hr 1 (by decide)),
            mzInto_on_clean L.dim (L.ab + st.site + 2) (L.mb + st.slot + 2) τ (hs 2 (by decide))
              (hr 2 (by decide))]
    · simp at h
  | cond d b ih =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h hw hI ho hi ha hc
    obtain ⟨g, r⟩ := d
    obtain ⟨m, rfl⟩ : ∃ m, g = .lit m := by
      cases g <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    obtain ⟨w, hgw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, g1⟩ := link_wf L b st off s1 h1 hw
    cases F with
    | zero => simp [inlineAt] at hi
    | succ F =>
      simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at hi
      obtain ⟨⟨b', bb, aa⟩, hib, hi⟩ := Option.bind_eq_some_iff.mp hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      -- the wire the allocator finds is the walk's
      obtain ⟨we, hwe, hwv, ha⟩ : ∃ we : GExpr, True ∧ we.eval [] ae = w ∧
          (allocCircAt (.lit L.ab) (.lit L.mb) (.lit L.ma) offE n cm b').map
            (fun r => (Circ.cif we r.1, r.2.1, r.2.2)) = some (c, n1, cm1) := by
        cases r with
        | c =>
          simp only [guardWire] at hgw
          split at hgw
          · cases Option.some.inj hgw
            exact ⟨.lit m, trivial, rfl, by simpa only [allocCircAt] using ha⟩
          · simp at hgw
        | m =>
          obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hgw
          obtain ⟨e, he, hev⟩ := hI.cm m v hv
          exact ⟨e.2, trivial, hev, by simpa only [allocCircAt, he, Option.map_some] using ha⟩
      obtain ⟨⟨cb, nb, cmb⟩, hab, ha⟩ := Option.map_eq_some_iff.mp ha
      simp only [Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      simp only [Circ.toBaseCom] at hc
      cases hcb : cb.toBaseCom ae L.dim [] 0 with
      | none => simp [hcb] at hc
      | some B =>
        simp only [hcb, Option.some.injEq, hwv] at hc
        subst hc
        obtain ⟨sb, ib⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 hw hI ho hib hab hcb
        refine ⟨sb.guard g1 hgw, ⟨ib.base, ib.slot, ?_, ?_⟩⟩
        · intro j e he
          split at he
          · rename_i hcase
            have hbe : bb = base := by
              have := (Bool.and_eq_true _ _ ▸ hcase : _ ∧ _).1
              simpa using this
            have hsite : s1.site = st.site := by
              have h5 := ib.base; have h6 := hI.base
              rw [hbe, h6] at h5
              injection h5 with h5
              exact h5.symm
            obtain ⟨k, h7, h8⟩ := hI.am j e he
            exact ⟨k, h7, by simp only [LinkSt.join, g1.pm hsite, ite_true, h8]⟩
          · simp at he
        · intro k v hk
          simp only [LinkSt.join] at hk
          split at hk
          · rename_i heq
            exact ib.cm k v (heq.trans hk)
          · simp at hk
  | _ =>
    intro F base am p' b1 am1 offE n cm c n1 cm1 C st off st' h
    simp [link] at h

#verify_clean axis_ground
#verify_clean emit_sim

end FormalRV.Compile.Passes.Link
