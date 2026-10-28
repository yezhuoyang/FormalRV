import FormalRV.Compile.Passes.Layout.LayoutSound.Rules

/-!
# L5 soundness: measurement, readout, preparation and the parameter branch

`simK_measure` and `simK_measureStore` (a logical measurement by lattice surgery), the destructive
readout `simK_readout`, the preparation rule `simK_prepare` and the parameter branch.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords vLeaf vFrame FusedGate Trio
  toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf projHalf_hermitian)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}
variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §4. The measurement rule -/

theorem mergedRecords_below (r : Nat → Bool) (o : Nat) (b : Bool) :
    ∀ R j, j < o → mergedRecords r o b R j = r j
  | 0, _, _ => rfl
  | R + 1, j, hj => by
      simp only [mergedRecords]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact mergedRecords_below r o b R j hj

theorem final_pair_parity (r : Nat → Bool) (o : Nat) (b : Bool) (R : Nat) (hR : 0 < R) :
    parity (mergedRecords r o b R) (o + 2 * R - 2) (o + 2 * R) = b := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have h1 : o + 2 * (R' + 1) - 2 = o + 2 * R' := by omega
  have h2 : o + 2 * (R' + 1) - (o + 2 * R') = 2 := by omega
  obtain ⟨ha, hb⟩ := surgeryOutcome_final_pair r o b R'
  simp only [parity, h1, h2]
  simp [List.range_succ, ha, hb]

theorem flatMap_checks_length (hchecks : ∀ b, (M.checks b).length = nchecks) :
    ∀ l : List (String × Nat), (l.flatMap M.checks).length = l.length * nchecks
  | [] => by simp
  | b :: l => by
      simp only [List.flatMap_cons, List.length_append, hchecks, flatMap_checks_length hchecks l,
        List.length_cons, Nat.succ_mul]
      omega

theorem encoded_codespace (hM : M.Laws) (blocks : List (String × Nat))
    (hfix : ∀ S ∈ blocks.flatMap M.checks, S * E.V = E.V) (ρ : Density lw) :
    M.InCodespace blocks (encodeDensity E.V ρ) := by
  intro b hb S hS
  have hSV := hfix S (List.mem_flatMap.mpr ⟨b, hb, hS⟩)
  have hSh := hM.check_hermitian b S hS
  have hVS : E.V.conjTranspose * S = E.V.conjTranspose := by
    have := congrArg Matrix.conjTranspose hSV
    rw [Matrix.conjTranspose_mul, hSh] at this
    exact this
  constructor
  · simp only [encodeDensity, ← Matrix.mul_assoc, hSV]
  · simp only [encodeDensity, Matrix.mul_assoc, hVS]

theorem measure_encoded {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hP : P.conjTranspose = P)
    (hPV : P * E.V = E.V * F) (ρ : Density lw) (b : Bool) :
    sourceBranch P (encodeDensity E.V ρ) b =
      encodeDensity E.V (projHalf F b * ρ * projHalf F b) := by
  have hF := logical_hermitian_of E hP hPV
  have h := measurement_transport E.V P F hPV b ρ
  rw [projHalf_hermitian P hP, projHalf_hermitian F hF] at h
  exact h

/-- The measurement block, into `RelAt`: every register cell but the measured slot's still reads
as the source's records. -/
theorem simK_measureAt (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTarget fam Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * ((parentBlocks (env.target target)).length * nchecks))
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) :
    ∃ K, SimKR (Rel E env Γ)
      (RelAt E env
        { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
          ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (dst.reg, env.eval dst.idx))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.measure ops dst)))
      (runBody M qcall env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := qok_surgery hq
  set m := Γ.cur.merged π target Γ.blk
  set R := π.rounds
  have hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R := by
    simp only [m, Cursors.merged, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1 := by
    simp only [m, Cursors.merged, Cursors.helper, Env.eval_add, Env.eval_lit]
  have hrounds : env.eval (.lit R) = R := Env.eval_lit env R
  have hsyn : env.eval (Γ.cur.syndrome width).hi - env.eval (Γ.cur.syndrome width).lo =
      R * ((parentBlocks (env.target target)).flatMap M.checks).length := by
    have hw' := hwidth env
    rw [flatMap_checks_length hchecks]
    simp only [Cursors.syndrome, Env.eval_add, hw']
    omega
  obtain ⟨himp, hcarry⟩ := block_implements M env qcall target m (.lit R) (Γ.cur.syndrome width)
    (Γ.cur.parent π width) P hP R hR hout hhelper hrounds hsyn
  refine ⟨blockKernel M env target m P R (Γ.cur.syndrome width),
    ⟨blockKernel_additive M env target m P R _, himp, hcarry⟩, fun s t hr ↦ ?_⟩
  -- the branch's wiring, and the product on both sides
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  obtain ⟨F2, hPV, hfix, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
  -- the target run, from the template theorem
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := t
  have hq' : tq = encodeDensity E.V Rx ⊗ₖ zeroState := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  obtain ⟨L, hL, hmix⟩ := surgeryBlock_measures M env hM qcall target m (.lit R)
    (Γ.cur.syndrome width) (Γ.cur.parent π width) P hP R hR hout hhelper hrounds hsyn
    (encodeDensity E.V Rx) (encoded_codespace E hM _ hfix _) tr ty tsrc
  have hKL : (blockKernel M env target m P R (Γ.cur.syndrome width)).apply
      ⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ = L := by
    have := himp ⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ rfl
    rw [hL] at this
    exact (Except.ok.inj this).symm
  -- the source run
  set F := product lw words
  set i := vctx.eval dst.idx
  have hidx : env.eval dst.idx = i := hA.eval hdst
  refine ⟨[false, true].map fun b ↦ FormalRV.QParamPPM.Instrument.measuredState s dst.reg i b
      (projHalf F b * s.quantum * projHalf F b), ?_, ?_⟩
  · simp only [vevalBody, vLeaf, hw]; rfl
  refine ⟨fun u hu ↦ ?_, _, hKL ▸ hmix, ?_⟩
  · simp only [Kernel.apply, List.mem_map] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    exact hcarry _ rfl p hp
  -- each measurement branch is related to its surgery outcome
  have hrecAt : env.recAt m.mout.lo = env.recAt Γ.cur.records := rfl
  have hsel_lo : env.recAt (Γ.cur.selector π).lo = env.recAt Γ.cur.records + 2 * R - 2 := by
    simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
      Env.eval_lit]
    omega
  have hsel_hi : env.recAt (Γ.cur.selector π).hi = env.recAt Γ.cur.records + 2 * R := by
    simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hadv : env.recAt (Γ.cur.advance π reserve).records = env.recAt Γ.cur.records + 2 * R := by
    simp only [Env.recAt, Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hrel : ∀ b, RelAt E env
      (⟨Γ.cur.advance π reserve, .bound dst (Γ.cur.selector π) :: Γ.recs, Γ.ports, Γ.blk + 1,
        Γ.mirror⟩ : LState) (dst.reg, env.eval dst.idx)
      (FormalRV.QParamPPM.Instrument.measuredState s dst.reg i b
        (projHalf F b * s.quantum * projHalf F b))
      (surgeryOutcome P (encodeDensity E.V Rx) tr ty tsrc (env.recAt m.mout.lo)
        (env.synAt (Γ.cur.syndrome width).lo) R
        (R * ((parentBlocks (env.target target)).flatMap M.checks).length) b) := by
    intro b
    refine ⟨⟨ω, projHalf F2 b * Rx * projHalf F2 b, ⟨hPo.lfam, hPo.data, hPo.holds, hPo.below⟩,
      ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
    · simp only [surgeryOutcome, Config.with_quantum, encoded]
      rw [measure_encoded E (hM.logical_hermitian _ P hP) hPV]
    · show ω.clean (projHalf F b * s.quantum * projHalf F b) = _
      rw [ω.clean_conj (fun w hw ↦ Fusion.offWire_projHalf' (hoff w hw) b)
        (fun w hw ↦ Fusion.offWire_projHalf' (hoff w hw) b), hsq]
      exact (ω.lifts_conj (lifts_projHalf hlift b) (lifts_projHalf hlift b) Rx).symm
    · refine ⟨fun _ ↦ ?_, ?_⟩
      · simp only [FormalRV.QParamPPM.Instrument.measuredState,
          FormalRV.QParamPPM.Instrument.State.write, surgeryOutcome, Config.with, hidx,
          hrecAt, hsel_lo, hsel_hi]
        rw [if_pos ⟨trivial, trivial⟩]
        exact (final_pair_parity tr _ b R hR).symm
      · refine holds_frame env (env.recAt Γ.cur.records) s.records _ tr _
          (fun j hj ↦ mergedRecords_below tr _ b R j hj) Γ.recs _ (fun r j hrj ↦ ?_) hr.fresh
          (holds_weaken _ _ _ _ _ _ (fun _ _ h ↦ h.elim) hr.holds)
        simp only [Entry.hides, false_or, not_and] at hrj
        simp only [FormalRV.QParamPPM.Instrument.measuredState,
          FormalRV.QParamPPM.Instrument.State.write]
        split_ifs with hc
        · exact absurd (hc.2.trans hidx.symm) (hrj hc.1)
        · rfl
    · refine ⟨by rw [hsel_hi, hadv], fresh_mono _ ?_ _ hr.fresh⟩
      rw [hadv]; exact Nat.le_add_right _ _
    · -- every cell but the measured slot's is unchanged on both sides
      intro r hr' j hj
      simp only [surgeryOutcome, Config.with, FormalRV.QParamPPM.Instrument.measuredState,
        FormalRV.QParamPPM.Instrument.State.write]
      split_ifs with hc
      · exact absurd (Prod.ext hc.1 (hc.2.trans hidx.symm)) hj
      · exact congrFun (hr.mirror r hr') j
  exact .cons (hrel false) (.cons (hrel true) .nil)

/-- **A-Measure is sound**, for a register the program does not keep in the source record
register. -/
theorem simK_measure (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTarget fam Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * ((parentBlocks (env.target target)).length * nchecks))
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width)))
    (hmir : dst.reg ∉ Γ.mirror) :
    ∃ K, SimK E env Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.measure ops dst)))
      (runBody M qcall env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) K := by
  obtain ⟨K, hK⟩ := simK_measureAt E vcall qcall callOK qcallOK hM hchecks hR hA Γ width reserve
    ht hfree hdst hwidth hok hq
  exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ h.rel hmir)⟩

/-- The store after a measurement: the measured slot's cell takes the outcome its new binding
holds, and every other cell keeps its value. -/
theorem simKR_store {env : Env} {cur : Cursors} {recs : List Entry} {ports : List PEntry}
    {blk : Nat} {mir : List FormalRV.QParamPPM.CReg} {dst : CSite} {band : Band} :
    SimKR (RelAt E env ⟨cur, .bound dst band :: recs, ports, blk, mir⟩ (dst.reg, env.eval dst.idx))
      (Rel E env ⟨cur, .bound dst band :: recs, ports, blk, mir⟩)
      FormalRV.QParamPPM.Instrument.pureStep
      (runBody M qcall env (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec band 0))))
      (Kernel.relabel fun c ↦ { c with source := (writeSource c.source dst.reg (env.eval dst.idx)
        (parity c.records (env.recAt band.lo) (env.recAt band.hi))) }) := by
  refine ⟨⟨Kernel.relabel_additive _, fun t _ ↦ ?_, fun c hc p hp ↦ ?_⟩, fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, selector]; rfl
  · simp only [Kernel.relabel, List.mem_singleton] at hp; subst hp; exact hc
  · refine ⟨[s], rfl, fun u hu ↦ ?_, _, rfl, .cons ⟨hr.quantum, hr.seam, hr.holds, hr.fresh, ?_⟩ .nil⟩
    · simp only [Kernel.apply, Kernel.relabel, List.map_cons, List.map_nil,
        List.mem_singleton] at hu
      subst hu; exact hr.seam
    · intro r hr'
      funext j
      show writeSource t.source dst.reg (env.eval dst.idx)
          (parity t.records (env.recAt band.lo) (env.recAt band.hi)) r j = s.records r j
      unfold writeSource
      by_cases hrd : r = dst.reg
      · subst hrd
        rw [Function.update_self]
        by_cases hj : j = env.eval dst.idx
        · subst hj
          rw [Function.update_self]
          exact (hr.holds.1 not_false).symm
        · rw [Function.update_of_ne hj]
          exact hr.mirror _ hr' j (fun he ↦ hj (congrArg Prod.snd he))
      · rw [Function.update_of_ne hrd]
        exact hr.mirror r hr' j (fun he ↦ hrd (congrArg Prod.fst he))

/-- **A-MeasureStore is sound**: the measurement block, then the store, keep the relation. -/
theorem simK_measureStore (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTarget fam Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * ((parentBlocks (env.target target)).length * nchecks))
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) :
    ∃ K, SimK E env Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.measure ops dst)))
      (runBody M qcall env (.seq (surgeryBlock target (Γ.cur.merged π target Γ.blk)
          (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0))))) K := by
  obtain ⟨K, hK⟩ := simK_measureAt E vcall qcall callOK qcallOK hM hchecks hR hA Γ width reserve
    ht hfree hdst hwidth hok hq
  refine ⟨_, simKR_congr (simKR_follow hK (simKR_store E qcall)) ?_ ?_⟩
  · funext s'; exact (instrument_follow_pureStep _).symm
  · funext t'; rfl

/-! ## §4a'. The destructive readout (docs §8.10) -/

theorem foldl_xor_first (g : Nat → Bool) (b : Bool) :
    ∀ m, 0 < m → g 0 = b → (∀ j, 0 < j → j < m → g j = false) →
      (List.range m).foldl (fun acc j ↦ xor acc (g j)) false = b
  | 0, h, _, _ => absurd h (lt_irrefl 0)
  | 1, _, h0, _ => by simp [h0]
  | m + 2, _, h0, hz => by
      rw [List.range_succ, List.foldl_append,
        foldl_xor_first g b (m + 1) (by omega) h0 (fun j hj hj' ↦ hz j hj (by omega))]
      simp [hz (m + 1) (by omega) (by omega)]

/-- A readout band's parity is its outcome. -/
theorem readoutRecords_parity (r : Nat → Bool) (lo w : Nat) (b : Bool) (hw : 0 < w) :
    parity (readoutRecords r lo w b) lo (lo + w) = b := by
  simp only [parity, Nat.add_sub_cancel_left]
  apply foldl_xor_first _ b w hw
  · simp [readoutRecords]
  · intro j hj hjw
    simp only [readoutRecords]
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]

/-- Below the band, the records are unchanged. -/
theorem readoutRecords_below (r : Nat → Bool) (lo w : Nat) (b : Bool) (j : Nat) (hj : j < lo) :
    readoutRecords r lo w b j = r j := by
  simp only [readoutRecords]
  rw [if_neg (by omega), if_neg (by omega)]

/-- The readout's kernel: one branch per outcome, the logical projection and the band. -/
noncomputable def Kernel.readout (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (lo w : Nat) :
    Kernel (Fin (2 ^ width)) := fun c ↦
  [false, true].map fun b ↦ ({ c with records := readoutRecords c.records lo w b },
    fun q ↦ (projHalf P b * discardAncilla q * projHalf P b) ⊗ₖ zeroState)

theorem Kernel.readout_additive (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (lo w : Nat) :
    (Kernel.readout P lo w).Additive := by
  intro c p hp x y
  simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl <;>
    simp only [discardAncilla_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_kronecker]

theorem qok_readout {qcallOK : Env → String → List IdxExpr → Prop} {env : Env} {f : LFactor}
    {band : Band} (h : QOK M qcallOK env (readoutBlock f band)) :
    ∃ P, M.logical (env.target [f]) = some P := by
  simp only [readoutBlock, QOK] at h
  exact h.1

/-- The readout block runs as its kernel on idle branches. -/
theorem readout_implements (env : Env) (f : LFactor) (band : Band)
    {Pm : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hP : M.logical (env.target [f]) = some Pm)
    (hw : 0 < env.eval band.hi - env.eval band.lo) :
    ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env (readoutBlock f band))
      (Kernel.readout Pm (env.recAt band.lo) (env.eval band.hi - env.eval band.lo)) := by
  intro t ht
  obtain ⟨q, r, y, seam, src⟩ := t
  simp only [State.config] at ht
  subst ht
  simp only [readoutBlock, runBody_seq, runBody_stmt, stmt, logicalOf, hP, if_pos hw]
  rfl

/-- The readout, into `RelAt`: every register cell but the measured slot's still reads as the
source's records. -/
theorem simK_readoutAt (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTarget fam Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w))) :
    ∃ K, SimKR (Rel E env Γ) (RelAt E env (Γ.afterReadout dst e w) (dst.reg, env.eval dst.idx))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.readout e kind dst)))
      (runBody M qcall env (readoutBlock f (Γ.cur.readoutBand w))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨Pm, hP⟩ := qok_readout hq
  have hlo : env.recAt (Γ.cur.readoutBand w).lo = env.recAt Γ.cur.records := rfl
  have hhi : env.recAt (Γ.cur.readoutBand w).hi = env.recAt Γ.cur.records + w := by
    simp only [Cursors.readoutBand, Env.recAt, Env.eval_add, Env.eval_lit]; omega
  have hwid : env.eval (Γ.cur.readoutBand w).hi - env.eval (Γ.cur.readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  have hadv : env.recAt (Γ.afterReadout dst e w).cur.records = env.recAt Γ.cur.records + w := by
    simp only [LState.afterReadout, Env.recAt, Env.eval_add, Env.eval_lit]; omega
  have himp := readout_implements qcall env f (Γ.cur.readoutBand w) hP (by rw [hwid]; exact hw0)
  rw [hwid] at himp
  refine ⟨Kernel.readout Pm (env.recAt Γ.cur.records) w,
    ⟨Kernel.readout_additive Pm _ w, himp, fun c hc p hp ↦ ?_⟩, fun s t hr ↦ ?_⟩
  · simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hc
  -- the branch's wiring, and the product on both sides
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  have hfree' : opsFree [.port e kind] = true := by simp [opsFree, hfree]
  obtain ⟨F2, hPV, hfix, hlift, hoff⟩ := request E hA hPo ht hfree' hw hP
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := t
  have hq' : tq = encodeDensity E.V Rx ⊗ₖ zeroState := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  -- the source run
  set F := product lw words
  set i := vctx.eval dst.idx
  have hidx : env.eval dst.idx = i := hA.eval hdst
  refine ⟨[false, true].map fun b ↦ FormalRV.QParamPPM.Instrument.measuredState s dst.reg i b
      (projHalf F b * s.quantum * projHalf F b), ?_, ?_⟩
  · simp only [vevalBody, vLeaf, hw]; rfl
  refine ⟨fun u hu ↦ ?_, _, rfl, ?_⟩
  · simp only [Kernel.apply, Kernel.readout, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> rfl
  have hPo' : PortsOK dc k env (Γ.afterReadout dst e w) ω :=
    ⟨hPo.lfam, hPo.data, ⟨trivial, pholds_weaken env dc k ω Γ.ports _ _ (fun _ h ↦ h.elim)
      hPo.holds⟩, hPo.below⟩
  have hrel : ∀ b, RelAt E env (Γ.afterReadout dst e w) (dst.reg, env.eval dst.idx)
      (FormalRV.QParamPPM.Instrument.measuredState s dst.reg i b
        (projHalf F b * s.quantum * projHalf F b))
      (({ (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width).config with
          records := readoutRecords tr (env.recAt Γ.cur.records) w b } : Config).with
        ((projHalf Pm b * discardAncilla (encodeDensity E.V Rx ⊗ₖ zeroState) * projHalf Pm b) ⊗ₖ
          zeroState)) := by
    intro b
    refine ⟨⟨ω, projHalf F2 b * Rx * projHalf F2 b, hPo', ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
    · have hme := measure_encoded E (hM.logical_hermitian _ Pm hP) hPV Rx b
      simp only [sourceBranch] at hme
      simp only [Config.with_quantum, encoded, discardAncilla_tensor, zeroState_trace, one_smul,
        hme]
    · show ω.clean (projHalf F b * s.quantum * projHalf F b) = _
      rw [ω.clean_conj (fun w hw ↦ Fusion.offWire_projHalf' (hoff w hw) b)
        (fun w hw ↦ Fusion.offWire_projHalf' (hoff w hw) b), hsq]
      exact (ω.lifts_conj (lifts_projHalf hlift b) (lifts_projHalf hlift b) Rx).symm
    · refine ⟨fun _ ↦ ?_, ?_⟩
      · simp only [FormalRV.QParamPPM.Instrument.measuredState,
          FormalRV.QParamPPM.Instrument.State.write, Config.with, State.config, hidx]
        rw [if_pos ⟨trivial, trivial⟩, hlo, hhi]
        exact (readoutRecords_parity tr _ w b hw0).symm
      · refine holds_frame env (env.recAt Γ.cur.records) s.records _ tr _
          (fun j hj ↦ readoutRecords_below tr _ w b j hj) Γ.recs _ (fun r j hrj ↦ ?_) hr.fresh
          (holds_weaken _ _ _ _ _ _ (fun _ _ h ↦ h.elim) hr.holds)
        simp only [Entry.hides, false_or, not_and] at hrj
        simp only [FormalRV.QParamPPM.Instrument.measuredState,
          FormalRV.QParamPPM.Instrument.State.write]
        split_ifs with hc
        · exact absurd (hc.2.trans hidx.symm) (hrj hc.1)
        · rfl
    · refine ⟨by rw [hhi, hadv], fresh_mono _ ?_ _ hr.fresh⟩
      rw [hadv]; exact Nat.le_add_right _ _
    · intro r hr' j hj
      simp only [Config.with, State.config, FormalRV.QParamPPM.Instrument.measuredState,
        FormalRV.QParamPPM.Instrument.State.write]
      split_ifs with hc
      · exact absurd (Prod.ext hc.1 (hc.2.trans hidx.symm)) hj
      · exact congrFun (hr.mirror r hr') j
  exact .cons (hrel false) (.cons (hrel true) .nil)

/-- **A-Readout is sound**, for a register the program does not keep. -/
theorem simK_readout (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTarget fam Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w)))
    (hmir : dst.reg ∉ Γ.mirror) :
    ∃ K, SimK E env Γ (Γ.afterReadout dst e w)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.readout e kind dst)))
      (runBody M qcall env (readoutBlock f (Γ.cur.readoutBand w))) K := by
  obtain ⟨K, hK⟩ := simK_readoutAt E vcall qcall callOK qcallOK hM hA Γ ht hfree hdst hw0 hok hq
  exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ h.rel hmir)⟩

/-- **A-ReadoutStore is sound**: the readout, then the store, keep the relation. -/
theorem simK_readoutStore (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTarget fam Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w))) :
    ∃ K, SimK E env Γ (Γ.afterReadout dst e w)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.readout e kind dst)))
      (runBody M qcall env (.seq (readoutBlock f (Γ.cur.readoutBand w))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0))))) K := by
  obtain ⟨K, hK⟩ := simK_readoutAt E vcall qcall callOK qcallOK hM hA Γ ht hfree hdst hw0 hok hq
  refine ⟨_, simKR_congr (simKR_follow hK (simKR_store E qcall)) ?_ ?_⟩
  · funext s'; exact (instrument_follow_pureStep _).symm
  · funext t'; rfl

/-! ## §4b. The preparation rule -/

/-- A delivered channel on the blocks, after the helper is discarded. -/
noncomputable def Kernel.deliver
    (ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Kernel (Fin (2 ^ width)) := fun c ↦
  [(c, fun q ↦ ch (discardAncilla q) ⊗ₖ zeroState)]

theorem Kernel.deliver_additive
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : ∀ x y, ch (x + y) = ch x + ch y) : (Kernel.deliver ch).Additive := by
  intro c p hp x y
  simp only [Kernel.deliver, List.mem_singleton] at hp
  subst hp
  simp only [discardAncilla_add, hch, Matrix.add_kronecker]

theorem stmtOK_prep (env : Env) (sp : FormalRV.QParamPPM.MagicSpecies) (band : Band) :
    StmtOK M env (prepStmt sp band) ↔ ∃ ch, M.deliver (deliveryOf sp) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi) = some ch := by
  cases sp <;> rfl

theorem stmt_prep (env : Env) (sp : FormalRV.QParamPPM.MagicSpecies) (band : Band)
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi) = some ch)
    (t : TState width) (ht : t.seam = .idle) :
    stmt M env (prepStmt sp band) t =
      pureStep { t with quantum := ch (discardAncilla t.quantum) ⊗ₖ zeroState } := by
  cases sp <;> simp only [prepStmt, stmt, deliveryOf] at hch ⊢ <;> rw [ht, hch]

theorem simK_prepare (hk : 0 < k) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr}
    (hslot : srcFree slot = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.prepare sp slot)))
    (hq : QOK M qcallOK env (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
      (.stmt (prepStmt sp (Γ.cur.prepBand sp))))) :
    ∃ K, SimK E env Γ (Γ.afterPrep sp slot)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.prepare sp slot)))
      (runBody M qcall env (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
        (.stmt (prepStmt sp (Γ.cur.prepBand sp))))) K := by
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have htuple : (env.logicalFamily, env.frame.logical + env.eval (Γ.cur.prepBand sp).lo,
      env.frame.logical + env.eval (Γ.cur.prepBand sp).hi) = ("LogicalAncilla", b, b + arity sp) := by
    simp only [Cursors.prepBand, Env.eval_add, Env.eval_lit, hA.lfam, hbdef, Nat.add_assoc]
  obtain ⟨ch, hch⟩ := (stmtOK_prep env sp _).mp hq.2
  rw [htuple] at hch
  obtain ⟨hb, hadd, hact⟩ := E.deliver sp b ch hch
  have hch' : M.deliver (deliveryOf sp) (env.logicalFamily,
      env.frame.logical + env.eval (Γ.cur.prepBand sp).lo,
      env.frame.logical + env.eval (Γ.cur.prepBand sp).hi) = some ch := by
    rw [htuple]; exact hch
  refine ⟨Kernel.deliver ch, ⟨Kernel.deliver_additive hadd, fun t ht ↦ ?_, fun c hc p hp ↦ ?_⟩,
    fun s t hr ↦ ?_⟩
  · rw [runBody_seq, runBody_stmt, stmt, follow_pure, runBody_stmt, stmt_prep env sp _ hch' t ht]
    rfl
  · simp only [Kernel.deliver, List.mem_singleton] at hp; subst hp; exact hc
  · obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
    have hcap : dc + vctx.eval slot + arity sp ≤ lw := hok
    have hsv : env.eval slot = vctx.eval slot := hA.eval hslot
    set W := FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + vctx.eval slot)
      (arity sp) hcap
    set W2 : Fin (arity sp) → Fin lw := fun t ↦ ⟨ancWire dc k (b + t) 0, hb t⟩
    obtain ⟨i2, i1, hfresh, hPo'⟩ := portsOK_prep hk hPo sp slot W2 W (fun t ↦ rfl)
      (fun t ↦ by simp [W, FormalRV.Compile.CanonicalPreparationChart.boundedPorts, hsv,
        Nat.add_assoc])
    have hview := ω.view_prep i2 i1 hfresh (fun p ↦ ket sp (bits.symm p)) Rx
    refine ⟨[{ s with quantum := prepW lw W (fun p ↦ ket sp (bits.symm p)) s.quantum }], ?_, ?_⟩
    · simp only [vevalBody, vLeaf, CanonicalPreparation.carrier, dif_pos hcap,
        WireView.carrier_channel]
      rfl
    · refine ⟨fun u hu ↦ ?_, _, rfl, .cons ⟨⟨ω.rebind W2 W i1,
        prepW lw W2 (fun p ↦ ket sp (bits.symm p)) Rx, hPo', ?_, ?_⟩, hr.seam, hr.holds,
        hr.fresh, hr.mirror⟩ .nil⟩
      · simp only [Kernel.apply, Kernel.deliver, List.map_cons, List.map_nil,
          List.mem_singleton] at hu
        subst hu; exact hr.seam
      · simp only [Config.with_quantum, hqt, encoded, discardAncilla_tensor, zeroState_trace,
          one_smul, hact]
      · show (ω.rebind W2 W i1).clean (prepW lw W (fun p ↦ ket sp (bits.symm p)) s.quantum) = _
        rw [ω.clean_rebind i2 i1 hfresh, hsq, hview]

/-! ## §5. The parameter branch -/

theorem simulates_ite {Γ Γ₁ Γ₂ : LState} {p : GPred} {a b : VProg} {qa qb : Prog}
    {g : IdxExpr} {gv ev : String}
    (hg : ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0)
    (hgfree : srcFree g = true) (hgv : reserved gv = true) (hev : reserved ev = true)
    (hgvΓ : gv ∉ Γ.freeVars) (hevΓ : ev ∉ (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars)
    (hgvF : gv ∉ factsFV F) (hevF : ev ∉ factsFV F)
    (hgvC : gv ∉ C.freeVars []) (hevC : ev ∉ C.freeVars [])
    (ha : Lays fam π nchecks sums C (.nz g :: F) Γ a qa Γ₁)
    (hb : Lays fam π nchecks sums C (.nz (.sub (.lit 1) g) :: F) ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩
      b qb Γ₂)
    (hgv₁' : gv ∉ Γ₁.cur.freeVars) (hev₂' : ev ∉ Γ₂.cur.freeVars)
    (iha : Simulates E vcall qcall R P callOK qcallOK C bound (.nz g :: F) Γ Γ₁ a qa)
    (ihb : Simulates E vcall qcall R P callOK qcallOK C bound (.nz (.sub (.lit 1) g) :: F)
      ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ Γ₂ b qb) :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ
      { Γ₂ with recs := (written sums a ++ written sums b).map .barrier ++ Γ.recs
                ports := (pmasks sums a ++ pmasks sums b) ++ Γ.ports }
      (.ite p a b)
      (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) := by
  intro vctx env hA hvis hglob hbind hok hq hF hC
  have hgv₁ : gv ∉ Γ₁.cur.logical.freeVars [] := fun h ↦ hgv₁' (by simp [Cursors.freeVars, h])
  have hev₂ : ev ∉ Γ₂.cur.logical.freeVars [] := fun h ↦ hev₂' (by simp [Cursors.freeVars, h])
  have hgeval : env.eval g = if p.eval vctx.scope vctx.aenv then 1 else 0 := by
    rw [hA.eval hgfree]; exact hg _ _
  have hcur : env.recAt Γ.cur.records ≤ env.recAt Γ₂.cur.records := by
    have h₁ := lays_recAt env ha
    have h₂ := lays_recAt env hb
    exact le_trans h₁ h₂
  have hlog₂ : env.eval Γ₁.cur.logical ≤ env.eval Γ₂.cur.logical := by
    have := lays_logical env hb; exact this
  by_cases hp : p.eval vctx.scope vctx.aenv = true
  · -- the first arm runs once, the second never
    rw [hp, if_pos rfl] at hgeval
    simp only [LeavesOK, hp, if_true] at hok
    have hqa : QOK M qcallOK (env.bind gv 0) qa := by
      have := hq.1 0 (by rw [hgeval]; simp)
      simpa using this
    have hag : EnvAgreeOn Γ.freeVars env (env.bind gv 0) := envAgreeOn_bind env hgvΓ 0
    have hgb : (env.bind gv 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hgv) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind gv 0).eval C = env.eval C :=
      (envAgreeOn_bind env hgvC 0).eval (fun x hx ↦ hx)
    obtain ⟨Ka, hKa⟩ := iha vctx (env.bind gv 0) (agrees_bind_reserved hA hgv 0)
      (hvis.mono fun x hx ↦ vbelow_ite_left hx) hglob
      (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx')) hok hqa
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show (env.bind gv 0).eval g ≠ 0
          rw [hgb, hgeval]; exact one_ne_zero
        · exact factsHold_bind hgvF 0 hF f hf)
      (by rw [hCb]; exact hC)
    have hqrun : runBody M qcall env
        (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) =
          runBody M qcall (env.bind gv 0) qa := by
      funext t
      rw [runBody_seq, runBody_forRange_one M env qcall gv (.lit 0) g qa
        (by rw [hgeval, Env.eval_lit]),
        runBody_forRange_zero M env qcall ev (.lit 0) (.sub (.lit 1) g) qb
          (by rw [Env.eval_sub, hgeval, Env.eval_lit, Env.eval_lit]), Env.eval_lit,
        follow_pureStep]
    have hv : vevalBody (vLeaf dc lw k) vcall vctx (.ite p a b) =
        vevalBody (vLeaf dc lw k) vcall vctx a := by
      funext s; simp only [vevalBody, hp, if_true]
    refine ⟨Ka, simKR_congr ⟨hKa.1, fun s t hr ↦ ?_⟩ hv hqrun⟩
    obtain ⟨pre, hpre, hslots⟩ := lays_recs ha
    obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks ha
    obtain ⟨S', hS', hsim⟩ := hKa.2 s t (rel_move E rfl rfl rfl
      (hag.mono (fun x hx ↦ recs_mem_freeVars hx))
      (hag.mono (fun x hx ↦ ports_mem_freeVars hx))
      (le_of_eq (hag.recAt (fun x hx ↦ records_mem_freeVars hx)).symm)
      (le_of_eq (hag.eval (fun x hx ↦ logical_mem_freeVars hx)).symm) hr)
    refine ⟨S', hS', simR_mono (fun s' t' hr' ↦ ?_) hsim⟩
    have hlog : (env.bind gv 0).eval Γ₁.cur.logical ≤ env.eval Γ₂.cur.logical := by
      rw [(envAgreeOn_bind env hgv₁ 0).eval (fun x hx ↦ hx)]; exact hlog₂
    refine rel_exitM E Γ₂.cur Γ₂.blk hpre (hslots.mono (fun w hw ↦ List.mem_append_left _ hw))
      (hag.mono (fun x hx ↦ recs_mem_freeVars hx)).symm hr.fresh hcur hppre
      (fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_inert _ a m) (pmasks_inert _ b m))
      (fun e he i hh ↦ ?_) (hag.mono (fun x hx ↦ ports_mem_freeVars hx)).symm hlog
      ((lays_mirror ha).trans (lays_mirror hb).symm) hr'
    obtain ⟨m, hm, hmh⟩ := hpslots (env.bind gv 0) e he i hh
    have hgm : gv ∉ m.freeVars := fun hx ↦ by
      have := pmasks_free _ a m hm gv hx
      rw [hgv] at this
      cases this
    rw [PEntry.hides_congr (envAgreeOn_bind env hgm 0)] at hmh
    exact ⟨m, List.mem_append_left _ hm, hmh⟩
  · -- the first arm never runs, the second once
    have hp' : p.eval vctx.scope vctx.aenv = false := by simpa using hp
    rw [hp'] at hgeval
    simp only [Bool.false_eq_true, if_false] at hgeval
    simp only [LeavesOK, hp', Bool.false_eq_true, if_false] at hok
    have hqb : QOK M qcallOK (env.bind ev 0) qb := by
      have := hq.2 0 (by rw [Env.eval_sub, hgeval]; simp)
      simpa using this
    have hag : EnvAgreeOn (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars env
        (env.bind ev 0) :=
      envAgreeOn_bind env hevΓ 0
    have hgb : (env.bind ev 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hev) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind ev 0).eval C = env.eval C :=
      (envAgreeOn_bind env hevC 0).eval (fun x hx ↦ hx)
    obtain ⟨Kb, hKb⟩ := ihb vctx (env.bind ev 0) (agrees_bind_reserved hA hev 0)
      (hvis.mono fun x hx ↦ vbelow_ite_right hx) hglob
      (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx')) hok hqb
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show (env.bind ev 0).eval (.sub (.lit 1) g) ≠ 0
          rw [Env.eval_sub, hgb, hgeval, Env.eval_lit]; exact one_ne_zero
        · exact factsHold_bind hevF 0 hF f hf)
      (by rw [hCb]; exact hC)
    have hqrun : runBody M qcall env
        (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) =
          runBody M qcall (env.bind ev 0) qb := by
      funext t
      rw [runBody_seq, runBody_forRange_zero M env qcall gv (.lit 0) g qa
        (by rw [hgeval, Env.eval_lit]), follow_pure,
        runBody_forRange_one M env qcall ev (.lit 0) (.sub (.lit 1) g) qb
          (by rw [Env.eval_sub, hgeval, Env.eval_lit, Env.eval_lit]), Env.eval_lit]
    have hv : vevalBody (vLeaf dc lw k) vcall vctx (.ite p a b) =
        vevalBody (vLeaf dc lw k) vcall vctx b := by
      funext s; simp only [vevalBody, hp']; rfl
    refine ⟨Kb, simKR_congr ⟨hKb.1, fun s t hr ↦ ?_⟩ hv hqrun⟩
    obtain ⟨pre, hpre, hslots⟩ := lays_recs hb
    obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks hb
    have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) env (env.bind ev 0) :=
      hag.mono (fun x hx ↦ recs_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) env (env.bind ev 0) :=
      hag.mono (fun x hx ↦ ports_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have hrec : (env.bind ev 0).recAt Γ₁.cur.records = env.recAt Γ₁.cur.records :=
      hag.recAt (fun x hx ↦ records_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have hlg : (env.bind ev 0).eval Γ₁.cur.logical = env.eval Γ₁.cur.logical :=
      hag.eval (fun x hx ↦ logical_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have henter : env.recAt Γ.cur.records ≤ (env.bind ev 0).recAt Γ₁.cur.records := by
      rw [hrec]; exact lays_recAt env ha
    have hlenter : env.eval Γ.cur.logical ≤ (env.bind ev 0).eval Γ₁.cur.logical := by
      rw [hlg]; exact lays_logical env ha
    obtain ⟨S', hS', hsim⟩ := hKb.2 s t
      (rel_move E (Γ := Γ) (Γ' := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) rfl rfl rfl hagr hagp henter
        hlenter hr)
    refine ⟨S', hS', simR_mono (fun s' t' hr' ↦ ?_) hsim⟩
    have hlog : (env.bind ev 0).eval Γ₂.cur.logical ≤ env.eval Γ₂.cur.logical :=
      le_of_eq ((envAgreeOn_bind env hev₂ 0).eval (fun x hx ↦ hx))
    refine rel_exitM E Γ₂.cur Γ₂.blk hpre (hslots.mono (fun w hw ↦ List.mem_append_right _ hw))
      hagr.symm hr.fresh hcur hppre
      (fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_inert _ a m) (pmasks_inert _ b m))
      (fun e he i hh ↦ ?_) hagp.symm hlog rfl hr'
    obtain ⟨m, hm, hmh⟩ := hpslots (env.bind ev 0) e he i hh
    have hem : ev ∉ m.freeVars := fun hx ↦ by
      have := pmasks_free _ b m hm ev hx
      rw [hev] at this
      cases this
    rw [PEntry.hides_congr (envAgreeOn_bind env hem 0)] at hmh
    exact ⟨m, List.mem_append_right _ hm, hmh⟩

theorem simulates_iteTrue {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qa : Prog}
    (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = true)
    (iha : Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ₁ a qa) :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ₁ (.ite p a b) qa := by
  intro vctx env hA hvis hglob hbind hok hq hF hC
  have hpv := hp vctx.scope vctx.aenv
  simp only [LeavesOK, hpv, if_true] at hok
  obtain ⟨K, hK⟩ := iha vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_left hx) hglob
    (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx')) hok hq hF hC
  refine ⟨K, simKR_congr hK ?_ rfl⟩
  funext s; simp only [vevalBody, hpv, if_true]

theorem simulates_iteFalse {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qb : Prog}
    (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = false)
    (ihb : Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ₁ b qb) :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ₁ (.ite p a b) qb := by
  intro vctx env hA hvis hglob hbind hok hq hF hC
  have hpv := hp vctx.scope vctx.aenv
  simp only [LeavesOK, hpv, Bool.false_eq_true, if_false] at hok
  obtain ⟨K, hK⟩ := ihb vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_right hx) hglob
    (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx')) hok hq hF hC
  refine ⟨K, simKR_congr hK ?_ rfl⟩
  funext s; simp only [vevalBody, hpv]; rfl

end FormalRV.Compile.Passes.Layout
