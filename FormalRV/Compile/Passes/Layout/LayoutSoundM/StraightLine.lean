import FormalRV.Compile.Passes.Layout.LayoutSound
import FormalRV.Compile.Passes.Layout.LayoutSimM
import FormalRV.Compile.Passes.Fuse.FanObligation

/-!
# Soundness of the layout rules without control flow

The layout rules for operands, gates, measurements, the destructive readout and preparations keep
the meaning of the program. `LayoutSoundM` adds the parameter branch and the loops.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (ScalarEnv)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL
  PLayout PFam FusedGate Trio toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf projHalf_hermitian)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker

/-! ## §1. Environments and names -/

theorem agrees_qenv {fams : List String} (vctx : VContext)
    (hfam : ∀ F ∈ fams, F ≠ "LogicalAncilla") : Agrees fams vctx (qenv vctx) :=
  ⟨rfl, hfam, rfl, fun x _ ↦ by simp [qenv, VContext.scope]⟩

/-! ## §2. Operands and the encoding -/

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
    {dc lw k : Nat}
  {π : Protocol} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

/-- Every operand list the run reaches addresses logical wires at its parameter point, and every
preparation's port fits the register.  A call's obligation is `callOK`: the callee's operands,
in the callee's context. -/
def LeavesOK (N : PLayout) (dc lw : Nat)
    (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
    (vctx : VContext) : VProg → Prop
  | .leaf (.measure ops _) | .leaf (.frame ops) | .leaf (.condFrame _ ops) =>
      ∃ words, vWordsL N dc lw vctx ops = some words
  | .leaf (.rotate _ ops _ _ _ _ _ _) => ∃ words, vWordsL N dc lw vctx ops = some words
  | .leaf (.prepare sp slot) => dc + vctx.eval slot + arity sp ≤ lw
  | .leaf (.readout e kind _) => ∃ words, vWordsL N dc lw vctx [.port e kind] = some words
  | .leaf (.fused _ c t a₀ a₁ a₂ _ _ _ _ _ _) =>
      (∃ wc wt, vWordsL N dc lw vctx [.data c, .data t] = some [wc, wt] ∧ wc.2 ≠ wt.2) ∧
        dc + vctx.eval a₀ + 1 ≤ lw ∧ dc + vctx.eval a₁ + 1 ≤ lw ∧ dc + vctx.eval a₂ + 1 ≤ lw
  | .leaf (.fusedH c t h₁ p h₂) =>
      (∃ wc wt, vWordsL N dc lw vctx [.data c, .data t] = some [wc, wt] ∧ wc.2 ≠ wt.2) ∧
        ∀ a ∈ h₁.ports ++ p.ports ++ h₂.ports, dc + vctx.eval a + 1 ≤ lw
  | .leaf (.hadamard q _ h) =>
      (∃ words, vWordsL N dc lw vctx [.data q] = some words) ∧
        ∀ a ∈ h.ports, dc + vctx.eval a + 1 ≤ lw
  | .leaf (.fusedPair c t u p a₃ _ _) =>
      (∃ wc wt wu, vWordsL N dc lw vctx [.data c, .data t, .data u] = some [wc, wt, wu] ∧
        wc.2 ≠ wt.2 ∧ wc.2 ≠ wu.2 ∧ wt.2 ≠ wu.2) ∧
        ∀ a ∈ p.ports ++ [a₃], dc + vctx.eval a + 1 ≤ lw
  | .leaf (.ccz a b c us ns) =>
      (∃ wa wb wc, vWordsL N dc lw vctx [.data a, .data b, .data c] = some [wa, wb, wc] ∧
        wa.2 ≠ wb.2 ∧ wa.2 ≠ wc.2 ∧ wb.2 ≠ wc.2) ∧
        ∀ e ∈ cczPorts us ns, dc + vctx.eval e + 1 ≤ lw
  | .leaf (.toffoli a b t pre x₁ us ns x₂ post) =>
      (∃ wa wb wt, vWordsL N dc lw vctx [.data a, .data b, .data t] = some [wa, wb, wt] ∧
        wa.2 ≠ wb.2 ∧ wa.2 ≠ wt.2 ∧ wb.2 ≠ wt.2) ∧
        ∀ e ∈ toffPorts pre x₁ us ns x₂ post, dc + vctx.eval e + 1 ≤ lw
  | .seq a b => LeavesOK N dc lw callOK vctx a ∧ LeavesOK N dc lw callOK vctx b
  | .guard _ b => LeavesOK N dc lw callOK vctx b
  | .ite p a b => if p.eval vctx.scope vctx.aenv then LeavesOK N dc lw callOK vctx a
      else LeavesOK N dc lw callOK vctx b
  | .forRange v lo hi b => ∀ i, i < vctx.eval hi - vctx.eval lo →
      LeavesOK N dc lw callOK { vctx with env := (v, vctx.eval lo + i) :: vctx.env } b
  | .forDown v hi b => ∀ i, i < vctx.eval hi →
      LeavesOK N dc lw callOK { vctx with env := (v, i) :: vctx.env } b
  | .call g args δ => callOK vctx g args δ
  | _ => True

/-- **The product of a request, both sides.**  In a branch's wiring, a represented target's
representative intertwines an extended product, which passes through the view as the source
product; the stabilizers of the target's blocks fix the code image. -/
theorem request (E : Encoding M N dc lw k) {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env) {Γ : LState} {ω : Wiring lw lw} (hPo : PortsOK dc k env Γ ω)
    {ops : List Operand} {target : LTarget} (ht : portTargetM fams Γ.ports ops = some target)
    (hfree : opsFree ops = true) {words : List Word} (hw : vWordsL N dc lw vctx ops = some words)
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hP : M.logical (env.target target) = some P) :
    ∃ F2 : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ, P * E.V = E.V * F2 ∧
      (∀ S ∈ (parentBlocks (env.target target)).flatMap M.checks, S * E.V = E.V) ∧
      ω.Lifts F2 (product lw words) ∧
      ∀ w, ¬ ω.Live w → WireView.OffWire lw w (product lw words) := by
  obtain ⟨words2, hg, hrel⟩ := portTarget_words hA hPo ops target words ht hfree hw
  obtain ⟨hPV, hfix⟩ := E.logical _ words2 P hg hP
  exact ⟨product lw words2, hPV, hfix, ω.lifts_product hrel, ω.offWire_product hrel⟩

/-- The logical product is Hermitian when an Hermitian representative intertwines it. -/
theorem logical_hermitian_of (E : Encoding M N dc lw k)
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    {L : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hP : P.conjTranspose = P)
    (h : P * E.V = E.V * L) : L.conjTranspose = L := by
  have hL : L = E.V.conjTranspose * P * E.V := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, E.isometry, Matrix.one_mul]
  rw [hL, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hP, Matrix.mul_assoc]

theorem conj_encoded (E : Encoding M N dc lw k)
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (h : P * E.V = E.V * F) (ρ : Density lw) :
    (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * encoded E ρ *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose =
      encoded E (F * ρ * F.conjTranspose) := by
  simp only [encoded, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [conjugation_transport E.V P F h ρ]

/-! ## §3. Straight-line rules -/

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)
  (fcallOK : Env → String → List IdxExpr → Prop)

/-- The layout's wires, as `FanOK` asks for them: a ground factor that names a wire. -/
def wireOf (N : PLayout) (dc lw k : Nat) (f : GroundFactor) : Prop :=
  ∃ w, groundWord N dc lw k f = some w

/-- The statement proved for every derivation: at every agreeing pair of environments where
the operands are valid and the emitted program meets its model obligations, the emitted program
simulates the VQEC program through some kernel.  The VQEC context still shows the program's
globals `P` at the names `v`'s calls read (`vbelow R v`), the QEC globals are `P`, and no loop
binder of `v` is read below.  The facts `F` hold, and the rank ceiling `C` is within the call
budget `bound`. -/
def Simulates (fams : List String) (C : IdxExpr) (bound : Nat) (F : List Fact) (Γ Γ' : LState)
    (v : VProg) (q : Prog) : Prop :=
  ∀ vctx env, Agrees fams vctx env → Visible (vbelow R v) P vctx → env.globals = P →
    (∀ x ∈ vbinders v, x ∉ vbelow R v) → LeavesOK N dc lw callOK vctx v → QOK M qcallOK env q →
    FanOK M (wireOf N dc lw k) fcallOK env q →
    FactsHold env F → env.eval C ≤ bound →
    ∃ K, SimK E env Γ Γ' (vevalBody (vLeafL N dc lw) vcall vctx v) (runBody M qcall env q) K

theorem simK_skip (vctx : VContext) (env : Env) (Γ : LState) :
    SimK E env Γ Γ (vevalBody (vLeafL N dc lw) vcall vctx .skip) (runBody M qcall env .skip)
      (Kernel.relabel id) :=
  simKR_pure (fun _ _ hr ↦ hr.seam)

theorem simK_seq {vctx : VContext} {env : Env} {Γ Γ₁ Γ₂ : LState} {a b : VProg} {qa qb : Prog}
    {Ka Kb : Kernel (Fin (2 ^ width))}
    (ha : SimK E env Γ Γ₁ (vevalBody (vLeafL N dc lw) vcall vctx a) (runBody M qcall env qa) Ka)
    (hb : SimK E env Γ₁ Γ₂ (vevalBody (vLeafL N dc lw) vcall vctx b) (runBody M qcall env qb) Kb) :
    SimK E env Γ Γ₂ (vevalBody (vLeafL N dc lw) vcall vctx (.seq a b))
      (runBody M qcall env (.seq qa qb)) (Ka.andThen Kb) :=
  simKR_follow ha hb

theorem simK_frame {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) (Γ : LState)
    {ops : List Operand} {target : LTarget} (ht : portTargetM fams Γ.ports ops = some target)
    (hfree : opsFree ops = true)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.frame ops)))
    (hq : QOK M qcallOK env (.stmt (.frame target))) :
    ∃ K, SimK E env Γ Γ (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.frame ops)))
      (runBody M qcall env (.stmt (.frame target))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := hq
  refine ⟨Kernel.conjBy P, ⟨Kernel.conjBy_additive P, fun s _ ↦ ?_, fun c hc p hp ↦ ?_⟩,
    fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, logicalOf, hP]; rfl
  · simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc
  · obtain ⟨ω, R, hPo, hqt, hs⟩ := hr.quantum
    obtain ⟨F2, hPV, _, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
    refine ⟨[{ s with quantum := product lw words * s.quantum *
      (product lw words).conjTranspose }], ?_, ?_⟩
    · simp only [vevalBody, vLeafL, vFrameL, hw]
    · refine ⟨fun u hu ↦ ?_, _, rfl, .cons ?_ .nil⟩
      · simp only [Kernel.apply, Kernel.conjBy, List.map_cons, List.map_nil,
          List.mem_singleton] at hu
        subst hu; exact hr.seam
      · refine ⟨⟨ω, F2 * R * F2.conjTranspose, hPo, ?_, ?_⟩, hr.seam, hr.holds, hr.fresh, hr.mirror⟩
        · simp only [Config.with_quantum, hqt]
          exact conj_encoded E hPV R
        · show ω.clean (product lw words * s.quantum * (product lw words).conjTranspose) = _
          rw [ω.clean_conj hoff (fun w hw ↦ (hoff w hw).conjTranspose), hs]
          exact (ω.lifts_conj hlift (ω.lifts_conjTranspose hlift) R).symm

/-- **A-Rotate is sound**: the rotation about the represented axis, as the source rotation. -/
theorem simK_rotate {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) (Γ : LState)
    {ng : Bool} {ops : List Operand} {exp magic al ah cl ch : IdxExpr} {target : LTarget}
    (ht : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true)
    (hexp : srcFree exp = true)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.rotate ng ops exp magic al ah cl ch)))
    (hq : QOK M qcallOK env (.stmt (.ppmRot (Γ.cur.rotSpec π ng target exp magic al ah cl ch)))) :
    ∃ K, SimK E env Γ (Γ.afterRot ah ch)
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.rotate ng ops exp magic al ah cl ch)))
      (runBody M qcall env (.stmt (.ppmRot (Γ.cur.rotSpec π ng target exp magic al ah cl ch))))
      K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := hq
  have hP : M.logical (env.target target) = some P := hP
  set θ := FormalRV.Compile.RotationPrimitive.angle ng (env.eval exp)
  have hθ : θ = FormalRV.Compile.RotationPrimitive.angle ng (vctx.eval exp) := by
    simp only [θ, hA.eval hexp]
  refine ⟨Kernel.conjBy (rotOf θ P), ⟨Kernel.conjBy_additive _, fun s _ ↦ ?_,
    fun c hc p hp ↦ ?_⟩, fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, logicalOf, Cursors.rotSpec, hP]; rfl
  · simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc
  · obtain ⟨ω, R, hPo, hqt, hs⟩ := hr.quantum
    obtain ⟨F2, hPV, _, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
    have hrot : rotOf θ P * E.V = E.V * rotOf θ F2 :=
      FormalRV.Compile.RotationPrimitive.intertwines E.V P F2 hPV θ
    have hlr := lifts_rotOf hlift θ
    refine ⟨[{ s with quantum := rotOf θ (product lw words) * s.quantum *
      (rotOf θ (product lw words)).conjTranspose }], ?_, ?_⟩
    · simp only [vevalBody, vLeafL, hw, hθ]
    · refine ⟨fun u hu ↦ ?_, _, rfl, .cons ?_ .nil⟩
      · simp only [Kernel.apply, Kernel.conjBy, List.map_cons, List.map_nil,
          List.mem_singleton] at hu
        subst hu; exact hr.seam
      · refine ⟨⟨ω, rotOf θ F2 * R * (rotOf θ F2).conjTranspose,
          ⟨hPo.lfam, hPo.data, hPo.holds, hPo.below⟩, ?_, ?_⟩, hr.seam, hr.holds, ?_, hr.mirror⟩
        · simp only [Config.with_quantum, hqt]
          exact conj_encoded E hrot R
        · show ω.clean (rotOf θ (product lw words) * s.quantum *
            (rotOf θ (product lw words)).conjTranspose) = _
          rw [ω.clean_conj (fun w hw ↦ offWire_rotOf (hoff w hw) θ)
            (fun w hw ↦ (offWire_rotOf (hoff w hw) θ).conjTranspose), hs]
          exact (ω.lifts_conj hlr (ω.lifts_conjTranspose hlr) R).symm
        · show Fresh env (env.recAt (Γ.cur.records.add ch)) Γ.recs
          exact fresh_mono env (by simp only [Env.recAt, Env.eval_add]; omega) _ hr.fresh

theorem simK_condFrame {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) (Γ : LState)
    {site : CSite} {ops : List Operand} {target : LTarget} {band : Band}
    (ht : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true)
    (hs : srcFree site.idx = true) (hread : lookup F site Γ.recs = some band)
    (hF : FactsHold env F) (hok : LeavesOK N dc lw callOK vctx (.leaf (.condFrame site ops)))
    (hq : QOK M qcallOK env (.stmt (.condFrame [.bits .cRec band 0] target))) :
    ∃ K, SimK E env Γ Γ (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.condFrame site ops)))
      (runBody M qcall env (.stmt (.condFrame [.bits .cRec band 0] target))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := hq
  have hconjC : Carries (Kernel.conjBy P) (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := by
    intro c hc p hp; simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc
  refine ⟨Kernel.branch env band (Kernel.conjBy P) (Kernel.relabel id),
    ⟨Kernel.branch_additive env band (Kernel.conjBy_additive P) (Kernel.relabel_additive id),
      fun t _ ↦ ?_, Kernel.branch_carries env band hconjC (carries_relabel_id _)⟩,
    fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, selectors_one, Kernel.apply, Kernel.branch, State.config]
    by_cases hb : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
    · simp only [hb, logicalOf, hP, ite_true]; rfl
    · simp only [Bool.not_eq_true] at hb
      simp only [hb]; rfl
  · have hbit := lookup_holds env s.records t.records hF site Γ.recs _ band hread not_false hr.holds
    rw [hA.eval hs] at hbit
    have hidle : ∀ u ∈ [t], u.seam = .idle := fun u hu ↦ by
      simp only [List.mem_singleton] at hu; subst hu; exact hr.seam
    by_cases hb : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
    · obtain ⟨ω, R, hPo, hqt, hsq⟩ := hr.quantum
      obtain ⟨F2, hPV, _, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
      refine ⟨[{ s with quantum := product lw words * s.quantum *
        (product lw words).conjTranspose }], ?_, ?_⟩
      · simp only [vevalBody, vLeafL, hbit, hb, ite_true, vFrameL, hw]
      · simp only [Kernel.apply, Kernel.branch, State.config, hb, ite_true, Kernel.conjBy,
          List.map_cons, List.map_nil]
        refine ⟨fun u hu ↦ ?_, _, rfl,
          .cons ⟨⟨ω, F2 * R * F2.conjTranspose, hPo, ?_, ?_⟩, hr.seam, hr.holds, hr.fresh,
          hr.mirror⟩ .nil⟩
        · simp only [List.mem_singleton] at hu; subst hu; exact hr.seam
        · simp only [Config.with_quantum, hqt]
          exact conj_encoded E hPV R
        · show ω.clean (product lw words * s.quantum * (product lw words).conjTranspose) = _
          rw [ω.clean_conj hoff (fun w hw ↦ (hoff w hw).conjTranspose), hsq]
          exact (ω.lifts_conj hlift (ω.lifts_conjTranspose hlift) R).symm
    · simp only [Bool.not_eq_true] at hb
      refine ⟨[s], ?_, ?_⟩
      · simp only [vevalBody, vLeafL, hbit, hb]; rfl
      · simp only [Kernel.apply, Kernel.branch, State.config, hb, Kernel.relabel, id]
        exact ⟨hidle, [t], rfl, .cons hr .nil⟩

/-- **A-CondFrameSrc is sound**: a kept register's cell is the source's record. -/
theorem simK_condFrameSrc {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) (Γ : LState)
    {site : CSite} {ops : List Operand} {target : LTarget}
    (ht : portTargetM fams Γ.ports ops = some target) (hfree : opsFree ops = true)
    (hs : srcFree site.idx = true) (hmir : site.reg ∈ Γ.mirror)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.condFrame site ops)))
    (hq : QOK M qcallOK env (.stmt (.condFrame [.src site.reg site.idx] target))) :
    ∃ K, SimK E env Γ Γ (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.condFrame site ops)))
      (runBody M qcall env (.stmt (.condFrame [.src site.reg site.idx] target))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := hq
  have hconjC : Carries (Kernel.conjBy P) (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := by
    intro c hc p hp; simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc
  refine ⟨Kernel.branchSrc env site.reg site.idx (Kernel.conjBy P) (Kernel.relabel id),
    ⟨Kernel.branchSrc_additive env site.reg site.idx (Kernel.conjBy_additive P)
      (Kernel.relabel_additive id), fun t _ ↦ ?_,
      Kernel.branchSrc_carries env site.reg site.idx hconjC (carries_relabel_id _)⟩,
    fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, selectors_src, Kernel.apply, Kernel.branchSrc, State.config]
    by_cases hb : t.source site.reg (env.eval site.idx) = true
    · simp only [hb, logicalOf, hP, ite_true]; rfl
    · simp only [Bool.not_eq_true] at hb
      simp only [hb]; rfl
  · have hbit : s.records site.reg (vctx.eval site.idx) =
      t.source site.reg (env.eval site.idx) := by
      rw [hr.mirror site.reg hmir, hA.eval hs]
    have hidle : ∀ u ∈ [t], u.seam = .idle := fun u hu ↦ by
      simp only [List.mem_singleton] at hu; subst hu; exact hr.seam
    by_cases hb : t.source site.reg (env.eval site.idx) = true
    · obtain ⟨ω, R, hPo, hqt, hsq⟩ := hr.quantum
      obtain ⟨F2, hPV, _, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
      refine ⟨[{ s with quantum := product lw words * s.quantum *
        (product lw words).conjTranspose }], ?_, ?_⟩
      · simp only [vevalBody, vLeafL, hbit, hb, ite_true, vFrameL, hw]
      · simp only [Kernel.apply, Kernel.branchSrc, State.config, hb, ite_true, Kernel.conjBy,
          List.map_cons, List.map_nil]
        refine ⟨fun u hu ↦ ?_, _, rfl,
          .cons ⟨⟨ω, F2 * R * F2.conjTranspose, hPo, ?_, ?_⟩, hr.seam, hr.holds, hr.fresh,
            hr.mirror⟩ .nil⟩
        · simp only [List.mem_singleton] at hu; subst hu; exact hr.seam
        · simp only [Config.with_quantum, hqt]
          exact conj_encoded E hPV R
        · show ω.clean (product lw words * s.quantum * (product lw words).conjTranspose) = _
          rw [ω.clean_conj hoff (fun w hw ↦ (hoff w hw).conjTranspose), hsq]
          exact (ω.lifts_conj hlift (ω.lifts_conjTranspose hlift) R).symm
    · simp only [Bool.not_eq_true] at hb
      refine ⟨[s], ?_, ?_⟩
      · simp only [vevalBody, vLeafL, hbit, hb]; rfl
      · simp only [Kernel.apply, Kernel.branchSrc, State.config, hb, Kernel.relabel, id]
        exact ⟨hidle, [t], rfl, .cons hr .nil⟩

theorem simK_guard {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    {Γ Γ₁ : LState} {site : CSite} {b : VProg} {q : Prog} {band : Band}
    {Kb : Kernel (Fin (2 ^ width))} (hs : srcFree site.idx = true)
    (hread : lookup F site Γ.recs = some band) (hF : FactsHold env F)
    (hbody : Lays fams πm ck sums C F Γ b q Γ₁)
    (hb : SimK E env Γ Γ₁ (vevalBody (vLeafL N dc lw) vcall vctx b) (runBody M qcall env q) Kb) :
    SimK E env Γ ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
        pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩
      (vevalBody (vLeafL N dc lw) vcall vctx (.guard site b))
      (runBody M qcall env (.guard [.bits .cRec band 0] q))
      (Kernel.branch env band Kb (Kernel.relabel id)) := by
  obtain ⟨⟨hKb, hib, hcb⟩, hpb⟩ := hb
  have hcb' : Carries Kb (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := hcb
  obtain ⟨pre, hpre, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks hbody
  have hexit : ∀ {s : SState lw} {t : TState width}, Fresh env (env.recAt Γ.cur.records) Γ.recs →
      Rel E env Γ₁ s t → Rel E env ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
        pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩ s t :=
    fun hf hr ↦ rel_exitM E Γ₁.cur Γ₁.blk hpre hslots EnvAgreeOn.rfl' hf (lays_recAt env hbody)
      hppre (pmasks_inert _ b) (hpslots env) EnvAgreeOn.rfl' le_rfl rfl hr
  refine ⟨⟨Kernel.branch_additive env band hKb (Kernel.relabel_additive id), fun t ht ↦ ?_,
    Kernel.branch_carries env band hcb' (carries_relabel_id _)⟩, fun s t hr ↦ ?_⟩
  · simp only [runBody, selectors_one]
    by_cases hbit : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
    · simp only [hbit]
      rw [hib t ht]
      simp only [Kernel.apply, Kernel.branch, State.config, hbit, ite_true]
    · simp only [Bool.not_eq_true] at hbit
      simp only [hbit]
      simp only [Kernel.apply, Kernel.branch, State.config, hbit, Kernel.relabel]; rfl
  · have hsrc := lookup_holds env s.records t.records hF site Γ.recs _ band hread not_false hr.holds
    rw [hA.eval hs] at hsrc
    by_cases hbit : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
    · obtain ⟨S', hS', hsim⟩ := hpb s t hr
      refine ⟨S', ?_, ?_⟩
      · simp only [vevalBody, hsrc, hbit, ite_true]; exact hS'
      · simp only [Kernel.apply, Kernel.branch, State.config, hbit, ite_true]
        exact simR_mono (fun a c hac ↦ hexit hr.fresh hac) hsim
    · simp only [Bool.not_eq_true] at hbit
      refine ⟨[s], ?_, ?_⟩
      · simp only [vevalBody, hsrc, hbit]; rfl
      · simp only [Kernel.apply, Kernel.branch, State.config, hbit, Kernel.relabel, id]
        refine ⟨fun u hu ↦ ?_, [t], rfl, .cons ?_ .nil⟩
        · simp at hu
          rw [hu]; exact hr.seam
        · exact rel_exitM E Γ₁.cur Γ₁.blk (Γ₁ := Γ) (pre := []) rfl (by simp [CoveredBy])
            EnvAgreeOn.rfl' hr.fresh (lays_recAt env hbody) (ppre := []) rfl
            (pmasks_inert _ b) (by simp) EnvAgreeOn.rfl' (lays_logical env hbody)
            (lays_mirror hbody).symm hr

/-- **A-GuardSrc is sound**: the guard branches on a kept register's cell, which is the source's
record. -/
theorem simK_guardSrc {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    {Γ Γ₁ : LState} {site : CSite} {b : VProg} {q : Prog}
    {Kb : Kernel (Fin (2 ^ width))} (hs : srcFree site.idx = true) (hmir : site.reg ∈ Γ.mirror)
    (hbody : Lays fams πm ck sums C F Γ b q Γ₁)
    (hb : SimK E env Γ Γ₁ (vevalBody (vLeafL N dc lw) vcall vctx b) (runBody M qcall env q) Kb) :
    SimK E env Γ ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
        pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩
      (vevalBody (vLeafL N dc lw) vcall vctx (.guard site b))
      (runBody M qcall env (.guard [.src site.reg site.idx] q))
      (Kernel.branchSrc env site.reg site.idx Kb (Kernel.relabel id)) := by
  obtain ⟨⟨hKb, hib, hcb⟩, hpb⟩ := hb
  have hcb' : Carries Kb (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := hcb
  obtain ⟨pre, hpre, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks hbody
  have hexit : ∀ {s : SState lw} {t : TState width}, Fresh env (env.recAt Γ.cur.records) Γ.recs →
      Rel E env Γ₁ s t → Rel E env ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
        pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩ s t :=
    fun hf hr ↦ rel_exitM E Γ₁.cur Γ₁.blk hpre hslots EnvAgreeOn.rfl' hf (lays_recAt env hbody)
      hppre (pmasks_inert _ b) (hpslots env) EnvAgreeOn.rfl' le_rfl rfl hr
  refine ⟨⟨Kernel.branchSrc_additive env site.reg site.idx hKb (Kernel.relabel_additive id),
    fun t ht ↦ ?_, Kernel.branchSrc_carries env site.reg site.idx hcb' (carries_relabel_id _)⟩,
    fun s t hr ↦ ?_⟩
  · simp only [runBody, selectors_src]
    by_cases hbit : t.source site.reg (env.eval site.idx) = true
    · simp only [hbit]
      rw [hib t ht]
      simp only [Kernel.apply, Kernel.branchSrc, State.config, hbit, ite_true]
    · simp only [Bool.not_eq_true] at hbit
      simp only [hbit]
      simp only [Kernel.apply, Kernel.branchSrc, State.config, hbit, Kernel.relabel]; rfl
  · have hsrc : s.records site.reg (vctx.eval site.idx) =
      t.source site.reg (env.eval site.idx) := by
      rw [hr.mirror site.reg hmir, hA.eval hs]
    by_cases hbit : t.source site.reg (env.eval site.idx) = true
    · obtain ⟨S', hS', hsim⟩ := hpb s t hr
      refine ⟨S', ?_, ?_⟩
      · simp only [vevalBody, hsrc, hbit, ite_true]; exact hS'
      · simp only [Kernel.apply, Kernel.branchSrc, State.config, hbit, ite_true]
        exact simR_mono (fun a c hac ↦ hexit hr.fresh hac) hsim
    · simp only [Bool.not_eq_true] at hbit
      refine ⟨[s], ?_, ?_⟩
      · simp only [vevalBody, hsrc, hbit]; rfl
      · simp only [Kernel.apply, Kernel.branchSrc, State.config, hbit, Kernel.relabel, id]
        refine ⟨fun u hu ↦ ?_, [t], rfl, .cons ?_ .nil⟩
        · simp at hu
          rw [hu]; exact hr.seam
        · exact rel_exitM E Γ₁.cur Γ₁.blk (Γ₁ := Γ) (pre := []) rfl (by simp [CoveredBy])
            EnvAgreeOn.rfl' hr.fresh (lays_recAt env hbody) (ppre := []) rfl
            (pmasks_inert _ b) (by simp) EnvAgreeOn.rfl' (lays_logical env hbody)
            (lays_mirror hbody).symm hr

/-! ## §4. The measurement rule -/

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
theorem simK_measureAt (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTargetM fams Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * cksum ck (parentBlocks (env.target target)))
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) :
    ∃ K, SimKR (Rel E env Γ)
      (RelAt E env
        { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
          ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (dst.reg, env.eval dst.idx))
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.measure ops dst)))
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
  · simp only [vevalBody, vLeafL, hw]; rfl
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
        rw [ite_eq_left ⟨trivial, trivial⟩]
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
theorem simK_measure (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTargetM fams Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * cksum ck (parentBlocks (env.target target)))
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width)))
    (hmir : dst.reg ∉ Γ.mirror) :
    ∃ K, SimK E env Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.measure ops dst)))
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
  · refine ⟨[s], rfl, fun u hu ↦ ?_, _, rfl,
      .cons ⟨hr.quantum, hr.seam, hr.holds, hr.fresh, ?_⟩ .nil⟩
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
theorem simK_measureStore (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTargetM fams Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * cksum ck (parentBlocks (env.target target)))
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) :
    ∃ K, SimK E env Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.measure ops dst)))
      (runBody M qcall env (.seq (surgeryBlock target (Γ.cur.merged π target Γ.blk)
          (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0))))) K := by
  obtain ⟨K, hK⟩ := simK_measureAt E vcall qcall callOK qcallOK hM hchecks hR hA Γ width reserve
    ht hfree hdst hwidth hok hq
  refine ⟨_, simKR_congr (simKR_follow hK (simKR_store E qcall)) ?_ ?_⟩
  · funext s'; exact (instrument_follow_pureStep _).symm
  · funext t'; rfl

/-! ## §4a'. The destructive readout (docs §8.10) -/

/-- The readout, into `RelAt`: every register cell but the measured slot's still reads as the
source's records. -/
theorem simK_readoutAt (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTargetM fams Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w))) :
    ∃ K, SimKR (Rel E env Γ) (RelAt E env (Γ.afterReadout dst e w) (dst.reg, env.eval dst.idx))
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.readout e kind dst)))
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
  · simp only [vevalBody, vLeafL, hw]; rfl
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
        rw [ite_eq_left ⟨trivial, trivial⟩, hlo, hhi]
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
theorem simK_readout (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTargetM fams Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w)))
    (hmir : dst.reg ∉ Γ.mirror) :
    ∃ K, SimK E env Γ (Γ.afterReadout dst e w)
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.readout e kind dst)))
      (runBody M qcall env (readoutBlock f (Γ.cur.readoutBand w))) K := by
  obtain ⟨K, hK⟩ := simK_readoutAt E vcall qcall callOK qcallOK hM hA Γ ht hfree hdst hw0 hok hq
  exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ h.rel hmir)⟩

/-- **A-ReadoutStore is sound**: the readout, then the store, keep the relation. -/
theorem simK_readoutStore (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTargetM fams Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w))) :
    ∃ K, SimK E env Γ (Γ.afterReadout dst e w)
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.readout e kind dst)))
      (runBody M qcall env (.seq (readoutBlock f (Γ.cur.readoutBand w))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0))))) K := by
  obtain ⟨K, hK⟩ := simK_readoutAt E vcall qcall callOK qcallOK hM hA Γ ht hfree hdst hw0 hok hq
  refine ⟨_, simKR_congr (simKR_follow hK (simKR_store E qcall)) ?_ ?_⟩
  · funext s'; exact (instrument_follow_pureStep _).symm
  · funext t'; rfl

/-! ## §4b. The preparation rule -/

theorem simK_prepare (hk : 0 < k) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState) {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr}
    (hslot : srcFree slot = true)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.prepare sp slot)))
    (hq : QOK M qcallOK env (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
      (.stmt (prepStmt sp (Γ.cur.prepBand sp))))) :
    ∃ K, SimK E env Γ (Γ.afterPrep sp slot)
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.prepare sp slot)))
      (runBody M qcall env (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
        (.stmt (prepStmt sp (Γ.cur.prepBand sp))))) K := by
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have htuple : (env.logicalFamily, env.frame.logical + env.eval (Γ.cur.prepBand sp).lo,
      env.frame.logical + env.eval (Γ.cur.prepBand sp).hi) =
      ("LogicalAncilla", b, b + arity sp) := by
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
    · simp only [vevalBody, vLeafL, CanonicalPreparation.carrier, dite_eq_left hcap,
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

end FormalRV.Compile.Passes.LayoutM
