import FormalRV.Compile.Passes.Layout.LayoutSound
import FormalRV.Compile.Passes.Layout.LayoutSimM
import FormalRV.Compile.Passes.Fuse.FanObligation

/-!
# L5 over a family table: the per-rule simulation lemmas (core rules)

The per-rule simulation lemmas of L5 over a family table, built on the family-independent lemmas of
`LayoutSound`.

The leaf lemmas (`simK_measure`, `simK_rotate`, …) keep a plain `Protocol` `π`: the main theorem
instantiates it with the surgery's own protocol `πm.at target`.  The control lemmas take the
body's derivation over `LayoutM.Lays fams πm ck`.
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

/-! ## §5. The parameter branch -/

theorem simulates_ite {Γ Γ₁ Γ₂ : LState} {p : GPred} {a b : VProg} {qa qb : Prog}
    {g : IdxExpr} {gv ev : String}
    (hg : ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0)
    (hgfree : srcFree g = true) (hgv : reserved gv = true) (hev : reserved ev = true)
    (hgvΓ : gv ∉ Γ.freeVars)
    (hevΓ : ev ∉ (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars)
    (hgvF : gv ∉ factsFV F) (hevF : ev ∉ factsFV F)
    (hgvC : gv ∉ C.freeVars []) (hevC : ev ∉ C.freeVars [])
    (ha : Lays fams πm ck sums C (.nz g :: F) Γ a qa Γ₁)
    (hb : Lays fams πm ck sums C (.nz (.sub (.lit 1) g) :: F)
    ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ b qb Γ₂)
    (hgv₁' : gv ∉ Γ₁.cur.freeVars) (hev₂' : ev ∉ Γ₂.cur.freeVars)
    (iha : Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound (.nz g :: F) Γ Γ₁ a qa)
    (ihb : Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound
    (.nz (.sub (.lit 1) g) :: F) ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ Γ₂ b qb) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ
      { Γ₂ with recs := (written sums a ++ written sums b).map .barrier ++ Γ.recs
                ports := (pmasks sums a ++ pmasks sums b) ++ Γ.ports }
      (.ite p a b)
      (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) := by
  intro vctx env hA hvis hglob hbind hok hq hfan hF hC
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
    rw [hp, ite_eq_left rfl] at hgeval
    simp only [LeavesOK, hp, ite_true] at hok
    have hqa : QOK M qcallOK (env.bind gv 0) qa := by
      have := hq.1 0 (by rw [hgeval]; simp)
      simpa using this
    have hfa : FanOK M (wireOf N dc lw k) fcallOK (env.bind gv 0) qa := by
      have := hfan.1 0 (by rw [hgeval]; simp)
      simpa using this
    have hag : EnvAgreeOn Γ.freeVars env (env.bind gv 0) := envAgreeOn_bind env hgvΓ 0
    have hgb : (env.bind gv 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hgv) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind gv 0).eval C = env.eval C :=
      (envAgreeOn_bind env hgvC 0).eval (fun x hx ↦ hx)
    obtain ⟨Ka, hKa⟩ := iha vctx (env.bind gv 0) (agrees_bind_reserved hA hgv 0)
      (hvis.mono fun x hx ↦ vbelow_ite_left hx) hglob
      (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx')) hok hqa hfa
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
    have hv : vevalBody (vLeafL N dc lw) vcall vctx (.ite p a b) =
        vevalBody (vLeafL N dc lw) vcall vctx a := by
      funext s; simp only [vevalBody, hp, ite_true]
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
    simp only [Bool.false_eq_true, ite_false] at hgeval
    simp only [LeavesOK, hp', Bool.false_eq_true, ite_false] at hok
    have hqb : QOK M qcallOK (env.bind ev 0) qb := by
      have := hq.2 0 (by rw [Env.eval_sub, hgeval]; simp)
      simpa using this
    have hfb : FanOK M (wireOf N dc lw k) fcallOK (env.bind ev 0) qb := by
      have := hfan.2 0 (by rw [Env.eval_sub, hgeval]; simp)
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
      (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx')) hok hqb hfb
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
    have hv : vevalBody (vLeafL N dc lw) vcall vctx (.ite p a b) =
        vevalBody (vLeafL N dc lw) vcall vctx b := by
      funext s; simp only [vevalBody, hp']; rfl
    refine ⟨Kb, simKR_congr ⟨hKb.1, fun s t hr ↦ ?_⟩ hv hqrun⟩
    obtain ⟨pre, hpre, hslots⟩ := lays_recs hb
    obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks hb
    have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) env (env.bind ev 0) :=
      hag.mono (fun x hx ↦ recs_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) env (env.bind ev 0) :=
      hag.mono (fun x hx ↦ ports_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have hrec : (env.bind ev 0).recAt Γ₁.cur.records = env.recAt Γ₁.cur.records :=
      hag.recAt (fun x hx ↦ records_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩)
        hx)
    have hlg : (env.bind ev 0).eval Γ₁.cur.logical = env.eval Γ₁.cur.logical :=
      hag.eval (fun x hx ↦ logical_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩)
        hx)
    have henter : env.recAt Γ.cur.records ≤ (env.bind ev 0).recAt Γ₁.cur.records := by
      rw [hrec]; exact lays_recAt env ha
    have hlenter : env.eval Γ.cur.logical ≤ (env.bind ev 0).eval Γ₁.cur.logical := by
      rw [hlg]; exact lays_logical env ha
    obtain ⟨S', hS', hsim⟩ := hKb.2 s t
      (rel_move E (Γ := Γ) (Γ' := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) rfl rfl rfl hagr
      hagp henter hlenter hr)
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
    (iha : Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ₁ a qa) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ₁ (.ite p a b) qa := by
  intro vctx env hA hvis hglob hbind hok hq hfan hF hC
  have hpv := hp vctx.scope vctx.aenv
  simp only [LeavesOK, hpv, ite_true] at hok
  obtain ⟨K, hK⟩ := iha vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_left hx) hglob
    (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx')) hok hq hfan hF hC
  refine ⟨K, simKR_congr hK ?_ rfl⟩
  funext s; simp only [vevalBody, hpv, ite_true]

theorem simulates_iteFalse {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qb : Prog}
    (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = false)
    (ihb : Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ₁ b qb) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ₁ (.ite p a b) qb := by
  intro vctx env hA hvis hglob hbind hok hq hfan hF hC
  have hpv := hp vctx.scope vctx.aenv
  simp only [LeavesOK, hpv, Bool.false_eq_true, ite_false] at hok
  obtain ⟨K, hK⟩ := ihb vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_right hx) hglob
    (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx')) hok hq hfan hF hC
  refine ⟨K, simKR_congr hK ?_ rfl⟩
  funext s; simp only [vevalBody, hpv]; rfl

/-! ## §6. Loops -/

/-- The loop invariant before trip `j`: the bindings from before the loop, with the body's
slots barred, at the cursors `j` pitches past the loop's (a trip's preparations lie below the
next trip's cursor). -/
abbrev LoopInv (env : Env) (Γ : LState) (b : VProg) (W : Cursors) (j : Nat) :
    SState lw → TState width → Prop :=
  Rel E env ⟨Γ.cur.shift (.lit j) W, (written sums b).map .barrier ++ Γ.recs,
    (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩

/-- What a trip that ends in relation with `stop` leaves: the bindings it added. -/
theorem lastHolds_of_rel {env' : Env} {start stop : LState} {pre : List Entry} {c : Nat}
    (hpre : stop.recs = pre ++ start.recs) (hc : env'.recAt stop.cur.records ≤ c)
    {s : SState lw} {t : TState width} (hr : Rel E env' stop s t) :
    LastHolds env' (tripAdds start stop) c s t := by
  rw [tripAdds_eq hpre]
  have hh := hr.holds
  have hf := hr.fresh
  rw [hpre] at hh hf
  exact ⟨holds_prefix env' _ _ start.recs pre _ hh,
    fresh_mono env' hc _ (fresh_prefix env' _ start.recs pre hf)⟩

theorem loopInv_enter {env : Env} {Γ : LState} {b : VProg} (W : Cursors) {s : SState lw}
    {t : TState width} (hr : Rel E env Γ s t) : LoopInv (sums := sums) E env Γ b W 0 s t :=
  rel_exit E (Γ.cur.shift (.lit 0) W) Γ.blk (Γ₁ := Γ) (pre := []) rfl (by simp [CoveredBy])
    EnvAgreeOn.rfl' hr.fresh (by rw [shift_lit_records]; omega) (ppre := []) rfl
    (by simp [PCoveredBy]) EnvAgreeOn.rfl' (by rw [shift_lit_logical]; omega) rfl hr

theorem loopInv_exit {env : Env} {Γ : LState} {b : VProg} (n : IdxExpr) (W : Cursors)
    (blk j : Nat) (hn : env.eval n = j) {s : SState lw} {t : TState width}
    (hr : LoopInv (sums := sums) E env Γ b W j s t) : Rel E env (Γ.afterLoop sums b n W blk) s t :=
  rel_move E (Γ := ⟨Γ.cur.shift (.lit j) W, (written sums b).map .barrier ++ Γ.recs,
      (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩)
    (Γ' := Γ.afterLoop sums b n W blk) rfl rfl rfl EnvAgreeOn.rfl' EnvAgreeOn.rfl'
    (by rw [shift_lit_records]; simp only [LState.afterLoop, shift_records, Env.recAt, hn]; omega)
    (by rw [shift_lit_logical]; simp only [LState.afterLoop, shift_logical, hn]; omega) hr

/-- One trip takes the invariant before trip `j` to the one before trip `j + 1`, when the body
starts `j` pitches past the loop's cursors, in an environment agreeing with the loop's on the
loop state's and the pitch's names, and ends within one pitch. -/
theorem simKR_trip {env env' : Env} {Γ Γb : LState} {b : VProg} {qb : Prog} (off : IdxExpr)
    (W : Cursors) (j : Nat) (hbody : Lays fams πm ck sums C F (Γ.trip sums b off W) b qb Γb)
    (hag : EnvAgreeOn Γ.freeVars env env') (hagW : EnvAgreeOn W.freeVars env env')
    (hoff : env'.eval off = j)
    (hpitch : Cursors.Within env' (Γ.trip sums b off W).cur Γb.cur W)
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (h : SimK E env' (Γ.trip sums b off W) Γb f g K) :
    SimKR (LoopInv (sums := sums) E env Γ b W j)
      (fun s t ↦ LoopInv (sums := sums) E env Γ b W (j + 1) s t ∧
        LastHolds env' (tripAdds (Γ.trip sums b off W) Γb)
          (env.recAt (Γ.cur.shift (.lit (j + 1)) W).records) s t) f g K := by
  have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) env env' :=
    hag.mono (fun x hx ↦ recs_mem_freeVars hx)
  have hagr' : EnvAgreeOn (((written sums b).map Entry.barrier ++ Γ.recs).flatMap Entry.freeVars)
      env env' := by
    rw [barriers_freeVars]; exact hagr
  have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) env env' :=
    hag.mono (fun x hx ↦ ports_mem_freeVars hx)
  have hagp' : EnvAgreeOn (((pwritten sums b).map PEntry.barrier ++ Γ.ports).flatMap
    PEntry.freeVars) env env' := by
    rw [pbarriers_freeVars]; exact hagp
  have hrec : env'.recAt Γ.cur.records = env.recAt Γ.cur.records :=
    hag.recAt (fun x hx ↦ records_mem_freeVars hx)
  have hlog : env'.eval Γ.cur.logical = env.eval Γ.cur.logical :=
    hag.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hWr : env'.eval W.records = env.eval W.records :=
    hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl : env'.eval W.logical = env.eval W.logical :=
    hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have htrip_rec : env'.recAt (Γ.trip sums b off W).cur.records =
      env.recAt (Γ.cur.shift (.lit j) W).records := by
    rw [shift_lit_records, ← hrec, ← hoff, ← hWr]
    simp only [LState.trip, Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul]
    omega
  have htrip_log : env'.eval (Γ.trip sums b off W).cur.logical =
      env.eval (Γ.cur.shift (.lit j) W).logical := by
    rw [shift_lit_logical, ← hlog, ← hoff, ← hWl]
    simp only [LState.trip, Cursors.shift, Env.eval_add, Env.eval_mul]
  refine ⟨h.1, fun s t hr ↦ ?_⟩
  obtain ⟨S', hS', hsim⟩ := h.2 s t (rel_move E
    (Γ := ⟨Γ.cur.shift (.lit j) W, (written sums b).map .barrier ++ Γ.recs,
      (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩) (Γ' := Γ.trip sums b off W)
      rfl rfl rfl
    hagr' hagp'
    (le_of_eq htrip_rec.symm) (le_of_eq htrip_log.symm) hr)
  obtain ⟨pre, hpre, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_ports hbody
  have hnext : env'.recAt Γb.cur.records ≤ env.recAt (Γ.cur.shift (.lit (j + 1)) W).records := by
    have h1 := hpitch.2.2.2
    have h2 := htrip_rec
    rw [shift_lit_records] at h2
    rw [shift_lit_records]
    simp only [Env.recAt] at h2 ⊢
    rw [hWr] at h1
    have : (j + 1) * env.eval W.records = j * env.eval W.records + env.eval W.records := by ring
    omega
  refine ⟨S', hS', simR_mono (fun s' t' hr' ↦ ⟨?_, lastHolds_of_rel E hpre hnext hr'⟩) hsim⟩
  have hend : env'.eval Γb.cur.logical ≤ env.eval (Γ.cur.shift (.lit (j + 1)) W).logical := by
    have := hpitch.2.2.1
    rw [htrip_log, hWl, shift_lit_logical] at this
    rw [shift_lit_logical]
    have : (j + 1) * env.eval W.logical = j * env.eval W.logical + env.eval W.logical := by ring
    omega
  exact rel_exit E (Γ.cur.shift (.lit (j + 1)) W) Γ.blk
    (pre := pre ++ (written sums b).map .barrier)
    (by rw [hpre, List.append_assoc]; rfl) (hslots.append (coveredBy_barriers (written sums b)))
    hagr.symm (fresh_append _ _ _ _ hr.fresh)
    (by rw [shift_lit_records, shift_lit_records]
        have : (j + 1) * env.eval W.records = j * env.eval W.records + env.eval W.records := by ring
        omega)
    (ppre := ppre ++ (pwritten sums b).map .barrier) (by rw [hppre, List.append_assoc]; rfl)
    (hpslots.append (pcoveredBy_barriers (pwritten sums b))) hagp.symm hend (lays_mirror hbody) hr'

/-! ## §6b. Loop exports -/

/-- Prepending entries that each hold outright, and are fresh, keeps the relation. -/
theorem rel_prepend {env : Env} {cur : Cursors} {recs X : List Entry} {ports : List PEntry}
    {blk : Nat} {mir : List FormalRV.QParamPPM.CReg} {s : SState lw} {t : TState width}
    (hr : Rel E env ⟨cur, recs, ports, blk, mir⟩ s t)
    (hX : ∀ e ∈ X, e.Asserts env s.records t.records (fun _ _ ↦ False))
    (hfX : Fresh env (env.recAt cur.records) X) :
    Rel E env ⟨cur, X ++ recs, ports, blk, mir⟩ s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  refine ⟨⟨ω, R, ⟨hP.lfam, hP.data, hP.holds, hP.below⟩, hq, hs⟩, hr.seam, ?_,
    fresh_append_intro env _ recs X hfX hr.fresh, hr.mirror⟩
  exact holds_append_intro env _ _ recs X _ (holds_of_asserts env _ _ X _ hX)
    (holds_weaken env _ _ recs _ _ (fun _ _ h ↦ h.elim) hr.holds)

/-- Inserting bindings that hold outright and are fresh below the newest ones keeps the
relation. -/
theorem rel_insert {env : Env} {cur : Cursors} {X L recs : List Entry} {ports : List PEntry}
    {blk : Nat} {mir : List FormalRV.QParamPPM.CReg} {s : SState lw} {t : TState width}
    (hr : Rel E env ⟨cur, X ++ recs, ports, blk, mir⟩ s t)
    (hL : Holds env s.records t.records (fun _ _ ↦ False) L)
    (hfL : Fresh env (env.recAt cur.records) L) :
    Rel E env ⟨cur, X ++ (L ++ recs), ports, blk, mir⟩ s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  refine ⟨⟨ω, R, ⟨hP.lfam, hP.data, hP.holds, hP.below⟩, hq, hs⟩, hr.seam,
    holds_insert env _ _ L recs X _ hr.holds hL, ?_, hr.mirror⟩
  have hf := hr.fresh
  exact fresh_append_intro env _ _ X (fresh_prefix env _ recs X hf)
    (fresh_append_intro env _ recs L hfL (fresh_append env _ recs X hf))

/-- The loop invariant with exports before trip `j` of a loop over `v` whose low end is `l`:
read with `v` bound to `l + j`, so that the families cover exactly the trips before. -/
abbrev LoopInvX (env : Env) (Γ : LState) (b : VProg) (W : Cursors) (v : String)
    (lo : IdxExpr) (ex : List Export) (l j : Nat) : SState lw → TState width → Prop :=
  Rel E (env.bind v (l + j)) ⟨Γ.cur.shift (.lit j) W,
    famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs),
    (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩

/-- The invariant with exports before trip `j`, with the bindings `pre` of trip `j - 1`, read
with `v` at that trip. -/
abbrev LoopInvL (env : Env) (Γ : LState) (b : VProg) (W : Cursors) (v : String)
    (lo : IdxExpr) (ex : List Export) (pre : List Entry) (l j : Nat) :
    SState lw → TState width → Prop :=
  fun s t ↦ LoopInvX (sums := sums) E env Γ b W v lo ex l j s t ∧
    (0 < j → LastHolds (env.bind v (l + (j - 1))) pre
      ((env.bind v (l + j)).recAt (Γ.cur.shift (.lit j) W).records) s t)

/-- One trip takes the invariant with exports before trip `j` to the one before trip `j + 1`. -/
theorem simKR_tripX {env : Env} {Γ Γb : LState} {b : VProg} {qb : Prog} {v : String}
    {lo : IdxExpr} {ex : List Export} (W : Cursors) (l j : Nat)
    (hbody : Lays fams πm ck sums C F (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v))
    b qb Γb)
    (hex : ∀ e ∈ ex, exportOK sums b v (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb
    e = true) (hexn : (ex.map (·.site.reg)).Nodup) (hvΓ : v ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hvlo : v ∉ lo.freeVars []) (hl : env.eval lo = l)
    (hpitch : Cursors.Within (env.bind v (l + j)) (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur W)
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))}
    (h : SimK E (env.bind v (l + j)) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb
    f g K) : SimKR (LoopInvX (sums := sums) E env Γ b W v lo ex l j)
      (fun s t ↦ LoopInvX (sums := sums) E env Γ b W v lo ex l (j + 1) s t ∧
        LastHolds (env.bind v (l + j))
        (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb)
          ((env.bind v (l + (j + 1))).recAt (Γ.cur.shift (.lit (j + 1)) W).records) s t) f g K := by
  have hag1 : EnvAgreeOn Γ.freeVars env (env.bind v (l + j)) := envAgreeOn_bind env hvΓ _
  have hag2 : EnvAgreeOn Γ.freeVars env (env.bind v (l + (j + 1))) := envAgreeOn_bind env hvΓ _
  have hagW1 : EnvAgreeOn W.freeVars env (env.bind v (l + j)) := envAgreeOn_bind env hvW _
  have hagW2 : EnvAgreeOn W.freeVars env (env.bind v (l + (j + 1))) := envAgreeOn_bind env hvW _
  have hag : EnvAgreeOn Γ.freeVars (env.bind v (l + j)) (env.bind v (l + (j + 1))) :=
    hag1.symm.trans hag2
  have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) (env.bind v (l + j))
      (env.bind v (l + (j + 1))) := hag.mono (fun x hx ↦ recs_mem_freeVars hx)
  have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) (env.bind v (l + j))
      (env.bind v (l + (j + 1))) := hag.mono (fun x hx ↦ ports_mem_freeVars hx)
  have hc1 : (env.bind v (l + j)).eval Γ.cur.records = env.eval Γ.cur.records :=
    hag1.eval (fun x hx ↦ records_mem_freeVars hx)
  have hc2 : (env.bind v (l + (j + 1))).eval Γ.cur.records = env.eval Γ.cur.records :=
    hag2.eval (fun x hx ↦ records_mem_freeVars hx)
  have hlog1 : (env.bind v (l + j)).eval Γ.cur.logical = env.eval Γ.cur.logical :=
    hag1.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hlog2 : (env.bind v (l + (j + 1))).eval Γ.cur.logical = env.eval Γ.cur.logical :=
    hag2.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hWr1 : (env.bind v (l + j)).eval W.records = env.eval W.records :=
    hagW1.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWr2 : (env.bind v (l + (j + 1))).eval W.records = env.eval W.records :=
    hagW2.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl1 : (env.bind v (l + j)).eval W.logical = env.eval W.logical :=
    hagW1.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl2 : (env.bind v (l + (j + 1))).eval W.logical = env.eval W.logical :=
    hagW2.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hoff : (env.bind v (l + j)).eval (.sub (.var v) lo) = j := by
    rw [Env.eval_sub, Env.eval_bind_self, (envAgreeOn_bind env hvlo _).eval (fun _ h ↦ h), hl]
    omega
  have hfr1 : (env.bind v (l + j)).frame = env.frame := rfl
  have hfr2 : (env.bind v (l + (j + 1))).frame = env.frame := rfl
  have htrip_rec : (env.bind v (l + j)).recAt
      (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)).cur.records =
      (env.bind v (l + j)).recAt (Γ.cur.shift (.lit j) W).records := by
    simp only [LState.tripX, LState.trip, Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul,
      Env.eval_lit, hoff]
  have htrip_log : (env.bind v (l + j)).eval
      (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)).cur.logical =
      (env.bind v (l + j)).eval (Γ.cur.shift (.lit j) W).logical := by
    simp only [LState.tripX, LState.trip, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit,
      hoff]
  have hpr := hpitch.2.2.2
  have hpl := hpitch.2.2.1
  simp only [LState.trip, Cursors.shift, Env.eval_add, Env.eval_mul, hoff, hc1, hWr1, hlog1,
    hWl1] at hpr hpl
  refine ⟨h.1, fun s t hr ↦ ?_⟩
  obtain ⟨S', hS', hsim⟩ := h.2 s t (rel_move E
    (Γ := ⟨Γ.cur.shift (.lit j) W, famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs),
      (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩)
    (Γ' := Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) rfl rfl rfl EnvAgreeOn.rfl'
    EnvAgreeOn.rfl' (le_of_eq htrip_rec.symm) (le_of_eq htrip_log.symm) hr)
  obtain ⟨pre, hpre, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_ports hbody
  have hnext_rec : (env.bind v (l + j)).recAt Γb.cur.records ≤
      (env.bind v (l + (j + 1))).recAt (Γ.cur.shift (.lit (j + 1)) W).records := by
    simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hfr1, hfr2, hc2,
      hWr2]
    have : (j + 1) * env.eval W.records = j * env.eval W.records + env.eval W.records := by ring
    omega
  refine ⟨S', hS', simR_mono (fun s' t' hr' ↦ ⟨?_, lastHolds_of_rel E hpre hnext_rec hr'⟩) hsim⟩
  have hend : (env.bind v (l + j)).eval Γb.cur.logical ≤
      (env.bind v (l + (j + 1))).eval (Γ.cur.shift (.lit (j + 1)) W).logical := by
    simp only [Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hlog2, hWl2]
    have : (j + 1) * env.eval W.logical = j * env.eval W.logical + env.eval W.logical := by ring
    omega
  have hfr : Fresh (env.bind v (l + j))
      ((env.bind v (l + j)).recAt (Γ.cur.shift (.lit j) W).records) Γ.recs :=
    fresh_append _ _ _ _ (fresh_append _ _ _ _ hr.fresh)
  have hbase := rel_exit E (Γ.cur.shift (.lit (j + 1)) W) Γ.blk
    (pre := pre ++ famTrip ex lo v ++ (written sums b).map .barrier) (recs := Γ.recs)
    (by rw [hpre]; simp only [LState.tripX, LState.trip, List.append_assoc])
    ((hslots.append (coveredBy_exports lo (.var v) hex)).append
      (coveredBy_barriers (written sums b)))
    hagr (fresh_congr _ _ hagr hfr)
    (by
      simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hfr1, hfr2,
        hc1, hc2, hWr1, hWr2]
      have : (j + 1) * env.eval W.records = j * env.eval W.records + env.eval W.records := by ring
      omega)
    (ppre := ppre ++ (pwritten sums b).map .barrier) (by rw [hppre, List.append_assoc]; rfl)
    (hpslots.append (pcoveredBy_barriers (pwritten sums b))) hagp hend (lays_mirror hbody) hr'
  refine rel_prepend E hbase (fun fe hfe ↦ ?_) (fresh_of_each _ _ _ (fun fe hfe ↦ ?_))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨exA, exB, hsplit⟩ := List.append_of_mem he
    exact export_fold hsplit hexn (exportOK_facts (hex e he)) rfl hpre hvlo hl hr'.holds
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨exA, exB, hsplit⟩ := List.append_of_mem he
    exact export_fold_fresh hsplit (exportOK_facts (hex e he)) rfl hpre hvlo hl hr'.fresh
      hnext_rec

/-- Entering a loop with exports: no trip is done, so every family is empty. -/
theorem loopInvX_enter {env : Env} {Γ : LState} {b : VProg} (W : Cursors) {v : String}
    {lo : IdxExpr} (ex : List Export) {l : Nat} (hl : env.eval lo = l) (hvΓ : v ∉ Γ.freeVars)
    (hvW : v ∉ W.freeVars) (hvlo : v ∉ lo.freeVars []) {s : SState lw} {t : TState width}
    (hr : Rel E env Γ s t) : LoopInvX (sums := sums) E env Γ b W v lo ex l 0 s t := by
  have h0 := loopInv_enter E (sums := sums) (b := b) W hr
  have hag : EnvAgreeOn Γ.freeVars env (env.bind v (l + 0)) := envAgreeOn_bind env hvΓ _
  have hagW : EnvAgreeOn W.freeVars env (env.bind v (l + 0)) := envAgreeOn_bind env hvW _
  have hc : (env.bind v (l + 0)).recAt Γ.cur.records = env.recAt Γ.cur.records :=
    hag.recAt (fun x hx ↦ records_mem_freeVars hx)
  have hlg : (env.bind v (l + 0)).eval Γ.cur.logical = env.eval Γ.cur.logical :=
    hag.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hmove : Rel E (env.bind v (l + 0)) ⟨Γ.cur.shift (.lit 0) W,
      (written sums b).map .barrier ++ Γ.recs, (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk,
      Γ.mirror⟩ s t :=
    rel_move E rfl rfl rfl
      (by rw [barriers_freeVars]; exact hag.mono (fun x hx ↦ recs_mem_freeVars hx))
      (by rw [pbarriers_freeVars]; exact hag.mono (fun x hx ↦ ports_mem_freeVars hx))
      (by rw [shift_lit_records, shift_lit_records, hc]; omega)
      (by rw [shift_lit_logical, shift_lit_logical, hlg]; omega) h0
  have hlo : (env.bind v (l + 0)).eval lo = l := by
    rw [(envAgreeOn_bind env hvlo _).eval (fun _ h ↦ h)]; exact hl
  refine rel_prepend E hmove (fun fe hfe ↦ ?_) (fresh_of_each _ _ _ (fun fe hfe ↦ ?_))
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hfe
    simp only [Export.entry, Entry.Asserts]
    intro n hn1 hn2 _
    rw [hlo] at hn1
    rw [Env.eval_bind_self] at hn2
    omega
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hfe
    simp only [Export.entry, Fresh, and_true]
    intro n hn1 hn2
    rw [hlo] at hn1
    rw [Env.eval_bind_self] at hn2
    omega

/-- Leaving a loop with exports after its `n` trips: each family covers `[lo, hi)`. -/
theorem loopInvX_exit {env : Env} {Γ : LState} {b : VProg} {v : String} {lo hi : IdxExpr}
    {ex : List Export} {start stop : LState} (W : Cursors) (blk l n : Nat) (hl : env.eval lo = l)
    (hn : env.eval hi - l = n) (hex : ∀ e ∈ ex, exportOK sums b v start stop e = true)
    (hexn : (ex.map (·.site.reg)).Nodup) (hvΓ : v ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hvlo : v ∉ lo.freeVars []) {s : SState lw} {t : TState width}
    (hr : LoopInvX (sums := sums) E env Γ b W v lo ex l n s t) :
    Rel E env (Γ.afterLoopX sums b (.sub hi lo) W blk (ex.map (·.entry lo hi))) s t := by
  have hag : EnvAgreeOn Γ.freeVars (env.bind v (l + n)) env :=
    (envAgreeOn_bind env hvΓ _).symm
  have hagW : EnvAgreeOn W.freeVars (env.bind v (l + n)) env := (envAgreeOn_bind env hvW _).symm
  have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) (env.bind v (l + n)) env :=
    hag.mono (fun x hx ↦ recs_mem_freeVars hx)
  have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) (env.bind v (l + n)) env :=
    hag.mono (fun x hx ↦ ports_mem_freeVars hx)
  have hc : env.eval Γ.cur.records = (env.bind v (l + n)).eval Γ.cur.records :=
    hag.eval (fun x hx ↦ records_mem_freeVars hx)
  have hlg : env.eval Γ.cur.logical = (env.bind v (l + n)).eval Γ.cur.logical :=
    hag.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hWr : env.eval W.records = (env.bind v (l + n)).eval W.records :=
    hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl : env.eval W.logical = (env.bind v (l + n)).eval W.logical :=
    hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hsub : env.eval (.sub hi lo) = n := by rw [Env.eval_sub, hl]; exact hn
  have hcur : (env.bind v (l + n)).recAt (Γ.cur.shift (.lit n) W).records =
      env.recAt (Γ.cur.shift (.sub hi lo) W).records := by
    simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hsub, hc, hWr]
    rfl
  have hfr : Fresh (env.bind v (l + n))
      ((env.bind v (l + n)).recAt (Γ.cur.shift (.lit n) W).records) Γ.recs :=
    fresh_append _ _ _ _ (fresh_append _ _ _ _ hr.fresh)
  have hbase : Rel E env (Γ.afterLoop sums b (.sub hi lo) W blk) s t :=
    rel_exit E (Γ.cur.shift (.sub hi lo) W) blk
      (Γ₁ := ⟨Γ.cur.shift (.lit n) W, famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs),
        (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩)
      (pre := famTrip ex lo v ++ (written sums b).map .barrier) (recs := Γ.recs)
      (by simp only [List.append_assoc])
      ((coveredBy_exports lo (.var v) hex).append (coveredBy_barriers (written sums b)))
      hagr (fresh_congr _ _ hagr hfr) (le_of_eq hcur)
      (ppre := (pwritten sums b).map .barrier) rfl (pcoveredBy_barriers (pwritten sums b)) hagp
      (by simp only [Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hsub, hlg, hWl]; rfl)
      rfl hr
  have hvj : (env.bind v (l + n)).eval (.var v) = l + n := Env.eval_bind_self _ _ _
  have hlo : (env.bind v (l + n)).eval lo = l := by
    rw [(envAgreeOn_bind env hvlo _).eval (fun _ h ↦ h)]; exact hl
  refine rel_prepend E hbase (fun fe hfe ↦ ?_) (fresh_of_each _ _ _ (fun fe hfe ↦ ?_))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨exA, exB, hsplit⟩ := List.append_of_mem he
    obtain ⟨_, hvs, hvbl, hvbh, _, _, _⟩ := exportOK_facts (hex e he)
    have hrecs : famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs) =
        exA.map (·.entry lo (.var v)) ++ e.entry lo (.var v) ::
          (exB.map (·.entry lo (.var v)) ++ ((written sums b).map .barrier ++ Γ.recs)) := by
      rw [famTrip, hsplit]; simp [List.map_append, List.append_assoc]
    have hh := hr.holds
    simp only at hh
    rw [hrecs] at hh
    have ha := holds_split _ _ _ _ _ _ _ hh
    simp only [Export.entry, Entry.Asserts] at ha ⊢
    intro m hm1 hm2 _
    rw [hl] at hm1
    have := ha m (by rw [hlo]; exact hm1) (by rw [hvj]; omega) (by
      rintro (hF | hh')
      · exact hF
      · exact not_hides_other (reg_not_before hsplit hexn) hh')
    rwa [Env.eval_bind_other env hvs, Env.recAt_bind_other env hvbl,
      Env.recAt_bind_other env hvbh] at this
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨exA, exB, hsplit⟩ := List.append_of_mem he
    obtain ⟨_, hvs, hvbl, hvbh, _, _, _⟩ := exportOK_facts (hex e he)
    have hrecs : famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs) =
        exA.map (·.entry lo (.var v)) ++ e.entry lo (.var v) ::
          (exB.map (·.entry lo (.var v)) ++ ((written sums b).map .barrier ++ Γ.recs)) := by
      rw [famTrip, hsplit]; simp [List.map_append, List.append_assoc]
    have hf := hr.fresh
    simp only at hf
    rw [hrecs] at hf
    have hf1 := fresh_split _ _ _ _ _ hf
    simp only [Export.entry, Fresh, and_true] at hf1 ⊢
    intro m hm1 hm2
    rw [hl] at hm1
    have := hf1 m (by rw [hlo]; exact hm1) (by rw [hvj]; omega)
    rw [Env.recAt_bind_other env hvbh, hcur] at this
    exact this

/-- Leaving a loop after its `n` trips: the families cover `[lo, hi)`, and when the loop ran
at least once the last trip's bindings hold, read at `v = hi - 1`. -/
theorem loopInvL_exit {env : Env} {Γ Γb start : LState} {b : VProg} {v : String}
    {lo hi : IdxExpr} {ex : List Export} (W : Cursors) (blk l n : Nat) (hl : env.eval lo = l)
    (hn : env.eval hi - l = n) (hex : ∀ e ∈ ex, exportOK sums b v start Γb e = true)
    (hexn : (ex.map (·.site.reg)).Nodup) (hvΓ : v ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hvlo : v ∉ lo.freeVars []) (last : Bool) (hlast : last = true → l < env.eval hi)
    {s : SState lw} {t : TState width}
    (hr : LoopInvL (sums := sums) E env Γ b W v lo ex (tripAdds start Γb) l n s t) :
    Rel E env (Γ.afterLoopX sums b (.sub hi lo) W blk
      (ex.map (·.entry lo hi) ++ lastIf last v (.sub hi (.lit 1)) start Γb)) s t := by
  have h0 := loopInvX_exit E W blk l n hl hn hex hexn hvΓ hvW hvlo hr.1
  cases last with
  | false => simpa [lastIf] using h0
  | true =>
    have hpos : 0 < n := by have := hlast rfl; omega
    obtain ⟨hh, hf⟩ := hr.2 hpos
    have ha : env.eval (.sub hi (.lit 1)) = l + (n - 1) := by
      rw [Env.eval_sub, Env.eval_lit]; omega
    have hag : EnvAgreeOn Γ.freeVars (env.bind v (l + n)) env :=
      (envAgreeOn_bind env hvΓ _).symm
    have hagW : EnvAgreeOn W.freeVars (env.bind v (l + n)) env := (envAgreeOn_bind env hvW _).symm
    have hc : env.eval Γ.cur.records = (env.bind v (l + n)).eval Γ.cur.records :=
      hag.eval (fun x hx ↦ records_mem_freeVars hx)
    have hWr : env.eval W.records = (env.bind v (l + n)).eval W.records :=
      hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
    have hsub : env.eval (.sub hi lo) = n := by rw [Env.eval_sub, hl]; exact hn
    have hcur : (env.bind v (l + n)).recAt (Γ.cur.shift (.lit n) W).records =
        env.recAt (Γ.cur.shift (.sub hi lo) W).records := by
      simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hsub, hc, hWr]
      rfl
    have hh' : Holds env s.records t.records (fun _ _ ↦ False)
        (lastOf v (.sub hi (.lit 1)) start Γb) :=
      holds_last env v _ _ _ _ _ (by rw [ha]; exact hh)
    have hf' : Fresh env (env.recAt (Γ.cur.shift (.sub hi lo) W).records)
        (lastOf v (.sub hi (.lit 1)) start Γb) :=
      fresh_last env v _ _ _ (by rw [ha, ← hcur]; exact hf)
    have h1 := rel_insert E h0 hh' hf'
    show Rel E env ⟨_, (ex.map (·.entry lo hi) ++ lastOf v (.sub hi (.lit 1)) start Γb) ++ _,
      _, _, _⟩ s t
    rw [List.append_assoc]
    exact h1

theorem simulates_forRange {Γ Γb : LState} {v : String} {lo hi : IdxExpr} {b : VProg}
    {qb : Prog} {W : Cursors} {ex : List Export} (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true)
    (hhi : srcFree hi = true) (hvΓ : v ∉ Γ.freeVars) (hvlo : v ∉ lo.freeVars [])
    (hvhi : v ∉ hi.freeVars []) (hvW : v ∉ W.freeVars) (hvF : v ∉ factsFV F)
    (hvC : v ∉ C.freeVars [])
    (hbody : Lays fams πm ck sums C (.range v lo hi :: F)
      (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) b qb Γb)
    (hex : ∀ e ∈ ex, exportOK sums b v (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb
    e = true) (hexn : (ex.map (·.site.reg)).Nodup)
    (hpitch : ∀ env : Env, env.eval lo ≤ env.eval (.var v) → env.eval (.var v) < env.eval hi →
      Cursors.Within env (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur W)
    (last : Bool) (hlast : last = true → ∀ env : Env, env.eval lo < env.eval hi)
    (ih : Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound (.range v lo hi :: F)
      (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb b qb) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ
      (Γ.afterLoopX sums b (.sub hi lo) W Γb.blk (ex.map (·.entry lo hi) ++
        lastIf last v (.sub hi (.lit 1)) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v))
        Γb))
      (.forRange v lo hi b) (.forRange v lo hi qb) := by
  intro vctx env hA hvis hglob hbind hok hq hfan hF hC
  set n := vctx.eval hi - vctx.eval lo with hn
  have hlo' : env.eval lo = vctx.eval lo := hA.eval hlo
  have hhi' : env.eval hi = vctx.eval hi := hA.eval hhi
  have htrip : ∀ j, ∃ K, j < n → SimKR
      (LoopInvL (sums := sums) E env Γ b W v lo ex
      (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo) j)
      (LoopInvL (sums := sums) E env Γ b W v lo ex
        (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo)
        (j + 1))
      (vevalBody (vLeafL N dc lw) vcall { vctx with env := (v, vctx.eval lo + j) :: vctx.env } b)
      (runBody M qcall (env.bind v (vctx.eval lo + j)) qb) K := by
    intro j
    by_cases hj : j < n
    · have hqj : QOK M qcallOK (env.bind v (vctx.eval lo + j)) qb := by
        have := hq j (by rw [hhi', hlo']; exact hj)
        rwa [hlo'] at this
      have hfj : FanOK M (wireOf N dc lw k) fcallOK (env.bind v (vctx.eval lo + j)) qb := by
        have := hfan j (by rw [hhi', hlo']; exact hj)
        rwa [hlo'] at this
      have hlo'' : (env.bind v (vctx.eval lo + j)).eval lo = vctx.eval lo :=
        ((envAgreeOn_bind env hvlo _).eval (fun x hx ↦ hx)).trans hlo'
      have hhi'' : (env.bind v (vctx.eval lo + j)).eval hi = vctx.eval hi :=
        ((envAgreeOn_bind env hvhi _).eval (fun x hx ↦ hx)).trans hhi'
      obtain ⟨K, hK⟩ := ih _ _ (agrees_bind_source hA hvd _)
        (visible_bind hvis (hbind v (List.mem_cons_self ..)) _) hglob
        (fun x hx ↦ hbind x (List.mem_cons_of_mem _ hx)) (hok j hj) hqj hfj
        (fun f hf ↦ by
          rcases List.mem_cons.mp hf with rfl | hf
          · show _ ∧ _
            rw [Env.eval_bind_self, hlo'', hhi'']; omega
          · exact factsHold_bind hvF _ hF f hf)
        (by rw [(envAgreeOn_bind env hvC _).eval (fun x hx ↦ hx)]; exact hC)
      have hoff : (env.bind v (vctx.eval lo + j)).eval (.sub (.var v) lo) = j := by
        rw [Env.eval_sub, Env.eval_bind_self, hlo'']; omega
      have hpit := hpitch (env.bind v (vctx.eval lo + j))
        (by rw [Env.eval_bind_self, hlo'']; omega) (by rw [Env.eval_bind_self, hhi'']; omega)
      exact ⟨K, fun _ ↦ simKR_mono
        (simKR_tripX E W (vctx.eval lo) j hbody hex hexn hvΓ hvW hvlo hlo' hpit hK)
        (fun _ _ h ↦ h.1) (fun _ _ h ↦ ⟨h.1, fun _ ↦ by rw [Nat.add_sub_cancel]; exact h.2⟩)⟩
    · exact ⟨Kernel.relabel id, fun h ↦ absurd h hj⟩
  choose K hK using htrip
  refine ⟨chainK K (List.range n), ?_⟩
  have hpairs : List.Forall₂ (fun x y ↦ SimKR
      (LoopInvL (sums := sums) E env Γ b W v lo ex
      (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo) y)
      (LoopInvL (sums := sums) E env Γ b W v lo ex
        (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo)
        (y + 1))
      (vevalBody (vLeafL N dc lw) vcall { vctx with env := (v, vctx.eval lo + x) :: vctx.env } b)
      (runBody M qcall (env.bind v (vctx.eval lo + y)) qb) (K y)) (List.range n)
      (List.range' 0 n) := by
    rw [← List.range_eq_range']
    exact List.forall₂_same.mpr (fun j hj ↦ hK j (List.mem_range.mp hj))
  have hloop := simKR_runRange
    (I := fun j ↦ LoopInvL (sums := sums) E env Γ b W v lo ex
    (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo) j)
    (fun _ _ _ h ↦ h.1.seam)
    (F := fun j ↦ vevalBody (vLeafL N dc lw) vcall
      { vctx with env := (v, vctx.eval lo + j) :: vctx.env } b)
    (G := fun j ↦ runBody M qcall (env.bind v (vctx.eval lo + j)) qb) (K := K) n 0 _ hpairs
  rw [← List.range_eq_range', Nat.zero_add] at hloop
  have hqrun : runBody M qcall env (.forRange v lo hi qb) =
      runIndices (fun j ↦ runBody M qcall (env.bind v (vctx.eval lo + j)) qb) (List.range n) := by
    rw [runBody_forRange, hlo', hhi']
  have hv : vevalBody (vLeafL N dc lw) vcall vctx (.forRange v lo hi b) =
      FormalRV.QParamPPM.Instrument.runIndices (fun j ↦ vevalBody (vLeafL N dc lw) vcall
        { vctx with env := (v, vctx.eval lo + j) :: vctx.env } b) (List.range n) := by
    funext s; rfl
  exact simKR_mono (simKR_congr hloop hv hqrun)
    (fun s t hr ↦ ⟨loopInvX_enter E W ex hlo' hvΓ hvW hvlo hr, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩)
    (fun s t hr ↦ loopInvL_exit E W _ _ n hlo' (by rw [hhi']) hex hexn hvΓ hvW hvlo last
      (fun h ↦ by have := hlast h env; rw [hlo'] at this; exact this) hr)

/-- The descending loop's invariant before trip `j`, with the bindings `pre` of trip `j - 1`,
read in that trip's environment `envj (j - 1)`. -/
abbrev LoopInvD (env : Env) (Γ : LState) (b : VProg) (W : Cursors) (pre : List Entry)
    (envj : Nat → Env) (j : Nat) : SState lw → TState width → Prop :=
  fun s t ↦ LoopInv (sums := sums) E env Γ b W j s t ∧
    (0 < j → LastHolds (envj (j - 1)) pre (env.recAt (Γ.cur.shift (.lit j) W).records) s t)

/-- Leaving a descending loop after its `n` trips: when it ran at least once, the last trip's
bindings hold, read at `v = 0` and counter `hi - 1`. -/
theorem loopInvD_exit {env : Env} {Γ Γb start : LState} {b : VProg} {v kv : String}
    {hi : IdxExpr} (W : Cursors) (blk n : Nat) (hhi : env.eval hi = n) (last : Bool)
    (hlast : last = true → 0 < n) {s : SState lw} {t : TState width}
    (hr : LoopInvD (sums := sums) E env Γ b W (tripAdds start Γb)
      (fun j ↦ (env.bind kv j).bind v (n - 1 - j)) n s t) :
    Rel E env (Γ.afterLoopX sums b hi W blk
      ((lastIf last v (.lit 0) start Γb).map (Entry.last kv (.sub hi (.lit 1))))) s t := by
  have h0 := loopInv_exit E hi W blk n hhi hr.1
  cases last with
  | false => exact h0
  | true =>
    have hpos := hlast rfl
    obtain ⟨hh, hf⟩ := hr.2 hpos
    have hz : n - 1 - (n - 1) = 0 := Nat.sub_self _
    simp only [hz] at hh hf
    have ha : env.eval (.sub hi (.lit 1)) = n - 1 := by rw [Env.eval_sub, Env.eval_lit, hhi]
    have hh1 : Holds (env.bind kv (n - 1)) s.records t.records (fun _ _ ↦ False)
        ((tripAdds start Γb).map (Entry.last v (.lit 0))) :=
      holds_last (env.bind kv (n - 1)) v (.lit 0) _ _ _ _ hh
    have hh2 : Holds env s.records t.records (fun _ _ ↦ False)
        (((tripAdds start Γb).map (Entry.last v (.lit 0))).map
          (Entry.last kv (.sub hi (.lit 1)))) :=
      holds_last env kv _ _ _ _ _ (by rw [ha]; exact hh1)
    have hcur : env.recAt (Γ.cur.shift (.lit n) W).records =
        env.recAt (Γ.cur.shift hi W).records := by
      simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hhi]
    have hf1 : Fresh (env.bind kv (n - 1)) (env.recAt (Γ.cur.shift (.lit n) W).records)
        ((tripAdds start Γb).map (Entry.last v (.lit 0))) :=
      fresh_last (env.bind kv (n - 1)) v (.lit 0) _ _ hf
    have hf2 : Fresh env (env.recAt (Γ.cur.shift hi W).records)
        (((tripAdds start Γb).map (Entry.last v (.lit 0))).map
          (Entry.last kv (.sub hi (.lit 1)))) := by
      rw [← hcur]
      exact fresh_last env kv _ _ _ (by rw [ha]; exact hf1)
    exact rel_insert E (X := []) h0 hh2 hf2

theorem simulates_forDown {Γ Γb : LState} {v kv : String} {hi : IdxExpr} {b : VProg}
    {qb : Prog} {W : Cursors} (hvd : v ≠ rvDatabase) (hk : reserved kv = true)
    (hhi : srcFree hi = true) (hkhi : kv ∉ hi.freeVars []) (hvhi : v ∉ hi.freeVars [])
    (hvk : v ≠ kv) (hvΓ : v ∉ Γ.freeVars) (hkΓ : kv ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hkW : kv ∉ W.freeVars) (hvF : v ∉ factsFV F) (hkF : kv ∉ factsFV F)
    (hvC : v ∉ C.freeVars []) (hkC : kv ∉ C.freeVars [])
    (hbody : Lays fams πm ck sums C (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
      (Γ.trip sums b (.var kv) W) b qb Γb)
    (hpitch : ∀ env : Env, env.eval (.var kv) < env.eval hi →
      env.eval (.var v) + env.eval (.var kv) + 1 = env.eval hi →
      Cursors.Within env (Γ.trip sums b (.var kv) W).cur Γb.cur W)
    (last : Bool) (hlast : last = true → ∀ env : Env, 0 < env.eval hi)
    (ih : Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound
      (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F) (Γ.trip sums b (.var kv) W) Γb b qb) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ
      (Γ.afterLoopX sums b hi W Γb.blk
        ((lastIf last v (.lit 0) (Γ.trip sums b (.var kv) W) Γb).map
          (Entry.last kv (.sub hi (.lit 1))))) (.forDown v hi b)
      (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb)) := by
  intro vctx env hA hvis hglob hbind hok hq hfan hF hC
  set n := vctx.eval hi with hn
  have hhi' : env.eval hi = n := hA.eval hhi
  -- trip `j` binds the counter to `j` and the source binder to `n - 1 - j`
  let envj : Nat → Env := fun j ↦ (env.bind kv j).bind v (n - 1 - j)
  have hagj : ∀ j, EnvAgreeOn Γ.freeVars env (envj j) := fun j ↦
    (envAgreeOn_bind env hkΓ j).trans (envAgreeOn_bind _ hvΓ _)
  have hagWj : ∀ j, EnvAgreeOn W.freeVars env (envj j) := fun j ↦
    (envAgreeOn_bind env hkW j).trans (envAgreeOn_bind _ hvW _)
  have hhij : ∀ j, (env.bind kv j).eval hi = n := fun j ↦
    ((envAgreeOn_bind env hkhi j).eval (fun x hx ↦ hx)).trans hhi'
  have hhijj : ∀ j, (envj j).eval hi = n := fun j ↦
    ((envAgreeOn_bind (env.bind kv j) hvhi _).eval (fun x hx ↦ hx)).trans (hhij j)
  have hkv : ∀ j, (envj j).eval (.var kv) = j := by
    intro j
    have hne : v ≠ kv := hvk
    show ScalarEnv.get ((envj j).vars ++ (envj j).globals) kv = j
    simp only [envj]
    rw [Env.bind_scope, Core.Symbolic.ScalarEnv.get_cons, ite_eq_right hne]
    exact Env.eval_bind_self env kv j
  -- the trips' model obligations
  have hqj : ∀ j, j < n → QOK M qcallOK (envj j) qb := by
    intro j hj
    have h1 := hq j (by rw [hhi', Env.eval_lit]; omega)
    simp only [Env.eval_lit, Nat.zero_add] at h1
    have h2 := h1 0 (by
      rw [Env.eval_add, Env.eval_lit]; omega)
    simpa [envj, Env.eval_sub, Env.eval_lit, hhij, Env.eval_bind_self] using h2
  have hfj : ∀ j, j < n → FanOK M (wireOf N dc lw k) fcallOK (envj j) qb := by
    intro j hj
    have h1 := hfan j (by rw [hhi', Env.eval_lit]; omega)
    simp only [Env.eval_lit, Nat.zero_add] at h1
    have h2 := h1 0 (by
      rw [Env.eval_add, Env.eval_lit]; omega)
    simpa [envj, Env.eval_sub, Env.eval_lit, hhij, Env.eval_bind_self] using h2
  have htrip : ∀ j, ∃ K, j < n →
    SimKR (LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj j)
      (LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj (j + 1))
      (vevalBody (vLeafL N dc lw) vcall { vctx with env := (v, n - 1 - j) :: vctx.env } b)
      (runBody M qcall (envj j) qb) K := by
    intro j
    by_cases hj : j < n
    · have hvj : (envj j).eval (.var v) = n - 1 - j := Env.eval_bind_self _ v _
      obtain ⟨K, hK⟩ := ih _ (envj j)
        (agrees_bind_source (agrees_bind_reserved hA hk j) hvd _)
        (visible_bind hvis (hbind v (List.mem_cons_self ..)) _) hglob
        (fun x hx ↦ hbind x (List.mem_cons_of_mem _ hx)) (hok _ (by omega)) (hqj j hj) (hfj j hj)
        (fun f hf ↦ by
          rcases List.mem_cons.mp hf with rfl | hf
          · show _ ∧ _
            rw [hkv, hhijj, Env.eval_lit]; omega
          rcases List.mem_cons.mp hf with rfl | hf
          · show _ ∧ _
            rw [hvj, hhijj, Env.eval_lit]; omega
          · exact factsHold_bind hvF _ (factsHold_bind hkF j hF) f hf)
        (by
          rw [(envAgreeOn_bind (env.bind kv j) hvC _).eval (fun x hx ↦ hx),
            (envAgreeOn_bind env hkC j).eval (fun x hx ↦ hx)]
          exact hC)
      have hpit := hpitch (envj j) (by rw [hkv, hhijj]; exact hj)
        (by rw [hkv, hhijj, Env.eval_bind_self]; omega)
      exact ⟨K, fun _ ↦ simKR_mono (simKR_trip E _ W j hbody (hagj j) (hagWj j) (hkv j) hpit hK)
        (fun _ _ h ↦ h.1) (fun _ _ h ↦ ⟨h.1, fun _ ↦ by rw [Nat.add_sub_cancel]; exact h.2⟩)⟩
    · exact ⟨Kernel.relabel id, fun h ↦ absurd h hj⟩
  choose K hK using htrip
  refine ⟨chainK K (List.range n), ?_⟩
  have hpairs : List.Forall₂
    (fun x y ↦ SimKR (LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb)
    envj y)
      (LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj (y + 1))
      (vevalBody (vLeafL N dc lw) vcall { vctx with env := (v, x) :: vctx.env } b)
      (runBody M qcall (envj y) qb) (K y)) (List.range n).reverse (List.range' 0 n) := by
    rw [← List.range_eq_range', range_reverse, List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr (fun j hj ↦ hK j (List.mem_range.mp hj))
  have hloop := simKR_runRange
    (I := fun j ↦ LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj
    j) (fun _ _ _ h ↦ h.1.seam)
    (F := fun x ↦ vevalBody (vLeafL N dc lw) vcall { vctx with env := (v, x) :: vctx.env } b)
    (G := fun j ↦ runBody M qcall (envj j) qb) (K := K) n 0 _ hpairs
  rw [← List.range_eq_range', Nat.zero_add] at hloop
  -- the inner one-trip loop binds the source binder
  have hinner : ∀ j, runBody M qcall (env.bind kv j)
      (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb) = runBody M qcall (envj j) qb := by
    intro j
    rw [runBody_forRange_one M _ qcall v _ _ qb (by rw [Env.eval_add, Env.eval_lit]; omega)]
    simp only [envj, Env.eval_sub, Env.eval_lit, hhij, Env.eval_bind_self]
  have hqrun : runBody M qcall env (.forRange kv (.lit 0) hi (.forRange v
      (.sub (.sub hi (.lit 1)) (.var kv)) (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb)) =
        runIndices (fun j ↦ runBody M qcall (envj j) qb) (List.range n) := by
    rw [runBody_forRange, hhi', Env.eval_lit, Nat.sub_zero]
    simp only [Nat.zero_add, hinner]
  have hv : vevalBody (vLeafL N dc lw) vcall vctx (.forDown v hi b) =
      FormalRV.QParamPPM.Instrument.runIndices (fun x ↦ vevalBody (vLeafL N dc lw) vcall
        { vctx with env := (v, x) :: vctx.env } b) (List.range n).reverse := by
    funext s; rfl
  exact simKR_mono (simKR_congr hloop hv hqrun)
    (fun s t hr ↦ ⟨loopInv_enter E W hr, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩)
    (fun s t hr ↦ loopInvD_exit E W _ n hhi' last
      (fun h ↦ by have := hlast h env; rw [hhi'] at this; exact this) hr)

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean request
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_frame
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_rotate
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_condFrame
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_guard
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_measure
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_measureStore
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_readout
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_readoutStore
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_prepare
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simulates_ite
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simulates_forRange
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simulates_forDown
