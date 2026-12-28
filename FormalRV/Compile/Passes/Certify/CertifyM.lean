import FormalRV.Compile.Passes.Certify.Certify
import FormalRV.Compile.Passes.Validate.ValidateM
import FormalRV.Compile.Passes.EndToEnd.EndToEndMulti
import FormalRV.Compile.Passes.EndToEnd.EndToEndMultiPad

/-!
# Whole programs on certified code blocks over a family table, certified by computation

The multi-family form of `FormalRV/Compile/Passes/Certify/Certify.lean` (up to its final theorems):
the same lemmas over a family table.

`LayoutM.compile_sound_program` leaves three obligations at a parameter point, and this module
decides them: the source operands (`leavesB`, `callB`, `operandsB`, with calls only for the gadgets
that have a summary, `CallOKs`), the layout's point check (`Select.famsB`), and the model
obligations of the printed program (`qokB` with `codeLogicalB`, the test for the stabilizer model of
a family table).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL
  PLayout PFam FusedGate Trio phiF phiO phiL toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.Passes.QecSemantics (FanOK FCallOK)
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.QParamQEC.Syntax (Formal Prog)
open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.Compile.AddressedPauliMatrix (Placement interpret quantumCheck observable)

/-! ## §1. The source obligations, decided -/

section Decide

variable (N : PLayout) (dc lw : Nat)

/-- `LeavesOK`, decided, given a decision for calls. -/
def leavesB (callB : VContext → String → List IdxExpr → IdxExpr → Bool) (vctx : VContext) :
    VProg → Bool
  | .leaf (.measure ops _) | .leaf (.frame ops) | .leaf (.condFrame _ ops) =>
      (vWordsL N dc lw vctx ops).isSome
  | .leaf (.rotate _ ops _ _ _ _ _ _) => (vWordsL N dc lw vctx ops).isSome
  | .leaf (.prepare sp slot) => decide (dc + vctx.eval slot + arity sp ≤ lw)
  | .leaf (.readout e kind _) => (vWordsL N dc lw vctx [.port e kind]).isSome
  | .leaf (.fused _ c t a₀ a₁ a₂ _ _ _ _ _ _) =>
      (match vWordsL N dc lw vctx [.data c, .data t] with
       | some [wc, wt] => wc.2 != wt.2
       | _ => false) &&
        decide (dc + vctx.eval a₀ + 1 ≤ lw ∧ dc + vctx.eval a₁ + 1 ≤ lw ∧
        dc + vctx.eval a₂ + 1 ≤ lw)
  | .leaf (.fusedH c t h₁ p h₂) =>
      (match vWordsL N dc lw vctx [.data c, .data t] with
       | some [wc, wt] => wc.2 != wt.2
       | _ => false) &&
        (h₁.ports ++ p.ports ++ h₂.ports).all fun a ↦ decide (dc + vctx.eval a + 1 ≤ lw)
  | .leaf (.hadamard q _ h) =>
      (vWordsL N dc lw vctx [.data q]).isSome &&
        h.ports.all fun a ↦ decide (dc + vctx.eval a + 1 ≤ lw)
  | .leaf (.fusedPair c t u p a₃ _ _) =>
      (match vWordsL N dc lw vctx [.data c, .data t, .data u] with
       | some [wc, wt, wu] => wc.2 != wt.2 && wc.2 != wu.2 && wt.2 != wu.2
       | _ => false) &&
        (p.ports ++ [a₃]).all fun a ↦ decide (dc + vctx.eval a + 1 ≤ lw)
  | .leaf (.ccz a b c us ns) =>
      (match vWordsL N dc lw vctx [.data a, .data b, .data c] with
       | some [wa, wb, wc] => wa.2 != wb.2 && wa.2 != wc.2 && wb.2 != wc.2
       | _ => false) &&
        (cczPorts us ns).all fun e ↦ decide (dc + vctx.eval e + 1 ≤ lw)
  | .leaf (.toffoli a b t pre x₁ us ns x₂ post) =>
      (match vWordsL N dc lw vctx [.data a, .data b, .data t] with
       | some [wa, wb, wt] => wa.2 != wb.2 && wa.2 != wt.2 && wb.2 != wt.2
       | _ => false) &&
        (FormalRV.Compile.Passes.Select.toffPorts pre x₁ us ns x₂ post).all fun e ↦
          decide (dc + vctx.eval e + 1 ≤ lw)
  | .seq a b => leavesB callB vctx a && leavesB callB vctx b
  | .guard _ b => leavesB callB vctx b
  | .ite p a b => if p.eval vctx.scope vctx.aenv then leavesB callB vctx a
      else leavesB callB vctx b
  | .forRange v lo hi b => (List.range (vctx.eval hi - vctx.eval lo)).all fun i ↦
      leavesB callB { vctx with env := (v, vctx.eval lo + i) :: vctx.env } b
  | .forDown v hi b => (List.range (vctx.eval hi)).all fun i ↦
      leavesB callB { vctx with env := (v, i) :: vctx.env } b
  | .call g args δ => callB vctx g args δ
  | _ => true

/-- `CallOKs`, decided: a call of a summarised gadget, its callee's operands in the static
context; the others are not called by a derivation. -/
def callB (sums : String → Option GSum) (P : VarEnv) (vgs : List VGadget) :
    Nat → VContext → String → List IdxExpr → IdxExpr → Bool
  | 0 => fun _ _ _ _ ↦ true
  | n + 1 => fun vctx g args δ ↦
      match sums g with
      | none => true
      | some _ =>
        match vgs.find? (fun h ↦ h.name == g) with
        | some vg => leavesB N dc lw (callB sums P vgs n) (staticCtx P vctx vg args δ) vg.body
        | none => true

/-- The source operands of a whole program at call budget `fuel` and parameter point `env`,
`aenv`. -/
def operandsB (sums : String → Option GSum) (L : FamLayout) (sel : Chooser) (μ : String → Mode)
    (el : Layout.FrontOpts) (gs : PPMGadgetEnv) (p : QParamPPMAST) (env : VarEnv)
    (aenv : ArrEnv) (fuel : Nat) : Bool :=
  match frontGadgets L sel μ el gs, frontBodyPL L sel μ el p with
  | some vgs, some v =>
      leavesB N dc lw (callB N dc lw sums env vgs fuel) { env := env, aenv := aenv, base := 0 } v
  | _, _ => false

end Decide

section Sound

variable {N : PLayout} {dc lw k : Nat}

theorem leavesB_sound {cb : VContext → String → List IdxExpr → IdxExpr → Bool}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop}
    (hcall : ∀ vctx g args δ, cb vctx g args δ = true → callOK vctx g args δ) :
    ∀ (v : VProg) (vctx : VContext), leavesB N dc lw cb vctx v = true →
      LeavesOK N dc lw callOK vctx v
  | .skip, _, _ => trivial
  | .leaf (.measure _ _), _, h => Option.isSome_iff_exists.mp h
  | .leaf (.frame _), _, h => Option.isSome_iff_exists.mp h
  | .leaf (.condFrame _ _), _, h => Option.isSome_iff_exists.mp h
  | .leaf (.prepare _ _), _, h => by simpa [leavesB, LeavesOK] using h
  | .leaf (.rotate _ _ _ _ _ _ _ _), _, h => by
      simp only [LeavesOK]; exact Option.isSome_iff_exists.mp h
  | .leaf (.readout _ _ _), _, h => Option.isSome_iff_exists.mp h
  | .leaf (.fused _ c t a₀ a₁ a₂ _ _ _ _ _ _), vctx, h => by
      simp only [leavesB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hw, hp⟩ := h
      refine ⟨?_, hp⟩
      split at hw
      · rename_i wc wt hwords
        exact ⟨wc, wt, hwords, by simpa using hw⟩
      · cases hw
  | .leaf (.fusedH c t h₁ p h₂), vctx, h => by
      simp only [leavesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨hw, hp⟩ := h
      refine ⟨?_, hp⟩
      split at hw
      · rename_i wc wt hwords
        exact ⟨wc, wt, hwords, by simpa using hw⟩
      · cases hw
  | .leaf (.hadamard q _ h'), vctx, h => by
      simp only [leavesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact ⟨Option.isSome_iff_exists.mp h.1, h.2⟩
  | .leaf (.fusedPair c t u p a₃ _ _), vctx, h => by
      simp only [leavesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨hw, hp⟩ := h
      refine ⟨?_, hp⟩
      split at hw
      · rename_i wc wt wu hwords
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        exact ⟨wc, wt, wu, hwords, hw.1.1, hw.1.2, hw.2⟩
      · cases hw
  | .leaf (.ccz a b c us ns), vctx, h => by
      simp only [leavesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨hw, hp⟩ := h
      refine ⟨?_, hp⟩
      split at hw
      · rename_i wa wb wc hwords
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        exact ⟨wa, wb, wc, hwords, hw.1.1, hw.1.2, hw.2⟩
      · cases hw
  | .leaf (.toffoli a b t pre x₁ us ns x₂ post), vctx, h => by
      simp only [leavesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨hw, hp⟩ := h
      refine ⟨?_, hp⟩
      split at hw
      · rename_i wa wb wt hwords
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        exact ⟨wa, wb, wt, hwords, hw.1.1, hw.1.2, hw.2⟩
      · cases hw
  | .seq a b, vctx, h => by
      simp only [leavesB, Bool.and_eq_true] at h
      exact ⟨leavesB_sound hcall a vctx h.1, leavesB_sound hcall b vctx h.2⟩
  | .guard _ b, vctx, h => leavesB_sound hcall b vctx h
  | .ite p a b, vctx, h => by
      simp only [leavesB] at h
      simp only [LeavesOK]
      split
      · rename_i hp
        rw [ite_eq_left hp] at h
        exact leavesB_sound hcall a vctx h
      · rename_i hp
        rw [ite_eq_right hp] at h
        exact leavesB_sound hcall b vctx h
  | .forRange v lo hi b, vctx, h => by
      simp only [leavesB, List.all_eq_true, List.mem_range] at h
      exact fun i hi ↦ leavesB_sound hcall b _ (h i hi)
  | .forDown v hi b, vctx, h => by
      simp only [leavesB, List.all_eq_true, List.mem_range] at h
      exact fun i hi ↦ leavesB_sound hcall b _ (h i hi)
  | .call g args δ, vctx, h => hcall vctx g args δ h

theorem callB_sound (sums : String → Option GSum) (P : VarEnv) (vgs : List VGadget) :
    ∀ (n : Nat) (vctx : VContext) (g : String) (args : List IdxExpr) (δ : IdxExpr),
      callB N dc lw sums P vgs n vctx g args δ = true → CallOKs sums N dc lw P vgs n vctx g args δ
  | 0, _, _, _, _, _ => trivial
  | n + 1, vctx, g, args, δ, h => by
      intro hs vg hvg
      obtain ⟨sg, hsg⟩ := hs
      simp only [callB, hsg, hvg] at h
      exact leavesB_sound (callB_sound sums P vgs n) vg.body _ h

theorem operandsB_sound {sums : String → Option GSum} {L : FamLayout} {sel : Chooser}
    {μ : String → Mode} {el : Layout.FrontOpts} {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {env : VarEnv} {aenv : ArrEnv} {fuel : Nat}
    (h : operandsB N dc lw sums L sel μ el gs p env aenv fuel = true) :
    ∀ vgs v, frontGadgets L sel μ el gs = some vgs → frontBodyPL L sel μ el p = some v →
      LeavesOK N dc lw (CallOKs sums N dc lw env vgs fuel)
      { env := env, aenv := aenv, base := 0 } v := by
  intro vgs v hvgs hv
  simp only [operandsB, hvgs, hv] at h
  exact leavesB_sound (callB_sound sums env vgs fuel) v _ h

end Sound

/-! ## §2. The model obligations of the printed program, decided -/

section QDecide

variable (logicalB : List GroundFactor → Bool) (deliverB : Delivery → String × Nat × Nat → Bool)

end QDecide

section QSound

variable {width : Nat} {M : Model (Fin (2 ^ width))} {logicalB : List GroundFactor → Bool}
  {deliverB : Delivery → String × Nat × Nat → Bool}

end QSound

/-! ## §3. The declared code's model -/

/-- The stabilizer model of a family table represents a target: its interpretation exists and
passes the finite signed-support certificate. -/
def codeLogicalB (T : CodeTable) (width : Nat) (place : Placement) (t : List GroundFactor) : Bool :=
  match interpretM T width place t with
  | some I => quantumCheck width I
  | none => false

theorem codeLogicalB_sound {T : CodeTable} {width : Nat} {place : Placement}
    {deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)}
    (t : List GroundFactor) (h : codeLogicalB T width place t = true) :
    ∃ P, (codeModelM T width place deliver).logical t = some P := by
  unfold codeLogicalB at h
  split at h
  · rename_i I hI
    exact ⟨observable width I, by simp only [codeModelM, hI, h, ite_true]⟩
  · cases h

/-- The source operands of a whole program, for the summaries `certify` computes. -/
def operandsBP (N : PLayout) (dc lw : Nat) (fams : List String) (π : ProtocolM)
    (ck : String → Nat) (L : FamLayout) (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv)
    (p : QParamPPMAST) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Bool :=
  match certify fams π ck L sel μ gs with
  | none => false
  | some c => operandsB N dc lw (sumsOf c.entries) L sel μ π.base.eligible gs p env aenv fuel

theorem operandsBP_sound {N : PLayout} {dc lw : Nat} {fams : List String} {π : ProtocolM}
    {ck : String → Nat} {L : FamLayout} {sel : Chooser} {μ : String → Mode} {gs : PPMGadgetEnv}
    {p : QParamPPMAST} {env : VarEnv} {aenv : ArrEnv} {fuel : Nat}
    (h : operandsBP N dc lw fams π ck L sel μ gs p env aenv fuel = true) :
    ∀ c v, certify fams π ck L sel μ gs = some c → frontBodyPL L sel μ π.base.eligible p = some v →
      LeavesOK N dc lw (CallOKs (sumsOf c.entries) N dc lw env c.vgs fuel)
        { env := env, aenv := aenv, base := 0 } v := by
  intro c v hc hv
  have hvgs : frontGadgets L sel μ π.base.eligible gs = some c.vgs := by
    simp only [certify, Option.map_eq_some_iff] at hc
    obtain ⟨vgs, hf, rfl⟩ := hc
    exact hf
  simp only [operandsBP, hc] at h
  exact operandsB_sound h c.vgs v hvgs hv

/-- **A validated program on a certified register of several codes implements its source.**
The register holds the data segments `data` (one certified code each) and `ca` logical-ancilla
blocks of `anc`.  For a source file (gadgets `gs`, body `p`) and a printed `.qec` file (gadgets
`qgs`, body `body`) that `validateProgram` accepts, at a call budget covering the program's rank
ceiling and a parameter point where `operandsBP` accepts the source operands, `famsB` the layout's
point check and `qokB` the printed body, the printed body, run against the family table's
stabilizer model on the encoded input, simulates the source program. -/
theorem compile_sound_certifiedM (data : List Seg) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k)
    {πm : ProtocolM} (hR : 0 < πm.floor) {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateProgram (data.map (·.name)) πm (multiCk data anc) L sel μ gs p qgs body =
    true) (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel (data.map (·.name)) πm (multiCk data anc) L sel μ gs p env aenv ≤ fuel)
    (hops : operandsBP (segLayout data) (segsK data) (segsK data + anc.k * ca)
    (data.map (·.name)) πm (multiCk data anc) L sel μ gs p env aenv fuel = true)
    (hinfam : famsB L sel (segLayout data) (segsK data) μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p) = true)
    (hq : qokB (codeLogicalB (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc))
      (encDeliverB (segsK data + anc.k * ca) (segsK data) anc.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (hfan : FanOK (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
        (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
      (wireOf (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
        (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
        (wireOf (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density (segsK data + anc.k * ca)) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (segsK data) (segsK data + anc.k * ca)) gs fuel
          { env := env, aenv := aenv } p
          ⟨(dataWiring (segsK data) (segsK data + anc.k * ca)).view R, src⟩ = .ok S ∧
      run (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
          (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiFamily data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamily data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_program (codeModelM_laws _ _ _ _) (multiFamily data ancCert ca)
    (fun F hF ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hF
      exact hnames s hs)
    (fun b ↦ multiFamily_checks_length data ancCert ca b) hR hk hvalid fuel env aenv hfuel
    (operandsBP_sound hops) (famsB_sound _ _ _ _ hinfam)
    (qokB_sound (fun t h ↦ codeLogicalB_sound t h)
      (fun d b h ↦ encDeliverB_sound _ _ _ d b h) hq) hfan R src r y

/-- **Certified end to end through R1's hygiene**: as `compile_sound_certifiedM`, for a printed
program R1 laid out from its renamed source; the source run is the program as written. -/
theorem compile_sound_certified_hygienicM (data : List Seg) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k)
    {πm : ProtocolM} (hR : 0 < πm.floor) {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateHygienic (data.map (·.name)) πm (multiCk data anc) L sel μ h gs p qgs body =
    true) (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel (data.map (·.name)) πm (multiCk data anc) L sel μ (hygienic h gs p).1
      (hygienic h gs p).2 env aenv ≤ fuel)
    (hops : operandsBP (segLayout data) (segsK data) (segsK data + anc.k * ca)
    (data.map (·.name)) πm
      (multiCk data anc) L sel μ (hygienic h gs p).1 (hygienic h gs p).2 env aenv fuel = true)
    (hinfam : famsB L sel (segLayout data) (segsK data) μ (desugared (hygienic h gs p).1) fuel
    .global []
      (.lit 0) { env := env, aenv := aenv, base := 0 } (desugar (hygienic h gs p).2) = true)
    (hq : qokB (codeLogicalB (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc))
      (encDeliverB (segsK data + anc.k * ca) (segsK data) anc.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (hfan : FanOK (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
        (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
      (wireOf (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
        (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
        (wireOf (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density (segsK data + anc.k * ca)) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (segsK data) (segsK data + anc.k * ca)) gs fuel
          { env := env, aenv := aenv } p
          ⟨(dataWiring (segsK data) (segsK data + anc.k * ca)).view R, src⟩ = .ok S ∧
      run (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
          (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiFamily data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamily data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_hygienic (codeModelM_laws _ _ _ _) (multiFamily data ancCert ca)
    (fun F hF ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hF
      exact hnames s hs)
    (fun b ↦ multiFamily_checks_length data ancCert ca b) hR hk hvalid fuel env aenv hfuel
    (operandsBP_sound hops) (famsB_sound _ _ _ _ hinfam)
    (qokB_sound (fun t h ↦ codeLogicalB_sound t h)
      (fun d b h ↦ encDeliverB_sound _ _ _ d b h) hq) hfan R src r y

/-- **A validated program on a certified register of several codes implements its source.**
The register holds the data segments `data` (one certified code each) and `ca` logical-ancilla
blocks of `anc`.  For a source file (gadgets `gs`, body `p`) and a printed `.qec` file (gadgets
`qgs`, body `body`) that `validateProgram` accepts, at a call budget covering the program's rank
ceiling and a parameter point where `operandsBP` accepts the source operands, `famsB` the layout's
point check and `qokB` the printed body, the printed body, run against the family table's
stabilizer model on the encoded input, simulates the source program. -/
theorem compile_sound_certifiedMPad (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k)
    {πm : ProtocolM} (hR : 0 < πm.floor) {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateProgram (data.map (·.name)) πm (multiCkP data anc) L sel μ gs p qgs body =
    true) (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel (data.map (·.name)) πm (multiCkP data anc) L sel μ gs p env aenv ≤ fuel)
    (hops : operandsBP (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca)
    (data.map (·.name)) πm (multiCkP data anc) L sel μ gs p env aenv fuel = true)
    (hinfam : famsB L sel (segLayoutP data) (segsKP data) μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p) = true)
    (hq : qokB (codeLogicalB (multiCodeP data anc) (segsNP data + anc.n * ca)
      (multiPlaceP data anc)) (encDeliverB (segsKP data + anc.k * ca) (segsKP data) anc.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (hfan : FanOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca)
      (multiPlaceP data anc) (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
      (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
        (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
        (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density (segsKP data + anc.k * ca)) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (segsKP data) (segsKP data + anc.k * ca)) gs
      fuel { env := env, aenv := aenv } p
          ⟨(dataWiring (segsKP data) (segsKP data + anc.k * ca)).view R, src⟩ = .ok S ∧
      run (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
          (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiFamilyPad data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamilyPad data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_program (codeModelM_laws _ _ _ _) (multiFamilyPad data ancCert ca)
    (fun F hF ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hF
      exact hnames s hs)
    (fun b ↦ multiFamilyPad_checks_length data ancCert ca b) hR hk hvalid fuel env aenv hfuel
    (operandsBP_sound hops) (famsB_sound _ _ _ _ hinfam)
    (qokB_sound (fun t h ↦ codeLogicalB_sound t h)
      (fun d b h ↦ encDeliverB_sound _ _ _ d b h) hq) hfan R src r y

/-- **Certified end to end through R1's hygiene**: as `compile_sound_certifiedMPad`, for a printed
program R1 laid out from its renamed source; the source run is the program as written. -/
theorem compile_sound_certified_hygienicMPad (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k)
    {πm : ProtocolM} (hR : 0 < πm.floor) {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateHygienic (data.map (·.name)) πm (multiCkP data anc) L sel μ h gs p qgs body =
    true) (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel (data.map (·.name)) πm (multiCkP data anc) L sel μ (hygienic h gs p).1
      (hygienic h gs p).2 env aenv ≤ fuel)
    (hops : operandsBP (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca)
    (data.map (·.name)) πm
      (multiCkP data anc) L sel μ (hygienic h gs p).1 (hygienic h gs p).2 env aenv fuel = true)
    (hinfam : famsB L sel (segLayoutP data) (segsKP data) μ (desugared (hygienic h gs p).1) fuel
    .global []
      (.lit 0) { env := env, aenv := aenv, base := 0 } (desugar (hygienic h gs p).2) = true)
    (hq : qokB (codeLogicalB (multiCodeP data anc) (segsNP data + anc.n * ca)
      (multiPlaceP data anc)) (encDeliverB (segsKP data + anc.k * ca) (segsKP data) anc.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (hfan : FanOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca)
      (multiPlaceP data anc) (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
      (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
        (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
        (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density (segsKP data + anc.k * ca)) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (segsKP data) (segsKP data + anc.k * ca)) gs
      fuel { env := env, aenv := aenv } p
          ⟨(dataWiring (segsKP data) (segsKP data + anc.k * ca)).view R, src⟩ = .ok S ∧
      run (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
          (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiFamilyPad data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamilyPad data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_hygienic (codeModelM_laws _ _ _ _) (multiFamilyPad data ancCert ca)
    (fun F hF ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hF
      exact hnames s hs)
    (fun b ↦ multiFamilyPad_checks_length data ancCert ca b) hR hk hvalid fuel env aenv hfuel
    (operandsBP_sound hops) (famsB_sound _ _ _ _ hinfam)
    (qokB_sound (fun t h ↦ codeLogicalB_sound t h)
      (fun d b h ↦ encDeliverB_sound _ _ _ d b h) hq) hfan R src r y

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean leavesB_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean callB_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean operandsB_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean codeLogicalB_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean operandsBP_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_certifiedM
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_certified_hygienicM
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_certifiedMPad
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_certified_hygienicMPad
