import FormalRV.Compile.Passes.Validate.Validate
import FormalRV.Compile.Passes.Encoding.EncodingInstance

/-!
# Whole programs on certified code blocks, certified by computation

`compile_sound_program` leaves two obligations at a parameter point.  This module decides both.

* The source obligation (`LeavesOK`, through the calls `CallOK`): every operand list addresses
  logical wires and every preparation's port fits the register.  `leavesB` and `callB` mirror
  the two predicates constructor by constructor; `operandsB_sound`.
* The model obligation of the printed program (`QOK`, through the calls `QCallOK`): its
  operands are represented and its deliveries provided.  `qokBody` and `qcallB` mirror the two
  predicates, given Boolean tests that under-approximate the model (`qokB_sound`).
  `codeLogicalB` is the test for the declared code's stabilizer model (the interpretation
  exists and passes its signed-support certificate); `encDeliverB` the test for its encoded
  delivery.

`compile_sound_certified`: for a certified code block with `cd` data and `ca` logical-ancilla
blocks, a program that `validateProgram` accepts, whose operands `operandsB` accepts and whose
printed body `qokB` accepts implements its source.  Every hypothesis of the end-to-end theorem is
then a computation, except the code certificate itself.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State GroundFactor Delivery codeModel
  codeModel_laws enter)
open FormalRV.QParamQEC.Syntax (CodeBlock Gadget Prog Stmt)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.AddressedPauliMatrix (Density Placement interpret quantumCheck observable)
open FormalRV.Compile.PreparationExecution (arity)

/-! ## §1. The source obligations, decided -/

section Decide

variable (dc lw k : Nat)

/-- `LeavesOK`, decided, given a decision for calls. -/
def leavesB (callB : VContext → String → List IdxExpr → IdxExpr → Bool) (vctx : VContext) :
    VProg → Bool
  | .leaf (.measure ops _) | .leaf (.frame ops) | .leaf (.condFrame _ ops) =>
      (vWords dc lw k vctx ops).isSome
  | .leaf (.rotate _ ops _ _ _ _ _ _) => (vWords dc lw k vctx ops).isSome
  | .leaf (.prepare sp slot) => decide (dc + vctx.eval slot + arity sp ≤ lw)
  | .leaf (.readout e kind _) => (vWords dc lw k vctx [.port e kind]).isSome
  | .leaf (.fused _ c t a₀ a₁ a₂ _ _ _ _ _ _) =>
      (match vWords dc lw k vctx [.data c, .data t] with
       | some [wc, wt] => wc.2 != wt.2
       | _ => false) &&
        decide (dc + vctx.eval a₀ + 1 ≤ lw ∧ dc + vctx.eval a₁ + 1 ≤ lw ∧
        dc + vctx.eval a₂ + 1 ≤ lw)
  | .leaf (.fusedH c t h₁ p h₂) =>
      (match vWords dc lw k vctx [.data c, .data t] with
       | some [wc, wt] => wc.2 != wt.2
       | _ => false) &&
        (h₁.ports ++ p.ports ++ h₂.ports).all fun a ↦ decide (dc + vctx.eval a + 1 ≤ lw)
  | .leaf (.hadamard q _ h) =>
      (vWords dc lw k vctx [.data q]).isSome &&
        h.ports.all fun a ↦ decide (dc + vctx.eval a + 1 ≤ lw)
  | .leaf (.fusedPair c t u p a₃ _ _) =>
      (match vWords dc lw k vctx [.data c, .data t, .data u] with
       | some [wc, wt, wu] => wc.2 != wt.2 && wc.2 != wu.2 && wt.2 != wu.2
       | _ => false) &&
        (p.ports ++ [a₃]).all fun a ↦ decide (dc + vctx.eval a + 1 ≤ lw)
  | .leaf (.ccz a b c us ns) =>
      (match vWords dc lw k vctx [.data a, .data b, .data c] with
       | some [wa, wb, wc] => wa.2 != wb.2 && wa.2 != wc.2 && wb.2 != wc.2
       | _ => false) &&
        (cczPorts us ns).all fun e ↦ decide (dc + vctx.eval e + 1 ≤ lw)
  | .leaf (.toffoli a b t pre x₁ us ns x₂ post) =>
      (match vWords dc lw k vctx [.data a, .data b, .data t] with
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

/-- `CallOK`, decided. -/
def callB (P : VarEnv) (vgs : List VGadget) :
    Nat → VContext → String → List IdxExpr → IdxExpr → Bool
  | 0 => fun _ _ _ _ ↦ true
  | n + 1 => fun vctx g args δ ↦
      match vgs.find? (fun h ↦ h.name == g) with
      | some vg => leavesB dc lw k (callB P vgs n) (staticCtx P vctx vg args δ) vg.body
      | none => true

/-- The source operands of a whole program at call budget `fuel` and parameter point `env`,
`aenv`. -/
def operandsB (fam : String) (gs : PPMGadgetEnv) (p : QParamPPMAST) (env : VarEnv)
    (aenv : ArrEnv) (fuel : Nat) (el : Layout.FrontOpts := ⟨fun _ ↦ false, fun _ ↦ false⟩) : Bool :=
  match frontGadgets fam k el gs, frontBody fam k el p with
  | some vgs, some v =>
      leavesB dc lw k (callB dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v
  | _, _ => false

end Decide

section Sound

variable {dc lw k : Nat}

theorem leavesB_sound {cb : VContext → String → List IdxExpr → IdxExpr → Bool}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop}
    (hcall : ∀ vctx g args δ, cb vctx g args δ = true → callOK vctx g args δ) :
    ∀ (v : VProg) (vctx : VContext), leavesB dc lw k cb vctx v = true →
      LeavesOK dc lw k callOK vctx v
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

theorem callB_sound (P : VarEnv) (vgs : List VGadget) :
    ∀ (n : Nat) (vctx : VContext) (g : String) (args : List IdxExpr) (δ : IdxExpr),
      callB dc lw k P vgs n vctx g args δ = true → CallOK dc lw k P vgs n vctx g args δ
  | 0, _, _, _, _, _ => trivial
  | n + 1, vctx, g, args, δ, h => by
      intro vg hvg
      simp only [callB, hvg] at h
      exact leavesB_sound (callB_sound P vgs n) vg.body _ h

theorem operandsB_sound {fam : String} {gs : PPMGadgetEnv} {p : QParamPPMAST} {env : VarEnv}
    {aenv : ArrEnv} {fuel : Nat} {el : Layout.FrontOpts}
    (h : operandsB dc lw k fam gs p env aenv fuel el = true) :
    ∀ vgs v, frontGadgets fam k el gs = some vgs → frontBody fam k el p = some v →
      LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v := by
  intro vgs v hvgs hv
  simp only [operandsB, hvgs, hv] at h
  exact leavesB_sound (callB_sound env vgs fuel) v _ h

end Sound

/-! ## §2. The model obligations of the printed program, decided -/

section QDecide

variable (logicalB : List GroundFactor → Bool) (deliverB : Delivery → String × Nat × Nat → Bool)

/-- `StmtOK`, decided. -/
def stmtB (env : Env) : Stmt → Bool
  | .frame t => logicalB (env.target t)
  | .condFrame _ t => logicalB (env.target t)
  | .mergeOp t m => logicalB (env.mergedTarget t (m.bind (·.fan)))
  | .extract _ (some ⟨_, _, _, _, _, some fan⟩) =>
      (QecSemantics.fanRange env (some fan)).all fun f ↦ logicalB [f]
  | .magic kind _ (some band) => deliverB (.magic kind) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi)
  | .prepState st band => deliverB (.state st) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi)
  | .ppmRot spec => logicalB (env.target spec.raxis)
  | .measLogical f _ => logicalB (env.target [f])
  | _ => true

/-- `QOK`, decided, given a decision for calls. -/
def qokBody (qcb : Env → String → List IdxExpr → Bool) (env : Env) : Prog → Bool
  | .skip => true
  | .stmt i => stmtB logicalB deliverB env i
  | .seq a b => qokBody qcb env a && qokBody qcb env b
  | .forRange v lo hi b => (List.range (env.eval hi - env.eval lo)).all fun j ↦
      qokBody qcb (env.bind v (env.eval lo + j)) b
  | .guard _ b => qokBody qcb env b
  | .call g args => qcb env g args

/-- `QCallOK`, decided. -/
def qcallB (qgs : List Gadget) : Nat → Env → String → List IdxExpr → Bool
  | 0 => fun _ _ _ ↦ true
  | n + 1 => fun env g args ↦
      match qgs.find? (fun h ↦ h.gname == g) with
      | some qg =>
          match enter env qg args with
          | some callee => qokBody logicalB deliverB (qcallB qgs n) callee qg.gbody
          | none => true
      | none => true

/-- The model obligations of a printed body at call budget `fuel`. -/
def qokB (qgs : List Gadget) (fuel : Nat) (env : Env) (body : Prog) : Bool :=
  qokBody logicalB deliverB (qcallB logicalB deliverB qgs fuel) env body

end QDecide

section QSound

variable {width : Nat} {M : Model (Fin (2 ^ width))} {logicalB : List GroundFactor → Bool}
  {deliverB : Delivery → String × Nat × Nat → Bool}

theorem stmtB_sound (hlog : ∀ t, logicalB t = true → ∃ P, M.logical t = some P)
    (hdel : ∀ d b, deliverB d b = true → ∃ ch, M.deliver d b = some ch) (env : Env) :
    ∀ i : Stmt, stmtB logicalB deliverB env i = true → StmtOK M env i
  | .frame _, h => hlog _ h
  | .condFrame _ _, h => hlog _ h
  | .mergeOp _ _, h => hlog _ h
  | .magic _ _ (some _), h => hdel _ _ h
  | .magic _ _ none, _ => trivial
  | .prepState _ _, h => hdel _ _ h
  | .alloc _ _, _ => trivial
  | .prepPlus _, _ => trivial
  | .request _, _ => trivial
  | .condMerge _ _ _, _ => trivial
  | .mergeBatch _, _ => trivial
  | .extract _ none, _ => trivial
  | .extract _ (some ⟨_, _, _, _, _, none⟩), _ => trivial
  | .extract _ (some ⟨_, _, _, _, _, some _⟩), h => by
      simp only [stmtB, List.all_eq_true] at h
      exact fun f hf ↦ hlog _ (h f hf)
  | .split _, _ => trivial
  | .release, _ => trivial
  | .decode _ _, _ => trivial
  | .measLogical _ _, h => hlog _ h
  | .ppmRot _, h => by simp only [StmtOK]; exact hlog _ h
  | .storeSrc _ _ _, _ => trivial
  | .transversal _ _, _ => trivial

theorem qokBody_sound (hlog : ∀ t, logicalB t = true → ∃ P, M.logical t = some P)
    (hdel : ∀ d b, deliverB d b = true → ∃ ch, M.deliver d b = some ch)
    {qcb : Env → String → List IdxExpr → Bool} {qcallOK : Env → String → List IdxExpr → Prop}
    (hcall : ∀ env g args, qcb env g args = true → qcallOK env g args) :
    ∀ (q : Prog) (env : Env), qokBody logicalB deliverB qcb env q = true → QOK M qcallOK env q
  | .skip, _, _ => trivial
  | .stmt i, env, h => stmtB_sound hlog hdel env i h
  | .seq a b, env, h => by
      simp only [qokBody, Bool.and_eq_true] at h
      exact ⟨qokBody_sound hlog hdel hcall a env h.1, qokBody_sound hlog hdel hcall b env h.2⟩
  | .forRange v lo hi b, env, h => by
      simp only [qokBody, List.all_eq_true, List.mem_range] at h
      exact fun j hj ↦ qokBody_sound hlog hdel hcall b _ (h j hj)
  | .guard _ b, env, h => qokBody_sound hlog hdel hcall b env h
  | .call g args, env, h => hcall env g args h

theorem qcallB_sound (hlog : ∀ t, logicalB t = true → ∃ P, M.logical t = some P)
    (hdel : ∀ d b, deliverB d b = true → ∃ ch, M.deliver d b = some ch) (qgs : List Gadget) :
    ∀ (n : Nat) (env : Env) (g : String) (args : List IdxExpr),
      qcallB logicalB deliverB qgs n env g args = true → QCallOK M qgs n env g args
  | 0, _, _, _, _ => trivial
  | n + 1, env, g, args, h => by
      intro qg hqg callee hc
      simp only [qcallB, hqg, hc] at h
      exact qokBody_sound hlog hdel (qcallB_sound hlog hdel qgs n) qg.gbody callee h

theorem qokB_sound (hlog : ∀ t, logicalB t = true → ∃ P, M.logical t = some P)
    (hdel : ∀ d b, deliverB d b = true → ∃ ch, M.deliver d b = some ch) {qgs : List Gadget}
    {fuel : Nat} {env : Env} {body : Prog} (h : qokB logicalB deliverB qgs fuel env body = true) :
    QOK M (QCallOK M qgs fuel) env body :=
  qokBody_sound hlog hdel (qcallB_sound hlog hdel qgs fuel) body env h

end QSound

/-! ## §3. The declared code's model -/

/-- The stabilizer model represents a target: its interpretation exists and passes the finite
signed-support certificate. -/
def codeLogicalB (code : CodeBlock) (width : Nat) (place : Placement) (t : List GroundFactor) :
    Bool :=
  match interpret code width place t with
  | some I => quantumCheck width I
  | none => false

theorem codeLogicalB_sound {code : CodeBlock} {width : Nat} {place : Placement}
    {deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)}
    (t : List GroundFactor) (h : codeLogicalB code width place t = true) :
    ∃ P, (codeModel code width place deliver).logical t = some P := by
  unfold codeLogicalB at h
  split at h
  · rename_i I hI
    exact ⟨observable width I, by simp only [codeModel, hI, h, ite_true]⟩
  · cases h

/-- The encoded delivery provides a species on in-range logical-ancilla blocks. -/
def encDeliverB (lw dc k : Nat) (d : Delivery) (blk : String × Nat × Nat) : Bool :=
  match d with
  | .state .plus => decide (blk.1 = "LogicalAncilla" ∧ blk.2.2 = blk.2.1 + 1 ∧
      ancWire dc k blk.2.1 0 < lw)
  | d => match speciesOf d with
    | none => false
    | some sp => decide (blk.1 = "LogicalAncilla" ∧ blk.2.2 = blk.2.1 + arity sp ∧
        ∀ t : Fin (arity sp), ancWire dc k (blk.2.1 + t) 0 < lw)

theorem encDeliverB_sound {w lw : Nat} (V : Matrix (Fin (2 ^ w)) (Fin (2 ^ lw)) ℂ) (dc k : Nat)
    (d : Delivery) (blk : String × Nat × Nat) (h : encDeliverB lw dc k d blk = true) :
    ∃ ch, encDeliver V dc k d blk = some ch := by
  unfold encDeliverB at h
  unfold encDeliver
  split at h
  · rw [dite_eq_left (of_decide_eq_true h)]
    exact ⟨_, rfl⟩
  · rename_i d hd
    split at h
    · cases h
    · rename_i sp hsp
      split
      · exact absurd rfl hd
      · simp only [hsp]
        rw [dite_eq_left (of_decide_eq_true h)]
        exact ⟨_, rfl⟩

/-! ## §4. Certified by computation -/

/-- **A validated program on certified code blocks implements its source.**  The code block
`code` carries a certificate `c`; the extended register holds `cd` data blocks and `ca`
logical-ancilla blocks.  For a source file (gadgets `gs`, body `p`) and a printed `.qec` file
(gadgets `qgs`, body `body`) that `validateProgram` accepts, at a call budget covering the
program's rank ceiling (`programFuel`) and a parameter point where `operandsB` accepts the
source operands and `qokB` the printed body, the printed body, run against the declared code's
model on the encoded input, simulates the source program. -/
theorem compile_sound_certified {code : CodeBlock} (c : CertifiedCodeBlock.Certificate code)
    (hk : 0 < code.k) (cd ca : Nat) {fam : String} (hfam : fam ≠ "LogicalAncilla")
    {π : Protocol} (hR : 0 < π.rounds)
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List Gadget} {body : Prog}
    (hvalid : validateProgram fam π code.stabs.length code.k gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fam π code.stabs.length code.k gs p env aenv ≤ fuel)
    (hops : operandsB (code.k * cd) (code.k * (cd + ca)) code.k fam gs p env aenv fuel π.eligible =
    true) (hq : qokB (codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd))
      (encDeliverB (code.k * (cd + ca)) (code.k * cd) code.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (R : Density (code.k * (cd + ca))) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (code.k * cd) (code.k * (cd + ca))) gs fuel
          { env := env, aenv := aenv } p
          ⟨(dataWiring (code.k * cd) (code.k * (cd + ca))).view R, src⟩
          = .ok S ∧
      run (codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
            (encDeliver (BlockRegister.certificate c.block (cd + ca)).matrix (code.k * cd) code.k))
          qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiBlock c cd ca fam) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiBlock c cd ca fam) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_program (codeModel_laws _ _ _ _) (multiBlock c cd ca fam) hfam
    (fun _ ↦ by simp [codeModel]) hR hk hvalid fuel env aenv hfuel (operandsB_sound hops)
    (qokB_sound (fun t h ↦ codeLogicalB_sound t h)
      (fun d b h ↦ encDeliverB_sound _ _ _ d b h) hq) R src r y


/-- **Certified end to end through R1's hygiene**: as `compile_sound_certified`, for a printed
program R1 laid out from its renamed source; the source run is the program as written. -/
theorem compile_sound_certified_hygienic {code : CodeBlock}
    (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k) (cd ca : Nat) {fam : String}
    (hfam : fam ≠ "LogicalAncilla") {π : Protocol} (hR : 0 < π.rounds) {h : Hygiene.Header}
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List Gadget} {body : Prog}
    (hvalid : validateHygienic fam π code.stabs.length code.k h gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fam π code.stabs.length code.k (hygienic h gs p).1 (hygienic h gs p).2 env
      aenv ≤ fuel)
    (hops : operandsB (code.k * cd) (code.k * (cd + ca)) code.k fam (hygienic h gs p).1
      (hygienic h gs p).2 env aenv fuel π.eligible = true)
    (hq : qokB (codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd))
      (encDeliverB (code.k * (cd + ca)) (code.k * cd) code.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (R : Density (code.k * (cd + ca))) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (code.k * cd) (code.k * (cd + ca))) gs fuel
          { env := env, aenv := aenv } p
          ⟨(dataWiring (code.k * cd) (code.k * (cd + ca))).view R, src⟩
          = .ok S ∧
      run (codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
            (encDeliver (BlockRegister.certificate c.block (cd + ca)).matrix (code.k * cd) code.k))
          qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiBlock c cd ca fam) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiBlock c cd ca fam) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_hygienic (codeModel_laws _ _ _ _) (multiBlock c cd ca fam) hfam
    (fun _ ↦ by simp [codeModel]) hR hk hvalid fuel env aenv hfuel (operandsB_sound hops)
    (qokB_sound (fun t h ↦ codeLogicalB_sound t h)
      (fun d b h ↦ encDeliverB_sound _ _ _ d b h) hq) R src r y

end FormalRV.Compile.Passes
