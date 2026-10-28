import FormalRV.Compile.Passes.Select.Select

/-!
# L4 is sound: VQEC semantics of the selected program = the source semantics

The VQEC semantics `veval` has the source's structure (branching instrument, per-branch
records, call fuel) and interprets a leaf through its operands: data operand
`family[block][logical]` is logical wire `block·k + logical`, a port `anc[e]` is wire
`dataCapacity + e`, exactly the canonical source registers (`CanonicalSourceExecution`).
The data base is the context field `base`, bound to `rv_database` when expressions are
evaluated; a call sets the callee's base to the caller's `δ`.

`sound`: for every derivation `Selects fam k δ p v` of a reserved-free source whose context
agrees with the VQEC context — same scalars and tables, and placement = shift by `⟦δ⟧` — the
two semantics are equal at every call budget, for the canonical density algebras.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Symbolic (ScalarEnv NExpr)
open FormalRV.Compile.CanonicalSourceExecution (Word product sourceWord sourceWords)
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-! ## §1. Evaluation depends only on the free variables -/

theorem get_cons (v : String) (x : Nat) (env : VarEnv) (s : String) :
    ScalarEnv.get ((v, x) :: env) s = if v = s then x else ScalarEnv.get env s := by
  by_cases h : v = s
  · subst h; simp
  · have hb : (v == s) = false := by simpa using h
    simp [List.find?, hb, h]

theorem eval_congr_on (aenv : ArrEnv) : ∀ (e : GExpr) (env₁ env₂ : VarEnv),
    (∀ s ∈ e.freeVars [], ScalarEnv.get env₁ s = ScalarEnv.get env₂ s) →
    e.eval env₁ aenv = e.eval env₂ aenv := by
  intro e
  induction e with
  | var s => intro e1 e2 h; exact h s (by simp [NExpr.freeVars])
  | lit n => intro _ _ _; rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | pow a b iha ihb
  | mod a b iha ihb =>
      intro e1 e2 h
      simp only [NExpr.freeVars, List.mem_append] at h
      simp only [NExpr.eval, iha e1 e2 (fun s hs ↦ h s (Or.inl hs)),
        ihb e1 e2 (fun s hs ↦ h s (Or.inr hs))]
  | idx n i ih =>
      intro e1 e2 h
      simp only [NExpr.freeVars] at h
      simp only [NExpr.eval, ih e1 e2 h]
  | ifLt x y a b ihx ihy iha ihb =>
      intro e1 e2 h
      simp only [NExpr.freeVars, List.mem_append] at h
      simp only [NExpr.eval, ihx e1 e2 (fun s hs ↦ h s (Or.inl (Or.inl (Or.inl hs)))),
        ihy e1 e2 (fun s hs ↦ h s (Or.inl (Or.inl (Or.inr hs)))),
        iha e1 e2 (fun s hs ↦ h s (Or.inl (Or.inr hs))), ihb e1 e2 (fun s hs ↦ h s (Or.inr hs))]
  | tableMax n b ih =>
      intro e1 e2 h
      simp only [NExpr.freeVars] at h
      simp only [NExpr.eval, ih e1 e2 h]
  | recBand lo hi st ihlo ihhi ihst =>
      intro e1 e2 h
      simp only [NExpr.freeVars, List.mem_append] at h
      simp only [NExpr.eval, ihlo e1 e2 (fun s hs ↦ h s (Or.inl (Or.inl hs))),
        ihhi e1 e2 (fun s hs ↦ h s (Or.inl (Or.inr hs))), ihst e1 e2 (fun s hs ↦ h s (Or.inr hs))]

/-- A variable that does not occur may be bound anywhere without changing the value. -/
theorem eval_cons_absent (aenv : ArrEnv) (e : GExpr) (v : String) (x : Nat) (env : VarEnv)
    (hv : v ∉ e.freeVars []) : e.eval ((v, x) :: env) aenv = e.eval env aenv := by
  apply eval_congr_on
  intro s hs
  rw [get_cons]
  split_ifs with h
  · subst h; exact absurd hs hv
  · rfl

/-- Swapping two front bindings of different names changes no value. -/
theorem eval_swap (aenv : ArrEnv) (e : GExpr) (v w : String) (x y : Nat) (env : VarEnv)
    (hvw : v ≠ w) : e.eval ((v, x) :: (w, y) :: env) aenv = e.eval ((w, y) :: (v, x) :: env) aenv := by
  apply eval_congr_on
  intro s _
  simp only [get_cons]
  by_cases h1 : v = s <;> by_cases h2 : w = s
  · exact absurd (h1.trans h2.symm) hvw
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-! ## §2. Reserved-name freedom of the source -/

/-- The expression does not mention the reserved data-base formal. -/
def free (e : GExpr) : Bool := !((e.freeVars []).contains rvDatabase)

theorem free_spec {e : GExpr} (h : free e = true) : rvDatabase ∉ e.freeVars [] := by
  simpa [free] using h

def predFree : GPred → Bool
  | .testBit c n => free c && free n
  | .isZero e | .nonzero e => free e

def factorsFree (ps : List PFactorS) : Bool := ps.all fun f ↦ free f.qubit

def mapFree : MapExpr → Bool
  | .gen e => free e
  | .table es => es.all free

/-- Admission's reserved-name check, restricted to the one name selection introduces. -/
def reservedFree : QParamPPMAST → Bool
  | .app a b => reservedFree a && reservedFree b
  | .forRange v lo hi b => (v != rvDatabase) && free lo && free hi && reservedFree b
  | .forRangeH v lo hi b => (v != rvDatabase) && free lo && free hi && reservedFree b
  | .forRangeDown v hi b => (v != rvDatabase) && free hi && reservedFree b
  | .ite p a b => predFree p && reservedFree a && reservedFree b
  | .cond s b => free s.idx && reservedFree b
  | .embed e b => free e && reservedFree b
  | .call _ args m => args.all free && mapFree m
  | .meas q c => free q && free c
  | .measP ps d => factorsFree ps && free d.idx
  | .frameP ps => factorsFree ps
  | .prepMagic _ d => free d
  | .ppmRot _ ps exp _ _ _ _ _ => factorsFree ps && free exp
  | .prepAutoCcz d => free d
  | .condNot s b => free s.idx && reservedFree b
  | _ => true

/-! ## §3. The VQEC semantics -/

structure VContext where
  env : VarEnv := []
  aenv : ArrEnv := []
  base : Nat := 0

/-- The scope expressions are evaluated in: the data base under its reserved name first. -/
def VContext.scope (c : VContext) : VarEnv := (rvDatabase, c.base) :: c.env

def VContext.eval (c : VContext) (e : GExpr) : Nat := e.eval c.scope c.aenv

abbrev VLeafAlgebra (α : Type*) := VContext → VLeaf → Step α
abbrev VCallAlgebra (α : Type*) := VContext → String → List GExpr → GExpr → Step α

def vevalBody {α : Type*} (leaf : VLeafAlgebra α) (call : VCallAlgebra α) (ctx : VContext) :
    VProg → Step α
  | .skip, s => pureStep s
  | .leaf l, s => leaf ctx l s
  | .seq a b, s => follow (vevalBody leaf call ctx a s) (vevalBody leaf call ctx b)
  | .forRange v lo hi b, s =>
      runIndices (fun i ↦ vevalBody leaf call { ctx with env := (v, ctx.eval lo + i) :: ctx.env } b)
        (List.range (ctx.eval hi - ctx.eval lo)) s
  | .forDown v hi b, s =>
      runIndices (fun i ↦ vevalBody leaf call { ctx with env := (v, i) :: ctx.env } b)
        (List.range (ctx.eval hi)).reverse s
  | .ite p a b, s =>
      if p.eval ctx.scope ctx.aenv then vevalBody leaf call ctx a s else vevalBody leaf call ctx b s
  | .guard site b, s =>
      if s.records site.reg (ctx.eval site.idx) then vevalBody leaf call ctx b s else pureStep s
  | .call g args base, s => call ctx g args base s

/-- Entering a callee: formals bound to the actuals, the data base to the caller's `δ`. -/
def VContext.called (ctx : VContext) (g : VGadget) (args : List GExpr) (base : GExpr) : VContext :=
  { env := g.params.zip (args.map ctx.eval) ++ ctx.env, aenv := ctx.aenv, base := ctx.eval base }

def veval {α : Type*} (leaf : VLeafAlgebra α) (gs : List VGadget) :
    Nat → VContext → VProg → Step α
  | 0, ctx, p => vevalBody leaf (fun _ name _ _ _ ↦ .error (.callFuel name)) ctx p
  | fuel + 1, ctx, p => vevalBody leaf (fun caller name args base s ↦
      match gs.find? (fun g ↦ g.name == name) with
      | none => .error (.missingGadget name)
      | some g =>
          if g.params.length = args.length then
            veval leaf gs fuel (caller.called g args base) g.body s
          else .error (.callArity name g.params.length args.length)) ctx p

/-! ## §4. The canonical VQEC leaves -/

variable (dataCapacity logicalWidth k : Nat)

/-- The logical wire of an operand, with the canonical bounds. -/
def vWord (ctx : VContext) : Operand → Option Word
  | .data f =>
      let wire := ctx.eval f.patch * k + ctx.eval f.logical
      if wire < logicalWidth ∧ wire < dataCapacity then some (f.lkind, wire) else none
  | .port e kind =>
      let wire := dataCapacity + ctx.eval e
      if wire < logicalWidth then some (kind, wire) else none

def vWords (ctx : VContext) (ops : List Operand) : Option (List Word) :=
  ops.mapM (vWord dataCapacity logicalWidth k ctx)

noncomputable def vFrame (ops : List Operand) (ctx : VContext)
    (s : State (Density logicalWidth)) : Result (Density logicalWidth) :=
  match vWords dataCapacity logicalWidth k ctx ops with
  | none => .error .unsupportedLeaf
  | some words =>
      let F := product logicalWidth words
      .ok [{ s with quantum := F * s.quantum * F.conjTranspose }]

/-- The leaves a fused gate stands for, with `vLeaf`'s meaning (`vLeaf_base`). -/
noncomputable def vBase (ctx : VContext) : VLeaf → Step (Density logicalWidth)
  | .measure ops dst, s =>
      match vWords dataCapacity logicalWidth k ctx ops with
      | none => .error .unsupportedLeaf
      | some words => sourceMeasurement (sourcePlan (product logicalWidth words))
          dst.reg (ctx.eval dst.idx) s
  | .frame ops, s => vFrame dataCapacity logicalWidth k ops ctx s
  | .condFrame site ops, s =>
      if s.records site.reg (ctx.eval site.idx) then vFrame dataCapacity logicalWidth k ops ctx s
      else pureStep s
  | .prepare sp slot, s =>
      match CanonicalPreparation.carrier dataCapacity logicalWidth sp (ctx.eval slot) with
      | none => .error .unsupportedLeaf
      | some c => .ok [{ s with quantum := c.carrier.targetChannel s.quantum }]
  | _, _ => .error .unsupportedLeaf

/-- Leaves in sequence, with `vBase`. -/
noncomputable def runBase (ctx : VContext) : List VLeaf → Step (Density logicalWidth)
  | [] => pureStep
  | l :: ls => fun s ↦ follow (vBase dataCapacity logicalWidth k ctx l s) (runBase ctx ls)

/-- Items with guards, run with `vBase`: a guarded group runs when its record is set. -/
noncomputable def runGItems (ctx : VContext) : List GItem → Step (Density logicalWidth)
  | [] => pureStep
  | .leaf l :: rest => fun s ↦ follow (vBase dataCapacity logicalWidth k ctx l s) (runGItems ctx rest)
  | .guard site ls :: rest => fun s ↦
      follow (if s.records site.reg (ctx.eval site.idx) then runBase dataCapacity logicalWidth k ctx ls s
        else pureStep s) (runGItems ctx rest)

noncomputable def vLeaf : VLeafAlgebra (Density logicalWidth) := fun ctx l s ↦
  match l with
  | .measure ops dst =>
      match vWords dataCapacity logicalWidth k ctx ops with
      | none => .error .unsupportedLeaf
      | some words => sourceMeasurement (sourcePlan (product logicalWidth words))
          dst.reg (ctx.eval dst.idx) s
  | .frame ops => vFrame dataCapacity logicalWidth k ops ctx s
  | .condFrame site ops =>
      if s.records site.reg (ctx.eval site.idx) then vFrame dataCapacity logicalWidth k ops ctx s
      else pureStep s
  | .rotate ng ops exp _ _ _ _ _ =>
      match vWords dataCapacity logicalWidth k ctx ops with
      | none => .error .unsupportedLeaf
      | some target =>
          let U := FormalRV.PauliRotation.rotOf
            (FormalRV.Compile.RotationPrimitive.angle ng (ctx.eval exp)) (product logicalWidth target)
          .ok [{ s with quantum := U * s.quantum * U.conjTranspose }]
  | .prepare sp slot =>
      match CanonicalPreparation.carrier dataCapacity logicalWidth sp (ctx.eval slot) with
      | none => .error .unsupportedLeaf
      | some c => .ok [{ s with quantum := c.carrier.targetChannel s.quantum }]
  | .readout slot kind dst =>
      match vWords dataCapacity logicalWidth k ctx [.port slot kind] with
      | none => .error .unsupportedLeaf
      | some words => sourceMeasurement (sourcePlan (product logicalWidth words))
          dst.reg (ctx.eval dst.idx) s
  | .fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      runBase dataCapacity logicalWidth k ctx (fusedLeaves g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) s
  | .fusedH c t h₁ p h₂ => runBase dataCapacity logicalWidth k ctx (fusedHLeaves c t h₁ p h₂) s
  | .hadamard q xFirst h => runBase dataCapacity logicalWidth k ctx (hadLeaves q xFirst h) s
  | .fusedPair c t u p a₃ r₆ r₇ =>
      runBase dataCapacity logicalWidth k ctx (pairLeaves c t u p a₃ r₆ r₇) s
  | .ccz a b c us ns => runGItems dataCapacity logicalWidth k ctx (cczGItems a b c us ns) s
  | .toffoli a b t pre x₁ us ns x₂ post =>
      runGItems dataCapacity logicalWidth k ctx (toffGItems a b t pre x₁ us ns x₂ post) s

/-! ## §5. The agreement invariant and the operand lemma -/

/-- The source and VQEC contexts agree: same scalars and tables, and the source placement is
the shift by the data base. -/
def Agree (ctx : Context) (vctx : VContext) (δ : GExpr) : Prop :=
  vctx.env = ctx.env ∧ vctx.aenv = ctx.aenv ∧ ∀ i, ctx.place i = some (vctx.eval δ + i)

variable {dataCapacity logicalWidth k}

theorem eval_free {ctx : Context} {vctx : VContext} {δ : GExpr} (hA : Agree ctx vctx δ)
    {e : GExpr} (he : free e = true) : vctx.eval e = ctx.index e := by
  obtain ⟨henv, haenv, _⟩ := hA
  simp only [VContext.eval, VContext.scope, Context.index, henv, haenv]
  exact eval_cons_absent _ e _ _ _ (free_spec he)

theorem pred_free {ctx : Context} {vctx : VContext} {δ : GExpr} (hA : Agree ctx vctx δ)
    {p : GPred} (hp : predFree p = true) : p.eval vctx.scope vctx.aenv = p.eval ctx.env ctx.aenv := by
  have h := fun (e : GExpr) (he : free e = true) ↦ eval_free hA he
  cases p with
  | testBit c n =>
      simp only [predFree, Bool.and_eq_true] at hp
      have hc := h c hp.1; have hn := h n hp.2
      simp only [VContext.eval, Context.index] at hc hn
      simp only [GPred.eval, hc, hn]
  | isZero e =>
      have he := h e hp; simp only [VContext.eval, Context.index] at he
      simp only [GPred.eval, he]
  | nonzero e =>
      have he := h e hp; simp only [VContext.eval, Context.index] at he
      simp only [GPred.eval, he]

/-- **The operand lemma.**  The selected operand denotes the source factor's logical wire. -/
theorem vWord_operand {ctx : Context} {vctx : VContext} {δ : GExpr} (hA : Agree ctx vctx δ)
    (fam : String) (f : PFactorS) (hf : free f.qubit = true) :
    vWord dataCapacity logicalWidth k vctx (operand fam k δ f) =
      sourceWord dataCapacity logicalWidth ctx f := by
  have he := eval_free hA hf
  obtain ⟨f, kind, reg⟩ := f
  cases reg with
  | q =>
      have hwire : vctx.eval ((δ.add f).div (.lit k)) * k + vctx.eval ((δ.add f).mod (.lit k)) =
          vctx.eval δ + ctx.index f := by
        simp only [VContext.eval] at he ⊢
        simp only [NExpr.eval]
        rw [Nat.div_add_mod', he]
      simp only [operand, vWord, hwire, sourceWord, Context.site, hA.2.2, Except.toOption]
      simp
  | anc =>
      simp only [operand, vWord, sourceWord, Context.site, he, Except.toOption]
      simp

theorem vWords_operands {ctx : Context} {vctx : VContext} {δ : GExpr} (hA : Agree ctx vctx δ)
    (fam : String) : ∀ (ps : List PFactorS), factorsFree ps = true →
      vWords dataCapacity logicalWidth k vctx (ps.map (operand fam k δ)) =
        sourceWords dataCapacity logicalWidth ctx ps
  | [], _ => rfl
  | f :: ps, h => by
      simp only [factorsFree, List.all_cons, Bool.and_eq_true] at h
      have ih := vWords_operands hA fam ps h.2
      simp only [vWords, sourceWords] at ih
      simp only [vWords, sourceWords, List.map_cons, List.mapM_cons, vWord_operand hA fam f h.1, ih]

/-! ## §6. Soundness -/

theorem agree_bind {ctx : Context} {vctx : VContext} {δ : GExpr} (hA : Agree ctx vctx δ)
    (v : String) (hv : v ∉ δ.freeVars []) (hvr : v ≠ rvDatabase) (x : Nat) :
    Agree { ctx with env := (v, x) :: ctx.env } { vctx with env := (v, x) :: vctx.env } δ := by
  refine ⟨by simp [hA.1], hA.2.1, fun i ↦ ?_⟩
  have hδ : ({ vctx with env := (v, x) :: vctx.env } : VContext).eval δ = vctx.eval δ := by
    simp only [VContext.eval, VContext.scope]
    rw [eval_swap _ _ _ _ _ _ _ (Ne.symm hvr), eval_cons_absent _ _ _ _ _ hv]
  rw [hδ]; exact hA.2.2 i

theorem agree_embed {ctx : Context} {vctx : VContext} {δ e : GExpr} (hA : Agree ctx vctx δ)
    (he : free e = true) : Agree (ctx.embedded e) vctx (δ.add e) := by
  refine ⟨hA.1, hA.2.1, fun i ↦ ?_⟩
  have hsum : vctx.eval (δ.add e) = vctx.eval δ + ctx.index e := by
    rw [← eval_free hA he]; rfl
  simp only [Context.embedded, hA.2.2, hsum, Nat.add_assoc]

theorem frame_eq {ctx : Context} {vctx : VContext} {δ : GExpr} (hA : Agree ctx vctx δ)
    (fam : String) (ps : List PFactorS) (hps : factorsFree ps = true)
    (s : State (Density logicalWidth)) :
    vFrame dataCapacity logicalWidth k (ps.map (operand fam k δ)) vctx s =
      CanonicalSourceExecution.sourceLeaf dataCapacity logicalWidth ctx (.frameP ps) s := by
  simp only [vFrame, vWords_operands hA fam ps hps, CanonicalSourceExecution.sourceLeaf]
  cases sourceWords dataCapacity logicalWidth ctx ps <;> rfl

/-- **Structural soundness.**  Given call algebras that agree on agreeing contexts, every
derivation preserves the body semantics. -/
theorem evalBody_sound (fam : String) (ca : CallAlgebra (Density logicalWidth))
    (cb : VCallAlgebra (Density logicalWidth))
    (hcall : ∀ ctx vctx δ name args, Agree ctx vctx δ → args.all free = true →
      cb vctx name args δ = ca ctx name args MapExpr.idM)
    {δ : GExpr} {p : QParamPPMAST} {v : VProg} (h : Selects fam k δ p v) :
    reservedFree p = true → ∀ ctx vctx, Agree ctx vctx δ →
      vevalBody (vLeaf dataCapacity logicalWidth k) cb vctx v =
        evalBody (CanonicalPreparation.sourceLeaf dataCapacity logicalWidth) ca ctx p := by
  induction h with
  | nop => intro _ _ _ _; rfl
  | app _ _ iha ihb =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true] at hfree
      funext s
      simp only [vevalBody, evalBody, iha hfree.1 ctx vctx hA, ihb hfree.2 ctx vctx hA]
  | @forRange δ w lo hi b b' hw _ ih =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfree
      obtain ⟨⟨⟨hwr, hlo⟩, hhi⟩, hb⟩ := hfree
      funext s
      simp only [vevalBody, evalBody, eval_free hA hlo, eval_free hA hhi]
      congr 1
      funext i
      exact ih hb _ _ (agree_bind hA w hw hwr (ctx.index lo + i))
  | @forRangeDown δ w hi b b' hw _ ih =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfree
      obtain ⟨⟨hwr, hhi⟩, hb⟩ := hfree
      funext s
      simp only [vevalBody, evalBody, eval_free hA hhi]
      congr 1
      funext i
      exact ih hb _ _ (agree_bind hA w hw hwr i)
  | @ite δ pr a b a' b' _ _ iha ihb =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true] at hfree
      funext s
      simp only [vevalBody, evalBody, pred_free hA hfree.1.1, iha hfree.1.2 ctx vctx hA,
        ihb hfree.2 ctx vctx hA]
  | @condFrame δ site ps =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true] at hfree
      funext s
      simp only [vevalBody, vLeaf, evalBody, eval_free hA hfree.1]
      split
      · exact frame_eq hA fam ps hfree.2 s
      · rfl
  | @cond δ site b b' _ _ ih =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true] at hfree
      funext s
      simp only [vevalBody, evalBody, eval_free hA hfree.1, ih hfree.2 ctx vctx hA]
  | @embed δ e b b' _ ih =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true] at hfree
      funext s
      simp only [evalBody]
      exact congrFun (ih hfree.2 _ _ (agree_embed hA hfree.1)) s
  | @call δ g args =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true] at hfree
      funext s
      exact congrFun (hcall ctx vctx δ g args hA hfree.1) s
  | @measP δ ps d =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true] at hfree
      funext s
      simp only [vevalBody, vLeaf, evalBody, vWords_operands hA fam ps hfree.1,
        eval_free hA hfree.2]
      rfl
  | @frameP δ ps =>
      intro hfree ctx vctx hA
      funext s
      simp only [vevalBody, vLeaf, evalBody]
      exact frame_eq hA fam ps hfree s
  | @prepMagic δ sp d =>
      intro hfree ctx vctx hA
      funext s
      simp only [vevalBody, vLeaf, evalBody, eval_free hA hfree]
      rfl
  | @ppmRot δ ng ps exp magic al ah cl ch =>
      intro hfree ctx vctx hA
      simp only [reservedFree, Bool.and_eq_true] at hfree
      funext s
      simp only [vevalBody, vLeaf, evalBody, vWords_operands hA fam ps hfree.1,
        eval_free hA hfree.2]
      rfl

/-- Gadget environments related by selection: same names and formals, reserved-free bodies,
selected at the base `rv_database`. -/
def GadgetsSelect (fam : String) (k : Nat) (gs : PPMGadgetEnv) (vgs : List VGadget) : Prop :=
  List.Forall₂ (fun g vg ↦ vg.name = g.name ∧ vg.params = g.params ∧
    reservedFree g.body = true ∧ Selects fam k (.var rvDatabase) g.body vg.body) gs vgs

theorem find_selected {fam : String} {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelect fam k gs vgs) (nm : String) :
    (gs.find? (fun g ↦ g.name == nm) = none ∧ vgs.find? (fun g ↦ g.name == nm) = none) ∨
    ∃ g vg, gs.find? (fun g ↦ g.name == nm) = some g ∧
      vgs.find? (fun g ↦ g.name == nm) = some vg ∧
      vg.name = g.name ∧ vg.params = g.params ∧ reservedFree g.body = true ∧
      Selects fam k (.var rvDatabase) g.body vg.body := by
  induction hg with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons g vg rest vrest hr _ ih =>
      obtain ⟨hn, hp, hf, hb⟩ := hr
      by_cases hm : g.name = nm
      · right
        exact ⟨g, vg, by simp [List.find?, hm], by simp [List.find?, hn, hm], hn, hp, hf, hb⟩
      · have h1 : (g.name == nm) = false := by simpa using hm
        have h2 : (vg.name == nm) = false := by simpa [hn] using hm
        simp only [List.find?, h1, h2]
        exact ih

theorem agree_call {ctx : Context} {vctx : VContext} {δ : GExpr} (hA : Agree ctx vctx δ)
    (g : PPMGadget) (vg : VGadget) (hp : vg.params = g.params) (args : List GExpr)
    (hargs : args.all free = true) :
    Agree (ctx.called g args MapExpr.idM) (vctx.called vg args δ) (.var rvDatabase) := by
  have hmap : args.map vctx.eval = args.map ctx.index := by
    apply List.map_congr_left
    intro e he
    exact eval_free hA (List.all_eq_true.mp hargs e he)
  refine ⟨?_, hA.2.1, fun i ↦ ?_⟩
  · simp only [VContext.called, Context.called, hp, hmap, hA.1]
  · simp only [Context.called, mapAt, MapExpr.idM, VContext.eval, VContext.scope,
      VContext.called]
    simp [NExpr.eval, hA.2.2]
    rfl

/-- **L4 is sound.**  At every call budget, the VQEC semantics of a selected program equals
the source semantics, for the canonical density algebras. -/
theorem sound (fam : String) {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelect fam k gs vgs) (fuel : Nat) :
    ∀ {δ : GExpr} {p : QParamPPMAST} {v : VProg}, Selects fam k δ p v → reservedFree p = true →
      ∀ ctx vctx, Agree ctx vctx δ →
        veval (vLeaf dataCapacity logicalWidth k) vgs fuel vctx v =
          eval (CanonicalPreparation.sourceLeaf dataCapacity logicalWidth) gs fuel ctx p := by
  induction fuel with
  | zero =>
      intro δ p v h hfree ctx vctx hA
      exact evalBody_sound fam _ _ (fun _ _ _ _ _ _ _ ↦ rfl) h hfree ctx vctx hA
  | succ fuel ih =>
      intro δ p v h hfree ctx vctx hA
      apply evalBody_sound fam _ _ ?_ h hfree ctx vctx hA
      intro ctx₁ vctx₁ δ₁ nm args hA₁ hargs
      funext s
      rcases find_selected hg nm with ⟨h1, h2⟩ | ⟨g, vg, h1, h2, _, hp, hf, hb⟩
      · simp only [h1, h2]
      · simp only [h1, h2, hp]
        split
        · exact congrFun (ih hb hf _ _ (agree_call hA₁ g vg hp args hargs)) s
        · rfl

/-- The program body starts at the identity placement and data base `0`. -/
theorem agree_start (env : VarEnv) (aenv : ArrEnv) :
    Agree { env := env, aenv := aenv } { env := env, aenv := aenv, base := 0 } (.lit 0) := by
  refine ⟨rfl, rfl, fun i ↦ ?_⟩
  simp [VContext.eval, NExpr.eval]

end FormalRV.Compile.Passes.Select
