import FormalRV.Compile.Passes.Select.SelectSound
import FormalRV.Verifier.ProofGate

/-!
# Selection over a layout of several code families: rules and meaning

The layouts, modes and operand map of the selection pass, its rules, the semantics of its output
over a layout at a parameter point, and the obligation `InFamilies` with its decider.
`SelectLayout` proves the pass sound.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.Core.Symbolic (ScalarEnv NExpr)
open FormalRV.Compile.CanonicalSourceExecution (Word product sourceWord sourceWords)
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-! ## §1. Layouts, modes and the operand map -/

/-- One family of a layout: its name, logical qubits per block and wire range `[lo, hi)`,
the endpoints over the program's parameters. -/
structure FamRange where
  fam : String
  k : Nat
  lo : GExpr
  hi : GExpr
  deriving DecidableEq, Repr

/-- A symbolic layout.  (Named `FamLayout`: `FormalRV.Compile.Passes.Layout` is already a
namespace.) -/
abbrev FamLayout := List FamRange

def FamLayout.lookup (L : FamLayout) (F : String) : Option FamRange :=
  L.find? (fun fr ↦ fr.fam == F)

/-- How a unit's data operands are mapped. -/
inductive Mode where
  | global
  | placed (F : String)
  | free
  deriving DecidableEq, Repr

/-- The data base a unit of this mode is selected at. -/
def Mode.base : Mode → GExpr
  | .placed _ => .var rvDatabase
  | _ => .lit 0

/-- The enclosing loop binders and their ranges, innermost first, as `Lower_select` keeps them. -/
abbrev Binders := List (String × GExpr × GExpr)

/-- The compiler's family choice for an absolute wire under its binders. -/
abbrev Chooser := Binders → GExpr → Option String

/-- `w ∸ lo`, written `w` when `lo` is the literal `0` (OCaml's `fold (Sub (w, Lit 0))`). -/
def localW (w : GExpr) : GExpr → GExpr
  | .lit 0 => w
  | lo => .sub w lo

/-- Family `fr`'s map of one factor at data base `δ`. -/
def famOperand (fr : FamRange) (δ : GExpr) (f : PFactorS) : Operand :=
  match f.reg with
  | .q => .data ⟨fr.fam, .div (localW (.add δ f.qubit) fr.lo) (.lit fr.k),
      .mod (localW (.add δ f.qubit) fr.lo) (.lit fr.k), f.kind, 0⟩
  | .anc => .port f.qubit f.kind

/-- The family of an absolute wire in a unit of mode `π`. -/
def famOf (L : FamLayout) (sel : Chooser) : Mode → Binders → GExpr → Option FamRange
  | .placed F, _, _ => L.lookup F
  | .global, bs, w => (sel bs w).bind L.lookup
  | .free, _, _ => none

/-- **The operand map `⟦·⟧_Σ`** over a layout. -/
def operandL (L : FamLayout) (sel : Chooser) (π : Mode) (bs : Binders) (δ : GExpr)
    (f : PFactorS) : Option Operand :=
  match f.reg with
  | .q => (famOf L sel π bs (.add δ f.qubit)).map fun fr ↦ famOperand fr δ f
  | .anc => some (.port f.qubit f.kind)

def operandsL (L : FamLayout) (sel : Chooser) (π : Mode) (bs : Binders) (δ : GExpr)
    (ps : List PFactorS) : Option (List Operand) :=
  ps.mapM (operandL L sel π bs δ)

/-- A syntactic zero (a subset of what OCaml's `fold` reduces to `Lit 0`). -/
def zeroB : GExpr → Bool
  | .lit 0 => true
  | .add a b => zeroB a && zeroB b
  | .mul a b => zeroB a || zeroB b
  | .sub a _ => zeroB a
  | .div a _ => zeroB a
  | .mod a _ => zeroB a
  | _ => false

theorem zeroB_eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) :
    ∀ e : GExpr, zeroB e = true → e.eval env aenv = 0
  | .lit 0, _ => rfl
  | .add a b, h => by
      simp only [zeroB, Bool.and_eq_true] at h
      simp only [NExpr.eval, zeroB_eval env aenv a h.1, zeroB_eval env aenv b h.2]
  | .mul a b, h => by
      simp only [zeroB, Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [NExpr.eval, zeroB_eval env aenv a h, Nat.zero_mul]
      · simp only [NExpr.eval, zeroB_eval env aenv b h, Nat.mul_zero]
  | .sub a _, h => by simp only [NExpr.eval, zeroB_eval env aenv a h, Nat.zero_sub]
  | .div a _, h => by simp only [NExpr.eval, zeroB_eval env aenv a h, Nat.zero_div]
  | .mod a _, h => by simp only [NExpr.eval, zeroB_eval env aenv a h, Nat.zero_mod]
  | .lit (_ + 1), h => by simp [zeroB] at h
  | .var _, h | .pow _ _, h | .idx _ _, h | .ifLt _ _ _ _, h | .tableMax _ _, h
  | .recBand _ _ _, h => by simp [zeroB] at h

/-- **Call admission** (`Lower_select`'s S-Call with `Data_footprint`'s modes): a placed
callee from a global unit, or from a unit placed in the same family; a free callee from
anywhere; a global callee only from a global unit, unshifted. -/
def callAdm (μ : String → Mode) (π : Mode) (δ : GExpr) (g : String) : Bool :=
  match μ g, π with
  | .free, _ => true
  | .placed _, .global => true
  | .placed F, .placed F' => F == F'
  | .global, .global => zeroB δ
  | _, _ => false

/-! ## §2. The rules and the function -/

/-- **The rules of L4 over a layout.**  `π` is the unit's mode, `bs` the enclosing binders. -/
inductive SelectsL (L : FamLayout) (sel : Chooser) (μ : String → Mode) (π : Mode) :
    Binders → GExpr → QParamPPMAST → VProg → Prop where
  | nop {bs : Binders} {δ : GExpr} : SelectsL L sel μ π bs δ .nop .skip
  | app {bs : Binders} {δ : GExpr} {a b : QParamPPMAST} {a' b' : VProg} :
      SelectsL L sel μ π bs δ a a' → SelectsL L sel μ π bs δ b b' →
      SelectsL L sel μ π bs δ (.app a b) (.seq a' b')
  | forRange {bs : Binders} {δ : GExpr} {v : String} {lo hi : GExpr} {b : QParamPPMAST}
      {b' : VProg} :
      v ∉ δ.freeVars [] → SelectsL L sel μ π ((v, lo, hi) :: bs) δ b b' →
      SelectsL L sel μ π bs δ (.forRange v lo hi b) (.forRange v lo hi b')
  | forRangeDown {bs : Binders} {δ : GExpr} {v : String} {hi : GExpr} {b : QParamPPMAST}
      {b' : VProg} :
      v ∉ δ.freeVars [] → SelectsL L sel μ π ((v, .lit 0, hi) :: bs) δ b b' →
      SelectsL L sel μ π bs δ (.forRangeDown v hi b) (.forDown v hi b')
  | ite {bs : Binders} {δ : GExpr} {p : GPred} {a b : QParamPPMAST} {a' b' : VProg} :
      SelectsL L sel μ π bs δ a a' → SelectsL L sel μ π bs δ b b' →
      SelectsL L sel μ π bs δ (.ite p a b) (.ite p a' b')
  | condFrame {bs : Binders} {δ : GExpr} {s : CSite} {ps : List PFactorS} {ops : List Operand} :
      operandsL L sel π bs δ ps = some ops →
      SelectsL L sel μ π bs δ (.cond s (.frameP ps)) (.leaf (.condFrame s ops))
  | cond {bs : Binders} {δ : GExpr} {s : CSite} {b : QParamPPMAST} {b' : VProg} :
      (∀ ps, b ≠ .frameP ps) → SelectsL L sel μ π bs δ b b' →
      SelectsL L sel μ π bs δ (.cond s b) (.guard s b')
  | embed {bs : Binders} {δ e : GExpr} {b : QParamPPMAST} {b' : VProg} :
      SelectsL L sel μ π bs (.add δ e) b b' → SelectsL L sel μ π bs δ (.embed e b) b'
  | call {bs : Binders} {δ : GExpr} {g : String} {args : List GExpr} :
      callAdm μ π δ g = true →
      SelectsL L sel μ π bs δ (.call g args MapExpr.idM) (.call g args δ)
  | measP {bs : Binders} {δ : GExpr} {ps : List PFactorS} {d : CSite} {ops : List Operand} :
      operandsL L sel π bs δ ps = some ops →
      SelectsL L sel μ π bs δ (.measP ps d) (.leaf (.measure ops d))
  | frameP {bs : Binders} {δ : GExpr} {ps : List PFactorS} {ops : List Operand} :
      operandsL L sel π bs δ ps = some ops →
      SelectsL L sel μ π bs δ (.frameP ps) (.leaf (.frame ops))
  | prepMagic {bs : Binders} {δ : GExpr} {sp : MagicSpecies} {d : GExpr} :
      SelectsL L sel μ π bs δ (.prepMagic sp d) (.leaf (.prepare sp d))
  | ppmRot {bs : Binders} {δ : GExpr} {ng : Bool} {ps : List PFactorS}
      {exp magic al ah cl ch : GExpr} {ops : List Operand} :
      operandsL L sel π bs δ ps = some ops →
      SelectsL L sel μ π bs δ (.ppmRot ng ps exp magic al ah cl ch)
        (.leaf (.rotate ng ops exp magic al ah cl ch))

/-- L4 over a layout, as it runs. -/
def selectL (L : FamLayout) (sel : Chooser) (μ : String → Mode) (π : Mode) :
    Binders → GExpr → QParamPPMAST → Option VProg
  | _, _, .nop => some .skip
  | bs, δ, .app a b => do return .seq (← selectL L sel μ π bs δ a) (← selectL L sel μ π bs δ b)
  | bs, δ, .forRange v lo hi b =>
      if (δ.freeVars []).contains v then none
      else (selectL L sel μ π ((v, lo, hi) :: bs) δ b).map (.forRange v lo hi)
  | bs, δ, .forRangeDown v hi b =>
      if (δ.freeVars []).contains v then none
      else (selectL L sel μ π ((v, .lit 0, hi) :: bs) δ b).map (.forDown v hi)
  | bs, δ, .ite p a b => do return .ite p (← selectL L sel μ π bs δ a) (← selectL L sel μ π bs δ b)
  | bs, δ, .cond s b =>
      match b with
      | .frameP ps => (operandsL L sel π bs δ ps).map fun ops ↦ .leaf (.condFrame s ops)
      | _ => (selectL L sel μ π bs δ b).map (.guard s)
  | bs, δ, .embed e b => selectL L sel μ π bs (.add δ e) b
  | _, δ, .call g args m =>
      if m = MapExpr.idM ∧ callAdm μ π δ g = true then some (.call g args δ) else none
  | bs, δ, .measP ps d => (operandsL L sel π bs δ ps).map fun ops ↦ .leaf (.measure ops d)
  | bs, δ, .frameP ps => (operandsL L sel π bs δ ps).map fun ops ↦ .leaf (.frame ops)
  | _, _, .prepMagic sp d => some (.leaf (.prepare sp d))
  | bs, δ, .ppmRot ng ps exp magic al ah cl ch =>
      (operandsL L sel π bs δ ps).map fun ops ↦ .leaf (.rotate ng ops exp magic al ah cl ch)
  | _, _, _ => none

section Rules

variable {L : FamLayout} {sel : Chooser} {μ : String → Mode} {π : Mode}

theorem selectL_sound_rules :
    ∀ (bs : Binders) (δ : GExpr) (p : QParamPPMAST) (v : VProg),
      selectL L sel μ π bs δ p = some v → SelectsL L sel μ π bs δ p v
  | _, _, .nop, v, h => by cases h; exact .nop
  | bs, δ, .app a b, v, h => by
      simp only [selectL, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      exact .app (selectL_sound_rules bs δ a a' ha) (selectL_sound_rules bs δ b b' hb)
  | bs, δ, .forRange w lo hi b, v, h => by
      simp only [selectL] at h
      split at h
      · cases h
      · rename_i hv
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .forRange (by simpa using hv) (selectL_sound_rules _ δ b b' hb)
  | bs, δ, .forRangeDown w hi b, v, h => by
      simp only [selectL] at h
      split at h
      · cases h
      · rename_i hv
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .forRangeDown (by simpa using hv) (selectL_sound_rules _ δ b b' hb)
  | bs, δ, .ite p a b, v, h => by
      simp only [selectL, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      exact .ite (selectL_sound_rules bs δ a a' ha) (selectL_sound_rules bs δ b b' hb)
  | bs, δ, .cond s b, v, h => by
      cases b with
      | frameP ps =>
          simp only [selectL] at h
          obtain ⟨ops, hops, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .condFrame hops
      | _ =>
          simp only [selectL] at h
          obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .cond (by intro ps hps; cases hps) (selectL_sound_rules bs δ _ b' hb)
  | bs, δ, .embed e b, v, h => .embed (selectL_sound_rules bs (.add δ e) b v h)
  | bs, δ, .call g args m, v, h => by
      simp only [selectL] at h
      split at h
      · rename_i hm; obtain ⟨hm, ha⟩ := hm; subst hm; cases h; exact .call ha
      · cases h
  | bs, δ, .measP ps d, v, h => by
      simp only [selectL] at h
      obtain ⟨ops, hops, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .measP hops
  | bs, δ, .frameP ps, v, h => by
      simp only [selectL] at h
      obtain ⟨ops, hops, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .frameP hops
  | bs, δ, .prepMagic sp d, v, h => by cases h; exact .prepMagic
  | bs, δ, .ppmRot ng ps exp magic al ah cl ch, v, h => by
      simp only [selectL] at h
      obtain ⟨ops, hops, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .ppmRot hops
  | _, _, .meas _ _, _, h => by cases h
  | _, _, .forRangeH _ _ _ _, _, h => by cases h
  | _, _, .gate _, _, h => by cases h
  | _, _, .rot _, _, h => by cases h
  | _, _, .frameC _, _, h => by cases h
  | _, _, .parityC _ _ _ _ _, _, h => by cases h
  -- refused by `selectL`'s wildcard: VQEC has no `|AutoCCZ>` request and no negated guard yet
  | _, _, .prepAutoCcz _, _, h => by cases h
  | _, _, .condNot _ _, _, h => by cases h

theorem rules_selectL {bs : Binders} {δ : GExpr} {p : QParamPPMAST} {v : VProg}
    (h : SelectsL L sel μ π bs δ p v) : selectL L sel μ π bs δ p = some v := by
  induction h with
  | nop => rfl
  | app _ _ iha ihb => simp [selectL, iha, ihb]
  | forRange hv _ ih => simp [selectL, hv, ih]
  | forRangeDown hv _ ih => simp [selectL, hv, ih]
  | ite _ _ iha ihb => simp [selectL, iha, ihb]
  | condFrame hops => simp [selectL, hops]
  | @cond bs δ s b b' hnf _ ih =>
      have hc : selectL L sel μ π bs δ (.cond s b) = (selectL L sel μ π bs δ b).map (.guard s) := by
        cases b with
        | frameP ps => exact absurd rfl (hnf ps)
        | _ => rfl
      rw [hc, ih]; rfl
  | embed _ ih => simpa [selectL] using ih
  | call ha => simp [selectL, ha]
  | measP hops => simp [selectL, hops]
  | frameP hops => simp [selectL, hops]
  | prepMagic => rfl
  | ppmRot hops => simp [selectL, hops]

/-- **The rules are exactly the function's graph.** -/
theorem selectL_iff {bs : Binders} {δ : GExpr} {p : QParamPPMAST} {v : VProg} :
    selectL L sel μ π bs δ p = some v ↔ SelectsL L sel μ π bs δ p v :=
  ⟨selectL_sound_rules bs δ p v, rules_selectL⟩

end Rules

/-- Gadget environments related by selection: each gadget selected in its own mode, at its
mode's data base. -/
def GadgetsSelectL (L : FamLayout) (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv)
    (vgs : List VGadget) : Prop :=
  List.Forall₂ (fun g vg ↦ vg.name = g.name ∧ vg.params = g.params ∧
    reservedFree g.body = true ∧ SelectsL L sel μ (μ g.name) [] (μ g.name).base g.body vg.body)
    gs vgs

/-- The gadgets, selected. -/
def selectGadgetsL (L : FamLayout) (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv) :
    Option (List VGadget) :=
  gs.mapM fun g ↦
    if reservedFree g.body then
      (selectL L sel μ (μ g.name) [] (μ g.name).base g.body).map fun b ↦ ⟨g.name, g.params, b⟩
    else none

theorem selectGadgetsL_sound {L : FamLayout} {sel : Chooser} {μ : String → Mode} :
    ∀ (gs : PPMGadgetEnv) (vgs : List VGadget), selectGadgetsL L sel μ gs = some vgs →
      GadgetsSelectL L sel μ gs vgs
  | [], vgs, h => by
      simp only [selectGadgetsL, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact .nil
  | g :: gs, vgs, h => by
      simp only [selectGadgetsL, List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨vg, hvg, vrest, hrest, rfl⟩ := h
      split at hvg
      · rename_i hr
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hvg
        exact .cons ⟨rfl, rfl, hr, selectL_iff.mp hb⟩ (selectGadgetsL_sound gs vrest hrest)
      · cases hvg

/-! ## §3. The VQEC semantics over a layout at a parameter point -/

/-- A family at a parameter point. -/
structure PFam where
  fam : String
  k : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

abbrev PLayout := List PFam

def PLayout.lookup (N : PLayout) (F : String) : Option PFam := N.find? (fun nf ↦ nf.fam == F)

/-- The layout at a parameter point. -/
def FamLayout.at (L : FamLayout) (env : VarEnv) (aenv : ArrEnv) : PLayout :=
  L.map fun fr ↦ ⟨fr.fam, fr.k, fr.lo.eval env aenv, fr.hi.eval env aenv⟩

section Semantics

variable (N : PLayout) (dataCapacity logicalWidth : Nat)

/-- The logical wire of an operand: family `F`'s block `b`, logical `l` is wire
`LO_F + b·k_F + l`, refused outside `[LO_F, HI_F)` and the canonical bounds. -/
def vWordL (ctx : VContext) : Operand → Option Word
  | .data f =>
      match N.lookup f.lfam with
      | none => none
      | some nf =>
          let wire := nf.lo + ctx.eval f.patch * nf.k + ctx.eval f.logical
          if wire < nf.hi ∧ wire < logicalWidth ∧ wire < dataCapacity then some (f.lkind, wire)
          else none
  | .port e kind =>
      let wire := dataCapacity + ctx.eval e
      if wire < logicalWidth then some (kind, wire) else none

def vWordsL (ctx : VContext) (ops : List Operand) : Option (List Word) :=
  ops.mapM (vWordL N dataCapacity logicalWidth ctx)

noncomputable def vFrameL (ops : List Operand) (ctx : VContext)
    (s : State (Density logicalWidth)) : Result (Density logicalWidth) :=
  match vWordsL N dataCapacity logicalWidth ctx ops with
  | none => .error .unsupportedLeaf
  | some words =>
      let F := product logicalWidth words
      .ok [{ s with quantum := F * s.quantum * F.conjTranspose }]

noncomputable def vBaseL (ctx : VContext) : VLeaf → Step (Density logicalWidth)
  | .measure ops dst, s =>
      match vWordsL N dataCapacity logicalWidth ctx ops with
      | none => .error .unsupportedLeaf
      | some words => sourceMeasurement (sourcePlan (product logicalWidth words))
          dst.reg (ctx.eval dst.idx) s
  | .frame ops, s => vFrameL N dataCapacity logicalWidth ops ctx s
  | .condFrame site ops, s =>
      if s.records site.reg (ctx.eval site.idx) then vFrameL N dataCapacity logicalWidth ops ctx s
      else pureStep s
  | .prepare sp slot, s =>
      match CanonicalPreparation.carrier dataCapacity logicalWidth sp (ctx.eval slot) with
      | none => .error .unsupportedLeaf
      | some c => .ok [{ s with quantum := c.carrier.targetChannel s.quantum }]
  | _, _ => .error .unsupportedLeaf

noncomputable def runBaseL (ctx : VContext) : List VLeaf → Step (Density logicalWidth)
  | [] => pureStep
  | l :: ls => fun s ↦ follow (vBaseL N dataCapacity logicalWidth ctx l s) (runBaseL ctx ls)

noncomputable def runGItemsL (ctx : VContext) : List GItem → Step (Density logicalWidth)
  | [] => pureStep
  | .leaf l :: rest => fun s ↦
      follow (vBaseL N dataCapacity logicalWidth ctx l s) (runGItemsL ctx rest)
  | .guard site ls :: rest => fun s ↦
      follow (if s.records site.reg (ctx.eval site.idx) then
          runBaseL N dataCapacity logicalWidth ctx ls s
        else pureStep s) (runGItemsL ctx rest)

/-- The VQEC leaves over a layout: `vLeaf` with `vWordL` for `vWord`. -/
noncomputable def vLeafL : VLeafAlgebra (Density logicalWidth) := fun ctx l s ↦
  match l with
  | .measure ops dst =>
      match vWordsL N dataCapacity logicalWidth ctx ops with
      | none => .error .unsupportedLeaf
      | some words => sourceMeasurement (sourcePlan (product logicalWidth words))
          dst.reg (ctx.eval dst.idx) s
  | .frame ops => vFrameL N dataCapacity logicalWidth ops ctx s
  | .condFrame site ops =>
      if s.records site.reg (ctx.eval site.idx) then vFrameL N dataCapacity logicalWidth ops ctx s
      else pureStep s
  | .rotate ng ops exp _ _ _ _ _ =>
      match vWordsL N dataCapacity logicalWidth ctx ops with
      | none => .error .unsupportedLeaf
      | some target =>
          let U := FormalRV.PauliRotation.rotOf
            (FormalRV.Compile.RotationPrimitive.angle ng (ctx.eval exp))
            (product logicalWidth target)
          .ok [{ s with quantum := U * s.quantum * U.conjTranspose }]
  | .prepare sp slot =>
      match CanonicalPreparation.carrier dataCapacity logicalWidth sp (ctx.eval slot) with
      | none => .error .unsupportedLeaf
      | some c => .ok [{ s with quantum := c.carrier.targetChannel s.quantum }]
  | .readout slot kind dst =>
      match vWordsL N dataCapacity logicalWidth ctx [.port slot kind] with
      | none => .error .unsupportedLeaf
      | some words => sourceMeasurement (sourcePlan (product logicalWidth words))
          dst.reg (ctx.eval dst.idx) s
  | .fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      runBaseL N dataCapacity logicalWidth ctx (fusedLeaves g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) s
  | .fusedH c t h₁ p h₂ => runBaseL N dataCapacity logicalWidth ctx (fusedHLeaves c t h₁ p h₂) s
  | .hadamard q xFirst h => runBaseL N dataCapacity logicalWidth ctx (hadLeaves q xFirst h) s
  | .fusedPair c t u p a₃ r₆ r₇ =>
      runBaseL N dataCapacity logicalWidth ctx (pairLeaves c t u p a₃ r₆ r₇) s
  | .ccz a b c us ns => runGItemsL N dataCapacity logicalWidth ctx (cczGItems a b c us ns) s
  | .toffoli a b t pre x₁ us ns x₂ post =>
      runGItemsL N dataCapacity logicalWidth ctx (toffGItems a b t pre x₁ us ns x₂ post) s

end Semantics

/-! ## §4. The per-point obligation `InFamilies` and its decider -/

section Obligation

variable (L : FamLayout) (sel : Chooser) (N : PLayout) (dc : Nat)

/-- The check at one data operand: the chosen family exists at the point with the same `k`,
its endpoint `LO` evaluates here to its point value (no binder or formal captured it), and a
data wire (`w < dc`) lies in `[LO, HI)`. -/
def factorOK (vctx : VContext) (fr : FamRange) (w : GExpr) : Prop :=
  ∃ nf, N.lookup fr.fam = some nf ∧ nf.k = fr.k ∧ nf.lo = vctx.eval fr.lo ∧
    (vctx.eval w < dc → nf.lo ≤ vctx.eval w ∧ vctx.eval w < nf.hi)

def factorB (vctx : VContext) (fr : FamRange) (w : GExpr) : Bool :=
  match N.lookup fr.fam with
  | none => false
  | some nf => decide (nf.k = fr.k ∧ nf.lo = vctx.eval fr.lo ∧
      (vctx.eval w < dc → nf.lo ≤ vctx.eval w ∧ vctx.eval w < nf.hi))

theorem factorB_sound {vctx : VContext} {fr : FamRange} {w : GExpr}
    (h : factorB N dc vctx fr w = true) : factorOK N dc vctx fr w := by
  unfold factorB at h
  split at h
  · cases h
  · rename_i nf hnf
    exact ⟨nf, hnf, of_decide_eq_true h⟩

def factorsOK (π : Mode) (bs : Binders) (δ : GExpr) (vctx : VContext) (ps : List PFactorS) :
    Prop :=
  ∀ f ∈ ps, f.reg = .q → ∀ fr, famOf L sel π bs (.add δ f.qubit) = some fr →
    factorOK N dc vctx fr (.add δ f.qubit)

def factorsB (π : Mode) (bs : Binders) (δ : GExpr) (vctx : VContext) (ps : List PFactorS) :
    Bool :=
  ps.all fun f ↦ match f.reg with
    | .anc => true
    | .q => match famOf L sel π bs (.add δ f.qubit) with
      | none => true
      | some fr => factorB N dc vctx fr (.add δ f.qubit)

theorem factorsB_sound {π : Mode} {bs : Binders} {δ : GExpr} {vctx : VContext}
    {ps : List PFactorS} (h : factorsB L sel N dc π bs δ vctx ps = true) :
    factorsOK L sel N dc π bs δ vctx ps := by
  intro f hf hq fr hfr
  have := List.all_eq_true.mp h f hf
  simp only [hq, hfr] at this
  exact factorB_sound N dc this

/-- The callee context: formals bound to the actuals, the data base to the caller's `δ`. -/
def VContext.calledP (vctx : VContext) (params : List String) (args : List GExpr) (base : GExpr) :
    VContext :=
  { env := params.zip (args.map vctx.eval) ++ vctx.env, aenv := vctx.aenv, base := vctx.eval base }

/-- `InFamilies` of one body, given the obligation of its calls.  It walks the source as the
VQEC semantics runs it: loops at the point, the taken arm of an `if`, both outcomes of a
record guard. -/
def InFamBody (callOK : VContext → String → List GExpr → GExpr → Prop) (π : Mode) :
    Binders → GExpr → VContext → QParamPPMAST → Prop
  | bs, δ, vctx, .app a b =>
      InFamBody callOK π bs δ vctx a ∧ InFamBody callOK π bs δ vctx b
  | bs, δ, vctx, .forRange v lo hi b => ∀ i < vctx.eval hi - vctx.eval lo,
      InFamBody callOK π ((v, lo, hi) :: bs) δ
        { vctx with env := (v, vctx.eval lo + i) :: vctx.env } b
  | bs, δ, vctx, .forRangeDown v hi b => ∀ i < vctx.eval hi,
      InFamBody callOK π ((v, .lit 0, hi) :: bs) δ { vctx with env := (v, i) :: vctx.env } b
  | bs, δ, vctx, .ite p a b =>
      if p.eval vctx.scope vctx.aenv then InFamBody callOK π bs δ vctx a
      else InFamBody callOK π bs δ vctx b
  | bs, δ, vctx, .cond _ b => InFamBody callOK π bs δ vctx b
  | bs, δ, vctx, .condNot _ b => InFamBody callOK π bs δ vctx b
  | bs, δ, vctx, .embed e b => InFamBody callOK π bs (.add δ e) vctx b
  | _, δ, vctx, .call g args _ => callOK vctx g args δ
  | bs, δ, vctx, .measP ps _ => factorsOK L sel N dc π bs δ vctx ps
  | bs, δ, vctx, .frameP ps => factorsOK L sel N dc π bs δ vctx ps
  | bs, δ, vctx, .ppmRot _ ps _ _ _ _ _ _ => factorsOK L sel N dc π bs δ vctx ps
  | _, _, _, _ => True

/-- The obligation of a call at budget `n`: the callee body's, in the callee's mode. -/
def InFamCall (μ : String → Mode) (gs : PPMGadgetEnv) :
    Nat → VContext → String → List GExpr → GExpr → Prop
  | 0 => fun _ _ _ _ ↦ True
  | n + 1 => fun vctx g args δ ↦ ∀ pg, gs.find? (fun h ↦ h.name == g) = some pg →
      pg.params.length = args.length →
      InFamBody L sel N dc (InFamCall μ gs n) (μ g) [] (μ g).base
        (vctx.calledP pg.params args δ) pg.body

/-- **The per-point obligation** of a body at call budget `fuel`. -/
def InFamilies (μ : String → Mode) (gs : PPMGadgetEnv) (fuel : Nat) (π : Mode) (bs : Binders)
    (δ : GExpr) (vctx : VContext) (p : QParamPPMAST) : Prop :=
  InFamBody L sel N dc (InFamCall L sel N dc μ gs fuel) π bs δ vctx p

def famsBody (cb : VContext → String → List GExpr → GExpr → Bool) (π : Mode) :
    Binders → GExpr → VContext → QParamPPMAST → Bool
  | bs, δ, vctx, .app a b => famsBody cb π bs δ vctx a && famsBody cb π bs δ vctx b
  | bs, δ, vctx, .forRange v lo hi b => (List.range (vctx.eval hi - vctx.eval lo)).all fun i ↦
      famsBody cb π ((v, lo, hi) :: bs) δ { vctx with env := (v, vctx.eval lo + i) :: vctx.env } b
  | bs, δ, vctx, .forRangeDown v hi b => (List.range (vctx.eval hi)).all fun i ↦
      famsBody cb π ((v, .lit 0, hi) :: bs) δ { vctx with env := (v, i) :: vctx.env } b
  | bs, δ, vctx, .ite p a b =>
      if p.eval vctx.scope vctx.aenv then famsBody cb π bs δ vctx a else famsBody cb π bs δ vctx b
  | bs, δ, vctx, .cond _ b => famsBody cb π bs δ vctx b
  | bs, δ, vctx, .condNot _ b => famsBody cb π bs δ vctx b
  | bs, δ, vctx, .embed e b => famsBody cb π bs (.add δ e) vctx b
  | _, δ, vctx, .call g args _ => cb vctx g args δ
  | bs, δ, vctx, .measP ps _ => factorsB L sel N dc π bs δ vctx ps
  | bs, δ, vctx, .frameP ps => factorsB L sel N dc π bs δ vctx ps
  | bs, δ, vctx, .ppmRot _ ps _ _ _ _ _ _ => factorsB L sel N dc π bs δ vctx ps
  | _, _, _, _ => true

def famsCall (μ : String → Mode) (gs : PPMGadgetEnv) :
    Nat → VContext → String → List GExpr → GExpr → Bool
  | 0 => fun _ _ _ _ ↦ true
  | n + 1 => fun vctx g args δ ↦
      match gs.find? (fun h ↦ h.name == g) with
      | none => true
      | some pg =>
          if pg.params.length = args.length then
            famsBody L sel N dc (famsCall μ gs n) (μ g) [] (μ g).base
              (vctx.calledP pg.params args δ) pg.body
          else true

/-- **`InFamilies`, decided at the point.** -/
def famsB (μ : String → Mode) (gs : PPMGadgetEnv) (fuel : Nat) (π : Mode) (bs : Binders)
    (δ : GExpr) (vctx : VContext) (p : QParamPPMAST) : Bool :=
  famsBody L sel N dc (famsCall L sel N dc μ gs fuel) π bs δ vctx p

theorem famsBody_sound {cb : VContext → String → List GExpr → GExpr → Bool}
    {callOK : VContext → String → List GExpr → GExpr → Prop}
    (hcall : ∀ vctx g args δ, cb vctx g args δ = true → callOK vctx g args δ) (π : Mode) :
    ∀ (p : QParamPPMAST) (bs : Binders) (δ : GExpr) (vctx : VContext),
      famsBody L sel N dc cb π bs δ vctx p = true → InFamBody L sel N dc callOK π bs δ vctx p := by
  intro p
  induction p with
  | app a b iha ihb =>
      intro bs δ vctx h
      simp only [famsBody, Bool.and_eq_true] at h
      exact ⟨iha _ _ _ h.1, ihb _ _ _ h.2⟩
  | forRange v lo hi b ih =>
      intro bs δ vctx h
      simp only [famsBody, List.all_eq_true, List.mem_range] at h
      exact fun i hi ↦ ih _ _ _ (h i hi)
  | forRangeDown v hi b ih =>
      intro bs δ vctx h
      simp only [famsBody, List.all_eq_true, List.mem_range] at h
      exact fun i hi ↦ ih _ _ _ (h i hi)
  | ite p a b iha ihb =>
      intro bs δ vctx h
      simp only [famsBody] at h
      simp only [InFamBody]
      split
      · rename_i hp; rw [ite_eq_left hp] at h; exact iha _ _ _ h
      · rename_i hp; rw [ite_eq_right hp] at h; exact ihb _ _ _ h
  | cond s b ih => intro bs δ vctx h; exact ih _ _ _ h
  | condNot s b ih => intro bs δ vctx h; exact ih _ _ _ h
  | embed e b ih => intro bs δ vctx h; exact ih _ _ _ h
  | call g args m => intro bs δ vctx h; exact hcall _ _ _ _ h
  | measP ps d => intro bs δ vctx h; exact factorsB_sound L sel N dc h
  | frameP ps => intro bs δ vctx h; exact factorsB_sound L sel N dc h
  | ppmRot ng ps exp magic al ah cl ch => intro bs δ vctx h; exact factorsB_sound L sel N dc h
  | gate _ | rot _ | meas _ _ | frameC _ | prepMagic _ _ | parityC _ _ _ _ _ | nop
  | prepAutoCcz _ =>
      intro _ _ _ _; trivial
  | forRangeH _ _ _ _ _ => intro _ _ _ _; trivial

theorem famsCall_sound (μ : String → Mode) (gs : PPMGadgetEnv) :
    ∀ (n : Nat) (vctx : VContext) (g : String) (args : List GExpr) (δ : GExpr),
      famsCall L sel N dc μ gs n vctx g args δ = true → InFamCall L sel N dc μ gs n vctx g args δ
  | 0, _, _, _, _, _ => trivial
  | n + 1, vctx, g, args, δ, h => by
      intro pg hpg hlen
      have h' : famsBody L sel N dc (famsCall L sel N dc μ gs n) (μ g) [] (μ g).base
          (vctx.calledP pg.params args δ) pg.body = true := by
        simpa [famsCall, hpg, hlen] using h
      exact famsBody_sound L sel N dc (famsCall_sound μ gs n) _ _ _ _ _ h'

/-- **The decider is sound.** -/
theorem famsB_sound {μ : String → Mode} {gs : PPMGadgetEnv} {fuel : Nat} {π : Mode}
    {bs : Binders} {δ : GExpr} {vctx : VContext} {p : QParamPPMAST}
    (h : famsB L sel N dc μ gs fuel π bs δ vctx p = true) :
    InFamilies L sel N dc μ gs fuel π bs δ vctx p :=
  famsBody_sound L sel N dc (famsCall_sound L sel N dc μ gs fuel) π p bs δ vctx h

end Obligation

/-! ## §5. Agreement and the operand lemma -/

/-- The source and VQEC contexts agree: same scalars and tables, and, outside a free unit, the
source placement is the shift by the data base. -/
def AgreeL (π : Mode) (ctx : Context) (vctx : VContext) (δ : GExpr) : Prop :=
  vctx.env = ctx.env ∧ vctx.aenv = ctx.aenv ∧
    (π ≠ .free → ∀ i, ctx.place i = some (vctx.eval δ + i))

theorem eval_free_w {ctx : Context} {vctx : VContext} (he : vctx.env = ctx.env)
    (ha : vctx.aenv = ctx.aenv) {e : GExpr} (hf : free e = true) : vctx.eval e = ctx.index e := by
  simp only [VContext.eval, VContext.scope, Context.index, he, ha]
  exact eval_cons_absent _ e _ _ _ (free_spec hf)

theorem pred_free_w {ctx : Context} {vctx : VContext} (he : vctx.env = ctx.env)
    (ha : vctx.aenv = ctx.aenv) {p : GPred} (hp : predFree p = true) :
    p.eval vctx.scope vctx.aenv = p.eval ctx.env ctx.aenv := by
  have h := fun (e : GExpr) (hf : free e = true) ↦ eval_free_w he ha hf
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

theorem eval_localW (c : VContext) (w lo : GExpr) :
    c.eval (localW w lo) = c.eval w - c.eval lo := by
  unfold localW
  split
  · simp [VContext.eval, NExpr.eval]
  · rfl

theorem wire_split (lo W k : Nat) : lo + (W - lo) / k * k + (W - lo) % k = lo + (W - lo) := by
  rw [Nat.add_assoc, Nat.div_add_mod']

section Operands

variable {L : FamLayout} {sel : Chooser} {N : PLayout} {dc lw : Nat}

/-- **The operand lemma.**  The selected operand denotes the source factor's logical wire, given
the point check at that factor. -/
theorem vWordL_operandL {π : Mode} {bs : Binders} {δ : GExpr} {ctx : Context} {vctx : VContext}
    (hA : AgreeL π ctx vctx δ) (f : PFactorS) (o : Operand)
    (ho : operandL L sel π bs δ f = some o) (hf : free f.qubit = true)
    (hok : f.reg = .q → ∀ fr, famOf L sel π bs (.add δ f.qubit) = some fr →
      factorOK N dc vctx fr (.add δ f.qubit)) :
    vWordL N dc lw vctx o = sourceWord dc lw ctx f := by
  have he := eval_free_w hA.1 hA.2.1 hf
  obtain ⟨q, kind, reg⟩ := f
  cases reg with
  | anc =>
      simp only [operandL, Option.some.injEq] at ho
      subst ho
      simp only [vWordL, sourceWord, Context.site, he, Except.toOption]
      simp
  | q =>
      simp only [operandL] at ho
      obtain ⟨fr, hfr, rfl⟩ := Option.map_eq_some_iff.mp ho
      have hπ : π ≠ .free := by
        rintro rfl; simp [famOf] at hfr
      obtain ⟨nf, hlook, hk, hlo, hin⟩ := hok rfl fr hfr
      have hW : vctx.eval (.add δ q) = vctx.eval δ + ctx.index q := by
        rw [← he]; rfl
      rw [hW] at hin
      have hplace := hA.2.2 hπ (ctx.index q)
      have hwire : nf.lo + vctx.eval (.div (localW (.add δ q) fr.lo) (.lit fr.k)) * nf.k +
          vctx.eval (.mod (localW (.add δ q) fr.lo) (.lit fr.k)) =
          nf.lo + (vctx.eval δ + ctx.index q - nf.lo) := by
        have h1 : vctx.eval (.div (localW (.add δ q) fr.lo) (.lit fr.k)) =
            vctx.eval (localW (.add δ q) fr.lo) / fr.k := rfl
        have h2 : vctx.eval (.mod (localW (.add δ q) fr.lo) (.lit fr.k)) =
            vctx.eval (localW (.add δ q) fr.lo) % fr.k := rfl
        rw [h1, h2, eval_localW, hW, ← hlo, hk, wire_split]
      simp only [famOperand, vWordL, hlook, hwire, sourceWord, Context.site, hplace,
        Except.toOption]
      by_cases hd : vctx.eval δ + ctx.index q < dc
      · obtain ⟨hl, hh⟩ := hin hd
        have hx : nf.lo + (vctx.eval δ + ctx.index q - nf.lo) = vctx.eval δ + ctx.index q := by
          omega
        rw [hx]
        simp [hh, hd]
      · have h1 : ¬ nf.lo + (vctx.eval δ + ctx.index q - nf.lo) < dc := by omega
        simp [h1, hd]

theorem vWordsL_operandsL {π : Mode} {bs : Binders} {δ : GExpr} {ctx : Context}
    {vctx : VContext} (hA : AgreeL π ctx vctx δ) :
    ∀ (ps : List PFactorS) (ops : List Operand), operandsL L sel π bs δ ps = some ops →
      factorsFree ps = true → factorsOK L sel N dc π bs δ vctx ps →
      vWordsL N dc lw vctx ops = sourceWords dc lw ctx ps
  | [], ops, h, _, _ => by
      simp only [operandsL, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; rfl
  | f :: ps, ops, h, hfree, hok => by
      simp only [operandsL, List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨o, ho, os, hos, rfl⟩ := h
      simp only [factorsFree, List.all_cons, Bool.and_eq_true] at hfree
      have ih := vWordsL_operandsL hA ps os hos hfree.2
        (fun g hg ↦ hok g (List.mem_cons_of_mem f hg))
      have h1 := vWordL_operandL (N := N) (dc := dc) (lw := lw) hA f o ho hfree.1
        (hok f (List.mem_cons.mpr (Or.inl rfl)))
      simp only [vWordsL, sourceWords] at ih
      simp only [vWordsL, sourceWords, List.mapM_cons, h1, ih]

theorem frame_eqL {ops : List Operand} {ctx : Context} {vctx : VContext} {ps : List PFactorS}
    (hw : vWordsL N dc lw vctx ops = sourceWords dc lw ctx ps) (s : State (Density lw)) :
    vFrameL N dc lw ops vctx s =
      CanonicalSourceExecution.sourceLeaf dc lw ctx (.frameP ps) s := by
  simp only [vFrameL, hw, CanonicalSourceExecution.sourceLeaf]
  cases sourceWords dc lw ctx ps <;> rfl

end Operands

end FormalRV.Compile.Passes.Select
