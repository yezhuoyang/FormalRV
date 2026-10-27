import FormalRV.Compile.Passes.Select.SelectSound
import FormalRV.Verifier.ProofGate

/-!
# L4 over a multi-family layout: operand selection with symbolic family ranges

Design: `docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §3 P2 and §5 (staging step 4), and
`docs/design/QPPM_TO_QEC_PASSES.md` §3.2 and §8.1.  OCaml twin: `Code_layout.place`,
`Code_layout.resolve`, `Data_footprint.assign` and `Lower_select.operand`.

A layout `L` is a list of families `(F, k, LO, HI)`, the endpoints expressions over the
program's parameters.  Every gadget has a mode `μ g`:

* `placed F` — its body reads data wire `rv_database + w`, and maps it by `F`'s own map
  `w ↦ (F, (w ∸ LO_F)/k_F, (w ∸ LO_F) mod k_F)`;
* `global` — its wires are absolute (data base `0`), and each operand takes the family the
  compiler chose for it (`sel`, the interval analysis of `Code_layout.resolve`);
* `free` — it addresses no data wire.

The program body is `global`.  The family choice and the footprint analysis are the compiler's
and are not trusted: Lean checks at the parameter point, at every data operand the selected
program reaches, that the chosen family's range holds the wire and that its endpoint has its
point value (`InFamilies`, decided by `famsB`).  No symbolic inequality is proved here.

* `selectL_iff`: the rules `SelectsL` are exactly the graph of the function `selectL`.
* `soundL`: the VQEC semantics over the layout (`vLeafL`, family `F`'s operand `(b, l)` is
  wire `LO_F + b·k_F + l`, refused outside `[LO_F, HI_F)`) of a selected program equals the
  source semantics, at every call budget.
* `placed_eq_global`, `operand_is_global`: on a well-formed layout at a point, a placed map
  agrees with the global map on every wire the family holds.  `block_lt`: the block index is
  below the family's block count.  `placeL_eq`: family `i` starts at `Σ_{j<i} (HI_j − LO_j)`.
* `sound_of_soundL`: `SelectSound.sound`'s exact statement, derived from `soundL` with the one
  family `[(fam, k, 0, dataCapacity)]`.  The single-family pass is an instance.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.Symbolic (ScalarEnv NExpr)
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
  -- ⚠ refused by `selectL`'s wildcard: VQEC has no `|AutoCCZ>` request and no negated guard yet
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
            (FormalRV.Compile.RotationPrimitive.angle ng (ctx.eval exp)) (product logicalWidth target)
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
      · rename_i hp; rw [if_pos hp] at h; exact iha _ _ _ h
      · rename_i hp; rw [if_neg hp] at h; exact ihb _ _ _ h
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
  vctx.env = ctx.env ∧ vctx.aenv = ctx.aenv ∧ (π ≠ .free → ∀ i, ctx.place i = some (vctx.eval δ + i))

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

/-! ## §6. Soundness -/

theorem agreeL_bind {π : Mode} {ctx : Context} {vctx : VContext} {δ : GExpr}
    (hA : AgreeL π ctx vctx δ) (v : String) (hv : v ∉ δ.freeVars []) (hvr : v ≠ rvDatabase)
    (x : Nat) :
    AgreeL π { ctx with env := (v, x) :: ctx.env } { vctx with env := (v, x) :: vctx.env } δ := by
  refine ⟨by simp [hA.1], hA.2.1, fun hπ ↦ ?_⟩
  exact (agree_bind ⟨hA.1, hA.2.1, hA.2.2 hπ⟩ v hv hvr x).2.2

theorem agreeL_embed {π : Mode} {ctx : Context} {vctx : VContext} {δ e : GExpr}
    (hA : AgreeL π ctx vctx δ) (he : free e = true) :
    AgreeL π (ctx.embedded e) vctx (δ.add e) := by
  refine ⟨hA.1, hA.2.1, fun hπ ↦ ?_⟩
  exact (agree_embed ⟨hA.1, hA.2.1, hA.2.2 hπ⟩ he).2.2

theorem eval_var_rv (c : VContext) : c.eval (.var rvDatabase) = c.base := by
  simp [VContext.eval, VContext.scope, NExpr.eval]

/-- **The callee agrees** in its own mode, for every admitted call. -/
theorem agreeL_call {π : Mode} {ctx : Context} {vctx : VContext} {δ : GExpr}
    (hA : AgreeL π ctx vctx δ) (μ : String → Mode) (nm : String)
    (hadm : callAdm μ π δ nm = true) (g : PPMGadget) (vg : VGadget) (hp : vg.params = g.params)
    (args : List GExpr) (hargs : args.all free = true) :
    AgreeL (μ nm) (ctx.called g args MapExpr.idM) (vctx.called vg args δ) (μ nm).base := by
  have hmap : args.map vctx.eval = args.map ctx.index := by
    apply List.map_congr_left
    intro e he
    exact eval_free_w hA.1 hA.2.1 (List.all_eq_true.mp hargs e he)
  refine ⟨?_, hA.2.1, fun hμ ↦ ?_⟩
  · simp only [VContext.called, Context.called, hp, hmap, hA.1]
  · have hπ : π ≠ .free := by
      rintro rfl
      simp only [callAdm] at hadm
      split at hadm <;> simp_all
    have hAg : Agree ctx vctx δ := ⟨hA.1, hA.2.1, hA.2.2 hπ⟩
    have hc := (agree_call hAg g vg hp args hargs).2.2
    intro i
    rw [hc i]
    cases hm : μ nm with
    | free => exact absurd hm hμ
    | placed F => rfl
    | global =>
        simp only [callAdm, hm] at hadm
        cases π with
        | global =>
            have hz : vctx.eval δ = 0 := zeroB_eval _ _ δ hadm
            simp only [Mode.base, eval_var_rv, VContext.called, hz]
            simp [VContext.eval, NExpr.eval]
        | placed _ => simp at hadm
        | free => exact absurd rfl hπ

theorem runIndices_congr_mem {α : Type*} (f g : Nat → Step α) :
    ∀ (is : List Nat), (∀ i ∈ is, f i = g i) → runIndices f is = runIndices g is
  | [], _ => rfl
  | i :: is, h => by
      funext s
      simp only [runIndices]
      rw [h i (List.mem_cons.mpr (Or.inl rfl)),
        runIndices_congr_mem f g is (fun j hj ↦ h j (List.mem_cons_of_mem i hj))]

section Sound

variable {L : FamLayout} {sel : Chooser} {μ : String → Mode} {N : PLayout} {dc lw : Nat}

/-- **Structural soundness.**  Given call algebras that agree on agreeing contexts at admitted
calls, every derivation preserves the body semantics wherever the obligation holds. -/
theorem evalBodyL_sound (ca : CallAlgebra (Density lw)) (cb : VCallAlgebra (Density lw))
    (callOK : VContext → String → List GExpr → GExpr → Prop)
    (hcall : ∀ π ctx vctx δ name args, AgreeL π ctx vctx δ → callAdm μ π δ name = true →
      args.all free = true → callOK vctx name args δ →
      cb vctx name args δ = ca ctx name args MapExpr.idM)
    {π : Mode} {bs : Binders} {δ : GExpr} {p : QParamPPMAST} {v : VProg}
    (h : SelectsL L sel μ π bs δ p v) :
    reservedFree p = true → ∀ ctx vctx, AgreeL π ctx vctx δ →
      InFamBody L sel N dc callOK π bs δ vctx p →
      vevalBody (vLeafL N dc lw) cb vctx v =
        evalBody (CanonicalPreparation.sourceLeaf dc lw) ca ctx p := by
  induction h with
  | nop => intro _ _ _ _ _; rfl
  | app _ _ iha ihb =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, evalBody, iha hfree.1 ctx vctx hA hok.1, ihb hfree.2 ctx vctx hA hok.2]
  | @forRange bs δ w lo hi b b' hw _ ih =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfree
      obtain ⟨⟨⟨hwr, hlo⟩, hhi⟩, hb⟩ := hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, evalBody]
      rw [eval_free_w hA.1 hA.2.1 hlo, eval_free_w hA.1 hA.2.1 hhi] at hok ⊢
      apply congrFun
      apply runIndices_congr_mem
      intro i hi
      exact ih hb _ _ (agreeL_bind hA w hw hwr (ctx.index lo + i)) (hok i (List.mem_range.mp hi))
  | @forRangeDown bs δ w hi b b' hw _ ih =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfree
      obtain ⟨⟨hwr, hhi⟩, hb⟩ := hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, evalBody]
      rw [eval_free_w hA.1 hA.2.1 hhi] at hok ⊢
      apply congrFun
      apply runIndices_congr_mem
      intro i hi
      exact ih hb _ _ (agreeL_bind hA w hw hwr i)
        (hok i (List.mem_range.mp (List.mem_reverse.mp hi)))
  | @ite bs δ pr a b a' b' _ _ iha ihb =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      have hp := pred_free_w hA.1 hA.2.1 hfree.1.1
      funext s
      simp only [vevalBody, evalBody, hp]
      rw [hp] at hok
      by_cases hc : pr.eval ctx.env ctx.aenv = true
      · rw [if_pos hc] at hok; rw [if_pos hc, if_pos hc]
        exact congrFun (iha hfree.1.2 ctx vctx hA hok) s
      · rw [if_neg hc] at hok; rw [if_neg hc, if_neg hc]
        exact congrFun (ihb hfree.2 ctx vctx hA hok) s
  | @condFrame bs δ site ps ops hops =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, vLeafL, evalBody, eval_free_w hA.1 hA.2.1 hfree.1]
      split
      · exact frame_eqL (vWordsL_operandsL hA ps ops hops hfree.2 hok) s
      · rfl
  | @cond bs δ site b b' _ _ ih =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, evalBody, eval_free_w hA.1 hA.2.1 hfree.1, ih hfree.2 ctx vctx hA hok]
  | @embed bs δ e b b' _ ih =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [evalBody]
      exact congrFun (ih hfree.2 _ _ (agreeL_embed hA hfree.1) hok) s
  | @call bs δ g args hadm =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      exact congrFun (hcall _ ctx vctx δ g args hA hadm hfree.1 hok) s
  | @measP bs δ ps d ops hops =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, vLeafL, evalBody, vWordsL_operandsL hA ps ops hops hfree.1 hok,
        eval_free_w hA.1 hA.2.1 hfree.2]
      rfl
  | @frameP bs δ ps ops hops =>
      intro hfree ctx vctx hA hok
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, vLeafL, evalBody]
      exact frame_eqL (vWordsL_operandsL hA ps ops hops hfree hok) s
  | @prepMagic bs δ sp d =>
      intro hfree ctx vctx hA _
      funext s
      simp only [vevalBody, vLeafL, evalBody, eval_free_w hA.1 hA.2.1 hfree]
      rfl
  | @ppmRot bs δ ng ps exp magic al ah cl ch ops hops =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, vLeafL, evalBody, vWordsL_operandsL hA ps ops hops hfree.1 hok,
        eval_free_w hA.1 hA.2.1 hfree.2]
      rfl

theorem find_selectedL {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelectL L sel μ gs vgs) (nm : String) :
    (gs.find? (fun g ↦ g.name == nm) = none ∧ vgs.find? (fun g ↦ g.name == nm) = none) ∨
    ∃ g vg, gs.find? (fun g ↦ g.name == nm) = some g ∧
      vgs.find? (fun g ↦ g.name == nm) = some vg ∧ g.name = nm ∧
      vg.name = g.name ∧ vg.params = g.params ∧ reservedFree g.body = true ∧
      SelectsL L sel μ (μ g.name) [] (μ g.name).base g.body vg.body := by
  induction hg with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons g vg rest vrest hr _ ih =>
      obtain ⟨hn, hp, hf, hb⟩ := hr
      by_cases hm : g.name = nm
      · right
        exact ⟨g, vg, by simp [List.find?, hm], by simp [List.find?, hn, hm], hm, hn, hp, hf, hb⟩
      · have h1 : (g.name == nm) = false := by simpa using hm
        have h2 : (vg.name == nm) = false := by simpa [hn] using hm
        simp only [List.find?, h1, h2]
        exact ih

/-- **L4 over a layout is sound.**  At every call budget, the VQEC semantics over the layout
at the point `N` of a selected program equals the source semantics, wherever the per-point
obligation `InFamilies` holds. -/
theorem soundL {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelectL L sel μ gs vgs) (fuel : Nat) :
    ∀ {π : Mode} {bs : Binders} {δ : GExpr} {p : QParamPPMAST} {v : VProg},
      SelectsL L sel μ π bs δ p v → reservedFree p = true →
      ∀ ctx vctx, AgreeL π ctx vctx δ → InFamilies L sel N dc μ gs fuel π bs δ vctx p →
        veval (vLeafL N dc lw) vgs fuel vctx v =
          eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p := by
  induction fuel with
  | zero =>
      intro π bs δ p v h hfree ctx vctx hA hok
      unfold InFamilies at hok
      exact evalBodyL_sound _ _ _ (fun _ _ _ _ _ _ _ _ _ _ ↦ rfl) h hfree ctx vctx hA hok
  | succ fuel ih =>
      intro π bs δ p v h hfree ctx vctx hA hok
      unfold InFamilies at hok
      apply evalBodyL_sound _ _ _ ?_ h hfree ctx vctx hA hok
      intro π₁ ctx₁ vctx₁ δ₁ nm args hA₁ hadm hargs hcall
      funext s
      rcases find_selectedL hg nm with ⟨h1, h2⟩ | ⟨g, vg, h1, h2, hnm, _, hp, hf, hb⟩
      · simp only [h1, h2]
      · simp only [h1, h2, hp]
        split
        · rename_i hlen
          have hA' := agreeL_call hA₁ μ nm hadm g vg hp args hargs
          have hok' := hcall g h1 hlen
          rw [hnm] at hb
          have hctx : vctx₁.called vg args δ₁ = vctx₁.calledP g.params args δ₁ := by
            simp [VContext.called, VContext.calledP, hp]
          rw [hctx] at hA' ⊢
          exact congrFun (ih hb hf _ _ hA' hok') s
        · rfl

/-- **The whole program**, decided: a body selected globally at data base `0`, gadgets selected
by `selectGadgetsL`, and the obligation decided at the point by `famsB`. -/
theorem soundL_program {gs : PPMGadgetEnv} {vgs : List VGadget} {p : QParamPPMAST} {v : VProg}
    (hgs : selectGadgetsL L sel μ gs = some vgs)
    (hp : selectL L sel μ .global [] (.lit 0) p = some v) (hfree : reservedFree p = true)
    (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (hfam : famsB L sel N dc μ gs fuel .global [] (.lit 0) { env := env, aenv := aenv, base := 0 } p
      = true) :
    veval (vLeafL N dc lw) vgs fuel { env := env, aenv := aenv, base := 0 } v =
      eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p :=
  soundL (selectGadgetsL_sound gs vgs hgs) fuel (selectL_iff.mp hp) hfree _ _
    (by
      have h := agree_start env aenv
      exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩)
    (famsB_sound L sel N dc hfam)

end Sound

/-! ## §7. The layout at a point: well-formedness, placed = global, blocks, bases -/

/-- Contiguous from wire `s`: each family starts where the previous one ended and is nonempty. -/
def PLayout.Contig : Nat → PLayout → Prop
  | _, [] => True
  | s, nf :: rest => nf.lo = s ∧ nf.lo < nf.hi ∧ PLayout.Contig nf.hi rest

def PLayout.contigB : Nat → PLayout → Bool
  | _, [] => true
  | s, nf :: rest => decide (nf.lo = s ∧ nf.lo < nf.hi) && PLayout.contigB nf.hi rest

theorem PLayout.contigB_sound : ∀ (s : Nat) (N : PLayout), PLayout.contigB s N = true →
    PLayout.Contig s N
  | _, [], _ => trivial
  | s, nf :: rest, h => by
      simp only [PLayout.contigB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, PLayout.contigB_sound nf.hi rest h.2⟩

/-- **Well-formed at a point**: nonempty, contiguous from wire `0` with nonempty and hence
disjoint ranges, distinct names, `k > 0`. -/
def PLayout.WF (N : PLayout) : Prop :=
  N ≠ [] ∧ PLayout.Contig 0 N ∧ (N.map PFam.fam).Nodup ∧ ∀ nf ∈ N, 0 < nf.k

def PLayout.wfB (N : PLayout) : Bool :=
  !N.isEmpty && PLayout.contigB 0 N && decide (N.map PFam.fam).Nodup && N.all (fun nf ↦ 0 < nf.k)

theorem PLayout.wfB_sound {N : PLayout} (h : N.wfB = true) : N.WF := by
  simp only [PLayout.wfB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hne, hc⟩, hnd⟩, hk⟩ := h
  exact ⟨hne, PLayout.contigB_sound 0 N hc, hnd, fun nf hm ↦ by simpa using hk nf hm⟩

/-- A symbolic layout is well-formed at a parameter point when its value there is. -/
def FamLayout.WFAt (L : FamLayout) (env : VarEnv) (aenv : ArrEnv) : Prop := (L.at env aenv).WF

theorem PLayout.contig_le {s : Nat} {N : PLayout} (h : PLayout.Contig s N) :
    ∀ nf ∈ N, s ≤ nf.lo := by
  induction N generalizing s with
  | nil => intro _ hm; simp at hm
  | cons x rest ih =>
      obtain ⟨hlo, hlt, hc⟩ := h
      intro nf hm
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have := ih hc nf hm; omega

/-- **Disjointness**: on a contiguous layout one wire lies in at most one family. -/
theorem PLayout.contig_unique {s : Nat} {N : PLayout} (h : PLayout.Contig s N) {a b : PFam}
    {w : Nat} (ha : a ∈ N) (hb : b ∈ N) (ha1 : a.lo ≤ w) (ha2 : w < a.hi) (hb1 : b.lo ≤ w)
    (hb2 : w < b.hi) : a = b := by
  induction N generalizing s with
  | nil => simp at ha
  | cons x rest ih =>
      obtain ⟨_, _, hc⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · have := PLayout.contig_le hc b hb'; omega
      · have := PLayout.contig_le hc a ha'; omega
      · exact ih hc ha' hb'

/-- The global map's family at a point: the first family, in layout order, holding the wire. -/
def PLayout.selectN (N : PLayout) (w : Nat) : Option PFam :=
  N.find? fun nf ↦ decide (nf.lo ≤ w ∧ w < nf.hi)

/-- Family `nf`'s map: `w ↦ (F, (w ∸ LO)/k, (w ∸ LO) mod k)`. -/
def PFam.addr (nf : PFam) (w : Nat) : String × Nat × Nat :=
  (nf.fam, (w - nf.lo) / nf.k, (w - nf.lo) % nf.k)

def PLayout.globalAddr (N : PLayout) (w : Nat) : Option (String × Nat × Nat) :=
  (N.selectN w).map (·.addr w)

def PLayout.placedAddr (N : PLayout) (F : String) (w : Nat) : Option (String × Nat × Nat) :=
  (N.lookup F).map (·.addr w)

theorem PLayout.lookup_mem {N : PLayout} {F : String} {nf : PFam} (h : N.lookup F = some nf) :
    nf ∈ N ∧ nf.fam = F := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem PLayout.selectN_eq {s : Nat} {N : PLayout} (hc : PLayout.Contig s N) {nf : PFam}
    (hm : nf ∈ N) {w : Nat} (h1 : nf.lo ≤ w) (h2 : w < nf.hi) : N.selectN w = some nf := by
  unfold PLayout.selectN
  cases hf : N.find? (fun nf ↦ decide (nf.lo ≤ w ∧ w < nf.hi)) with
  | none =>
      have := List.find?_eq_none.mp hf nf hm
      simp [h1, h2] at this
  | some x =>
      have hx := List.find?_some hf
      have hxm := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at hx
      rw [PLayout.contig_unique hc hxm hm hx.1 hx.2 h1 h2]

/-- **Placed = global.**  On a contiguous layout, family `F`'s own map agrees with the global map
on every wire `F` holds. -/
theorem placed_eq_global {s : Nat} {N : PLayout} (hc : PLayout.Contig s N) {F : String}
    {nf : PFam} (hF : N.lookup F = some nf) {w : Nat} (h1 : nf.lo ≤ w) (h2 : w < nf.hi) :
    N.placedAddr F w = N.globalAddr w := by
  simp [PLayout.placedAddr, PLayout.globalAddr, hF, PLayout.selectN_eq hc (PLayout.lookup_mem hF).1 h1 h2]

/-- The footprint form: if every site satisfies `δ + fp ⊆ [LO_F, HI_F)`, the placed map equals
the global map on every wire the gadget touches. -/
theorem placed_eq_global_footprint {N : PLayout} (hN : N.WF) {F : String} {nf : PFam}
    (hF : N.lookup F = some nf) (sites : List Nat) (fp : List Nat)
    (hsite : ∀ δ ∈ sites, ∀ e ∈ fp, nf.lo ≤ δ + e ∧ δ + e < nf.hi) :
    ∀ δ ∈ sites, ∀ e ∈ fp, N.placedAddr F (δ + e) = N.globalAddr (δ + e) := by
  intro δ hδ e he
  obtain ⟨h1, h2⟩ := hsite δ hδ e he
  exact placed_eq_global hN.2.1 hF h1 h2

/-- **The selected operand is the global map's value** wherever the point check passes on a
data wire: whatever family the compiler chose (placed or global), the address it denotes is the
one the global map gives at the point. -/
theorem operand_is_global {N : PLayout} {dc : Nat} (hN : N.WF) {vctx : VContext} {fr : FamRange}
    {δ : GExpr} {f : PFactorS} (hq : f.reg = .q) (hok : factorOK N dc vctx fr (.add δ f.qubit))
    (hd : vctx.eval (.add δ f.qubit) < dc) :
    famOperand fr δ f = .data ⟨fr.fam, .div (localW (.add δ f.qubit) fr.lo) (.lit fr.k),
        .mod (localW (.add δ f.qubit) fr.lo) (.lit fr.k), f.kind, 0⟩ ∧
      N.globalAddr (vctx.eval (.add δ f.qubit)) =
        some (fr.fam, vctx.eval (.div (localW (.add δ f.qubit) fr.lo) (.lit fr.k)),
          vctx.eval (.mod (localW (.add δ f.qubit) fr.lo) (.lit fr.k))) := by
  obtain ⟨nf, hlook, hk, hlo, hin⟩ := hok
  obtain ⟨h1, h2⟩ := hin hd
  obtain ⟨hm, hfam⟩ := PLayout.lookup_mem hlook
  refine ⟨by simp only [famOperand, hq], ?_⟩
  have e1 : vctx.eval (.div (localW (.add δ f.qubit) fr.lo) (.lit fr.k)) =
      (vctx.eval (.add δ f.qubit) - nf.lo) / nf.k := by
    show vctx.eval (localW (.add δ f.qubit) fr.lo) / fr.k = _
    rw [eval_localW, ← hlo, hk]
  have e2 : vctx.eval (.mod (localW (.add δ f.qubit) fr.lo) (.lit fr.k)) =
      (vctx.eval (.add δ f.qubit) - nf.lo) % nf.k := by
    show vctx.eval (localW (.add δ f.qubit) fr.lo) % fr.k = _
    rw [eval_localW, ← hlo, hk]
  rw [PLayout.globalAddr, PLayout.selectN_eq hN.2.1 hm h1 h2, e1, e2]
  simp [PFam.addr, hfam]

/-- A family's block count, `⌈(HI − LO)/k⌉` (`Code_layout.blocks`). -/
def PFam.blocks (nf : PFam) : Nat := (nf.hi - nf.lo + nf.k - 1) / nf.k

/-- **The block index is in range**: `(w ∸ LO)/k < ⌈(HI − LO)/k⌉` for `LO ≤ w < HI`. -/
theorem block_lt {k lo hi w : Nat} (hk : 0 < k) (h1 : lo ≤ w) (h2 : w < hi) :
    (w - lo) / k < (hi - lo + k - 1) / k := by
  have hm : hi - lo + k - 1 = (hi - lo - 1) + k := by omega
  rw [hm, Nat.add_div_right _ hk]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem PFam.block_lt_blocks {nf : PFam} (hk : 0 < nf.k) {w : Nat} (h1 : nf.lo ≤ w)
    (h2 : w < nf.hi) : (w - nf.lo) / nf.k < nf.blocks :=
  block_lt hk h1 h2

/-- The logical base of each family, accumulated in layout order: `placeFrom b N w` is
`b_i + (w − LO_i)` for the first family `i` holding `w`, `b_i = b + Σ_{j<i} (HI_j − LO_j)`. -/
def PLayout.placeFrom : Nat → PLayout → Nat → Option Nat
  | _, [], _ => none
  | b, nf :: rest, w =>
      if nf.lo ≤ w ∧ w < nf.hi then some (b + (w - nf.lo))
      else PLayout.placeFrom (b + (nf.hi - nf.lo)) rest w

def PLayout.placeL (N : PLayout) (w : Nat) : Option Nat := PLayout.placeFrom 0 N w

theorem PLayout.placeFrom_eq {s : Nat} {N : PLayout} (h : PLayout.Contig s N) {nf : PFam}
    {w : Nat} (hm : nf ∈ N) (h1 : nf.lo ≤ w) (h2 : w < nf.hi) : PLayout.placeFrom s N w = some w := by
  induction N generalizing s with
  | nil => simp at hm
  | cons x rest ih =>
      obtain ⟨hlo, hlt, hc⟩ := h
      simp only [PLayout.placeFrom]
      split
      · rename_i hx; congr 1; omega
      · rename_i hx
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd ⟨h1, h2⟩ hx
        · have hb : s + (x.hi - x.lo) = x.hi := by omega
          rw [hb]
          exact ih hc hm

/-- **The placement is the identity on the families' wires**: family `i` starts at
`Σ_{j<i} (HI_j − LO_j) = LO_i`. -/
theorem placeL_eq {N : PLayout} (hN : N.WF) {nf : PFam} (hm : nf ∈ N) {w : Nat}
    (h1 : nf.lo ≤ w) (h2 : w < nf.hi) : N.placeL w = some w :=
  PLayout.placeFrom_eq hN.2.1 hm h1 h2

/-- The physical base of family `i`: `Σ_{j<i} blocks_j · n_j`, `n_j` the physical qubits per
block of family `j`'s code. -/
def PLayout.physBase (n : String → Nat) (N : PLayout) (i : Nat) : Nat :=
  ((N.take i).map fun nf ↦ nf.blocks * n nf.fam).sum

theorem PLayout.physBase_succ (n : String → Nat) : ∀ (N : PLayout) (i : Nat) (hi : i < N.length),
    N.physBase n (i + 1) = N.physBase n i + N[i].blocks * n N[i].fam
  | [], i, hi => by simp at hi
  | x :: rest, 0, _ => by simp [PLayout.physBase]
  | x :: rest, i + 1, hi => by
      have ih := PLayout.physBase_succ n rest i (by simpa using hi)
      simp only [PLayout.physBase, List.take_succ_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp [Nat.add_assoc]

/-- **A block lies in its family's physical range**: block `b = (w ∸ LO)/k` of family `i`
occupies `[base_i + b·n_i, base_i + (b+1)·n_i) ⊆ [base_i, base_{i+1})`. -/
theorem phys_block_in_family (n : String → Nat) {N : PLayout} {i : Nat} (hi : i < N.length)
    (hk : 0 < N[i].k) {w : Nat} (h1 : N[i].lo ≤ w) (h2 : w < N[i].hi) :
    N.physBase n i + (w - N[i].lo) / N[i].k * n N[i].fam + n N[i].fam ≤ N.physBase n (i + 1) := by
  rw [PLayout.physBase_succ n N i hi, Nat.add_assoc]
  apply Nat.add_le_add_left
  have hb := PFam.block_lt_blocks hk h1 h2
  calc (w - N[i].lo) / N[i].k * n N[i].fam + n N[i].fam
      = ((w - N[i].lo) / N[i].k + 1) * n N[i].fam := by rw [Nat.succ_mul]
    _ ≤ N[i].blocks * n N[i].fam := Nat.mul_le_mul_right _ hb

/-! ## §8. The single-family pass is an instance -/

/-- The one family `fam` over the data register `[0, dataCapacity)`. -/
def singleLayout (fam : String) (k dc : Nat) : FamLayout := [⟨fam, k, .lit 0, .lit dc⟩]

def singlePoint (fam : String) (k dc : Nat) : PLayout := [⟨fam, k, 0, dc⟩]

def singleModes (fam : String) : String → Mode := fun _ ↦ .placed fam

theorem famOperand_single (fam : String) (k dc : Nat) (δ : GExpr) (f : PFactorS) :
    famOperand ⟨fam, k, .lit 0, .lit dc⟩ δ f = operand fam k δ f := by
  obtain ⟨q, kind, reg⟩ := f
  cases reg <;> rfl

theorem operandsL_single {fam : String} {k dc : Nat} {sel : Chooser} {π : Mode} {bs : Binders}
    {δ : GExpr} (hπ : ∀ w, famOf (singleLayout fam k dc) sel π bs w = some ⟨fam, k, .lit 0, .lit dc⟩) :
    ∀ ps : List PFactorS,
      operandsL (singleLayout fam k dc) sel π bs δ ps = some (ps.map (operand fam k δ))
  | [] => rfl
  | f :: ps => by
      have ih := operandsL_single (δ := δ) hπ ps
      have hf : operandL (singleLayout fam k dc) sel π bs δ f = some (operand fam k δ f) := by
        unfold operandL
        cases hr : f.reg with
        | q => simp only [hπ, Option.map_some, famOperand_single]
        | anc => simp [operand, hr]
      simp only [operandsL] at ih ⊢
      simp [List.mapM_cons, hf, ih]

/-- Selection in a unit whose every factor maps to the one family, and whose every call is
admitted, is the single-family `select`. -/
theorem select_single {fam : String} {k dc : Nat} {sel : Chooser} {μ : String → Mode}
    {π : Mode}
    (hπ : ∀ bs w, famOf (singleLayout fam k dc) sel π bs w = some ⟨fam, k, .lit 0, .lit dc⟩)
    (hadm : ∀ δ g, callAdm μ π δ g = true) :
    ∀ (p : QParamPPMAST) (bs : Binders) (δ : GExpr),
      selectL (singleLayout fam k dc) sel μ π bs δ p = select fam k δ p := by
  intro p
  induction p with
  | app a b iha ihb => intro bs δ; simp [selectL, select, iha, ihb]
  | forRange v lo hi b ih => intro bs δ; simp [selectL, select, ih]
  | forRangeDown v hi b ih => intro bs δ; simp [selectL, select, ih]
  | ite pr a b iha ihb => intro bs δ; simp [selectL, select, iha, ihb]
  | cond s b ih =>
      intro bs δ
      cases b with
      | frameP ps => simp [selectL, select, operandsL_single (hπ bs) ps]
      | _ => exact congrArg (Option.map (VProg.guard s)) (ih bs δ)
  | embed e b ih => intro bs δ; simp [selectL, select, ih]
  | call g args m => intro bs δ; simp [selectL, select, hadm]
  | measP ps d => intro bs δ; simp [selectL, select, operandsL_single (hπ bs) ps]
  | frameP ps => intro bs δ; simp [selectL, select, operandsL_single (hπ bs) ps]
  | ppmRot ng ps exp magic al ah cl ch =>
      intro bs δ; simp [selectL, select, operandsL_single (hπ bs) ps]
  | nop | prepMagic _ _ | gate _ | rot _ | meas _ _ | frameC _ | parityC _ _ _ _ _ =>
      intro _ _; rfl
  -- both refused by `selectL` and `select` alike (their wildcards)
  | prepAutoCcz _ | condNot _ _ _ => intro _ _; rfl
  | forRangeH _ _ _ _ _ => intro _ _; rfl

theorem famOf_single_placed (fam : String) (k dc : Nat) (sel : Chooser) (bs : Binders)
    (w : GExpr) :
    famOf (singleLayout fam k dc) sel (.placed fam) bs w = some ⟨fam, k, .lit 0, .lit dc⟩ := by
  simp [famOf, FamLayout.lookup, singleLayout]

theorem famOf_single_global (fam : String) (k dc : Nat) (bs : Binders) (w : GExpr) :
    famOf (singleLayout fam k dc) (fun _ _ ↦ some fam) .global bs w =
      some ⟨fam, k, .lit 0, .lit dc⟩ := by
  simp [famOf, FamLayout.lookup, singleLayout]

/-- **`Selects` is the single-family `SelectsL`**, in a placed unit. -/
theorem selects_iff_single (fam : String) (k dc : Nat) (sel : Chooser) (bs : Binders)
    {δ : GExpr} {p : QParamPPMAST} {v : VProg} :
    Selects fam k δ p v ↔
      SelectsL (singleLayout fam k dc) sel (singleModes fam) (.placed fam) bs δ p v := by
  rw [← select_iff, ← selectL_iff,
    select_single (famOf_single_placed fam k dc sel) (fun _ _ ↦ by simp [callAdm, singleModes])]

/-- …and in the program body, with the compiler choosing the one family for every wire. -/
theorem selects_iff_single_global (fam : String) (k dc : Nat) (bs : Binders)
    {δ : GExpr} {p : QParamPPMAST} {v : VProg} :
    Selects fam k δ p v ↔
      SelectsL (singleLayout fam k dc) (fun _ _ ↦ some fam) (singleModes fam) .global bs δ p v := by
  rw [← select_iff, ← selectL_iff,
    select_single (famOf_single_global fam k dc) (fun _ _ ↦ by simp [callAdm, singleModes])]

theorem gadgetsSelectL_single {fam : String} {k dc : Nat} (sel : Chooser) {gs : PPMGadgetEnv}
    {vgs : List VGadget} (hg : GadgetsSelect fam k gs vgs) :
    GadgetsSelectL (singleLayout fam k dc) sel (singleModes fam) gs vgs := by
  induction hg with
  | nil => exact .nil
  | cons hr _ ih =>
      obtain ⟨hn, hp, hf, hb⟩ := hr
      exact .cons ⟨hn, hp, hf, (selects_iff_single fam k dc sel []).mp hb⟩ ih

/-! ### The two leaf semantics agree on the one family -/

def Operand.inFam (fam : String) : Operand → Prop
  | .data f => f.lfam = fam
  | .port _ _ => True

def VLeaf.inFam (fam : String) : VLeaf → Prop
  | .measure ops _ | .frame ops | .condFrame _ ops => ∀ o ∈ ops, o.inFam fam
  | .rotate _ ops _ _ _ _ _ _ => ∀ o ∈ ops, o.inFam fam
  | .prepare _ _ => True
  | _ => False

def VProg.inFam (fam : String) : VProg → Prop
  | .skip => True
  | .leaf l => l.inFam fam
  | .seq a b => VProg.inFam fam a ∧ VProg.inFam fam b
  | .forRange _ _ _ b => VProg.inFam fam b
  | .forDown _ _ b => VProg.inFam fam b
  | .ite _ a b => VProg.inFam fam a ∧ VProg.inFam fam b
  | .guard _ b => VProg.inFam fam b
  | .call _ _ _ => True

theorem operand_inFam (fam : String) (k : Nat) (δ : GExpr) (f : PFactorS) :
    (operand fam k δ f).inFam fam := by
  unfold operand
  split <;> simp [Operand.inFam]

theorem ops_inFam (fam : String) (k : Nat) (δ : GExpr) (ps : List PFactorS) :
    ∀ o ∈ ps.map (operand fam k δ), o.inFam fam := by
  intro o ho
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp ho
  exact operand_inFam fam k δ f

theorem selects_inFam {fam : String} {k : Nat} {δ : GExpr} {p : QParamPPMAST} {v : VProg}
    (h : Selects fam k δ p v) : v.inFam fam := by
  induction h with
  | nop => trivial
  | app _ _ iha ihb => exact ⟨iha, ihb⟩
  | forRange _ _ ih => exact ih
  | forRangeDown _ _ ih => exact ih
  | ite _ _ iha ihb => exact ⟨iha, ihb⟩
  | condFrame => exact ops_inFam _ _ _ _
  | cond _ _ ih => exact ih
  | embed _ ih => exact ih
  | call => trivial
  | measP => exact ops_inFam _ _ _ _
  | frameP => exact ops_inFam _ _ _ _
  | prepMagic => trivial
  | ppmRot => exact ops_inFam _ _ _ _

theorem gadgets_inFam {fam : String} {k : Nat} {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelect fam k gs vgs) : ∀ vg ∈ vgs, vg.body.inFam fam := by
  induction hg with
  | nil => intro _ h; simp at h
  | cons hr _ ih =>
      intro vg hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact selects_inFam hr.2.2.2
      · exact ih vg hm

section Single

variable {fam : String} {k dc lw : Nat}

theorem vWordL_single (ctx : VContext) (o : Operand) (h : o.inFam fam) :
    vWordL (singlePoint fam k dc) dc lw ctx o = vWord dc lw k ctx o := by
  cases o with
  | data f =>
      simp only [Operand.inFam] at h
      simp only [vWordL, vWord, PLayout.lookup, singlePoint, List.find?, h, beq_self_eq_true,
        Nat.zero_add]
      by_cases h1 : ctx.eval f.patch * k + ctx.eval f.logical < lw <;>
        by_cases h2 : ctx.eval f.patch * k + ctx.eval f.logical < dc <;> simp [h1, h2]
  | port e kind => rfl

theorem vWordsL_single (ctx : VContext) :
    ∀ ops : List Operand, (∀ o ∈ ops, o.inFam fam) →
      vWordsL (singlePoint fam k dc) dc lw ctx ops = vWords dc lw k ctx ops
  | [], _ => rfl
  | o :: ops, h => by
      have ih := vWordsL_single ctx ops (fun x hx ↦ h x (List.mem_cons_of_mem o hx))
      simp only [vWordsL, vWords] at ih ⊢
      simp only [List.mapM_cons, vWordL_single ctx o (h o (List.mem_cons.mpr (Or.inl rfl))), ih]

theorem vLeafL_single (ctx : VContext) (l : VLeaf) (h : l.inFam fam) :
    vLeafL (singlePoint fam k dc) dc lw ctx l = vLeaf dc lw k ctx l := by
  funext s
  cases l with
  | measure ops dst => simp only [vLeafL, vLeaf, vWordsL_single ctx ops h]; rfl
  | frame ops => simp only [vLeafL, vLeaf, vFrameL, vFrame, vWordsL_single ctx ops h]; rfl
  | condFrame site ops => simp only [vLeafL, vLeaf, vFrameL, vFrame, vWordsL_single ctx ops h]; rfl
  | rotate ng ops exp _ _ _ _ _ => simp only [vLeafL, vLeaf, vWordsL_single ctx ops h]; rfl
  | prepare sp slot => rfl
  | readout _ _ _ => exact False.elim h
  | fused _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim h
  | fusedH _ _ _ _ _ => exact False.elim h
  | hadamard _ _ _ => exact False.elim h
  | fusedPair _ _ _ _ _ _ _ => exact False.elim h
  | ccz _ _ _ _ _ => exact False.elim h
  | toffoli _ _ _ _ _ _ _ _ _ => exact False.elim h

theorem vevalBody_single (cb : VCallAlgebra (Density lw)) :
    ∀ (v : VProg) (ctx : VContext), v.inFam fam →
      vevalBody (vLeafL (singlePoint fam k dc) dc lw) cb ctx v =
        vevalBody (vLeaf dc lw k) cb ctx v := by
  intro v
  induction v with
  | skip => intro _ _; rfl
  | leaf l => intro ctx h; funext s; exact congrFun (vLeafL_single ctx l h) s
  | seq a b iha ihb =>
      intro ctx h; funext s; simp only [vevalBody, iha ctx h.1, ihb ctx h.2]
  | forRange v lo hi b ih =>
      intro ctx h; funext s; simp only [vevalBody]
      congr 1; funext i; exact ih _ h
  | forDown v hi b ih =>
      intro ctx h; funext s; simp only [vevalBody]
      congr 1; funext i; exact ih _ h
  | ite p a b iha ihb =>
      intro ctx h; funext s; simp only [vevalBody, iha ctx h.1, ihb ctx h.2]
  | guard site b ih => intro ctx h; funext s; simp only [vevalBody, ih ctx h]
  | call g args base => intro _ _; rfl

theorem veval_single {vgs : List VGadget} (hvgs : ∀ vg ∈ vgs, vg.body.inFam fam) :
    ∀ (fuel : Nat) (ctx : VContext) (v : VProg), v.inFam fam →
      veval (vLeafL (singlePoint fam k dc) dc lw) vgs fuel ctx v = veval (vLeaf dc lw k) vgs fuel ctx v
  | 0, ctx, v, hv => vevalBody_single _ v ctx hv
  | fuel + 1, ctx, v, hv => by
      simp only [veval]
      rw [vevalBody_single _ v ctx hv]
      congr 1
      funext caller name args base s
      cases hvg : vgs.find? (fun g ↦ g.name == name) with
      | none => rfl
      | some vg =>
          dsimp only
          by_cases hl : vg.params.length = args.length
          · rw [if_pos hl, if_pos hl]
            exact congrFun (veval_single hvgs fuel _ _ (hvgs vg (List.mem_of_find?_eq_some hvg))) s
          · rw [if_neg hl, if_neg hl]

end Single

/-- In the one family every point check passes. -/
theorem inFamBody_single (fam : String) (k dc : Nat) (sel : Chooser)
    (callOK : VContext → String → List GExpr → GExpr → Prop)
    (hcall : ∀ vctx g args δ, callOK vctx g args δ) :
    ∀ (p : QParamPPMAST) (bs : Binders) (δ : GExpr) (vctx : VContext),
      InFamBody (singleLayout fam k dc) sel (singlePoint fam k dc) dc callOK (.placed fam)
        bs δ vctx p := by
  intro p
  induction p with
  | app a b iha ihb => intro bs δ vctx; exact And.intro (iha bs δ vctx) (ihb bs δ vctx)
  | forRange v lo hi b ih => intro bs δ vctx i _; exact ih _ _ _
  | forRangeDown v hi b ih => intro bs δ vctx i _; exact ih _ _ _
  | ite pr a b iha ihb =>
      intro bs δ vctx; simp only [InFamBody]
      split
      · exact iha bs δ vctx
      · exact ihb bs δ vctx
  | cond s b ih => intro bs δ vctx; exact ih bs δ vctx
  | condNot s b ih => intro bs δ vctx; exact ih bs δ vctx
  | embed e b ih => intro bs δ vctx; exact ih bs _ vctx
  | call g args m => intro bs δ vctx; exact hcall _ _ _ _
  | measP ps d | frameP ps | ppmRot _ ps _ _ _ _ _ _ =>
      intro bs δ vctx f _ _ fr hfr
      rw [famOf_single_placed] at hfr
      cases hfr
      exact ⟨⟨fam, k, 0, dc⟩, by simp [PLayout.lookup, singlePoint], rfl,
        by simp [VContext.eval, NExpr.eval], fun hd ↦ ⟨Nat.zero_le _, hd⟩⟩
  | nop | prepMagic _ _ | gate _ | rot _ | meas _ _ | frameC _ | parityC _ _ _ _ _
  | prepAutoCcz _ =>
      intro _ _ _; trivial
  | forRangeH _ _ _ _ _ => intro _ _ _; trivial

theorem inFam_single (fam : String) (k dc : Nat) (sel : Chooser) (gs : PPMGadgetEnv) :
    ∀ (n : Nat) (p : QParamPPMAST) (bs : Binders) (δ : GExpr) (vctx : VContext),
      InFamilies (singleLayout fam k dc) sel (singlePoint fam k dc) dc (singleModes fam) gs n
        (.placed fam) bs δ vctx p := by
  intro n
  induction n with
  | zero =>
      intro p bs δ vctx
      exact inFamBody_single fam k dc sel
        (InFamCall (singleLayout fam k dc) sel (singlePoint fam k dc) dc (singleModes fam) gs 0)
        (fun _ _ _ _ ↦ trivial) p bs δ vctx
  | succ n ihn =>
      intro p bs δ vctx
      exact inFamBody_single fam k dc sel
        (InFamCall (singleLayout fam k dc) sel (singlePoint fam k dc) dc (singleModes fam) gs (n + 1))
        (fun _ _ _ _ pg _ _ ↦ ihn pg.body [] _ _) p bs δ vctx

/-- **`SelectSound.sound`, derived from `soundL`.**  The statement is `sound`'s, word for word:
the single-family pass is the instance `L = [(fam, k, 0, dataCapacity)]`, every gadget placed
in `fam`, where every point check passes and the two leaf semantics coincide. -/
theorem sound_of_soundL {dc lw k : Nat} (fam : String) {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelect fam k gs vgs) (fuel : Nat) :
    ∀ {δ : GExpr} {p : QParamPPMAST} {v : VProg}, Selects fam k δ p v → reservedFree p = true →
      ∀ ctx vctx, Agree ctx vctx δ →
        veval (vLeaf dc lw k) vgs fuel vctx v =
          eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p := by
  intro δ p v h hfree ctx vctx hA
  rw [← veval_single (fam := fam) (k := k) (dc := dc) (lw := lw) (gadgets_inFam hg) fuel vctx v
    (selects_inFam h)]
  exact soundL (N := singlePoint fam k dc) (gadgetsSelectL_single (dc := dc) (fun _ _ ↦ none) hg) fuel
    ((selects_iff_single fam k dc (fun _ _ ↦ none) []).mp h) hfree ctx vctx
    ⟨hA.1, hA.2.1, fun _ ↦ hA.2.2⟩ (inFam_single fam k dc _ gs fuel p [] δ vctx)

/-! ## §9. A two-family instance, checked at a point

`Hot = [0, n)` and `Cold = [n, n + m)`, one logical qubit per block; the gadget `read` measures
its data wire `0` and is placed in `Cold`.  Called at offset `n` the point check passes; called
unshifted, its wire `0` is in `Hot` and the check refuses the placed map. -/

namespace TwoFamily

def layout : FamLayout :=
  [⟨"Hot", 1, .lit 0, .var "n"⟩, ⟨"Cold", 1, .var "n", .add (.var "n") (.var "m")⟩]

def modes : String → Mode := fun g ↦ if g = "read" then .placed "Cold" else .global

def read : PPMGadget := ⟨"read", [], .measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .c⟩⟩

def env : VarEnv := [("n", 2), ("m", 3)]

def point : PLayout := layout.at env []

def shifted : QParamPPMAST := .embed (.var "n") (.call "read" [] MapExpr.idM)

def unshifted : QParamPPMAST := .call "read" [] MapExpr.idM

theorem point_wf : point.wfB = true := by decide

theorem shifted_selects :
    selectL layout (fun _ _ ↦ some "Hot") modes .global [] (.lit 0) shifted =
      some (.call "read" [] (.add (.lit 0) (.var "n"))) := by decide

theorem shifted_checks :
    famsB layout (fun _ _ ↦ some "Hot") point 5 modes [read] 1 .global [] (.lit 0)
      { env := env, aenv := [], base := 0 } shifted = true := by decide

theorem unshifted_refused :
    famsB layout (fun _ _ ↦ some "Hot") point 5 modes [read] 1 .global [] (.lit 0)
      { env := env, aenv := [], base := 0 } unshifted = false := by decide

end TwoFamily

end FormalRV.Compile.Passes.Select

open FormalRV.Compile.Passes.Select in
#verify_clean selectL_iff
open FormalRV.Compile.Passes.Select in
#verify_clean famsB_sound
open FormalRV.Compile.Passes.Select in
#verify_clean soundL
open FormalRV.Compile.Passes.Select in
#verify_clean soundL_program
open FormalRV.Compile.Passes.Select in
#verify_clean placed_eq_global
open FormalRV.Compile.Passes.Select in
#verify_clean placed_eq_global_footprint
open FormalRV.Compile.Passes.Select in
#verify_clean operand_is_global
open FormalRV.Compile.Passes.Select in
#verify_clean block_lt
open FormalRV.Compile.Passes.Select in
#verify_clean placeL_eq
open FormalRV.Compile.Passes.Select in
#verify_clean phys_block_in_family
open FormalRV.Compile.Passes.Select in
#verify_clean PLayout.wfB_sound
open FormalRV.Compile.Passes.Select in
#verify_clean selects_iff_single
open FormalRV.Compile.Passes.Select in
#verify_clean selects_iff_single_global
open FormalRV.Compile.Passes.Select in
#verify_clean sound_of_soundL
open FormalRV.Compile.Passes.Select in
#verify_clean TwoFamily.shifted_checks
open FormalRV.Compile.Passes.Select in
#verify_clean TwoFamily.unshifted_refused
