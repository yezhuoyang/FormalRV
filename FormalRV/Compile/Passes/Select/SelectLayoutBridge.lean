import FormalRV.Compile.Passes.Select.SelectLayout
import FormalRV.Verifier.ProofGate

/-!
# The layout leaf semantics is the single-family one after a rewriting of data factors

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §1.4.

The single-family VQEC leaf semantics `vLeaf dc lw k` never reads a factor's family name: a
data factor `(F, b, l)` is wire `b·k + l`.  The layout semantics `vLeafL N dc lw` sends it to
`LO_F + b·k_F + l`, refused outside `[LO_F, HI_F)`.  `phiF N lw` rewrites a factor to block
`W`, logical `0`, with `W` that wire when it is below `HI_F` and `lw` (refused) otherwise.  At
`k = 1` the two semantics then agree on every leaf:

    vLeafL N dc lw ctx l = vLeaf dc lw 1 ctx (phiL N lw l)        (`vLeafL_phi`)

and `phiL` commutes with every pattern a fused leaf stands for (`fusedLeaves_phi`, …).  So each
source-side theorem about a fused pattern (`FuseSource`, `FuseSteps`, `CczSource`,
`ToffoliSource`), stated for `vLeaf`/`runBase`/`runGItems` at any `k` and any factors, applies
to the layout semantics at the rewritten factors, without being proved again.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.Symbolic (NExpr)
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-! ## §1. The rewriting -/

/-- The wire of a factor of a family at the point, as an expression. -/
def wireE (nf : PFam) (f : LFactor) : GExpr :=
  .add (.add (.lit nf.lo) (.mul f.patch (.lit nf.k))) f.logical

/-- A data factor rewritten for the single-family semantics at `k = 1`: block = its wire when
that lies below its family's end, `lw` (which no register holds) otherwise; logical index `0`.
The family name and the kind are kept. -/
def phiF (N : PLayout) (lw : Nat) (f : LFactor) : LFactor :=
  match N.lookup f.lfam with
  | none => { f with patch := .lit lw, logical := .lit 0 }
  | some nf =>
      { f with patch := .ifLt (wireE nf f) (.lit nf.hi) (wireE nf f) (.lit lw), logical := .lit 0 }

def phiO (N : PLayout) (lw : Nat) : Operand → Operand
  | .data f => .data (phiF N lw f)
  | .port e kind => .port e kind

def phiL (N : PLayout) (lw : Nat) : VLeaf → VLeaf
  | .measure ops dst => .measure (ops.map (phiO N lw)) dst
  | .prepare sp slot => .prepare sp slot
  | .rotate ng ops exp magic al ah cl ch => .rotate ng (ops.map (phiO N lw)) exp magic al ah cl ch
  | .frame ops => .frame (ops.map (phiO N lw))
  | .condFrame site ops => .condFrame site (ops.map (phiO N lw))
  | .readout slot kind dst => .readout slot kind dst
  | .fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      .fused g (phiF N lw c) (phiF N lw t) a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅
  | .fusedH c t h₁ p h₂ => .fusedH (phiF N lw c) (phiF N lw t) h₁ p h₂
  | .hadamard q xFirst h => .hadamard (phiF N lw q) xFirst h
  | .fusedPair c t u p a₃ r₆ r₇ =>
      .fusedPair (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇
  | .ccz a b c us ns => .ccz (phiF N lw a) (phiF N lw b) (phiF N lw c) us ns
  | .toffoli a b t pre x₁ us ns x₂ post =>
      .toffoli (phiF N lw a) (phiF N lw b) (phiF N lw t) pre x₁ us ns x₂ post

def phiG (N : PLayout) (lw : Nat) : GItem → GItem
  | .leaf l => .leaf (phiL N lw l)
  | .guard site ls => .guard site (ls.map (phiL N lw))

section Words

variable (N : PLayout) (dc lw : Nat)

theorem phiF_asX (f : LFactor) : phiF N lw f.asX = (phiF N lw f).asX := by
  unfold phiF
  show (match N.lookup f.lfam with
    | none => _
    | some nf => _) = _
  cases N.lookup f.lfam <;> rfl

/-- **The two operand maps agree after the rewriting.** -/
theorem vWord_phi (ctx : VContext) (o : Operand) :
    vWord dc lw 1 ctx (phiO N lw o) = vWordL N dc lw ctx o := by
  cases o with
  | port e kind => rfl
  | data f =>
      simp only [phiO, vWord, vWordL, phiF]
      cases hN : N.lookup f.lfam with
      | none =>
          simp only [VContext.eval, NExpr.eval, Nat.mul_one, Nat.add_zero]
          rw [if_neg (fun h ↦ Nat.lt_irrefl _ h.1)]
      | some nf =>
          simp only [VContext.eval, NExpr.eval, wireE, Nat.mul_one, Nat.add_zero]
          by_cases hh : nf.lo + f.patch.eval ctx.scope ctx.aenv * nf.k +
              f.logical.eval ctx.scope ctx.aenv < nf.hi
          · simp [hh]
          · simp [hh]

theorem vWords_phi (ctx : VContext) :
    ∀ ops : List Operand, vWords dc lw 1 ctx (ops.map (phiO N lw)) = vWordsL N dc lw ctx ops
  | [] => rfl
  | o :: ops => by
      have ih := vWords_phi ctx ops
      simp only [vWords, vWordsL] at ih ⊢
      simp only [List.map_cons, List.mapM_cons, vWord_phi N dc lw ctx o, ih]

theorem vFrame_phi (ops : List Operand) (ctx : VContext) (s : State (Density lw)) :
    vFrame dc lw 1 (ops.map (phiO N lw)) ctx s = vFrameL N dc lw ops ctx s := by
  simp only [vFrame, vFrameL, vWords_phi N dc lw ctx ops]
  cases vWordsL N dc lw ctx ops <;> rfl

/-- The base leaves agree. -/
theorem vBase_phi (ctx : VContext) (l : VLeaf) (s : State (Density lw)) :
    vBase dc lw 1 ctx (phiL N lw l) s = vBaseL N dc lw ctx l s := by
  cases l with
  | measure ops dst =>
      simp only [phiL, vBase, vBaseL, vWords_phi N dc lw ctx ops]
      cases vWordsL N dc lw ctx ops <;> rfl
  | frame ops => simp only [phiL, vBase, vBaseL, vFrame_phi N dc lw ops ctx s]
  | condFrame site ops => simp only [phiL, vBase, vBaseL, vFrame_phi N dc lw ops ctx s]
  | prepare sp slot => rfl
  | rotate _ _ _ _ _ _ _ _ => rfl
  | readout _ _ _ => rfl
  | fused _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | fusedH _ _ _ _ _ => rfl
  | hadamard _ _ _ => rfl
  | fusedPair _ _ _ _ _ _ _ => rfl
  | ccz _ _ _ _ _ => rfl
  | toffoli _ _ _ _ _ _ _ _ _ => rfl

theorem runBase_phi (ctx : VContext) :
    ∀ (ls : List VLeaf) (s : State (Density lw)),
      runBase dc lw 1 ctx (ls.map (phiL N lw)) s = runBaseL N dc lw ctx ls s
  | [], _ => rfl
  | l :: ls, s => by
      simp only [List.map_cons, runBase, runBaseL, vBase_phi N dc lw ctx l s]
      congr 1
      funext s'
      exact runBase_phi ctx ls s'

theorem runGItems_phi (ctx : VContext) :
    ∀ (is : List GItem) (s : State (Density lw)),
      runGItems dc lw 1 ctx (is.map (phiG N lw)) s = runGItemsL N dc lw ctx is s
  | [], _ => rfl
  | .leaf l :: rest, s => by
      simp only [List.map_cons, phiG, runGItems, runGItemsL, vBase_phi N dc lw ctx l s]
      congr 1
      funext s'
      exact runGItems_phi ctx rest s'
  | .guard site ls :: rest, s => by
      simp only [List.map_cons, phiG, runGItems, runGItemsL, runBase_phi N dc lw ctx ls s]
      congr 1
      funext s'
      exact runGItems_phi ctx rest s'

end Words

/-! ## §2. The rewriting commutes with the patterns -/

section Patterns

variable (N : PLayout) (lw : Nat)

theorem injectLeaves_phi (ops : List Operand) (a : GExpr) (ra rb : CSite) (u : Bool) :
    (injectLeaves ops a ra rb u).map (phiL N lw) =
      injectLeaves (ops.map (phiO N lw)) a ra rb u := by
  cases u <;> simp [injectLeaves, phiL, phiO]

theorem fusedLeaves_phi (g : FusedGate) (c t : LFactor) (a₀ a₁ a₂ : GExpr)
    (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) :
    (fusedLeaves g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅).map (phiL N lw) =
      fusedLeaves g (phiF N lw c) (phiF N lw t) a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ := by
  cases g <;> simp [fusedLeaves, injectLeaves_phi, phiO]

theorem hLeavesOn_phi (p₁ p₂ : LFactor) (h : Trio) :
    (hLeavesOn p₁ p₂ h).map (phiL N lw) = hLeavesOn (phiF N lw p₁) (phiF N lw p₂) h := by
  simp [hLeavesOn, injectLeaves_phi, phiO]

theorem hLeaves_phi (t : LFactor) (h : Trio) :
    (hLeaves t h).map (phiL N lw) = hLeaves (phiF N lw t) h := by
  rw [hLeaves_eq, hLeaves_eq, hLeavesOn_phi, phiF_asX]

theorem hadLeaves_phi (q : LFactor) (xFirst : Bool) (h : Trio) :
    (hadLeaves q xFirst h).map (phiL N lw) = hadLeaves (phiF N lw q) xFirst h := by
  cases xFirst <;> simp [hadLeaves, hLeavesOn_phi, phiF_asX]

theorem pairLeaves_phi (c t u : LFactor) (p : Trio) (a₃ : GExpr) (r₆ r₇ : CSite) :
    (pairLeaves c t u p a₃ r₆ r₇).map (phiL N lw) =
      pairLeaves (phiF N lw c) (phiF N lw t) (phiF N lw u) p a₃ r₆ r₇ := by
  simp [pairLeaves, injectLeaves_phi, phiO, phiL]

theorem fusedHLeaves_phi (c t : LFactor) (h₁ p h₂ : Trio) :
    (fusedHLeaves c t h₁ p h₂).map (phiL N lw) =
      fusedHLeaves (phiF N lw c) (phiF N lw t) h₁ p h₂ := by
  simp [fusedHLeaves, hLeaves_phi, fusedLeaves_phi, phiF_asX]

theorem tItems_phi (ops : List Operand) (u : TUnit) (n : Option Quart) :
    (tItems ops u n).map (phiG N lw) = tItems (ops.map (phiO N lw)) u n := by
  have hl : ∀ ls : List VLeaf,
      (ls.map GItem.leaf).map (phiG N lw) = (ls.map (phiL N lw)).map GItem.leaf := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons, ih, phiG]
  cases n with
  | none => simp [tItems, phiG, phiL, phiO, injectLeaves_phi]
  | some q =>
      simp only [tItems, List.map_append, hl, injectLeaves_phi]
      simp [phiG, phiL, phiO, injectLeaves_phi]

theorem cczGItems_phi (a b c : LFactor) (us : List TUnit) (ns : List Quart) :
    (cczGItems a b c us ns).map (phiG N lw) =
      cczGItems (phiF N lw a) (phiF N lw b) (phiF N lw c) us ns := by
  have haxes : cczAxes (phiF N lw a) (phiF N lw b) (phiF N lw c) =
      (cczAxes a b c).map (List.map (phiO N lw)) := by
    simp [cczAxes, phiO]
  simp only [cczGItems, haxes, List.map_flatMap]
  -- a zip with a mapped first component is the mapped zip
  have hzip : ∀ (xs : List (List Operand)) (ys : List (TUnit × Option Quart)),
      ((xs.map (List.map (phiO N lw))).zip ys).flatMap (fun p ↦ tItems p.1 p.2.1 p.2.2) =
        (xs.zip ys).flatMap fun p ↦ (tItems p.1 p.2.1 p.2.2).map (phiG N lw) := by
    intro xs
    induction xs with
    | nil => intro ys; rfl
    | cons x xs ih =>
        intro ys
        cases ys with
        | nil => rfl
        | cons y ys =>
            simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, ih ys,
              tItems_phi N lw x y.1 y.2]
  exact (hzip _ _).symm

theorem optLeaves_phi (ops : List Operand) (u : Bool) (q : Option Quart) :
    (optLeaves ops u q).map (phiL N lw) = optLeaves (ops.map (phiO N lw)) u q := by
  cases q with
  | none => rfl
  | some q => exact injectLeaves_phi N lw ops q.a q.r₀ q.r₁ u

theorem toffGItems_phi (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    (toffGItems a b t pre x₁ us ns x₂ post).map (phiG N lw) =
      toffGItems (phiF N lw a) (phiF N lw b) (phiF N lw t) pre x₁ us ns x₂ post := by
  simp only [toffGItems, List.map_append, List.map_map, cczGItems_phi]
  have hl : ∀ ls : List VLeaf, List.map (phiG N lw ∘ GItem.leaf) ls =
      List.map GItem.leaf (ls.map (phiL N lw)) := by
    intro ls; simp [Function.comp_def, phiG]
  simp only [hl, List.map_append, optLeaves_phi, injectLeaves_phi, List.map_cons, List.map_nil,
    phiO, phiL, phiF_asX]

end Patterns

/-! ## §3. The identity -/

/-- **The layout leaf semantics is the single-family one at the rewritten leaf.** -/
theorem vLeafL_phi (N : PLayout) (dc lw : Nat) (ctx : VContext) (l : VLeaf) :
    vLeafL N dc lw ctx l = vLeaf dc lw 1 ctx (phiL N lw l) := by
  funext s
  cases l with
  | measure ops dst =>
      simp only [phiL, vLeaf, vLeafL, vWords_phi N dc lw ctx ops]
      cases vWordsL N dc lw ctx ops <;> rfl
  | frame ops => simp only [phiL, vLeaf, vLeafL, vFrame_phi N dc lw ops ctx s]
  | condFrame site ops => simp only [phiL, vLeaf, vLeafL, vFrame_phi N dc lw ops ctx s]
  | rotate ng ops exp _ _ _ _ _ =>
      simp only [phiL, vLeaf, vLeafL, vWords_phi N dc lw ctx ops]
      cases vWordsL N dc lw ctx ops <;> rfl
  | prepare sp slot => rfl
  | readout slot kind dst => rfl
  | fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      simp only [phiL, vLeaf, vLeafL, ← fusedLeaves_phi, runBase_phi]
  | fusedH c t h₁ p h₂ => simp only [phiL, vLeaf, vLeafL, ← fusedHLeaves_phi, runBase_phi]
  | hadamard q xFirst h => simp only [phiL, vLeaf, vLeafL, ← hadLeaves_phi, runBase_phi]
  | fusedPair c t u p a₃ r₆ r₇ => simp only [phiL, vLeaf, vLeafL, ← pairLeaves_phi, runBase_phi]
  | ccz a b c us ns => simp only [phiL, vLeaf, vLeafL, ← cczGItems_phi, runGItems_phi]
  | toffoli a b t pre x₁ us ns x₂ post =>
      simp only [phiL, vLeaf, vLeafL, ← toffGItems_phi, runGItems_phi]

end FormalRV.Compile.Passes.Select

open FormalRV.Compile.Passes.Select in
#verify_clean vWord_phi
open FormalRV.Compile.Passes.Select in
#verify_clean fusedLeaves_phi
open FormalRV.Compile.Passes.Select in
#verify_clean cczGItems_phi
open FormalRV.Compile.Passes.Select in
#verify_clean toffGItems_phi
open FormalRV.Compile.Passes.Select in
#verify_clean vLeafL_phi
