import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Core.Half
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.HoldCtrl

/-!
# Full-state row of the `holdCtrl` leaf

This module parses the `holdCtrl` gadget of `GE2021.prog` and proves its full-state row: the leaf's
own `X` gate maps `Σ z α(z)|setReg(z, ctrl, 1, 0)⟩` to `Σ z α(z)|setReg(z, ctrl, 1, 1)⟩` on the
clear control wire (`hold_pairAction`, `hold_parsedCall`). The gate's bit action `x_gate_bits` and
`x_gate_set` also describes the top level's own `X(ctrl)`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.HoldCtrl`.
-/

set_option autoImplicit false

/-! ## The `holdCtrl` leaf under its full-state row

`Σ z α(z)|setReg(z, ctrl, 1, 0)⟩ ↦ Σ z α(z)|setReg(z, ctrl, 1, 1)⟩`: the leaf's own `X` gate on
the clear control wire. The gate's bit action (`x_gate_bits`, `x_gate_set`) is also the top
level's own `X(ctrl)`. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def newHold from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "holdCtrl"

/-! ### The gate -/

/-- the parsed call lowers to the leaf's own gate -/
theorem hold_lower (dim ctrl F : Nat) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 2) env
        (Circ.call "holdCtrl" [GExpr.lit ctrl] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (gateCom dim (Gate.X ctrl)) := by
  have h : (elabAt geGadgets aenv (F + 2) env
      (Circ.call "holdCtrl" [GExpr.lit ctrl] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (Com.embedU (BaseUCom.X (0 + ctrl))) := rfl
  rw [h, Nat.zero_add]
  rfl

/-! ### The row -/

def holdP : SExpr := .app "setReg" [.var "z", .var "ctrl", .lit 1, .lit 0]
def holdQ : SExpr := .app "setReg" [.var "z", .var "ctrl", .lit 1, .lit 1]

theorem hold_binders : newHold.binders = [("α", none)] := rfl
theorem hold_assumes : newHold.assumes = some { ket := fullKet holdP } := rfl
theorem hold_ensures : newHold.ensures = some { ket := fullKet holdQ } := rfl

abbrev holdBinds (dim ctrl : Nat) : List (String × Nat) := [("dim", dim), ("ctrl", ctrl)]

theorem hold_value (F : Nat) (c : Ctx) {dim ctrl : Nat} (hc : Binds c (holdBinds dim ctrl))
    (b : Nat) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 1) ((ampCtx c g).withVar "z" (z : ℂ))
        (.app "setReg" [.var "z", .var "ctrl", .lit 1, .lit b]) = (setRegN z ctrl 1 b : ℂ) :=
  setReg_value newDefs new_setReg_lookup F _ _ _ _ _ z ctrl 1 b
    (valN_var _ _ _ _ _ (wordVar c g z))
    (valN_var _ _ _ _ _ ((hc.word (by simp) g z).get "ctrl" ctrl)) (evalF_lit_any _ _ _ _)
    (evalF_lit_any _ _ _ _)

/-- the leaf's gate on the clear control wire -/
theorem hold_pairAction {dim ctrl : Nat} (hcd : ctrl < dim) :
    PairAction (gateCom dim (Gate.X ctrl)) (fun z ↦ setRegN z ctrl 1 0)
      (fun z ↦ word dim (setRegN z ctrl 1 1)) := by
  have p := gate_pairAction dim (Gate.X ctrl) (by show ctrl < dim; exact hcd)
    (fun z ↦ z ^^^ 2 ^ ctrl) (fun z q _ ↦ x_gate_bits ctrl z q)
  refine (p.precomp (fun z ↦ setRegN z ctrl 1 0)
    (fun z hz ↦ setRegN_lt hz (by omega))).congr (fun z _ ↦ ?_)
  rw [x_gate_set ctrl _ (by rw [testBit_setRegN, ite_eq_left ⟨le_rfl, by omega⟩, Nat.zero_testBit]),
    setRegN_setRegN_same]

theorem hold_block (F dim ctrl : Nat) (c : Ctx) (hc : Binds c (holdBinds dim ctrl)) :
    Block newHold newDefs (F + 1) c dim (gateCom dim (Gate.X ctrl)) :=
  block_of_pairAction newHold newDefs (F + 1) dim c _ holdP holdQ _ _ hold_binders hold_assumes
    hold_ensures (hc.get "dim" dim) (hold_value F c hc 0) (hold_value F c hc 1)
    (fun g hr ↦ hold_pairAction (lt_of_holds _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ ((hc.amp g).get "ctrl" ctrl))
      (valN_var _ _ _ _ _ ((hc.amp g).get "dim" dim)) hr))

/-- **`holdCtrl`, the parsed call and its row**, from its own gate -/
theorem hold_parsedCall (F G dim ctrl : Nat) (c : Ctx) (hc : Binds c (holdBinds dim ctrl))
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 2) env
        (Circ.call "holdCtrl" [GExpr.lit ctrl] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newHold newDefs (F + 1) c dim C :=
  ⟨_, hold_lower dim ctrl G aenv env venv, hold_block F dim ctrl c hc⟩

#verify_clean x_gate_bits
#verify_clean hold_lower
#verify_clean hold_parsedCall

end FormalRV.Audit.GidneyEkera2021.FullState
