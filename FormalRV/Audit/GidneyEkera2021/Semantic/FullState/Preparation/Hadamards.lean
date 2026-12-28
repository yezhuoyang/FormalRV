import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MulFromLow
import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.SmallRows
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Hadamards

/-!
# Full-state row of the `hadamards` leaf

This module parses the `hadamards` gadget of `GE2021.prog` and proves its full-state row, a uniform
superposition output: `Σ z α(z)|setReg(z, base, n, 0)⟩ ↦ Σ z Σ e<2^n (α(z)/√2^n)|setReg(z, base, n,
e)⟩`. The output column is a double sum (`fullKet2Body`, read by `fullKet2_toVec`), and the leaf's
action is the band matrix on a clear band (`had_pairAction`). The results are `had_block`,
`had_parsedCall` and `had_rowAction`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Hadamards`.
-/

set_option autoImplicit false

/-! ## The `hadamards` leaf under its full-state row: a uniform superposition output

`Σ z α(z)|setReg(z, base, n, 0)⟩ ↦ Σ z Σ e<2^n (α(z)/√2^n)|setReg(z, base, n, e)⟩`. The output
column is a double sum, read by `fullKet2_toVec`; the leaf's action is the band matrix on a clear
band. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.Shared.FullState FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.DefCongr (evalF_defEnv_congr)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geDefs hadamards_lower)
open FormalRV.Audit.SharedGadgets.HoareCoherentPrepRows (amplitudeOver)
open FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows (amplitudeOver_eval)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

qparmspec_def newHad from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "hadamards"

/-! ### Double-sum columns -/

/-- the amplitude `α(z) * (1/sqrt(2^v))`, in the proposed table: it calls no define, so its value
is the canonical table's -/
theorem amp_value (F : Nat) (cc : Ctx) (v : String) (m zv : Nat)
    (hm : cc.lookupVar v = (m : ℂ)) (hz : cc.lookupVar "z" = (zv : ℂ)) :
    SExpr.evalF newDefs F cc (amplitudeOver v) =
      cc.lookupAmp "α" zv * (Real.sqrt 2 / 2 : ℂ) ^ m := by
  rw [← evalF_defEnv_congr geDefs newDefs [] (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) F _
    (by intro nm hnm; simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf,
      amplitudeOver] at hnm) cc]
  exact amplitudeOver_eval F cc v m zv hm hz

/-! ### The row -/

def hadP : SExpr := .app "setReg" [.var "z", .var "base", .var "n", .lit 0]
def hadE : SExpr := .app "setReg" [.var "z", .var "base", .var "n", .var "e"]

theorem had_binders : newHad.binders = [("α", none)] := rfl
theorem had_assumes : newHad.assumes = some { ket := fullKet hadP } := rfl
def hadQk : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body "e" (.var "n") (amplitudeOver "n") hadE)

theorem had_ensures : newHad.ensures = some { ket := hadQk } := rfl
theorem had_requires : newHad.requires =
    (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "n")).and
      (SProp'.cmp CmpOp.le ((SExpr.var "base").add (SExpr.var "n")) (SExpr.var "dim")) := rfl

theorem had_P (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 1) ((ampCtx c g).withVar "z" (z : ℂ)) hadP =
      (setRegN z base n 0 : ℂ) := by
  have h := hc.word (by simp) g z
  exact setReg_value newDefs new_setReg_lookup F _ _ _ _ _ z base n 0
    (valN_var _ _ _ _ _ (wordVar c g z)) (valN_var _ _ _ _ _ (h.get "base" base))
    (valN_var _ _ _ _ _ (h.get "n" n)) (evalF_lit_any _ _ _ _)

theorem had_Q (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (g : Nat → ℂ) :
    Ket.toVec newDefs (F + 1) (ampCtx c g) dim hadQk =
      outKet dim (fun z ↦ hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z base n x))
        g := by
  have ha := hc.amp g
  rw [hadQk, fullKet2_toVec newDefs (F + 1) dim _ "e" (.var "n") (amplitudeOver "n") hadE n
    (hadS n) (fun z x ↦ setRegN z base n x)
    (by decide) (ha.get "dim" dim)
    (fun z ↦ valN_var _ _ _ _ _ ((ha.word (by simp) g z).get "n" n))
    (fun z j ↦ amp_value _ _ "n" n z
      (lk_ne _ (by decide) ((ha.word (by simp) g z).get "n" n))
      (lk_ne _ (by decide) (wordVar c g z)))
    (fun z j ↦ setReg_value newDefs new_setReg_lookup F _ _ _ _ _ z base n j
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) (wordVar c g z)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((ha.word (by simp) g z).get "base" base)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) ((ha.word (by simp) g z).get "n" n)))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])

theorem had_Qw (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (g : Nat → ℂ) :
    restWires dim (Ket.wires newDefs (F + 1) (ampCtx c g) hadQk) = [] :=
  fullKet2_wires newDefs (F + 1) dim _ "e" _ _ _ n (by decide) ((hc.amp g).get "dim" dim)
    (valN_var _ _ _ _ _ (((hc.amp g).word (by simp) g 0).get "n" n))

theorem had_geom (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (hr : SProp'.holds newDefs F c newHad.requires) : 0 < n ∧ base + n ≤ dim := by
  rw [had_requires] at hr
  obtain ⟨h1, h2⟩ := hr
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hc.get "n" n)) h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "base" base))
      (valN_var _ _ _ _ _ (hc.get "n" n))) (valN_var _ _ _ _ _ (hc.get "dim" dim)) h2⟩

theorem had_req (F : Nat) (c : Ctx) {dim base n : Nat} (hc : Binds c (hadBinds dim base n))
    (hn : 0 < n) (hfit : base + n ≤ dim) : SProp'.holds newDefs F c newHad.requires := by
  rw [had_requires]
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hc.get "n" n)) hn,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "base" base))
      (valN_var _ _ _ _ _ (hc.get "n" n))) (valN_var _ _ _ _ _ (hc.get "dim" dim)) hfit⟩

/-- The new full-state `hadamards` row, from the leaf's own band. -/
theorem had_block (F dim base n : Nat) (c : Ctx) (hc : Binds c (hadBinds dim base n)) :
    Block newHad newDefs (F + 1) c dim (FormalRV.QParam.Ex1.hBandCom dim base n) := by
  apply block_of_pairActionK newHad newDefs (F + 1) dim c _ hadP _ (fun z ↦ setRegN z base n 0)
    _ had_binders had_assumes had_ensures (hc.get "dim" dim) (had_P F c hc) (had_Q F c hc)
    (had_Qw F c hc)
  intro g hreq
  exact had_pairAction dim base n (had_geom _ _ (hc.amp g) hreq).2

/-- The parsed `hadamards` call meets its full-state row. -/
theorem had_parsedCall (F G dim base n : Nat) (c : Ctx) (hc : Binds c (hadBinds dim base n))
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 3) env
        (Circ.call "hadamards" [GExpr.lit base, GExpr.lit n] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ Block newHad newDefs (F + 1) c dim C :=
  ⟨_, hadamards_lower dim base n G env venv, had_block F dim base n c hc⟩

/-- the `hadamards` row's action, read from the row alone -/
theorem had_rowAction (F dim base n : Nat) (c : Ctx) (hc : Binds c (hadBinds dim base n))
    (hn : 0 < n) (hfit : base + n ≤ dim) (C : BaseCom dim)
    (hrow : Block newHad newDefs (F + 1) c dim C) :
    PairAction C (fun z ↦ setRegN z base n 0)
      (fun z ↦ hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z base n x)) :=
  pairAction_of_blockK newHad newDefs (F + 1) dim c C hadP _ _ _ had_binders had_assumes
    had_ensures (hc.get "dim" dim) (had_P F c hc) (had_Q F c hc) (had_Qw F c hc)
    (fun g ↦ had_req _ _ (hc.amp g) hn hfit) hrow

#verify_clean fullKet2_toVec
#verify_clean had_parsedCall
#verify_clean had_rowAction

end FormalRV.Audit.GidneyEkera2021.FullState
