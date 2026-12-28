import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationCall
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplicationRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MulRwRow

/-!
# The parsed row of `gMultiplicationRwLoaded` with runways

This module parses the runway multiplication (`rwMul`) and states its row: it pins the runway
defines `rwMulP` and `rwMulW` (`new_rwMulP_lookup`, `new_rwMulW_lookup`), defines the row's words
(`rmPreE`, `rmQE`) and proves its binders, assumes and ensures (`rm_binders`, `rm_assumes`,
`rm_ensures`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MulRwRow`.
-/

set_option autoImplicit false

/-! ## `gMultiplicationRwLoaded` with runways: the parsed row and its words' values -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def rwMul from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gMultiplicationRwLoaded"

/-! ### The runway defines -/

def rwPassApp (x y : SExpr) (pass : Nat) : SExpr :=
  .app "rwPassSum" [.var "bits", .var "gSep", .var "pieceLen", .var "wExp", .var "wMul", x, y,
    .var "e", .var "m", .lit pass, .var "numWinMul", .var "tSize"]

def rwMulPBody : SExpr :=
  .iteCmp .eq ((SExpr.var "m").mod (.lit 2)) (.lit 0)
    (rwPassApp (.var "x") (rwPassApp (.var "y") (.var "x") 0) 1) (rwPassApp (.var "x") (.var "y") 0)

def rwMulWBody : SExpr :=
  .iteCmp .eq ((SExpr.var "m").mod (.lit 2)) (.lit 0)
    (rwPassApp (.var "y") (.var "x") 0) (rwPassApp (.var "y") (rwPassApp (.var "x") (.var "y") 0) 1)

def rwMulParams : List String :=
  ["bits", "gSep", "pieceLen", "wExp", "wMul", "x", "y", "e", "m", "numWinMul", "tSize"]

theorem new_rwMulP_lookup : newDefs.find? (fun p => p.1 == "rwMulP") =
    some ("rwMulP", { params := rwMulParams, body := rwMulPBody }) := rfl

theorem new_rwMulW_lookup : newDefs.find? (fun p => p.1 == "rwMulW") =
    some ("rwMulW", { params := rwMulParams, body := rwMulWBody }) := rfl

/-- one pass's `rwPassSum`, inside a multiplication define -/
theorem rwPassApp_value (F Fq : Nat) (cc : Ctx) (X Y : SExpr)
    (pass bits G L wE wM x y e m nW tSize : Nat)
    (hFq : Fq = F + 3 * ((bits + G - 1) / G - 1) + 9)
    (T : Nat → Nat) (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ)) (hb : 0 < bits)
    (hg : 0 < G) (hGL : G ≤ L) (hB : cc.lookupVar "bits" = (bits : ℂ))
    (hG : cc.lookupVar "gSep" = (G : ℂ)) (hL : cc.lookupVar "pieceLen" = (L : ℂ))
    (hwE : cc.lookupVar "wExp" = (wE : ℂ)) (hwM : cc.lookupVar "wMul" = (wM : ℂ))
    (he : cc.lookupVar "e" = (e : ℂ)) (hm : cc.lookupVar "m" = (m : ℂ))
    (hn : cc.lookupVar "numWinMul" = (nW : ℂ)) (ht : cc.lookupVar "tSize" = (tSize : ℂ))
    (hX : SExpr.evalF newDefs Fq cc X = (x : ℂ)) (hY : SExpr.evalF newDefs Fq cc Y = (y : ℂ)) :
    SExpr.evalF newDefs (Fq + 1) cc (rwPassApp X Y pass) =
      (mrAccN T ((bits + G - 1) / G) G L m pass nW tSize wE wM x y e nW : ℂ) := by
  subst hFq
  have v := fun (s : String) (n : Nat) (h : cc.lookupVar s = (n : ℂ)) ↦
    valN_var newDefs (F + 3 * ((bits + G - 1) / G - 1) + 9) cc s n h
  exact rwPass_value F cc _ bits G L wE wM x y e m pass nW tSize T harrT hb hg hGL (by
    simp only [List.map_cons, List.map_nil, v _ _ hB, v _ _ hG, v _ _ hL, v _ _ hwE,
      v _ _ hwM, v _ _ he, v _ _ hm, v _ _ hn, v _ _ ht, hX, hY, evalF_lit_any])

/-- `rwMulP` and `rwMulW` -/
theorem rmPW_value (F Fq : Nat) (c : Ctx) (As : List SExpr)
    (bits G L wE wM x y e m nW tSize : Nat) (hFq : Fq = F + 3 * ((bits + G - 1) / G - 1) + 11)
    (T : Nat → Nat) (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (hb : 0 < bits)
    (hg : 0 < G) (hGL : G ≤ L)
    (hA : As.map (fun a ↦ SExpr.evalF newDefs Fq c a) =
      [bits, G, L, wE, wM, x, y, e, m, nW, tSize].map (fun v ↦ ((v : Nat) : ℂ))) :
    SExpr.evalF newDefs (Fq + 1) c (.app "rwMulP" As) =
        (rmPN T ((bits + G - 1) / G) G L wE wM x y e m nW tSize : ℂ) ∧
      SExpr.evalF newDefs (Fq + 1) c (.app "rwMulW" As) =
        (rmWN T ((bits + G - 1) / G) G L wE wM x y e m nW tSize : ℂ) := by
  subst hFq
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) ::
    ("pieceLen", (L : ℂ)) :: ("wExp", (wE : ℂ)) :: ("wMul", (wM : ℂ)) :: ("x", (x : ℂ)) ::
    ("y", (y : ℂ)) :: ("e", (e : ℂ)) :: ("m", (m : ℂ)) :: ("numWinMul", (nW : ℂ)) ::
    ("tSize", (tSize : ℂ)) :: c.vars }
  have x' := fun (s : String) (n : Nat) (h : c'.lookupVar s = (n : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s n h
  have pa := fun (F1 Fq1 : Nat) (hF : Fq1 = F1 + 3 * ((bits + G - 1) / G - 1) + 9)
      (X Y : SExpr) (pass x1 y1 : Nat)
      (hX : SExpr.evalF newDefs Fq1 c' X = (x1 : ℂ))
      (hY : SExpr.evalF newDefs Fq1 c' Y = (y1 : ℂ)) ↦
    rwPassApp_value F1 Fq1 c' X Y pass bits G L wE wM x1 y1 e m nW tSize hF T harrT hb hg hGL
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hX hY
  have hm2 : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 11) c'
      ((SExpr.var "m").mod (.lit 2)) = ((m % 2 : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ _ _ (x' "m" m rfl _) (evalF_lit_any _ _ _ 2) (by norm_num)
  have inner := fun (X Y : SExpr) (x1 y1 : Nat)
      (hX : ∀ fu, SExpr.evalF newDefs fu c' X = (x1 : ℂ))
      (hY : ∀ fu, SExpr.evalF newDefs fu c' Y = (y1 : ℂ)) ↦
    pa F (F + 3 * ((bits + G - 1) / G - 1) + 9) rfl X Y 0 x1 y1 (hX _) (hY _)
  constructor
  · rw [evalF_app_any newDefs (F + 3 * ((bits + G - 1) / G - 1) + 11) c "rwMulP" "rwMulP" _ _
      new_rwMulP_lookup, hA]
    simp only [rwMulParams, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.cons_append, List.nil_append]
    unfold rwMulPBody rmPN
    refine valN_iteCmp_eq _ _ _ _ _ _ _ (m % 2) 0 _ hm2 (evalF_lit_any _ _ _ _) (fun h ↦ ?_)
      (fun h ↦ ?_)
    · rw [ite_eq_left h]
      exact pa (F + 1) (F + 3 * ((bits + G - 1) / G - 1) + 10) (by omega) _ _ 1 _ _
        (x' "x" x rfl _) (inner _ _ _ _ (x' "y" y rfl) (x' "x" x rfl))
    · rw [ite_eq_right h]
      exact pa (F + 1) (F + 3 * ((bits + G - 1) / G - 1) + 10) (by omega) _ _ 0 _ _
        (x' "x" x rfl _) (x' "y" y rfl _)
  · rw [evalF_app_any newDefs (F + 3 * ((bits + G - 1) / G - 1) + 11) c "rwMulW" "rwMulW" _ _
      new_rwMulW_lookup, hA]
    simp only [rwMulParams, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.cons_append, List.nil_append]
    unfold rwMulWBody rmWN
    refine valN_iteCmp_eq _ _ _ _ _ _ _ (m % 2) 0 _ hm2 (evalF_lit_any _ _ _ _) (fun h ↦ ?_)
      (fun h ↦ ?_)
    · rw [ite_eq_left h]
      exact pa (F + 1) (F + 3 * ((bits + G - 1) / G - 1) + 10) (by omega) _ _ 0 _ _
        (x' "y" y rfl _) (x' "x" x rfl _)
    · rw [ite_eq_right h]
      exact pa (F + 1) (F + 3 * ((bits + G - 1) / G - 1) + 10) (by omega) _ _ 1 _ _
        (x' "y" y rfl _) (inner _ _ _ _ (x' "x" x rfl) (x' "y" y rfl))

/-! ### The row's words -/

def rmPreE : SExpr := .app "setReg" [mrClrE, .var "cb", mulNRE, .lit 0]

def rmArgs : List SExpr :=
  [.var "bits", .var "gSep", .var "pieceLen", .var "wExp", .var "wMul",
    .app "getReg" [.var "z", .var "pBase", mrPcL], .app "getReg" [.var "z", .var "wBase", mrPcL],
    .app "getReg" [.var "z", mrEWE, .var "wExp"], .var "m", .var "numWinMul", .var "tSize"]

def rmQE : SExpr :=
  .app "setReg" [.app "setReg" [mrClrE, .var "pBase", mrPcL, .app "rwMulP" rmArgs], .var "wBase",
    mrPcL, .app "rwMulW" rmArgs]

theorem rm_binders : rwMul.binders = [("α", none)] := rfl
theorem rm_assumes : rwMul.assumes = some { ket := fullKet rmPreE } := rfl
theorem rm_ensures : rwMul.ensures = some { ket := gapKet (.var "cb") mulHI rmQE } := rfl

section RMValues

variable {dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat}

theorem mul_of_rm {cc : Ctx}
    (h : Binds cc (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb)) :
    Binds cc (mulBinds dim wE wM W bits g L pb wb az eb ew m nWin nW tSize ctrl cb) :=
  h.mono (fun _ hp ↦ List.mem_append_left _ hp)

theorem rz_of_rm {cc : Ctx}
    (h : Binds cc (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb)) :
    Binds cc (rzBinds wE wM bits g L pb wb ob az nW ctrl) :=
  h.mono (by simp)

theorem rmNR_value (F : Nat) (cc : Ctx)
    (h : Binds cc (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc mulNRE = ((2 * nW * laM (wE + wM) W : Nat) : ℂ) := by
  exact mulNR_value F cc (mul_of_rm h)

theorem rmHI_value (F : Nat) (cc : Ctx)
    (h : Binds cc (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc mulHI = ((cb + 2 * nW * laM (wE + wM) W : Nat) : ℂ) := by
  exact mulHI_value F cc (mul_of_rm h)

theorem rmPreE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 8) cc rmPreE =
      (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
        (2 * nW * laM (wE + wM) W) z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 7) cc _ _ _ _ _ cb (2 * nW * laM (wE + wM) W) 0
    (mrClrE_value F cc (rz_of_rm h) hz hg) (valN_var _ _ _ _ _ (h.get "cb" cb))
    (rmNR_value (F + 3) cc h) (evalF_lit_any _ _ _ _)

/-- the post word: the two registers hold `rwMulP` and `rwMulW` -/
theorem rmQE_value (F : Nat) (cc : Ctx) {z : Nat} {T : Nat → Nat}
    (h : Binds cc (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hb : 0 < bits) (hg : 0 < g) (hgL : g ≤ L) :
    SExpr.evalF newDefs (F + 3 * ((bits + g - 1) / g - 1) + 14) cc rmQE =
      (rmQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl (eb + ew * wE) m nW
        tSize wE wM z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hPL : ∀ fu, 2 ≤ fu →
      SExpr.evalF newDefs fu cc mrPcL = (((bits + g - 1) / g * L : Nat) : ℂ) :=
    fun fu hfu ↦ by
      obtain ⟨F1, rfl⟩ : ∃ F1, fu = F1 + 2 := ⟨fu - 2, by omega⟩
      exact evalF_mul_nat _ _ _ _ _ _ _ (mrPc_value F1 cc (rz_of_rm h) hg)
        (v _ _ (h.get "pieceLen" L) (F1 + 2))
  have hA : ∀ Fq, 3 ≤ Fq → rmArgs.map (fun a ↦ SExpr.evalF newDefs Fq cc a) =
      [bits, g, L, wE, wM, getRegN z pb ((bits + g - 1) / g * L),
        getRegN z wb ((bits + g - 1) / g * L), getRegN z (eb + ew * wE) wE, m, nW,
        tSize].map (fun v ↦ ((v : Nat) : ℂ)) := by
    intro Fq hq
    obtain ⟨F2, rfl⟩ : ∃ F2, Fq = F2 + 1 := ⟨Fq - 1, by omega⟩
    have g1 : SExpr.evalF newDefs (F2 + 1) cc (.app "getReg" [.var "z", .var "pBase", mrPcL]) =
        (getRegN z pb ((bits + g - 1) / g * L) : ℂ) :=
      getReg_value newDefs new_getReg_lookup F2 cc _ _ _ z _ _ (v _ _ hz _)
        (v _ _ (h.get "pBase" pb) _) (hPL F2 (by omega))
    have g2 : SExpr.evalF newDefs (F2 + 1) cc (.app "getReg" [.var "z", .var "wBase", mrPcL]) =
        (getRegN z wb ((bits + g - 1) / g * L) : ℂ) :=
      getReg_value newDefs new_getReg_lookup F2 cc _ _ _ z _ _ (v _ _ hz _)
        (v _ _ (h.get "wBase" wb) _) (hPL F2 (by omega))
    have g3 : SExpr.evalF newDefs (F2 + 1) cc
        (.app "getReg" [.var "z", mrEWE, .var "wExp"]) = (getRegN z (eb + ew * wE) wE : ℂ) :=
      getReg_value newDefs new_getReg_lookup F2 cc _ _ _ z (eb + ew * wE) wE
        (v _ _ hz _) (aff_value _ _ _ _ _ _ eb ew wE (h.get "eBase" eb) (h.get "eWin" ew)
          (h.get "wExp" wE)) (v _ _ (h.get "wExp" wE) _)
    simp only [rmArgs, List.map_cons, List.map_nil, v _ _ (h.get "bits" bits),
      v _ _ (h.get "gSep" g), v _ _ (h.get "pieceLen" L), v _ _ (h.get "wExp" wE),
      v _ _ (h.get "wMul" wM), v _ _ (h.get "m" m), v _ _ (h.get "numWinMul" nW),
      v _ _ (h.get "tSize" tSize), g1, g2, g3]
  have hP := rmPW_value F (F + 3 * ((bits + g - 1) / g - 1) + 11) cc rmArgs bits g L wE wM _ _ _
    m nW tSize rfl T harrT hb hg hgL (hA _ (by omega))
  have hW := rmPW_value (F + 1) (F + 3 * ((bits + g - 1) / g - 1) + 12) cc rmArgs bits g L wE wM
    _ _ _ m nW tSize (by omega) T harrT hb hg hgL (hA _ (by omega))
  unfold rmQE rmQN
  exact setReg_value newDefs new_setReg_lookup (F + 3 * ((bits + g - 1) / g - 1) + 13) cc _ _ _ _
    _ wb _ _
    (setReg_value newDefs new_setReg_lookup (F + 3 * ((bits + g - 1) / g - 1) + 12) cc _ _ _ _ _
      pb _ _ (mrClrE_value (F + 3 * ((bits + g - 1) / g - 1) + 5) cc (rz_of_rm h) hz hg)
      (v _ _ (h.get "pBase" pb) _) (hPL _ (by omega)) hP.1)
    (v _ _ (h.get "wBase" wb) _) (hPL _ (by omega)) hW.2

end RMValues

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rmPW_value
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rmQE_value
