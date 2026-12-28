import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.ModExpCall

/-!
# The parsed row of `gModExpIdealLoaded` with runways

This module parses the runway `gModExpIdealLoaded` (`rwME`) and states its row. It pins the runway
defines `rwModStep`, `rwModState` and `measLaChain` (`new_rwModStep_lookup`,
`new_rwModState_lookup`, `new_measLaChain_lookup`), defines the row's words (`reStE`, `rePreE`,
`reQE`) and proves its binders, assumes and ensures (`re_binders`, `re_assumes`, `re_ensures`).
-/

set_option autoImplicit false

/-! ## `gModExpIdealLoaded` with runways: the parsed row and its words' values -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def rwME from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gModExpIdealLoaded"

/-! ### The runway defines -/

def rsPL : SExpr := (SExpr.lit 2).pow (pieceCountE.mul (.var "pieceLen"))

def rsMulArgs : List SExpr :=
  [.var "bits", .var "gSep", .var "pieceLen", .var "wExp", .var "wMul",
    (SExpr.var "state").mod rsPL, (SExpr.var "state").fdiv rsPL,
    (SExpr.shr (.var "e") ((SExpr.var "m").mul (.var "wExp"))).mod ((SExpr.lit 2).pow
        (.var "wExp")),
    .var "m", .var "numWinMul", .var "tSize"]

def rsStepBody : SExpr :=
  (SExpr.app "rwMulP" rsMulArgs).add (rsPL.mul (.app "rwMulW" rsMulArgs))

def rsStateBody : SExpr :=
  .iteCmp .eq (.var "r") (.lit 0) ((SExpr.var "x").add (rsPL.mul (.var "y")))
    (.app "rwModStep" [.var "bits", .var "gSep", .var "pieceLen", .var "wExp", .var "wMul",
      .app "rwModState" [(SExpr.var "r").sub (.lit 1), .var "bits", .var "gSep", .var "pieceLen",
        .var "wExp", .var "wMul", .var "x", .var "y", .var "e", .var "numWinMul", .var "tSize"],
      .var "e", (SExpr.var "r").sub (.lit 1), .var "numWinMul", .var "tSize"])

def mlcBody : SExpr :=
  (((SExpr.lit 2).mul (.var "numMults")).mul (.var "numWinMul")).mul
    (.app "measLookupAdd" [(SExpr.var "wExp").add (.var "wMul"), .var "W"])

def rsStepParams : List String :=
  ["bits", "gSep", "pieceLen", "wExp", "wMul", "state", "e", "m", "numWinMul", "tSize"]

def rsStateParams : List String :=
  ["r", "bits", "gSep", "pieceLen", "wExp", "wMul", "x", "y", "e", "numWinMul", "tSize"]

theorem new_rwModStep_lookup : newDefs.find? (fun p => p.1 == "rwModStep") =
    some ("rwModStep", { params := rsStepParams, body := rsStepBody }) := rfl

theorem new_rwModState_lookup : newDefs.find? (fun p => p.1 == "rwModState") =
    some ("rwModState", { params := rsStateParams, body := rsStateBody }) := rfl

def mlcParams : List String := ["wExp", "wMul", "W", "numMults", "numWinMul"]

theorem new_measLaChain_lookup : newDefs.find? (fun p => p.1 == "measLaChain") =
    some ("measLaChain", { params := mlcParams, body := mlcBody }) := rfl

theorem rsPL_value (fu : Nat) (c : Ctx) {bits G L : Nat} (hB : c.lookupVar "bits" = (bits : ℂ))
    (hG : c.lookupVar "gSep" = (G : ℂ)) (hL : c.lookupVar "pieceLen" = (L : ℂ)) (hg : 0 < G) :
    SExpr.evalF newDefs (fu + 2) c rsPL = ((2 ^ ((bits + G - 1) / G * L) : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _
    (pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup fu c _ _ bits G
      (valN_var _ _ _ _ _ hB) (valN_var _ _ _ _ _ hG) hg) (valN_var _ _ _ _ _ hL))

/-- `rwModStep` -/
theorem rsStep_value (F Fs : Nat) (c : Ctx) (Bs Gs Ls WE WM V E M C S : SExpr)
    (bits G L wE wM s e m nW tSize : Nat) (T : Nat → Nat)
    (hFs : Fs = F + 3 * ((bits + G - 1) / G - 1) + 12)
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (hb : 0 < bits) (hg : 0 < G)
    (hGL : G ≤ L)
    (hB : SExpr.evalF newDefs Fs c Bs = (bits : ℂ)) (hG : SExpr.evalF newDefs Fs c Gs = (G : ℂ))
    (hL : SExpr.evalF newDefs Fs c Ls = (L : ℂ)) (hwE : SExpr.evalF newDefs Fs c WE = (wE : ℂ))
    (hwM : SExpr.evalF newDefs Fs c WM = (wM : ℂ)) (hV : SExpr.evalF newDefs Fs c V = (s : ℂ))
    (hE : SExpr.evalF newDefs Fs c E = (e : ℂ)) (hM : SExpr.evalF newDefs Fs c M = (m : ℂ))
    (hC : SExpr.evalF newDefs Fs c C = (nW : ℂ)) (hS : SExpr.evalF newDefs Fs c S = (tSize : ℂ)) :
    SExpr.evalF newDefs (Fs + 1) c (.app "rwModStep" [Bs, Gs, Ls, WE, WM, V, E, M, C, S]) =
      (rsStepN T ((bits + G - 1) / G) G L wE wM s e m nW tSize : ℂ) := by
  subst hFs
  rw [evalF_app_any newDefs (F + 3 * ((bits + G - 1) / G - 1) + 12) c "rwModStep" "rwModStep" _ _
    new_rwModStep_lookup]
  simp only [rsStepParams, List.map_cons, List.map_nil, hB, hG, hL, hwE, hwM, hV, hE, hM, hC, hS,
    List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) ::
    ("pieceLen", (L : ℂ)) :: ("wExp", (wE : ℂ)) :: ("wMul", (wM : ℂ)) :: ("state", (s : ℂ)) ::
    ("e", (e : ℂ)) :: ("m", (m : ℂ)) :: ("numWinMul", (nW : ℂ)) :: ("tSize", (tSize : ℂ)) ::
    c.vars }
  have v := fun (s' : String) (n : Nat) (h : c'.lookupVar s' = (n : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s' n h
  have hPL := fun (fu : Nat) ↦ rsPL_value fu c' (bits := bits) (G := G) (L := L) rfl rfl rfl hg
  have hA : rsMulArgs.map (fun a ↦ SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 11)
      c' a) = [bits, G, L, wE, wM, s % 2 ^ ((bits + G - 1) / G * L),
        s / 2 ^ ((bits + G - 1) / G * L), (e / 2 ^ (m * wE)) % 2 ^ wE, m, nW,
        tSize].map (fun v ↦ ((v : Nat) : ℂ)) := by
    simp only [rsMulArgs, List.map_cons, List.map_nil, v "bits" bits rfl, v "gSep" G rfl,
      v "pieceLen" L rfl, v "wExp" wE rfl, v "wMul" wM rfl, v "m" m rfl, v "numWinMul" nW rfl,
      v "tSize" tSize rfl,
      valN_mod _ _ _ _ _ _ _ (v "state" s rfl _) (hPL _) (Nat.two_pow_pos _),
      valN_fdiv _ _ _ _ _ _ _ (v "state" s rfl _) (hPL _) (Nat.two_pow_pos _),
      valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ (v "e" e rfl _)
        (evalF_mul_nat _ _ _ _ _ _ _ (v "m" m rfl _) (v "wExp" wE rfl _)))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v "wExp" wE rfl _)) (Nat.two_pow_pos _)]
  have hPW := rmPW_value F (F + 3 * ((bits + G - 1) / G - 1) + 11) c' rsMulArgs bits G L wE wM _ _
    _ m nW tSize rfl T harrT hb hg hGL hA
  unfold rsStepBody rsStepN
  simp only [Nat.shiftRight_eq_div_pow]
  exact evalF_add_nat _ _ _ _ _ _ _ hPW.1 (evalF_mul_nat _ _ _ _ _ _ _ (hPL _) hPW.2)

/-- `rwModState`: `r` modular multiplications -/
theorem rsState_value (F bits G L wE wM x y e nW tSize : Nat) (T : Nat → Nat) (hb : 0 < bits)
    (hg : 0 < G) (hGL : G ≤ L) : ∀ (r : Nat) (c : Ctx) (Rs Bs Gs Ls WE WM X Y E C S : SExpr)
    (Fa : Nat), Fa = F + 3 * ((bits + G - 1) / G - 1) + 2 * r + 13 →
    (∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) →
    SExpr.evalF newDefs Fa c Rs = (r : ℂ) → SExpr.evalF newDefs Fa c Bs = (bits : ℂ) →
    SExpr.evalF newDefs Fa c Gs = (G : ℂ) → SExpr.evalF newDefs Fa c Ls = (L : ℂ) →
    SExpr.evalF newDefs Fa c WE = (wE : ℂ) → SExpr.evalF newDefs Fa c WM = (wM : ℂ) →
    SExpr.evalF newDefs Fa c X = (x : ℂ) → SExpr.evalF newDefs Fa c Y = (y : ℂ) →
    SExpr.evalF newDefs Fa c E = (e : ℂ) → SExpr.evalF newDefs Fa c C = (nW : ℂ) →
    SExpr.evalF newDefs Fa c S = (tSize : ℂ) →
    SExpr.evalF newDefs (Fa + 1) c (.app "rwModState" [Rs, Bs, Gs, Ls, WE, WM, X, Y, E, C, S]) =
      (rsStateN T ((bits + G - 1) / G) G L wE wM x y e nW tSize r : ℂ) := by
  intro r
  induction r with
  | zero =>
    intro c Rs Bs Gs Ls WE WM X Y E C S Fa hFa harrT hr hB hG hL hwE hwM hX hY hE hC hS
    subst hFa
    rw [evalF_app_any newDefs _ c "rwModState" "rwModState" _ _ new_rwModState_lookup]
    simp only [rsStateParams, List.map_cons, List.map_nil, hr, hB, hG, hL, hwE, hwM, hX, hY, hE,
      hC, hS, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
    set c' : Ctx := { c with vars := ("r", ((0 : Nat) : ℂ)) :: ("bits", (bits : ℂ)) ::
      ("gSep", (G : ℂ)) :: ("pieceLen", (L : ℂ)) :: ("wExp", (wE : ℂ)) :: ("wMul", (wM : ℂ)) ::
      ("x", (x : ℂ)) :: ("y", (y : ℂ)) :: ("e", (e : ℂ)) :: ("numWinMul", (nW : ℂ)) ::
      ("tSize", (tSize : ℂ)) :: c.vars }
    have v := fun (s' : String) (n : Nat) (h : c'.lookupVar s' = (n : ℂ)) (fu : Nat) ↦
      valN_var newDefs fu c' s' n h
    unfold rsStateBody rsStateN
    refine valN_iteCmp_eq _ _ _ _ _ _ _ 0 0 _ (v "r" 0 rfl _) (evalF_lit_any _ _ _ _) (fun _ ↦ ?_)
      (fun h ↦ absurd rfl h)
    exact evalF_add_nat _ _ _ _ _ _ _ (v "x" x rfl _) (evalF_mul_nat _ _ _ _ _ _ _
      (rsPL_value (F + 3 * ((bits + G - 1) / G - 1) + 2 * 0 + 11) c' (bits := bits) (G := G)
        (L := L) rfl rfl rfl hg) (v "y" y rfl _))
  | succ r ih =>
    intro c Rs Bs Gs Ls WE WM X Y E C S Fa hFa harrT hr hB hG hL hwE hwM hX hY hE hC hS
    subst hFa
    rw [evalF_app_any newDefs _ c "rwModState" "rwModState" _ _ new_rwModState_lookup]
    simp only [rsStateParams, List.map_cons, List.map_nil, hr, hB, hG, hL, hwE, hwM, hX, hY, hE,
      hC, hS, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
    set c' : Ctx := { c with vars := ("r", ((r + 1 : Nat) : ℂ)) :: ("bits", (bits : ℂ)) ::
      ("gSep", (G : ℂ)) :: ("pieceLen", (L : ℂ)) :: ("wExp", (wE : ℂ)) :: ("wMul", (wM : ℂ)) ::
      ("x", (x : ℂ)) :: ("y", (y : ℂ)) :: ("e", (e : ℂ)) :: ("numWinMul", (nW : ℂ)) ::
      ("tSize", (tSize : ℂ)) :: c.vars }
    have v := fun (s' : String) (n : Nat) (h : c'.lookupVar s' = (n : ℂ)) (fu : Nat) ↦
      valN_var newDefs fu c' s' n h
    have hp : ∀ fu, SExpr.evalF newDefs fu c' ((SExpr.var "r").sub (.lit 1)) = (r : ℂ) := by
      intro fu
      simpa only [Nat.add_sub_cancel] using
        valN_sub newDefs fu c' (.var "r") (.lit 1) (r + 1) 1 (v "r" (r + 1) rfl _)
          (evalF_lit_any _ _ _ _) (by omega)
    unfold rsStateBody
    refine valN_iteCmp_eq _ _ _ _ _ _ _ (r + 1) 0 _ (v "r" (r + 1) rfl _) (evalF_lit_any _ _ _ _)
      (fun h ↦ absurd h (by omega)) (fun _ ↦ ?_)
    have hin := ih c' ((SExpr.var "r").sub (.lit 1)) (.var "bits") (.var "gSep") (.var "pieceLen")
      (.var "wExp") (.var "wMul") (.var "x") (.var "y") (.var "e") (.var "numWinMul")
      (.var "tSize") _ rfl (fun j ↦ harrT j) (hp _) (v "bits" bits rfl _) (v "gSep" G rfl _)
      (v "pieceLen" L rfl _) (v "wExp" wE rfl _) (v "wMul" wM rfl _) (v "x" x rfl _)
      (v "y" y rfl _) (v "e" e rfl _) (v "numWinMul" nW rfl _) (v "tSize" tSize rfl _)
    have hstep := rsStep_value (F + 2 * r + 2)
      (F + 3 * ((bits + G - 1) / G - 1) + 2 * r + 13 + 1) c' (.var "bits") (.var "gSep")
      (.var "pieceLen") (.var "wExp") (.var "wMul") _ (.var "e") ((SExpr.var "r").sub (.lit 1))
      (.var "numWinMul") (.var "tSize") bits G L wE wM
      (rsStateN T ((bits + G - 1) / G) G L wE wM x y e nW tSize r) e r nW tSize T (by omega)
      (fun j ↦ harrT j) hb hg hGL (v "bits" bits rfl _) (v "gSep" G rfl _) (v "pieceLen" L rfl _)
      (v "wExp" wE rfl _) (v "wMul" wM rfl _) hin (v "e" e rfl _) (hp _)
      (v "numWinMul" nW rfl _) (v "tSize" tSize rfl _)
    rw [show F + 3 * ((bits + G - 1) / G - 1) + 2 * (r + 1) + 13 =
      F + 3 * ((bits + G - 1) / G - 1) + 2 * r + 13 + 1 + 1 by ring]
    exact hstep

/-! ### The row's words -/

def reStE : SExpr :=
  .app "rwModState" [.var "numMults", .var "bits", .var "gSep", .var "pieceLen", .var "wExp",
    .var "wMul", .app "getReg" [.var "z", .var "pBase", mrPcL],
    .app "getReg" [.var "z", .var "wBase", mrPcL],
    .app "getReg" [.var "z", .var "expWire", (SExpr.var "numMults").mul (.var "wExp")],
    .var "numWinMul", .var "tSize"]

def rePreE : SExpr := .app "setReg" [mrClrE, .var "cb", meNRE, .lit 0]

def reQE : SExpr :=
  .app "setReg" [.app "setReg" [mrClrE, .var "pBase", mrPcL, reStE.mod rsPL], .var "wBase", mrPcL,
    reStE.fdiv rsPL]

theorem re_binders : rwME.binders = [("α", none)] := rfl
theorem re_assumes : rwME.assumes = some { ket := fullKet rePreE } := rfl
theorem re_ensures : rwME.ensures = some { ket := gapKet (.var "cb") meHI reQE } := rfl

section REValues

variable {dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA : Nat}

theorem rz_of_me {cc : Ctx}
    (h : Binds cc (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA)) :
    Binds cc (rzBinds wE wM bits g L pb wb ob az nW ctrl) :=
  h.mono (by simp)

/-- `measLaChain`: the loop's record count -/
theorem reNR_value (F : Nat) (cc : Ctx)
    (h : Binds cc (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA)) :
    SExpr.evalF newDefs (F + 6) cc meNRE = ((nM * (2 * nW * laM (wE + wM) W) : Nat) : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  unfold meNRE
  rw [evalF_app_any newDefs (F + 5) cc "measLaChain" "measLaChain" _ _ new_measLaChain_lookup]
  simp only [mlcParams, List.map_cons, List.map_nil, v _ _ (h.get "wExp" wE),
    v _ _ (h.get "wMul" wM), v _ _ (h.get "W" W), v _ _ (h.get "numMults" nM),
    v _ _ (h.get "numWinMul" nW), List.zip_cons_cons, List.zip_nil_right, List.cons_append,
    List.nil_append]
  set c' : Ctx := { cc with vars := ("wExp", (wE : ℂ)) :: ("wMul", (wM : ℂ)) :: ("W", (W : ℂ)) ::
    ("numMults", (nM : ℂ)) :: ("numWinMul", (nW : ℂ)) :: cc.vars }
  have hla : SExpr.evalF newDefs (F + 5) c'
      (.app "measLookupAdd" [(SExpr.var "wExp").add (.var "wMul"), .var "W"]) =
      ((laM (wE + wM) W : Nat) : ℂ) := by
    exact measLookupAdd_newA (F + 1) c' _ _ (appsOf_add2 "wExp" "wMul") (appsOf_var "W")
      (fun f ↦ maW_value c' rfl rfl _ f) (fun f ↦ valN_var _ _ _ _ _ rfl)
  unfold mlcBody
  rw [evalF_mul_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
    (valN_var _ _ c' "numMults" nM rfl)) (valN_var _ _ c' "numWinMul" nW rfl)) hla]
  congr 1
  ring

theorem reHI_value (F : Nat) (cc : Ctx)
    (h : Binds cc (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA)) :
    SExpr.evalF newDefs (F + 6) cc meHI = ((cb + nM * (2 * nW * laM (wE + wM) W) : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb)) (reNR_value F cc h)

theorem rePreE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 8) cc rePreE =
      (SharedGadgets.Runway.mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
        (nM * (2 * nW * laM (wE + wM) W)) z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 7) cc _ _ _ _ _ cb _ 0
    (mrClrE_value F cc (rz_of_me h) hz hg) (valN_var _ _ _ _ _ (h.get "cb" cb))
    (reNR_value (F + 1) cc h) (evalF_lit_any _ _ _ _)

/-- the loop's state, read from the row's input word -/
theorem reSt_value (F Fa : Nat) (cc : Ctx) {z : Nat} {T : Nat → Nat}
    (hFa : Fa = F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 13)
    (h : Binds cc (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hb : 0 < bits) (hg : 0 < g) (hgL : g ≤ L) :
    SExpr.evalF newDefs (Fa + 1) cc reStE =
      (reSN T ((bits + g - 1) / g) g L pb wb xw nM wE wM nW tSize nM z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hPL : ∀ fu, 2 ≤ fu →
      SExpr.evalF newDefs fu cc mrPcL = (((bits + g - 1) / g * L : Nat) : ℂ) :=
    fun fu hfu ↦ by
      obtain ⟨F1, rfl⟩ : ∃ F1, fu = F1 + 2 := ⟨fu - 2, by omega⟩
      exact evalF_mul_nat _ _ _ _ _ _ _ (mrPc_value F1 cc (rz_of_me h) hg)
        (v _ _ (h.get "pieceLen" L) (F1 + 2))
  obtain ⟨F2, hF2⟩ : ∃ F2, Fa = F2 + 1 := ⟨Fa - 1, by omega⟩
  have g1 : SExpr.evalF newDefs Fa cc (.app "getReg" [.var "z", .var "pBase", mrPcL]) =
      (getRegN z pb ((bits + g - 1) / g * L) : ℂ) := by
    rw [hF2]
    exact getReg_value newDefs new_getReg_lookup F2 cc _ _ _ z _ _ (v _ _ hz _)
      (v _ _ (h.get "pBase" pb) _) (hPL F2 (by omega))
  have g2 : SExpr.evalF newDefs Fa cc (.app "getReg" [.var "z", .var "wBase", mrPcL]) =
      (getRegN z wb ((bits + g - 1) / g * L) : ℂ) := by
    rw [hF2]
    exact getReg_value newDefs new_getReg_lookup F2 cc _ _ _ z _ _ (v _ _ hz _)
      (v _ _ (h.get "wBase" wb) _) (hPL F2 (by omega))
  have g3 : SExpr.evalF newDefs Fa cc
      (.app "getReg" [.var "z", .var "expWire", (SExpr.var "numMults").mul (.var "wExp")]) =
      (getRegN z xw (nM * wE) : ℂ) := by
    rw [hF2]
    exact getReg_value newDefs new_getReg_lookup F2 cc _ _ _ z xw (nM * wE) (v _ _ hz _)
      (v _ _ (h.get "expWire" xw) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ (h.get "numMults" nM) _) (v _ _ (h.get "wExp" wE) _))
  exact rsState_value F bits g L wE wM _ _ _ nW tSize T hb hg hgL nM cc _ _ _ _ _ _ _ _ _ _ _ Fa
    hFa harrT (v _ _ (h.get "numMults" nM) _) (v _ _ (h.get "bits" bits) _)
    (v _ _ (h.get "gSep" g) _) (v _ _ (h.get "pieceLen" L) _) (v _ _ (h.get "wExp" wE) _)
    (v _ _ (h.get "wMul" wM) _) g1 g2 g3 (v _ _ (h.get "numWinMul" nW) _)
    (v _ _ (h.get "tSize" tSize) _)

/-- the post word: the two registers hold the halves of `rwModState` -/
theorem reQE_value (F : Nat) (cc : Ctx) {z : Nat} {T : Nat → Nat}
    (h : Binds cc (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hb : 0 < bits) (hg : 0 < g) (hgL : g ≤ L) :
    SExpr.evalF newDefs (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 16) cc reQE =
      (reQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl xw nM wE wM nW tSize z :
        ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hPL : ∀ fu, 2 ≤ fu →
      SExpr.evalF newDefs fu cc mrPcL = (((bits + g - 1) / g * L : Nat) : ℂ) :=
    fun fu hfu ↦ by
      obtain ⟨F1, rfl⟩ : ∃ F1, fu = F1 + 2 := ⟨fu - 2, by omega⟩
      exact evalF_mul_nat _ _ _ _ _ _ _ (mrPc_value F1 cc (rz_of_me h) hg)
        (v _ _ (h.get "pieceLen" L) (F1 + 2))
  have hPw : ∀ fu, 2 ≤ fu →
      SExpr.evalF newDefs fu cc rsPL = ((2 ^ ((bits + g - 1) / g * L) : Nat) : ℂ) :=
    fun fu hfu ↦ by
      obtain ⟨F1, rfl⟩ : ∃ F1, fu = F1 + 2 := ⟨fu - 2, by omega⟩
      exact rsPL_value F1 cc (h.get "bits" bits) (h.get "gSep" g) (h.get "pieceLen" L) hg
  have s1 := reSt_value F (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 13) cc rfl h harrT hz hb
    hg hgL (T := T)
  have s2 := reSt_value (F + 1) (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 14) cc (by omega) h
    harrT hz hb hg hgL (T := T)
  unfold reQE reQN
  exact setReg_value newDefs new_setReg_lookup (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 15) cc
    _ _ _ _ _ wb _ _
    (setReg_value newDefs new_setReg_lookup (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 14) cc _ _
      _ _ _ pb _ _
      (mrClrE_value (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 7) cc (rz_of_me h) hz hg)
      (v _ _ (h.get "pBase" pb) _) (hPL _ (by omega))
      (valN_mod _ _ _ _ _ _ _ s1 (hPw _ (by omega)) (Nat.two_pow_pos _)))
    (v _ _ (h.get "wBase" wb) _) (hPL _ (by omega))
    (valN_fdiv _ _ _ _ _ _ _ s2 (hPw _ (by omega)) (Nat.two_pow_pos _))

end REValues

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rsStep_value
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rsState_value
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.reQE_value
