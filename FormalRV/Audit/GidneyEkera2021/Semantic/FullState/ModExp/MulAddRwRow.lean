import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulAddRwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddCall
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRow

/-!
# The parsed row of `gMultiplyAddRwLoaded` with runways

This module parses the runway multiply-add pass (`rwMA`) and states its row. The pre word clears
both registers' carry cells, the lookup-output area, the zones and the records and sets the control;
the post word writes the source define `rwPassSum` into the target. It pins the runway defines
`vwWord` and `rwPassSum` (`new_vwWord_lookup`, `new_rwPass_lookup`), defines the row's words
(`mrClrE`, `mrPreE`, `mrQE`) and proves its binders, assumes and ensures.
-/

set_option autoImplicit false

/-! ## `gMultiplyAddRwLoaded` with runways: the parsed row and its words' values

The row's pre word clears both registers' carry cells, the lookup-output area, the zones, the
records and sets the control; its post word writes the source define `rwPassSum` into the
target. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def rwMA from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gMultiplyAddRwLoaded"

/-! ### The runway defines -/

def vwWordBody : SExpr :=
  .sum "v" (.app "vwWidth" [.var "bits", .var "gSep", .var "pieceLen"])
    ((SExpr.app "bit" [.app "rwFolded" [.var "bits", .var "gSep", .var "pieceLen", .lit 0,
      .var "y"], .app "vwPos" [.var "bits", .var "gSep", .var "pieceLen", .lit 0, .var "v"]]).mul
      ((SExpr.lit 2).pow (.var "v")))

def rwPassIdx : SExpr :=
  ((((((SExpr.lit 2).mul (.var "m")).add (.var "pass")).mul (.var "numWinMul")).add
    (.var "k")).mul (.var "tSize")).add (.var "e") |>.add
    (((SExpr.lit 2).pow (.var "wExp")).mul
      ((SExpr.shr (.app "vwWord" [.var "bits", .var "gSep", .var "pieceLen", .var "y"])
        ((SExpr.var "k").mul (.var "wMul"))).mod ((SExpr.lit 2).pow (.var "wMul"))))

def rwPassTerm : SExpr :=
  (SExpr.shr (.idx "T" rwPassIdx) ((SExpr.var "p").mul (.var "gSep"))).mod
    ((SExpr.lit 2).pow (.var "gSep"))

def rwPassBody : SExpr :=
  .sum "p" pieceCountE
    ((((SExpr.shr (.var "x") ((SExpr.var "p").mul (.var "pieceLen"))).mod
      ((SExpr.lit 2).pow (.var "pieceLen"))).add (.sum "k" (.var "numWinMul") rwPassTerm)).mod
        ((SExpr.lit 2).pow (.var "pieceLen")) |>.mul
      ((SExpr.lit 2).pow ((SExpr.var "p").mul (.var "pieceLen"))))

theorem new_vwWord_lookup : newDefs.find? (fun p => p.1 == "vwWord") =
    some ("vwWord", { params := ["bits", "gSep", "pieceLen", "y"], body := vwWordBody }) := rfl

theorem new_rwPass_lookup : newDefs.find? (fun p => p.1 == "rwPassSum") =
    some ("rwPassSum", { params := ["bits", "gSep", "pieceLen", "wExp", "wMul", "x", "y", "e",
      "m", "pass", "numWinMul", "tSize"], body := rwPassBody }) := rfl

/-- `vwWord` of a pattern -/
theorem vwWord_value (F : Nat) (c : Ctx) (Be Ge Le Ye : SExpr) (bits G L y : Nat)
    (hb : 0 < bits) (hg : 0 < G) (hGL : G ≤ L)
    (hB : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 8) c Be = (bits : ℂ))
    (hG : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 8) c Ge = (G : ℂ))
    (hL : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 8) c Le = (L : ℂ))
    (hY : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 8) c Ye = (y : ℂ)) :
    SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 9) c
      (.app "vwWord" [Be, Ge, Le, Ye]) = (vwWordN ((bits + G - 1) / G) G L y : ℂ) := by
  set P := (bits + G - 1) / G with hP
  rw [evalF_app_any newDefs (F + 3 * (P - 1) + 8) c "vwWord" "vwWord" _ _ new_vwWord_lookup]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, hY, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) ::
    ("pieceLen", (L : ℂ)) :: ("y", (y : ℂ)) :: c.vars }
  unfold vwWordBody
  rw [valN_sum newDefs (F + 3 * (P - 1) + 8) c' "v" _ _ (vwWidthN P G L)
      (fun v ↦ bitN (rwFoldN G L 0 P (P - 1) y) (vwPosN P G L 0 v) * 2 ^ v)
      (vwWidth_value (F + 3 * (P - 1) + 4) c' _ _ _ bits G L hb hg (valN_var _ _ _ _ _ rfl)
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)) ?_, foldl_range_add_eq_sum]
  · rfl
  intro v _
  set cv : Ctx := c'.withVar "v" (v : ℂ)
  have x := fun (s : String) (n : Nat) (h : cv.lookupVar s = (n : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cv s n h
  refine evalF_mul_nat _ _ _ _ _ _ _ ?_
    (valN_pow _ _ _ _ _ 2 v (evalF_lit_any _ _ _ _) (x "v" v rfl _))
  exact bit_value_gen newDefs new_bit_lookup (F + 3 * (P - 1) + 7) cv _ _ _ _
    (rwFolded_value F cv _ _ _ _ _ bits G L 0 y hb hg hGL (x "bits" bits rfl _)
      (x "gSep" G rfl _) (x "pieceLen" L rfl _) (evalF_lit_any _ _ _ _) (x "y" y rfl _))
    (vwPos_value (F + 3 * (P - 1) + 3) cv _ _ _ _ _ bits G L 0 v hb hg (x "bits" bits rfl _)
      (x "gSep" G rfl _) (x "pieceLen" L rfl _) (evalF_lit_any _ _ _ _) (x "v" v rfl _))

/-- `rwPassSum`: the target after the pass's windows -/
theorem rwPass_value (F : Nat) (c : Ctx) (As : List SExpr)
    (bits G L wE wM x y e m pass nW tSize : Nat) (T : Nat → Nat)
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (hb : 0 < bits) (hg : 0 < G)
    (hGL : G ≤ L)
    (hA : As.map (fun a ↦ SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 9) c a) =
      [bits, G, L, wE, wM, x, y, e, m, pass, nW, tSize].map (fun v ↦ ((v : Nat) : ℂ))) :
    SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 10) c (.app "rwPassSum" As) =
      (mrAccN T ((bits + G - 1) / G) G L m pass nW tSize wE wM x y e nW : ℂ) := by
  set P := (bits + G - 1) / G with hP
  rw [evalF_app_any newDefs (F + 3 * (P - 1) + 9) c "rwPassSum" "rwPassSum" _ _ new_rwPass_lookup,
    hA]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) ::
    ("pieceLen", (L : ℂ)) :: ("wExp", (wE : ℂ)) :: ("wMul", (wM : ℂ)) :: ("x", (x : ℂ)) ::
    ("y", (y : ℂ)) :: ("e", (e : ℂ)) :: ("m", (m : ℂ)) :: ("pass", (pass : ℂ)) ::
    ("numWinMul", (nW : ℂ)) :: ("tSize", (tSize : ℂ)) :: c.vars }
  have hpc : SExpr.evalF newDefs (F + 3 * (P - 1) + 9) c' pieceCountE = (P : ℂ) :=
    pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 3 * (P - 1) + 7) c'
      _ _ bits G (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) hg
  unfold rwPassBody
  rw [valN_sum newDefs (F + 3 * (P - 1) + 9) c' "p" _ _ P
      (fun p ↦ ((x / 2 ^ (p * L)) % 2 ^ L + ∑ j ∈ Finset.range nW,
        (T (((2 * m + pass) * nW + j) * tSize + e + 2 ^ wE *
          ((vwWordN P G L y / 2 ^ (j * wM)) % 2 ^ wM)) / 2 ^ (p * G)) % 2 ^ G) % 2 ^ L *
        2 ^ (p * L)) hpc ?_, foldl_range_add_eq_sum]
  · unfold mrAccN mrEnt
    simp only [Nat.shiftRight_eq_div_pow]
  intro p _
  set cp : Ctx := c'.withVar "p" (p : ℂ)
  have xp := fun (s : String) (n : Nat) (h : cp.lookupVar s = (n : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cp s n h
  have p2 : ∀ (cc : Ctx) (a : SExpr) (n : Nat),
      SExpr.evalF newDefs (F + 3 * (P - 1) + 9) cc a = (n : ℂ) →
      SExpr.evalF newDefs (F + 3 * (P - 1) + 9) cc ((SExpr.lit 2).pow a) = ((2 ^ n : Nat) : ℂ) :=
    fun cc a n h ↦ valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) h
  have hsum : SExpr.evalF newDefs (F + 3 * (P - 1) + 9) cp (.sum "k" (.var "numWinMul") rwPassTerm)
      = ((∑ j ∈ Finset.range nW, (T (((2 * m + pass) * nW + j) * tSize + e + 2 ^ wE *
          ((vwWordN P G L y / 2 ^ (j * wM)) % 2 ^ wM)) / 2 ^ (p * G)) % 2 ^ G : Nat) : ℂ) := by
    rw [valN_sum newDefs (F + 3 * (P - 1) + 9) cp "k" _ _ nW _ (xp "numWinMul" nW rfl _) ?_,
      foldl_range_add_eq_sum]
    intro j _
    set ck : Ctx := cp.withVar "k" (j : ℂ)
    have xk := fun (s : String) (n : Nat) (h : ck.lookupVar s = (n : ℂ)) (fu : Nat) ↦
      valN_var newDefs fu ck s n h
    have hw : SExpr.evalF newDefs (F + 3 * (P - 1) + 9) ck
        (.app "vwWord" [.var "bits", .var "gSep", .var "pieceLen", .var "y"]) =
        (vwWordN P G L y : ℂ) :=
      vwWord_value F ck _ _ _ _ bits G L y hb hg hGL (xk "bits" bits rfl _) (xk "gSep" G rfl _)
        (xk "pieceLen" L rfl _) (xk "y" y rfl _)
    have hidx : SExpr.evalF newDefs (F + 3 * (P - 1) + 9) ck rwPassIdx =
        ((((2 * m + pass) * nW + j) * tSize + e + 2 ^ wE *
          ((vwWordN P G L y / 2 ^ (j * wM)) % 2 ^ wM) : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (xk "m" m rfl _))
          (xk "pass" pass rfl _))
          (xk "numWinMul" nW rfl _)) (xk "k" j rfl _)) (xk "tSize" tSize rfl _))
        (xk "e" e rfl _))
        (evalF_mul_nat _ _ _ _ _ _ _ (p2 _ _ _ (xk "wExp" wE rfl _))
          (valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ hw
            (evalF_mul_nat _ _ _ _ _ _ _ (xk "k" j rfl _) (xk "wMul" wM rfl _)))
            (p2 _ _ _ (xk "wMul" wM rfl _)) (Nat.two_pow_pos _)))
    have hT : SExpr.evalF newDefs (F + 3 * (P - 1) + 9) ck (.idx "T" rwPassIdx) =
        ((T (((2 * m + pass) * nW + j) * tSize + e + 2 ^ wE *
          ((vwWordN P G L y / 2 ^ (j * wM)) % 2 ^ wM)) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN hidx]
      exact harrT _
    exact valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ hT
      (evalF_mul_nat _ _ _ _ _ _ _ (xk "p" p rfl _) (xk "gSep" G rfl _)))
      (p2 _ _ _ (xk "gSep" G rfl _)) (Nat.two_pow_pos _)
  exact evalF_mul_nat _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ (xp "x" x rfl _)
        (evalF_mul_nat _ _ _ _ _ _ _ (xp "p" p rfl _) (xp "pieceLen" L rfl _)))
        (p2 _ _ _ (xp "pieceLen" L rfl _)) (Nat.two_pow_pos _)) hsum)
      (p2 _ _ _ (xp "pieceLen" L rfl _)) (Nat.two_pow_pos _))
    (p2 _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (xp "p" p rfl _) (xp "pieceLen" L rfl _)))

/-! ### The row's words -/

def mrPcL : SExpr := pieceCountE.mul (.var "pieceLen")

def mrClrE : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg" [.app "setReg" [.app "setReg" [.var "z",
    (SExpr.var "pBase").add mrPcL, pieceCountE, .lit 0], (SExpr.var "wBase").add mrPcL,
    pieceCountE, .lit 0], laOutE, laOutWE, .lit 0], .var "addrZone", lwZsE, .lit 0], .var "ctrl",
    .lit 1, .lit 1]

def mrPreE : SExpr := .app "setReg" [mrClrE, .var "cb", maNRE, .lit 0]

def mrEWE : SExpr := (SExpr.var "eBase").add ((SExpr.var "eWin").mul (.var "wExp"))

def mrPassArgs : List SExpr :=
  [.var "bits", .var "gSep", .var "pieceLen", .var "wExp", .var "wMul",
    .app "getReg" [.var "z", maTgE, mrPcL], .app "getReg" [.var "z", maSrE, mrPcL],
    .app "getReg" [.var "z", mrEWE, .var "wExp"], .var "m", .var "pass", .var "numWinMul",
    .var "tSize"]

def mrQE : SExpr := .app "setReg" [mrClrE, maTgE, mrPcL, .app "rwPassSum" mrPassArgs]

theorem mr_binders : rwMA.binders = [("α", none)] := rfl
theorem mr_assumes : rwMA.assumes = some { ket := fullKet mrPreE } := rfl
theorem mr_ensures : rwMA.ensures = some { ket := gapKet (.var "cb") maHI mrQE } := rfl

/-- the names the clears read -/
abbrev rzBinds (wE wM bits g L pb wb ob az nW ctrl : Nat) : List (String × Nat) :=
  [("wExp", wE), ("wMul", wM), ("bits", bits), ("gSep", g), ("pieceLen", L), ("pBase", pb),
    ("wBase", wb), ("outBase", ob), ("addrZone", az), ("numWinMul", nW), ("ctrl", ctrl)]

/-- the row's names: the pass's, and the lookup-output area -/
abbrev mrBinds (dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  maBinds dim wE wM W bits g L pb wb az eb ew m pass nWin nW tSize ctrl cb ++ [("outBase", ob)]

section MRValues

variable {dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb : Nat}

theorem ma_of_mr {cc : Ctx}
    (h : Binds cc (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb)) :
    Binds cc (maBinds dim wE wM W bits g L pb wb az eb ew m pass nWin nW tSize ctrl cb) :=
  h.mono (fun _ hp ↦ List.mem_append_left _ hp)

theorem rz_of_mr {cc : Ctx}
    (h : Binds cc (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb)) :
    Binds cc (rzBinds wE wM bits g L pb wb ob az nW ctrl) :=
  h.mono (by simp)

theorem mrPc_value (F : Nat) (cc : Ctx)
    (h : Binds cc (rzBinds wE wM bits g L pb wb ob az nW ctrl)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 2) cc pieceCountE = (((bits + g - 1) / g : Nat) : ℂ) :=
  pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F cc _ _ bits g
    (valN_var _ _ _ _ _ (h.get "bits" bits)) (valN_var _ _ _ _ _ (h.get "gSep" g)) hg

theorem mrClrE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (rzBinds wE wM bits g L pb wb ob az nW ctrl))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 7) cc mrClrE =
      (mrClrN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hNZ : SExpr.evalF newDefs (F + 5) cc lwZsE = ((lwS wE wM : Nat) : ℂ) := by
    exact zs_value (F + 2) cc _ _ wE wM (valN_var _ _ _ _ _ (h.get "wExp" wE))
      (valN_var _ _ _ _ _ (h.get "wMul" wM))
  have hPL := fun (F1 : Nat) ↦ evalF_mul_nat _ _ _ _ _ _ _ (mrPc_value F1 cc h hg)
    (v _ _ (h.get "pieceLen" L) (F1 + 2))
  have hOW : SExpr.evalF newDefs (F + 4) cc laOutWE =
      (((bits + g - 1) / g * (L + 1) : Nat) : ℂ) :=
    slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
      new_ceilDiv_lookup (F + 1) cc _ _ _ bits g L (v _ _ (h.get "bits" bits) _)
      (v _ _ (h.get "gSep" g) _) (v _ _ (h.get "pieceLen" L) _) hg
  unfold mrClrE mrClrN
  exact setReg_value newDefs new_setReg_lookup (F + 6) cc _ _ _ _ _ ctrl 1 1
    (setReg_value newDefs new_setReg_lookup (F + 5) cc _ _ _ _ _ az (lwS wE wM) 0
      (setReg_value newDefs new_setReg_lookup (F + 4) cc _ _ _ _ _ ob _ 0
        (setReg_value newDefs new_setReg_lookup (F + 3) cc _ _ _ _ _ _ _ 0
          (setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ z _ _ 0 (v _ _ hz _)
            (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "pBase" pb) _) (hPL F))
            (mrPc_value F cc h hg) (evalF_lit_any _ _ _ _))
          (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "wBase" wb) _) (hPL (F + 1)))
          (mrPc_value (F + 1) cc h hg) (evalF_lit_any _ _ _ _))
        (v _ _ (h.get "outBase" ob) _) hOW (evalF_lit_any _ _ _ _))
      (v _ _ (h.get "addrZone" az) _) hNZ (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "ctrl" ctrl) _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

theorem mrNR_value (F : Nat) (cc : Ctx)
    (h : Binds cc (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc maNRE = ((nW * laM (wE + wM) W : Nat) : ℂ) := by
  exact maNR_valueC F cc (maBinds_sub (ma_of_mr h))

theorem mrHI_value (F : Nat) (cc : Ctx)
    (h : Binds cc (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc maHI = ((cb + nW * laM (wE + wM) W : Nat) : ℂ) := by
  exact maHI_valueC F cc (maBinds_sub (ma_of_mr h))

theorem mrPreE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 8) cc mrPreE =
      (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 7) cc _ _ _ _ _ cb (nW * laM (wE + wM) W) 0
    (mrClrE_value F cc (rz_of_mr h) hz hg) (valN_var _ _ _ _ _ (h.get "cb" cb))
    (mrNR_value (F + 3) cc h)
    (evalF_lit_any _ _ _ _)

theorem mrTg_value (fu : Nat) (cc : Ctx)
    (h : Binds cc (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb))
    (hpw : pb ≤ wb) :
    SExpr.evalF newDefs fu cc maTgE = ((pb + ((m + pass + 1) % 2) * (wb - pb) : Nat) : ℂ) := by
  exact maTg_value fu cc (ma_of_mr h) hpw

theorem mrSr_value (fu : Nat) (cc : Ctx)
    (h : Binds cc (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb))
    (hpw : pb ≤ wb) :
    SExpr.evalF newDefs fu cc maSrE = ((pb + ((m + pass) % 2) * (wb - pb) : Nat) : ℂ) := by
  exact maSr_value fu cc (ma_of_mr h) hpw

/-- the post word: the target holds `rwPassSum` of the target and the source -/
theorem mrQE_value (F : Nat) (cc : Ctx) {z : Nat} {T : Nat → Nat}
    (h : Binds cc (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hpw : pb ≤ wb) (hb : 0 < bits) (hg : 0 < g)
    (hgL : g ≤ L) :
    SExpr.evalF newDefs (F + 3 * ((bits + g - 1) / g - 1) + 11) cc mrQE =
      (mrQN T ((bits + g - 1) / g) g L pb wb ob (pb + ((m + pass + 1) % 2) * (wb - pb))
        (pb + ((m + pass) % 2) * (wb - pb)) az (lwS wE wM) ctrl (eb + ew * wE) m pass nW
        tSize wE wM z : ℂ) := by
  set P := (bits + g - 1) / g with hP
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hPL := fun (F1 : Nat) ↦ evalF_mul_nat _ _ _ _ _ _ _
    (mrPc_value F1 cc (rz_of_mr h) hg)
    (v _ _ (h.get "pieceLen" L) (F1 + 2))
  have g1 : SExpr.evalF newDefs (F + 3 * (P - 1) + 9) cc (.app "getReg" [.var "z", maTgE, mrPcL]) =
      (getRegN z (pb + ((m + pass + 1) % 2) * (wb - pb)) (P * L) : ℂ) :=
    getReg_value newDefs new_getReg_lookup (F + 3 * (P - 1) + 8) cc _ _ _ z _ _ (v _ _ hz _)
      (mrTg_value _ cc h hpw) (hPL (F + 3 * (P - 1) + 6))
  have g2 : SExpr.evalF newDefs (F + 3 * (P - 1) + 9) cc (.app "getReg" [.var "z", maSrE, mrPcL]) =
      (getRegN z (pb + ((m + pass) % 2) * (wb - pb)) (P * L) : ℂ) :=
    getReg_value newDefs new_getReg_lookup (F + 3 * (P - 1) + 8) cc _ _ _ z _ _ (v _ _ hz _)
      (mrSr_value _ cc h hpw) (hPL (F + 3 * (P - 1) + 6))
  have g3 : SExpr.evalF newDefs (F + 3 * (P - 1) + 9) cc
      (.app "getReg" [.var "z", mrEWE, .var "wExp"]) = (getRegN z (eb + ew * wE) wE : ℂ) :=
    getReg_value newDefs new_getReg_lookup (F + 3 * (P - 1) + 8) cc _ _ _ z (eb + ew * wE) wE
      (v _ _ hz _) (aff_value _ _ _ _ _ _ eb ew wE (h.get "eBase" eb) (h.get "eWin" ew)
        (h.get "wExp" wE)) (v _ _ (h.get "wExp" wE) _)
  have hA : mrPassArgs.map (fun a ↦ SExpr.evalF newDefs (F + 3 * (P - 1) + 9) cc a) =
      [bits, g, L, wE, wM, getRegN z (pb + ((m + pass + 1) % 2) * (wb - pb)) (P * L),
        getRegN z (pb + ((m + pass) % 2) * (wb - pb)) (P * L), getRegN z (eb + ew * wE) wE,
        m, pass, nW, tSize].map (fun v ↦ ((v : Nat) : ℂ)) := by
    simp only [mrPassArgs, List.map_cons, List.map_nil, v _ _ (h.get "bits" bits),
      v _ _ (h.get "gSep" g), v _ _ (h.get "pieceLen" L), v _ _ (h.get "wExp" wE),
      v _ _ (h.get "wMul" wM), v _ _ (h.get "m" m), v _ _ (h.get "pass" pass),
      v _ _ (h.get "numWinMul" nW), v _ _ (h.get "tSize" tSize), g1, g2, g3]
  unfold mrQE mrQN mrAt
  exact setReg_value newDefs new_setReg_lookup (F + 3 * (P - 1) + 10) cc _ _ _ _ _ _ _ _
    (mrClrE_value (F + 3 * (P - 1) + 3) cc (rz_of_mr h) hz hg)
    (mrTg_value _ cc h hpw)
    (hPL (F + 3 * (P - 1) + 8))
    (rwPass_value F cc mrPassArgs bits g L wE wM _ _ _ m pass nW tSize T harrT hb hg hgL hA)

end MRValues

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.vwWord_value
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rwPass_value
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.mrQE_value
