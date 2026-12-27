import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictWhole
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4LawNumeric
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.SubmaskIsPowerProduct
import FormalRV.QParamSpec.Hoare.SourceRows
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupRow

/-!
# Coherent `gUnloop3Step` source row from the parsed callee rows

This module gives the coherent source row of the third loop's reverse step `gUnloop3Step`: the parsed writer
families (`inWriter`, `outWriter`, `inKet`, `outKet`), their entry and exit basis labels (`inLabel`,
`outLabel`), and the row at the lowered parsed body. `source_row` derives the row from the parsed callee
rows at each binding of the saved reading, `callees_at` supplies the fourteen callee rows (lookups,
subtraction, add-back, comparison, readout and copies) from their proved parsed rows, and
`source_row_closed` states the row with no callee premise.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open HoareUnloop3StepLowering (flag)
open HoareLoop4LawNumeric (bind_values allLt_iff)
open FormalRV.QParamSpec.Hoare (evalF_amp lookupAmp_withVar)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)

-- The candidate coherent reverse-step row, parsed from the scratch source copy.

/-! ### The parsed families -/

def spectBand : Band := .range .q (.lit 0) (.var "dim")
def lowBand : Band := .range .q (.lit 0) (.var "cb")
def highBand : Band := .range .q cbWidthE (.var "dim")
def digitBand (base idx : String) : Band :=
  .strided .q
    (((SExpr.var base).add ((SExpr.lit 3).mul ((SExpr.var idx).mul (.var "w3")))).add (.lit 1))
    (((SExpr.var base).add
      ((SExpr.lit 3).mul (((SExpr.var idx).add (.lit 1)).mul (.var "w3")))).add (.lit 1))
    (.lit 3)
def railTop : SExpr :=
  (SExpr.var "helpBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))
def rail0Band : Band := .strided .q (.var "helpBase") railTop (.lit 3)
def rail1Band : Band :=
  .strided .q ((SExpr.var "helpBase").add (.lit 1)) (railTop.add (.lit 1)) (.lit 3)
def savedBand : Band := .one .q ((SExpr.var "cb").add (.var "rOff"))

def pw3 : SExpr := (SExpr.lit 2).pow (.var "w3")
def ampIdx : SExpr :=
  (SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul
    ((SExpr.var "x").add (pw3.mul ((SExpr.var "y").add (pw3.mul (.var "acc"))))))
def famKet (body : Ket) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.sum "x" pw3 (.sum "y" pw3
    (.sum "acc" (.var "modulus") body)))
def sumWord : SExpr :=
  ((SExpr.var "acc").add (.app "lookupVal" [(SExpr.lit 2).mul (.var "w3"),
    (SExpr.var "ell").add (.lit 1), .var "tOff", (SExpr.var "y").add (pw3.mul (.var "x"))])).mod
    ((SExpr.lit 2).pow ((SExpr.var "ell").add (.lit 1)))
def phaseE : SExpr :=
  (SExpr.lit 1).neg.pow ((SExpr.var "m").mul (.app "bit" [sumWord, .var "ell"]))
def outE : SExpr := .app "modAddBackVal" [.var "ell", .var "modulus", sumWord]

def inWriter : Writer :=
  ((((((((((Writer.ketE (.var "z") spectBand).tensor
    (.ketE (.var "x") (digitBand "dlogBase" "j"))).tensor
    (.ketE (.var "y") (digitBand "resBase" "k"))).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketE (.var "acc") rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false recBand)).tensor (.ketE (.var "m") savedBand)
def outWriter : Writer :=
  ((((((((((Writer.ketE (.var "z") lowBand).tensor
    (.ketE ((SExpr.var "z").shr cbWidthE) highBand)).tensor
    (.ketE (.var "x") (digitBand "dlogBase" "j"))).tensor
    (.ketE (.var "y") (digitBand "resBase" "k"))).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketE outE rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketE (.var "m") savedBand)
def inKet : Ket := famKet (.smul (.amp "α" ampIdx) (.w inWriter))
def outKet : Ket := famKet (.smul (.amp "α" ampIdx) (.smul phaseE (.w outWriter)))

theorem draft_binders : ResourceProof.gU3SReq.binders = [("m", some (.lit 2)), ("α", none)] := rfl
theorem draft_assumes : ResourceProof.gU3SReq.assumes = some { ket := inKet } := rfl
theorem draft_ensures : ResourceProof.gU3SReq.ensures = some { ket := outKet } := rfl

/-! ### The families' basis labels -/

section bands
variable (F : Nat) (cc : Ctx) (w : String → Nat) (hw : ∀ s, cc.lookupVar s = (w s : ℂ))
include hw

theorem digit_wires (base idx : String) :
    (digitBand base idx).wires gDefs F cc =
      strideWires (w base + 3 * (w idx * w "w3") + 1) 3 (w "w3") := by
  have vv (s : String) := valN_var gDefs F cc s (w s) (hw s)
  have lit (n : Nat) := evalF_lit_any gDefs F cc n
  rw [digitBand, wires_strided_q _ _ _ _ _ _ (w base + 3 * (w idx * w "w3") + 1)
    (w base + 3 * ((w idx + 1) * w "w3") + 1) 3
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv base)
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv idx) (vv "w3")))) (lit 1))
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv base)
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (vv idx) (lit 1)) (vv "w3")))) (lit 1))
    (lit 3) (by decide)]
  have e : w base + 3 * ((w idx + 1) * w "w3") + 1 - (w base + 3 * (w idx * w "w3") + 1) +
      3 - 1 = 3 * w "w3" + 3 - 1 := by rw [Nat.add_mul, one_mul]; omega
  rw [e, stride_cells _ _ (by decide)]

theorem rail_wires (r : Nat) (lo hi : SExpr)
    (hlo : SExpr.evalF gDefs F cc lo = ((w "helpBase" + r : Nat) : ℂ))
    (hhi : SExpr.evalF gDefs F cc hi = ((w "helpBase" + 3 * (w "ell" + 1) + r : Nat) : ℂ)) :
    (Band.strided .q lo hi (.lit 3)).wires gDefs F cc =
      strideWires (w "helpBase" + r) 3 (w "ell" + 1) := by
  rw [wires_strided_q _ _ _ _ _ _ _ _ 3 hlo hhi (evalF_lit_any _ _ _ _) (by decide)]
  rw [show w "helpBase" + 3 * (w "ell" + 1) + r - (w "helpBase" + r) + 3 - 1 =
    3 * (w "ell" + 1) + 3 - 1 by omega, stride_cells _ _ (by decide)]

theorem railTop_value : SExpr.evalF gDefs F cc railTop =
    ((w "helpBase" + 3 * (w "ell" + 1) : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "helpBase"))
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "ell")) (evalF_lit_any _ _ _ 1)))

theorem rail0_wires :
    rail0Band.wires gDefs F cc = strideWires (w "helpBase") 3 (w "ell" + 1) := by
  simpa using! rail_wires F cc w hw 0 _ _ (by simpa using! valN_var _ _ _ _ _ (hw "helpBase"))
    (by simpa using! railTop_value F cc w hw)

theorem rail1_wires :
    rail1Band.wires gDefs F cc = strideWires (w "helpBase" + 1) 3 (w "ell" + 1) :=
  rail_wires F cc w hw 1 _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "helpBase"))
    (evalF_lit_any _ _ _ 1)) (evalF_add_nat _ _ _ _ _ _ _ (railTop_value F cc w hw) (evalF_lit_any _ _ _ 1))

theorem range_wires (lo hi : SExpr) (a b : Nat) (hlo : SExpr.evalF gDefs F cc lo = (a : ℂ))
    (hhi : SExpr.evalF gDefs F cc hi = (b : ℂ)) :
    (Band.range .q lo hi).wires gDefs F cc = strideWires a 1 (b - a) :=
  wires_range_q _ _ _ _ _ _ _ hlo hhi

theorem saved_wires : savedBand.wires gDefs F cc = [w "cb" + w "rOff"] :=
  wires_one_q _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "cb"))
    (valN_var _ _ _ _ _ (hw "rOff")))

end bands

/-- The entry member `(z, x, y, acc)` with saved reading `m`, in the row's writer order. -/
noncomputable def inLabel (v : String → Nat) (m z x y acc : Nat) : Nat → Bool :=
  writeBits [v "cb" + v "rOff"] m <| clearBand (strideWires (v "cb") 1 (bandWidth v)) <|
  clearBand [flag v] <| clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  writeBits (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) acc <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 3 * (v "k" * v "w3") + 1) 3 (v "w3")) y <|
  writeBits (strideWires (v "dlogBase" + 3 * (v "j" * v "w3") + 1) 3 (v "w3")) x <|
  writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false)

/-- The exit member: the spectator word outside the step's records, the restored data and
workspace, the rail-1 result `out`, and the saved reading. -/
noncomputable def outLabel (v : String → Nat) (m z x y out : Nat) : Nat → Bool :=
  writeBits [v "cb" + v "rOff"] m <| clearBand [flag v] <|
  clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  writeBits (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) out <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 3 * (v "k" * v "w3") + 1) 3 (v "w3")) y <|
  writeBits (strideWires (v "dlogBase" + 3 * (v "j" * v "w3") + 1) 3 (v "w3")) x <|
  writeBits (strideWires (v "cb" + bandWidth v) 1 (v "dim" - (v "cb" + bandWidth v)))
    (z >>> (v "cb" + bandWidth v)) <|
  writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false)

theorem in_basis (F : Nat) (cc : Ctx) (w : String → Nat)
    (hw : ∀ s, cc.lookupVar s = (w s : ℂ)) :
    basisOf gDefs F cc inWriter (fun _ ↦ false) =
      inLabel w (w "m") (w "z") (w "x") (w "y") (w "acc") := by
  have vv (s : String) := valN_var gDefs F cc s (w s) (hw s)
  have lit (n : Nat) := evalF_lit_any gDefs F cc n
  have hs : spectBand.wires gDefs F cc = strideWires 0 1 (w "dim") := by
    simpa using! range_wires F cc w hw _ _ 0 (w "dim") (lit 0) (vv "dim")
  have ha : addrBand.wires gDefs F cc = strideWires (w "addrBase") 1 (2 * w "w3") := by
    simpa using! range_wires F cc w hw _ _ (w "addrBase") (w "addrBase" + 2 * w "w3")
      (vv "addrBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")))
  have hp : HoareLoop3StepWriters.productBand.wires gDefs F cc = strideWires (w "ppBase") 1 (2 ^ (2 * w "w3")) := by
    simpa using! range_wires F cc w hw _ _ (w "ppBase") (w "ppBase" + 2 ^ (2 * w "w3"))
      (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 _ (lit 2)
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))))
  have hr : recBand.wires gDefs F cc = strideWires (w "cb") 1 (bandWidth w) := by
    simpa using! range_wires F cc w hw _ _ (w "cb") (w "cb" + bandWidth w) (vv "cb")
      (cb_width_value F cc w hw)
  have hf : flagBand.wires gDefs F cc = [flag w] := wires_one_q _ _ _ _ _ (by
    unfold flag
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2))
  simp only [inWriter, basisOf, evalF_var_any, hw, toN_natCast, hs, ha, hp, hr, hf,
    digit_wires F cc w hw, rail0_wires F cc w hw, rail1_wires F cc w hw,
    carry_wires F cc w hw, saved_wires F cc w hw, inLabel, clearBand]

theorem out_basis (F : Nat) (cc : Ctx) (w : String → Nat)
    (hw : ∀ s, cc.lookupVar s = (w s : ℂ)) (o : Nat)
    (ho : SExpr.evalF gDefs F cc outE = (o : ℂ)) :
    basisOf gDefs F cc outWriter (fun _ ↦ false) =
      outLabel w (w "m") (w "z") (w "x") (w "y") o := by
  have vv (s : String) := valN_var gDefs F cc s (w s) (hw s)
  have lit (n : Nat) := evalF_lit_any gDefs F cc n
  have hl : lowBand.wires gDefs F cc = strideWires 0 1 (w "cb") := by
    simpa using! range_wires F cc w hw _ _ 0 (w "cb") (lit 0) (vv "cb")
  have hh : highBand.wires gDefs F cc =
      strideWires (w "cb" + bandWidth w) 1 (w "dim" - (w "cb" + bandWidth w)) :=
    range_wires F cc w hw _ _ _ _ (cb_width_value F cc w hw) (vv "dim")
  have hz := valN_shr gDefs F cc (.var "z") cbWidthE (w "z") (w "cb" + bandWidth w) (vv "z")
    (cb_width_value F cc w hw)
  have ha : addrBand.wires gDefs F cc = strideWires (w "addrBase") 1 (2 * w "w3") := by
    simpa using! range_wires F cc w hw _ _ (w "addrBase") (w "addrBase" + 2 * w "w3")
      (vv "addrBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")))
  have hp : HoareLoop3StepWriters.productBand.wires gDefs F cc = strideWires (w "ppBase") 1 (2 ^ (2 * w "w3")) := by
    simpa using! range_wires F cc w hw _ _ (w "ppBase") (w "ppBase" + 2 ^ (2 * w "w3"))
      (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 _ (lit 2)
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))))
  have hf : flagBand.wires gDefs F cc = [flag w] := wires_one_q _ _ _ _ _ (by
    unfold flag
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2))
  simp only [outWriter, basisOf, evalF_var_any, hw, toN_natCast, hl, hh, ha, hp, hf, ho,
    valN_toN hz, Nat.shiftRight_eq_div_pow, digit_wires F cc w hw, rail0_wires F cc w hw,
    rail1_wires F cc w hw,
    carry_wires F cc w hw, saved_wires F cc w hw, outLabel, clearBand]

/-! ### The families as finite superpositions -/

abbrev Member := Nat × Nat × Nat × Nat

def famIdx (v : String → Nat) : Finset Member :=
  Finset.range (2 ^ v "dim") ×ˢ (Finset.range (2 ^ v "w3") ×ˢ
    (Finset.range (2 ^ v "w3") ×ˢ Finset.range (v "modulus")))

def famEnc (v : String → Nat) (p : Member) : Nat :=
  p.1 + 2 ^ v "dim" * (p.2.1 + 2 ^ v "w3" * (p.2.2.1 + 2 ^ v "w3" * p.2.2.2))

def famCtx (c : Ctx) (p : Member) : Ctx :=
  (((c.withVar "z" (p.1 : ℂ)).withVar "x" (p.2.1 : ℂ)).withVar "y" (p.2.2.1 : ℂ)).withVar "acc"
    (p.2.2.2 : ℂ)

def famVals (v : String → Nat) (p : Member) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update v "z" p.1) "x" p.2.1) "y" p.2.2.1) "acc"
    p.2.2.2

theorem fam_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Member) : ∀ s, (famCtx c p).lookupVar s = (famVals v p s : ℂ) :=
  bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values c v hv _ _) _ _) _ _) _ _

/-- The four family sums of a parsed row, as one sum over the family's members. -/
theorem fam_vector (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (body : Ket) (g : Member → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ)
    (hbody : ∀ p ∈ famIdx v, Ket.toVec gDefs F (famCtx c p) (v "dim") body = g p) :
    Ket.toVec gDefs F c (v "dim") (famKet body) = ∑ p ∈ famIdx v, g p := by
  have pw (cc : Ctx) (u : String → Nat) (hu : ∀ s, cc.lookupVar s = (u s : ℂ)) (s : String) :=
    valN_pow gDefs F cc (.lit 2) (.var s) 2 (u s) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hu s))
  unfold famKet pw3
  rw [sum_toVec _ _ _ _ _ _ _ _ (pw c v hv "dim")]
  simp only [famIdx, Finset.sum_product]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  have h1 := bind_values c v hv "z" z
  rw [sum_toVec _ _ _ _ _ _ _ (2 ^ v "w3") (by simpa [Symbolic.Env.update] using! pw _ _ h1 "w3")]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  have h2 := bind_values _ _ h1 "x" x
  rw [sum_toVec _ _ _ _ _ _ _ (2 ^ v "w3") (by simpa [Symbolic.Env.update] using! pw _ _ h2 "w3")]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  have h3 := bind_values _ _ h2 "y" y
  rw [sum_toVec _ _ _ _ _ _ _ (v "modulus")
    (by simpa [Symbolic.Env.update] using! valN_var gDefs F _ _ _ (h3 "modulus"))]
  refine Finset.sum_congr rfl (fun acc hacc ↦ ?_)
  exact hbody (z, x, y, acc) (by simp_all [famIdx])

theorem amp_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Member) :
    SExpr.evalF gDefs F (famCtx c p) (.amp "α" ampIdx) = c.lookupAmp "α" (famEnc v p) := by
  have hw := fam_values c v hv p
  have vv (s : String) := valN_var gDefs F _ s _ (hw s)
  have lit (n : Nat) := evalF_lit_any gDefs F (famCtx c p) n
  have pv : SExpr.evalF gDefs F (famCtx c p) pw3 = ((2 ^ famVals v p "w3" : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w3")
  have hi : SExpr.evalF gDefs F (famCtx c p) ampIdx = ((famVals v p "z" + 2 ^ famVals v p "dim" *
      (famVals v p "x" + 2 ^ famVals v p "w3" * (famVals v p "y" + 2 ^ famVals v p "w3" *
        famVals v p "acc")) : Nat) : ℂ) := evalF_add_nat _ _ _ _ _ _ _ (vv "z") (evalF_mul_nat _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "dim")) (evalF_add_nat _ _ _ _ _ _ _ (vv "x")
      (evalF_mul_nat _ _ _ _ _ _ _ pv (evalF_add_nat _ _ _ _ _ _ _ (vv "y")
        (evalF_mul_nat _ _ _ _ _ _ _ pv (vv "acc"))))))
  rw [evalF_amp, hi, toN_natCast]
  simp [famEnc, famVals, Symbolic.Env.update, famCtx, lookupAmp_withVar]

theorem inLabel_vals (v : String → Nat) (p : Member) :
    inLabel (famVals v p) (famVals v p "m") (famVals v p "z") (famVals v p "x")
      (famVals v p "y") (famVals v p "acc") = inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [inLabel, famVals, Symbolic.Env.update, bandWidth, flag, String.reduceEq, ite_false, ite_true]

/-- The parsed entry family as the amplitude-weighted sum of its members. -/
theorem in_vector (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    Ket.toVec gDefs F c (v "dim") inKet = ∑ p ∈ famIdx v, c.lookupAmp "α" (famEnc v p) •
      Framework.f_to_vec (v "dim") (inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  apply fam_vector F c v hv
  intro p _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, amp_value F c v hv p,
    in_basis F _ (famVals v p) (fam_values c v hv p), inLabel_vals]

/-- The row's evaluation fuel: enough for both lookup tables in its `requires` and `ensures`. -/
def rowFuel (F : Nat) (v : String → Nat) : Nat :=
  F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3

/-- The two lookup words and the vent tables, as the row's `requires` states them. -/
structure Tables (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) : Prop where
  mod_le : v "modulus" ≤ 2 ^ v "ell"
  second_lt : ∀ addr < 2 ^ (2 * v "w3"), table2 v aenv addr < v "modulus"
  first : ∀ addr < 2 ^ (2 * v "w3"), anf1 v aenv addr =
    (2 ^ (v "ell" + 1) - (v "modulus" - table2 v aenv addr)) % 2 ^ (v "ell" + 1)
  ventA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff")
  ventB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (2 * v "w3"))

/-- One vent atom of the reverse step: both address halves have width `w3`. -/
theorem vent_atom3 (F : Nat) (c : Ctx) (w off b lo hi : Nat) (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (te bE lE hE wE : SExpr)
    (hte : SExpr.evalF gDefs F c te = (off : ℂ))
    (hw : SExpr.evalF gDefs F c wE = (w : ℂ))
    (vb : SExpr.evalF gDefs F c bE = (b : ℂ))
    (vl : SExpr.evalF gDefs F c lE = (lo : ℂ))
    (vh : SExpr.evalF gDefs F c hE = (hi : ℂ)) :
    SProp'.holds gDefs (F + 1) c (.cmp .eq
      (.app "bit" [.idx "Tbar" (.add (.add (.mul te (.lit 4096))
        (.mul bE (.pow (.lit 2) wE))) lE), hE])
      (.app "bit" [.idx "Tanf" (.add (.add te lE) (.mul (.pow (.lit 2) wE) hE)), bE])) →
      (tb (off * 4096 + b * 2 ^ w + lo)).testBit hi =
        (tanf (off + lo + 2 ^ w * hi)).testBit b := by
  have vph := valN_pow gDefs F c (.lit 2) wE 2 w (evalF_lit_any _ _ _ _) hw
  have viB := evalF_add_nat gDefs F c _ _ (off * 4096 + b * 2 ^ w) lo
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hte (evalF_lit_any _ _ _ _))
      (evalF_mul_nat _ _ _ _ _ _ _ vb vph)) vl
  have viA := evalF_add_nat gDefs F c _ _ (off + lo) (2 ^ w * hi)
    (evalF_add_nat _ _ _ _ _ _ _ hte vl) (evalF_mul_nat _ _ _ _ _ _ _ vph vh)
  have vB := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F c
    (.idx "Tbar" _) hE (tb (off * 4096 + b * 2 ^ w + lo)) hi
    (by rw [evalF_idx_any, viB, toN_natCast]; exact hb _) vh
  have vA := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F c
    (.idx "Tanf" _) bE (tanf (off + lo + 2 ^ w * hi)) b
    (by rw [evalF_idx_any, viA, toN_natCast]; exact ht _) vb
  intro h
  change toI (SExpr.evalF gDefs (F + 1) c _) = toI (SExpr.evalF gDefs (F + 1) c _) at h
  rw [vB, vA, toI_natCast, toI_natCast] at h
  unfold bitN at h
  cases hB : (tb (off * 4096 + b * 2 ^ w + lo)).testBit hi <;>
    cases hA : (tanf (off + lo + 2 ^ w * hi)).testBit b <;> simp_all

/-- The row's vent clause at one cube, as the numeric table law. -/
theorem vent_of_holds (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (h : SProp'.holds gDefs (F + 1) c (.allLt "cube" (.lit 2)
      (.allLt "b" (.add (.var "ell") (.lit 1))
        (.allLt "mL" (.pow (.lit 2) (.var "w3"))
          (.allLt "mH" (.pow (.lit 2) (.var "w3"))
            (.cmp .eq
              (.app "bit" [.idx "Tbar" (.add (.add (.mul (.add (.var "tOff")
                (.mul (.var "cube") (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))))
                (.lit 4096)) (.mul (.var "b") (.pow (.lit 2) (.var "w3")))) (.var "mL")),
                .var "mH"])
              (.app "bit" [.idx "Tanf" (.add (.add (.add (.var "tOff")
                (.mul (.var "cube") (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))))
                (.var "mL")) (.mul (.pow (.lit 2) (.var "w3")) (.var "mH"))),
                .var "b"]))))))) :
    ∀ k < 2, VentLaw v tanf tb (v "tOff" + k * 2 ^ (2 * v "w3")) := by
  rw [allLt_iff _ _ _ _ _ 2 (evalF_lit_any _ _ _ _)] at h
  intro k hk b hb' lo hlo hi hhi
  have h1 := h k hk
  have hvk := bind_values c v hv "cube" k
  rw [allLt_iff _ _ _ _ _ (v "ell" + 1)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvk "ell")) (evalF_lit_any _ _ _ _))] at h1
  have h2 := h1 b hb'
  have hvb := bind_values _ _ hvk "b" b
  rw [allLt_iff _ _ _ _ _ (2 ^ v "w3")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hvb "w3")))] at h2
  have h3 := h2 lo hlo
  have hvl := bind_values _ _ hvb "mL" lo
  rw [allLt_iff _ _ _ _ _ (2 ^ v "w3")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hvl "w3")))] at h3
  have h4 := h3 hi hhi
  let cc := (((c.withVar "cube" (k : ℂ)).withVar "b" (b : ℂ)).withVar "mL" (lo : ℂ)).withVar
    "mH" (hi : ℂ)
  have hvc := bind_values _ _ hvl "mH" hi
  have lv (s : String) (n : Nat)
      (hs : Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update v "cube" k) "b" b) "mL" lo) "mH" hi
        s = n) : SExpr.evalF gDefs F cc (.var s) = (n : ℂ) :=
    valN_var gDefs F cc s n ((hvc s).trans (by rw [hs]))
  have vo : SExpr.evalF gDefs F cc (.add (.var "tOff")
      (.mul (.var "cube") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))) =
      ((v "tOff" + k * 2 ^ (2 * v "w3") : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (lv "tOff" _ (by simp [Symbolic.Env.update]))
      (evalF_mul_nat _ _ _ _ _ _ _ (lv "cube" _ (by simp [Symbolic.Env.update]))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (lv "w3" _ (by simp [Symbolic.Env.update])))))
  exact vent_atom3 F cc (v "w3") _ b lo hi tanf tb ht hb _ _ _ _ _ vo
    (lv "w3" _ (by simp [Symbolic.Env.update])) (lv "b" _ (by simp [Symbolic.Env.update]))
    (lv "mL" _ (by simp [Symbolic.Env.update])) (lv "mH" _ (by simp [Symbolic.Env.update])) h4

/-- The row's `requires`: the reverse-step layout, the modulus bound, both lookup-table laws and
both vent laws. -/
theorem tables_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : SProp'.holds gDefs (rowFuel F v) c ResourceProof.gU3SReq.requires) :
    Layout v ∧ Tables v aenv tb := by
  have vv (s : String) := valN_var gDefs (rowFuel F v) c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs (rowFuel F v) c n
  obtain ⟨h1, h2, -, -, -, h6, -, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hmod, htab,
    hvent⟩ := hr
  have hp2 := valN_pow gDefs (rowFuel F v) c _ _ 2 (2 * v "w3") (lit 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  have hL : Layout v :=
    ⟨le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "ell") h1,
    lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "w3") h2,
    le_of_holds _ _ _ _ _ _ _ (width_value _ c v hv) (vv "rOff") h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2))))
      (vv "addrBase") h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))) (vv "ppBase") h9,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "dim") h10,
    le_of_holds _ _ _ _ _ _ _ (cb_width_value _ c v hv) (vv "recTop") h11,
    lt_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (vv "rOff")) (vv "recTop") h12,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3)
        (evalF_add_nat _ _ _ _ _ _ _ (vv "j") (lit 1))) (vv "w3"))) (vv "resBase") h13,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3)
        (evalF_add_nat _ _ _ _ _ _ _ (vv "k") (lit 1))) (vv "w3"))) (vv "helpBase") h14,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "top") h15,
    le_of_holds _ _ _ _ _ _ _ (vv "top") (vv "cb") h16,
    le_of_holds _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h17⟩
  have hm : v "modulus" ≤ 2 ^ v "ell" := le_of_holds _ _ _ _ _ _ _ (vv "modulus")
    (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "ell")) hmod
  refine ⟨hL, hm, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · have := vent_of_holds (F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2)
      c v _ tb hv ht hb hvent 0 (by omega)
    simpa using! this
  · have := vent_of_holds (F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2)
      c v _ tb hv ht hb hvent 1 (by omega)
    simpa using! this
  all_goals
    rw [allLt_iff _ _ _ _ _ (2 ^ (2 * v "w3")) hp2] at htab
    intro addr ha
    obtain ⟨hlt, heq⟩ := htab addr ha
    let ca := c.withVar "addr" (addr : ℂ)
    have hva := bind_values c v hv "addr" addr
    have lv (fl : Nat) (s : String) (n : Nat) (hs : Symbolic.Env.update v "addr" addr s = n) :
        SExpr.evalF gDefs fl ca (.var s) = (n : ℂ) :=
      valN_var gDefs fl ca s n ((hva s).trans (by rw [hs]))
    have hw (fl : Nat) : SExpr.evalF gDefs fl ca (.mul (.lit 2) (.var "w3")) =
        ((2 * v "w3" : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (lv fl "w3" _ (by simp [Symbolic.Env.update]))
    have hW (fl : Nat) : SExpr.evalF gDefs fl ca (.add (.var "ell") (.lit 1)) =
        ((v "ell" + 1 : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (lv fl "ell" _ (by simp [Symbolic.Env.update])) (evalF_lit_any _ _ _ 1)
    have hl1 := AnfFold.lookupVal_value_at (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
      (v "tOff") addr (F + 1) ca ht _ _ _ _ hw hW
      (fun fl ↦ lv fl "tOff" _ (by simp [Symbolic.Env.update]))
      (fun fl ↦ lv fl "addr" _ (by simp [Symbolic.Env.update]))
    have hl2 := AnfFold.lookupVal_value_at (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
      (v "tOff" + 2 ^ (2 * v "w3")) addr (F + 1) ca ht _ _ _ _ hw hW
      (fun fl ↦ evalF_add_nat _ _ _ _ _ _ _ (lv fl "tOff" _ (by simp [Symbolic.Env.update]))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (hw fl)))
      (fun fl ↦ lv fl "addr" _ (by simp [Symbolic.Env.update]))
    have hfuel : F + 1 + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2 =
        rowFuel F v := by
      unfold rowFuel; omega
    rw [hfuel] at hl1 hl2
    have hmv := lv (rowFuel F v) "modulus" (v "modulus") (by simp [Symbolic.Env.update])
    have h2lt : table2 v aenv addr < v "modulus" :=
      lt_of_holds _ _ _ _ _ _ _ hl2 hmv hlt
  · exact h2lt
  · have hsub := valN_sub gDefs (rowFuel F v) ca _ _ (v "modulus") (table2 v aenv addr)
      hmv hl2 (le_of_lt h2lt)
    have hpw := valN_pow gDefs (rowFuel F v) ca (.lit 2)
      (.add (.var "ell") (.lit 1)) 2 (v "ell" + 1) (evalF_lit_any _ _ _ 2) (hW _)
    have hle : v "modulus" - table2 v aenv addr ≤ 2 ^ (v "ell" + 1) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
      omega
    have hrhs := valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hpw hsub hle) hpw
      (Nat.two_pow_pos _)
    exact eq_of_holds _ _ _ _ _ _ _ hl1 hrhs heq

/-- The exit expressions at a member: the rail-1 result and the saved-reading phase. -/
theorem out_values (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hell : 1 ≤ v "ell")
    (p : Member) :
    let sw := (p.2.2.2 + anf1 v aenv (p.2.2.1 + 2 ^ v "w3" * p.2.1)) % 2 ^ (v "ell" + 1)
    SExpr.evalF gDefs (rowFuel F v) (famCtx c p) outE =
        (HoareModAddBackChain.result (v "ell") (v "modulus") sw : ℂ) ∧
      SExpr.evalF gDefs (rowFuel F v) (famCtx c p) phaseE =
        (-1 : ℂ) ^ (v "m" * bitN sw (v "ell")) := by
  intro sw
  have hw := fam_values c v hv p
  have lv (fl : Nat) (s : String) (n : Nat) (hs : famVals v p s = n) :
      SExpr.evalF gDefs fl (famCtx c p) (.var s) = (n : ℂ) :=
    valN_var gDefs fl _ s n ((hw s).trans (by rw [hs]))
  have hW3 (fl : Nat) : SExpr.evalF gDefs fl (famCtx c p) (.mul (.lit 2) (.var "w3")) =
      ((2 * v "w3" : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (lv fl "w3" _ (by simp [famVals, Symbolic.Env.update]))
  have hE1 (fl : Nat) : SExpr.evalF gDefs fl (famCtx c p) (.add (.var "ell") (.lit 1)) =
      ((v "ell" + 1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (lv fl "ell" _ (by simp [famVals, Symbolic.Env.update])) (evalF_lit_any _ _ _ 1)
  have hA (fl : Nat) : SExpr.evalF gDefs fl (famCtx c p)
      ((SExpr.var "y").add (pw3.mul (.var "x"))) = ((p.2.2.1 + 2 ^ v "w3" * p.2.1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (lv fl "y" _ (by simp [famVals, Symbolic.Env.update]))
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
        (lv fl "w3" _ (by simp [famVals, Symbolic.Env.update])))
        (lv fl "x" _ (by simp [famVals, Symbolic.Env.update])))
  have hl := AnfFold.lookupVal_value_at (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
    (v "tOff") (p.2.2.1 + 2 ^ v "w3" * p.2.1) F (famCtx c p) ht _ _ _ _ hW3 hE1
    (fun fl ↦ lv fl "tOff" _ (by simp [famVals, Symbolic.Env.update])) hA
  have hsw : SExpr.evalF gDefs (F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
      (2 ^ (2 * v "w3")) + 2) (famCtx c p) sumWord = (sw : ℂ) :=
    valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (lv _ "acc" _ (by simp [famVals, Symbolic.Env.update])) hl)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (hE1 _)) (Nat.two_pow_pos _)
  obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v "ell" ≠ 0)
  constructor
  · have he := ModAddBackRow.gModAddBackVal_value (F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
      (2 ^ (2 * v "w3")) + 1) (famCtx c p) (.var "ell") (.var "modulus") sumWord J
      (v "modulus") sw (lv _ "ell" _ (by simp [famVals, Symbolic.Env.update, hJ]))
      (lv _ "modulus" _ (by simp [famVals, Symbolic.Env.update])) hsw
    rw [show rowFuel F v = F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
      (2 ^ (2 * v "w3")) + 1 + 2 by unfold rowFuel; omega]
    simpa only [outE, ModAddBackRow.modAddBackValNat, HoareModAddBackChain.result,
      HoareModAddBackChain.wrap,
      hJ, Nat.succ_eq_add_one, ite_mul, one_mul, zero_mul] using! he
  · have hb := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + AnfFold.anfFuel (2 * v "w3")
      (v "ell" + 1) (2 ^ (2 * v "w3")) + 2) (famCtx c p) sumWord (.var "ell") sw (v "ell") hsw
      (lv _ "ell" _ (by simp [famVals, Symbolic.Env.update]))
    have hm := lv (rowFuel F v) "m" (v "m") (by simp [famVals, Symbolic.Env.update])
    unfold phaseE
    rw [evalF_pow_any, evalF_neg_any, evalF_lit_any, show rowFuel F v = F + AnfFold.anfFuel
      (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2 + 1 by unfold rowFuel; omega,
      evalF_mul_nat _ _ _ _ _ _ _ (by simpa [rowFuel] using! hm) hb, toI_natCast]
    norm_cast

theorem outLabel_vals (v : String → Nat) (p : Member) (o : Nat) :
    outLabel (famVals v p) (famVals v p "m") (famVals v p "z") (famVals v p "x")
      (famVals v p "y") o = outLabel v (v "m") p.1 p.2.1 p.2.2.1 o := by
  simp only [outLabel, famVals, Symbolic.Env.update, bandWidth, flag, String.reduceEq, ite_false,
    ite_true]

/-- A member's subtraction word: the accumulator plus the first lookup word. -/
noncomputable def swOf (v : String → Nat) (aenv : ArrEnv) (p : Member) : Nat :=
  (p.2.2.2 + anf1 v aenv (p.2.2.1 + 2 ^ v "w3" * p.2.1)) % 2 ^ (v "ell" + 1)

/-- The parsed exit family as the amplitude- and phase-weighted sum of its members. -/
theorem out_vector (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hell : 1 ≤ v "ell") :
    Ket.toVec gDefs (rowFuel F v) c (v "dim") outKet = ∑ p ∈ famIdx v,
      (c.lookupAmp "α" (famEnc v p) * (-1 : ℂ) ^ (v "m" * bitN (swOf v aenv p) (v "ell"))) •
        Framework.f_to_vec (v "dim") (outLabel v (v "m") p.1 p.2.1 p.2.2.1
          (HoareModAddBackChain.result (v "ell") (v "modulus") (swOf v aenv p))) := by
  apply fam_vector (rowFuel F v) c v hv
  intro p _
  obtain ⟨ho, hph⟩ := out_values F c v aenv hv ht hell p
  rw [toVec_smul, toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, amp_value _ c v hv p, hph,
    out_basis _ _ (famVals v p) (fam_values c v hv p) _ ho, outLabel_vals, smul_smul]
  rfl

/-! ### The wires the families name -/

/-- The unnamed wires, when exactly a record window is unnamed, are that window in order. -/
theorem restWires_eq_recs (dim cb n : Nat) (ws : List Nat) (hn : cb + n ≤ dim)
    (hw : ∀ w < dim, w ∉ ws ↔ cb ≤ w ∧ w < cb + n) :
    restWires dim ws = HoareAddNoCarryCoherent.recs cb n := by
  have hnd : (HoareAddNoCarryCoherent.recs cb n).Nodup :=
    List.nodup_range.map (fun a b h ↦ by omega)
  unfold restWires
  have hp : ((List.range dim).filter (fun w ↦ decide (w ∉ ws))).Perm
      (HoareAddNoCarryCoherent.recs cb n) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd]
    intro a
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq,
      HoareAddNoCarryCoherent.recs, List.mem_map]
    constructor
    · rintro ⟨ha, hna⟩
      have := (hw a ha).mp hna
      exact ⟨a - cb, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, (hw _ (by omega)).mpr ⟨by omega, by omega⟩⟩
  refine hp.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 ↦ by omega)
    (List.pairwise_lt_range.filter _) ?_
  exact List.pairwise_lt_range.map _ (fun a b h ↦ by omega)

/-- A wire of a family ket is a wire of one member's body. -/
theorem fam_wires (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (body : Ket) (q : Nat) :
    q ∈ Ket.wires gDefs F c (famKet body) ↔
      ∃ p ∈ famIdx v, q ∈ Ket.wires gDefs F (famCtx c p) body := by
  have pw (cc : Ctx) (u : String → Nat) (hu : ∀ s, cc.lookupVar s = (u s : ℂ)) (s : String) :
      toN (SExpr.evalF gDefs F cc ((SExpr.lit 2).pow (.var s))) = 2 ^ u s :=
    valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (valN_var _ _ _ _ _ (hu s)))
  have h1 (z : Nat) := bind_values c v hv "z" z
  have h2 (z x : Nat) := bind_values _ _ (h1 z) "x" x
  have h3 (z x y : Nat) := bind_values _ _ (h2 z x) "y" y
  have e1 (z : Nat) : toN (SExpr.evalF gDefs F (c.withVar "z" (z : ℂ)) pw3) = 2 ^ v "w3" := by
    simpa [Symbolic.Env.update] using! pw _ _ (h1 z) "w3"
  have e2 (z x : Nat) : toN (SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "x" (x : ℂ))
      pw3) = 2 ^ v "w3" := by simpa [Symbolic.Env.update] using! pw _ _ (h2 z x) "w3"
  have e3 (z x y : Nat) : toN (SExpr.evalF gDefs F (((c.withVar "z" (z : ℂ)).withVar "x"
      (x : ℂ)).withVar "y" (y : ℂ)) (.var "modulus")) = v "modulus" := by
    simpa [Symbolic.Env.update] using! valN_toN (valN_var gDefs F _ _ _ (h3 z x y "modulus"))
  simp only [famKet, Ket.wires, List.mem_flatMap, List.bind_eq_flatMap, List.pure_def,
    List.mem_singleton, List.mem_range, pw c v hv "dim"]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, _, ⟨acc, hacc, rfl⟩, hq⟩
    rw [e1] at hx
    rw [e2] at hy
    rw [e3] at hacc
    exact ⟨(z, x, y, acc), by simp [famIdx, hz, hx, hy, hacc], hq⟩
  · rintro ⟨⟨z, x, y, acc⟩, hp, hq⟩
    simp only [famIdx, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨_, ⟨z, hp.1, rfl⟩, _, ⟨x, by rw [e1]; exact hp.2.1, rfl⟩, _,
      ⟨y, by rw [e2]; exact hp.2.2.1, rfl⟩, _, ⟨acc, by rw [e3]; exact hp.2.2.2, rfl⟩, hq⟩

theorem in_names (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hpos : 0 < v "modulus") : restWires (v "dim") (Ket.wires gDefs F c inKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [inKet, fam_wires F c v hv]
  refine ⟨(0, 0, 0, 0), by simp [famIdx, hpos], ?_⟩
  have hw := fam_values c v hv (0, 0, 0, 0)
  have hs : spectBand.wires gDefs F (famCtx c (0, 0, 0, 0)) = strideWires 0 1 (v "dim") := by
    simpa [famVals, Symbolic.Env.update] using! range_wires F _ _ hw _ _ 0 _ (evalF_lit_any _ _ _ 0)
      (valN_var _ _ _ _ _ (hw "dim"))
  simp only [Ket.wires, inWriter, Writer.wires, List.mem_append]
  iterate 10 left
  rw [hs, FormalRV.QParamSpec.BasisRail.mem_stride1]
  omega

/-- Every exit band's wires at a family member, in the row's own values. -/
theorem member_bands (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (p : Member) :
    let cc := famCtx c p
    lowBand.wires gDefs F cc = strideWires 0 1 (v "cb") ∧
    highBand.wires gDefs F cc =
      strideWires (v "cb" + bandWidth v) 1 (v "dim" - (v "cb" + bandWidth v)) ∧
    (digitBand "dlogBase" "j").wires gDefs F cc =
      strideWires (v "dlogBase" + 3 * (v "j" * v "w3") + 1) 3 (v "w3") ∧
    (digitBand "resBase" "k").wires gDefs F cc =
      strideWires (v "resBase" + 3 * (v "k" * v "w3") + 1) 3 (v "w3") ∧
    addrBand.wires gDefs F cc = strideWires (v "addrBase") 1 (2 * v "w3") ∧
    HoareLoop3StepWriters.productBand.wires gDefs F cc = strideWires (v "ppBase") 1 (2 ^ (2 * v "w3")) ∧
    rail0Band.wires gDefs F cc = strideWires (v "helpBase") 3 (v "ell" + 1) ∧
    rail1Band.wires gDefs F cc = strideWires (v "helpBase" + 1) 3 (v "ell" + 1) ∧
    carryBand.wires gDefs F cc = strideWires (v "helpBase" + 2) 3 (v "ell" + 1) ∧
    flagBand.wires gDefs F cc = [flag v] ∧
    savedBand.wires gDefs F cc = [v "cb" + v "rOff"] := by
  intro cc
  have hw := fam_values c v hv p
  have vv (s : String) := valN_var gDefs F cc s (famVals v p s) (hw s)
  have lit (n : Nat) := evalF_lit_any gDefs F cc n
  have e (s : String) (hs : s ∉ ["z", "x", "y", "acc"]) : famVals v p s = v s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    simp [famVals, Symbolic.Env.update, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  have ebw : bandWidth (famVals v p) = bandWidth v := by
    simp only [bandWidth, e "w3" (by decide), e "ell" (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [e "cb" (by decide)] using! range_wires F cc _ hw _ _ 0 _ (lit 0) (vv "cb")
  · simpa [e "cb" (by decide), e "dim" (by decide), ebw] using!
      range_wires F cc _ hw _ _ _ _ (cb_width_value F cc _ hw) (vv "dim")
  · simpa [e "dlogBase" (by decide), e "j" (by decide), e "w3" (by decide)] using!
      digit_wires F cc _ hw "dlogBase" "j"
  · simpa [e "resBase" (by decide), e "k" (by decide), e "w3" (by decide)] using!
      digit_wires F cc _ hw "resBase" "k"
  · simpa [e "addrBase" (by decide), e "w3" (by decide)] using!
      range_wires F cc _ hw _ _ _ (famVals v p "addrBase" + 2 * famVals v p "w3")
        (vv "addrBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
          (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")))
  · simpa [e "ppBase" (by decide), e "w3" (by decide)] using!
      range_wires F cc _ hw _ _ _ (famVals v p "ppBase" + 2 ^ (2 * famVals v p "w3"))
        (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 _ (lit 2)
          (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))))
  · simpa [e "helpBase" (by decide), e "ell" (by decide)] using! rail0_wires F cc _ hw
  · simpa [e "helpBase" (by decide), e "ell" (by decide)] using! rail1_wires F cc _ hw
  · simpa [e "helpBase" (by decide), e "ell" (by decide)] using! carry_wires F cc _ hw
  · unfold flagBand
    rw [wires_one_q gDefs F cc _ (flag v) (by
      unfold flag
      rw [← e "helpBase" (by decide), ← e "ell" (by decide)]
      exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2))]
  · simpa [e "cb" (by decide), e "rOff" (by decide)] using! saved_wires F cc _ hw

/-- The exit family leaves exactly the step's record band unnamed. -/
theorem out_rest (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : Layout v) (hpos : 0 < v "modulus") :
    restWires (v "dim") (Ket.wires gDefs F c outKet) =
      HoareAddNoCarryCoherent.recs (v "cb") (bandWidth v) := by
  have hb := h.band_top
  have hr := h.rec_dim
  apply restWires_eq_recs _ _ _ _ (by omega)
  intro q hq
  rw [outKet, fam_wires F c v hv]
  simp only [Ket.wires, outWriter, Writer.wires, List.mem_append]
  constructor
  · intro hn
    by_contra hc
    apply hn
    refine ⟨(0, 0, 0, 0), by simp [famIdx, hpos], ?_⟩
    obtain ⟨hl, hh, -⟩ := member_bands F c v hv (0, 0, 0, 0)
    by_cases hq' : q < v "cb"
    · iterate 10 left
      rw [hl, FormalRV.QParamSpec.BasisRail.mem_stride1]
      omega
    · iterate 9 left
      right
      rw [hh, FormalRV.QParamSpec.BasisRail.mem_stride1]
      omega
  · rintro ⟨hlo, hhi⟩ ⟨p, _, hmem⟩
    obtain ⟨hl, hh, hd, hrs, ha, hp, h0, h1, h2, hf, hs⟩ := member_bands F c v hv p
    rw [hl, hh, hd, hrs, ha, hp, h0, h1, h2, hf, hs] at hmem
    simp only [FormalRV.QParamSpec.BasisRail.mem_stride1, mem_strideWires,
      List.mem_singleton] at hmem
    have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
    have := h.slot_above
    have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
    have hdr := h.dlog_res
    have hrh := h.res_help
    have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
    have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
    rw [ej] at hdr
    rw [ek] at hrh
    generalize v "j" * v "w3" = P at *
    generalize v "k" * v "w3" = Q at *
    unfold flag at hmem
    rcases hmem with ((((((((((h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h) | h) | ⟨i, hi, h⟩) |
      ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h) | h) <;> omega

#verify_clean vent_atom3
#verify_clean vent_of_holds
#verify_clean tables_of_requires

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisCascade
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open scoped BigOperators ComplexOrder

/-! ### Reading a family label one write at a time -/

theorem cb_off (a st n q : Nat) (f : Nat → Bool) (h : ∀ i < n, q ≠ a + st * i) :
    clearBand (strideWires a st n) f q = f q :=
  clearBand_notMem _ _ _ (by
    rw [mem_strideWires]
    rintro ⟨i, hi, rfl⟩
    exact h i hi rfl)

theorem cb_on (a st n i : Nat) (f : Nat → Bool) (hi : i < n) :
    clearBand (strideWires a st n) f (a + st * i) = false :=
  clearBand_mem _ _ _ ((mem_strideWires _ _ _ _).mpr ⟨i, hi, rfl⟩)

theorem wb1_off (w m q : Nat) (f : Nat → Bool) (h : q ≠ w) : writeBits [w] m f q = f q := by
  rw [writeBits_one]
  simp [FormalRV.Framework.update, h]

theorem wb1_on (w m : Nat) (f : Nat → Bool) : writeBits [w] m f w = m.testBit 0 := by
  rw [writeBits_one]
  simp [FormalRV.Framework.update]

theorem cb1_off (w q : Nat) (f : Nat → Bool) (h : q ≠ w) : clearBand [w] f q = f q :=
  clearBand_notMem _ _ _ (by simp [h])

theorem cb1_on (w : Nat) (f : Nat → Bool) : clearBand [w] f w = false :=
  clearBand_mem _ _ _ (by simp)

theorem wbs_off (a st v q n : Nat) (f : Nat → Bool) (h : ∀ i < n, q ≠ a + st * i) :
    writeBits (strideWires a st n) v f q = f q :=
  writeBits_stride_off a st v n f q h

/-! ### The entry label on each region -/

section inRegions
variable (v : String → Nat) (h : Layout v) (m z x y acc : Nat)
include h

theorem inLabel_pp (k : Nat) (hk : k < 2 ^ (2 * v "w3")) :
    inLabel v m z x y acc (v "ppBase" + k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  simpa using! cb_on (v "ppBase") 1 _ k _ hk

theorem inLabel_rec (k : Nat) (hk : k < bandWidth v) :
    inLabel v m z x y acc (v "cb" + k) = false := by
  have := h.slot_above
  unfold inLabel
  rw [wb1_off _ _ _ _ (by omega)]
  simpa using! cb_on (v "cb") 1 _ k _ hk

theorem inLabel_rail2 (k : Nat) (hk : k < v "ell" + 1) :
    inLabel v m z x y acc (v "helpBase" + 2 + 3 * k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega)]
  exact cb_on _ 3 _ k _ hk

theorem inLabel_rail1 (k : Nat) (hk : k < v "ell" + 1) :
    inLabel v m z x y acc (v "helpBase" + 1 + 3 * k) = acc.testBit k := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  exact writeBits_stride_at _ 3 acc (by decide) _ _ k hk

theorem inLabel_rail0 (k : Nat) (hk : k < v "ell" + 1) :
    inLabel v m z x y acc (v "helpBase" + 3 * k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega)]
  exact cb_on _ 3 _ k _ hk

theorem inLabel_flag : inLabel v m z x y acc (flag v) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  exact cb1_on _ _

theorem inLabel_saved : inLabel v m z x y acc (v "cb" + v "rOff") = m.testBit 0 := by
  unfold inLabel
  exact wb1_on _ _ _

end inRegions

/-- The family member's label after the two copies. -/
noncomputable def famLab (v : String → Nat) (p : Member) : Nat → Bool :=
  HoareLoop3CoherentCopies.copied v (inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Every family member satisfies the entry premises of the whole-step theorem. -/
theorem family_premises (v : String → Nat) (h : Layout v) (p : Member)
    (hacc : p.2.2.2 < v "modulus") (hmod : v "modulus" ≤ 2 ^ v "ell") :
    (∀ k < 2 ^ (2 * v "w3"), famLab v p (v "ppBase" + k) = false) ∧
      (∀ k < lkRecords v, famLab v p (v "cb" + k) = false) ∧
      mxSubInput v (fun _ ↦ 0) (famLab v p) ∧
      (∀ q ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v) ++ recSub v,
        famLab v p q.1 = q.2) ∧
      accW v (famLab v p) < v "modulus" := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have off (q : Nat) (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
      famLab v p q = inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2 q :=
    HoareLoop3CoherentCopies.copied_off v _ q hq
  have hbw : lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1 + lkRecords v +
      (v "ell" + 1) + (v "ell" + 1) + 2 * relW v ≤ bandWidth v := by
    unfold lkRecords relW bandWidth; omega
  have inRec (k : Nat) (hk : k < bandWidth v) : famLab v p (v "cb" + k) = false := by
    rw [off _ (by omega)]
    exact inLabel_rec v h _ _ _ _ _ k hk
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ inRec k (by omega), ⟨fun k hk ↦ ?_, fun k hk ↦ ?_,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩, ?_, ?_⟩
  · rw [off _ (by omega)]
    exact inLabel_pp v h _ _ _ _ _ k hk
  · rw [off _ (by omega), show v "helpBase" + (3 * k + 2) = v "helpBase" + 2 + 3 * k by omega]
    exact inLabel_rail2 v h _ _ _ _ _ k hk
  · have := inRec (release v - v "cb" + k) (by unfold release lkRecords at *; omega)
    rwa [show v "cb" + (release v - v "cb" + k) = release v + k by unfold release; omega] at this
  · have := inRec (release v - v "cb" + v "ell" + k) (by unfold release lkRecords at *; omega)
    have e : v "cb" + (release v - v "cb" + v "ell" + k) = release v + v "ell" + k := by
      unfold release; omega
    rwa [e] at this
  · rw [off _ (by omega), inLabel_rail0 v h _ _ _ _ _ k hk]
    simp
  · intro q hq
    have inBand (w : Nat) (h1 : v "cb" ≤ w) (h2 : w < v "cb" + bandWidth v) :
        famLab v p w = false := by
      have := inRec (w - v "cb") (by omega)
      rwa [show v "cb" + (w - v "cb") = w by omega] at this
    have zc (a n : Nat) (ha : v "cb" ≤ a) (hn : a + n ≤ v "cb" + bandWidth v)
        (hm : q ∈ zeroBandCells a n) : famLab v p q.1 = q.2 := by
      obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hm
      exact inBand _ (by omega) (by omega)
    have hb := hbw
    simp only [lkRecords, relW] at hb
    have hR : v "cb" ≤ release v := by unfold release; omega
    simp only [carryZ, flagC, recAB, recFix, recsAfterAB, recFix2, recL2, recCmp, recMx2, recRelL,
      recRelH, recSub, List.mem_append, List.mem_singleton] at hq
    rcases hq with (((((hc | hf) | hab) | hx) | (((((hx2 | hl2) | hcm) | hm2) | hrl) | hrh)) | hs)
    · obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hc
      rw [off _ (by omega)]
      simpa using! inLabel_rail2 v h _ _ _ _ _ k hk
    · subst hf
      rw [off _ (by unfold flag; omega)]
      exact inLabel_flag v h _ _ _ _ _
    · exact zc _ _ (by omega) (by unfold release; omega) hab
    · subst hx
      exact inBand _ (by unfold fixup; omega) (by unfold fixup release; omega)
    · subst hx2
      exact inBand _ (by unfold fixup; omega) (by unfold fixup release; omega)
    · exact zc _ _ (by omega) (by unfold release; omega) hl2
    · exact zc _ _ (by unfold records; omega) (by unfold records; omega) hcm
    · exact zc _ _ (by unfold records; omega) (by unfold records; omega) hm2
    · exact zc _ _ (by unfold records; omega) (by unfold records relW; omega) hrl
    · exact zc _ _ (by unfold records; omega) (by unfold records relW; omega) hrh
    · exact zc _ _ hR (by unfold release; omega) hs
  · have hw : accW v (famLab v p) = p.2.2.2 % 2 ^ (v "ell" + 1) := by
      unfold accW
      rw [← bitWord_testBit_mod]
      apply bitWord_congr
      intro k hk
      rw [off _ (by omega), show v "helpBase" + (3 * k + 1) = v "helpBase" + 1 + 3 * k by omega]
      exact inLabel_rail1 v h _ _ _ _ _ k hk
    have hle := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
    rw [hw, Nat.mod_eq_of_lt (by omega)]
    exact hacc

section inDigits
variable (v : String → Nat) (h : Layout v) (m z x y acc : Nat)
include h

theorem inLabel_addr (t : Nat) (ht : t < 2 * v "w3") :
    inLabel v m z x y acc (v "addrBase" + t) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  simpa using! cb_on (v "addrBase") 1 _ t _ ht

/-- A digit wire below the helper keeps the digit the entry writers put there. -/
theorem inLabel_digit (base idx : String) (d : Nat) (i : Nat) (hi : i < v "w3")
    (hbelow : v base + 3 * (v idx * v "w3") + 3 * v "w3" ≤ v "helpBase")
    (hw : writeBits (strideWires (v "resBase" + 3 * (v "k" * v "w3") + 1) 3 (v "w3")) y
        (writeBits (strideWires (v "dlogBase" + 3 * (v "j" * v "w3") + 1) 3 (v "w3")) x
          (writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false)))
        (v base + 3 * (v idx * v "w3") + 1 + 3 * i) = d.testBit i) :
    inLabel v m z x y acc (v base + 3 * (v idx * v "w3") + 1 + 3 * i) = d.testBit i := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel flag
  generalize v base + 3 * (v idx * v "w3") = P at *
  rw [wb1_off _ _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb1_off _ _ _ (by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  exact hw

end inDigits

theorem famLab_accW (v : String → Nat) (h : Layout v) (p : Member) :
    accW v (famLab v p) = p.2.2.2 % 2 ^ (v "ell" + 1) := by
  have := h.help_addr
  unfold accW
  rw [← bitWord_testBit_mod]
  apply bitWord_congr
  intro k hk
  rw [famLab, HoareLoop3CoherentCopies.copied_off v _ _ (Or.inl (by omega)),
    show v "helpBase" + (3 * k + 1) = v "helpBase" + 1 + 3 * k by omega]
  exact inLabel_rail1 v h _ _ _ _ _ k hk

theorem famLab_addrW (v : String → Nat) (h : Layout v) (p : Member)
    (hx : p.2.1 < 2 ^ v "w3") (hy : p.2.2.1 < 2 ^ v "w3") :
    addrW v (famLab v p) = p.2.2.1 + 2 ^ v "w3" * p.2.1 := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  let g := inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2
  have hlt : p.2.2.1 + 2 ^ v "w3" * p.2.1 < 2 ^ (2 * v "w3") := by
    rw [two_mul, pow_add]
    nlinarith
  unfold addrW ewWord
  apply (bitWord_eq_iff _ _ _ hlt).mpr
  intro t ht
  rw [Nat.add_comm p.2.2.1, Nat.testBit_two_pow_mul_add _ hy]
  have cT (i : Nat) : HoareLoop3CopyContract.values v true "cBase" + 3 * i =
      v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i := rfl
  have cF (i : Nat) : HoareLoop3CopyContract.values v false "cBase" + 3 * i =
      v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i := rfl
  have gx (i : Nat) (hi : i < v "w3") :
      g (v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i) = p.2.1.testBit i :=
    inLabel_digit v h _ _ _ _ _ "dlogBase" "j" _ i hi (by omega) (by
      generalize v "k" * v "w3" = Q at *
      generalize v "j" * v "w3" = P at *
      rw [wbs_off _ _ _ _ _ _ (fun i' _ ↦ by omega)]
      exact writeBits_stride_at _ 3 _ (by decide) _ _ i hi)
  have gy (i : Nat) (hi : i < v "w3") :
      g (v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i) = p.2.2.1.testBit i :=
    inLabel_digit v h _ _ _ _ _ "resBase" "k" _ i hi (by omega)
      (writeBits_stride_at _ 3 _ (by decide) _ _ i hi)
  have ga (i : Nat) (hi : i < 2 * v "w3") : g (v "addrBase" + i) = false :=
    inLabel_addr v h _ _ _ _ _ i hi
  by_cases hlo : t < v "w3"
  · rw [ite_eq_left hlo]
    show HoareLoop3CoherentCopies.act v false (HoareLoop3CoherentCopies.act v true g)
      (v "addrBase" + t) = _
    rw [show v "addrBase" + t = v "addrBase" + 1 * t by omega]
    unfold HoareLoop3CoherentCopies.act
    simp only [HoareLoop3CopyContract.values, Bool.false_eq_true, ite_false, ite_true]
    generalize v "k" * v "w3" = Q at *
    generalize v "j" * v "w3" = P at *
    rw [cascActS_at _ _ _ _ _ _ t hlo
      (fun i k hi hk ↦ by simp [HoareLoop3CopyContract.values]; omega)
      (fun i k hi hk hne ↦ by simp [HoareLoop3CopyContract.values]; omega)]
    simp only [HoareLoop3CopyContract.values, ite_false, Nat.one_mul]
    rw [cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by simp [HoareLoop3CopyContract.values]; omega),
      cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by simp [HoareLoop3CopyContract.values]; omega),
      ga t (by omega), gy t hlo]
    simp
  · rw [ite_eq_right hlo]
    obtain ⟨i, rfl⟩ : ∃ i, t = v "w3" + i := ⟨t - v "w3", by omega⟩
    show HoareLoop3CoherentCopies.act v false (HoareLoop3CoherentCopies.act v true g)
      (v "addrBase" + (v "w3" + i)) = _
    unfold HoareLoop3CoherentCopies.act
    simp only [HoareLoop3CopyContract.values, Bool.false_eq_true, ite_false, ite_true]
    generalize v "k" * v "w3" = Q at *
    generalize v "j" * v "w3" = P at *
    rw [cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by simp [HoareLoop3CopyContract.values]; omega),
      show v "addrBase" + (v "w3" + i) = (v "addrBase" + v "w3") + 1 * i by omega,
      cascActS_at _ _ _ _ _ _ i (by omega)
        (fun i k hi hk ↦ by simp [HoareLoop3CopyContract.values]; omega)
        (fun i k hi hk hne ↦ by simp [HoareLoop3CopyContract.values]; omega)]
    simp only [HoareLoop3CopyContract.values, ite_true, Nat.one_mul]
    rw [show v "addrBase" + v "w3" + i = v "addrBase" + (v "w3" + i) by omega,
      ga _ (by omega), gx i (by omega), show v "w3" + i - v "w3" = i by omega]
    simp

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisCascade
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open scoped BigOperators ComplexOrder

/-! ### The step's output label, region by region -/

/-- The first lookup and the subtraction keep every wire off the helper block and the products. -/
theorem lsLabel_keep2 (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (f : Nat → Bool)
    (hpp : ∀ k < 2 ^ (2 * v "w3"), f (v "ppBase" + k) = false)
    (hrec : ∀ k < lkRecords v, f (v "cb" + k) = false)
    (hcar : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 2)) = false)
    (q : Nat) (hq : q < v "dim")
    (hlo : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
    (hrc : q < v "cb" ∨ v "cb" + lkRecords v ≤ q)
    (hhelp : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ q) :
    lsLabel v aenv f q = f q := by
  let lv := lookupValues v (v "tOff") (v "cb")
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.ell2
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    simp only at hf
    have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
    omega
  have hl := lookup_layout v h (v "tOff") (v "cb") hcb hfit
  have keepLk (w : Nat) (hw : w < v "dim")
      (hwp : w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w)
      (hwr : ∀ j < v "ell" + 1, w ≠ v "helpBase" + 3 * j) :
      HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
        (HoareLookupConsume.canonical lv f) w = f w :=
    HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec w hw
      (by change w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w; omega)
      (fun j hj ↦ by change j < v "ell" + 1 at hj; change w ≠ v "helpBase" + 3 * j; exact hwr j hj)
  have hc : ∀ j, j ≤ v "ell" - 1 + 1 → HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
      (HoareLookupConsume.canonical lv f) (v "helpBase" + 3 * j + 2) = false := fun j hj ↦ by
    rw [keepLk _ (by omega) (Or.inl (by omega)) (fun i hi ↦ by omega)]
    simpa only [Nat.add_assoc] using! hcar j (by omega)
  unfold lsLabel
  rw [final_rest _ _ _ hc q (fun j hj ↦ by omega)]
  exact keepLk q hq hlo (fun j hj ↦ by omega)

/-- The flag-corrected side keeps every off-band wire outside the helper block. -/
theorem s14_keep (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "ell" + 1)))
    (m : Fin (2 ^ 1)) (u : Nat → Bool) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w)
    (hhelp : w < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ w) (hfl : w ≠ flag v) :
    s14LabelL v r m u w = u w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hbw : release v + 3 * v "ell" + 3 ≤ v "cb" + bandWidth v := by
    unfold bandWidth; unfold release; omega
  unfold s14LabelL
  rw [update_neq _ _ _ _ (by unfold fixup; omega)]
  unfold s14gL label HoareConstAddCoherent.labIn
  have hfl' : w ≠ v "helpBase" + ModAddBackRow.flagW (v "ell") := by
    unfold ModAddBackRow.flagW; unfold flag at hfl; omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp only [true_and]; exact hfl'),
    ite_eq_right (by omega), testBit_bitWord _ _ _ hw,
    HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega) (fun k hk ↦ by omega)]

/-- Off the step's record band, statement 15's selected side is the flag-corrected side. -/
theorem s15_sel (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (m2 r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) (u : Nat → Bool)
    (hu : Meets (extCells v) u) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w) :
    s15LabelL v aenv (Sum.inl (m2, (r, m))) u w = s14LabelL v r m u w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hbw : records v + 5 * v "ell" + 5 ≤ v "cb" + bandWidth v := by
    unfold bandWidth records; omega
  show HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
    (out2 v aenv (s14LabelL v r m u)) w = s14LabelL v r m u w
  have hpost := s14_transfer v h r m u hu
  obtain ⟨_, hr0, _, _, _⟩ := s14LabelL_facts v h r m u
  by_cases hd : ∃ k < v "ell" + 1, w = v "helpBase" + 3 * k
  · obtain ⟨k, hk, rfl⟩ := hd
    rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by decide)
        (fun a b _ _ ↦ by unfold rec2; omega) k hk, hr0 k hk]
  have hd' : ∀ k < v "ell" + 1, w ≠ v "helpBase" + 3 * k := fun k hk he ↦ hd ⟨k, hk, he⟩
  rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd' (fun k hk ↦ by unfold rec2; omega)]
  by_cases hpp : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ (2 * v "w3")
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (2 * v "w3"), w = v "ppBase" + j :=
      ⟨w - v "ppBase", by omega, by omega⟩
    have e1 : out2 v aenv (s14LabelL v r m u) (v "ppBase" + j) = false :=
      HoareLookupWriters.label_pp (lookup2Values v) _ _ _ j hj
    rw [e1]
    exact (hpost (v "ppBase" + j, false) (by
      have hm : (v "ppBase" + j, false) ∈ ppZ v := (mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩
      simp only [postCells, List.mem_append]; tauto)).symm
  · exact out2_off v h aenv _ hpost w hw (by omega) hd'

theorem foldl_setAt_congr (b : Nat × Nat → Bool) : ∀ (L : List (Nat × Nat)) (f g : Nat → Bool)
    (w : Nat), f w = g w →
    L.foldl (fun h p ↦ setAt h p.1 (b p)) f w = L.foldl (fun h p ↦ setAt h p.1 (b p)) g w := by
  intro L
  induction L with
  | nil => intro f g w h; exact h
  | cons p L ih =>
    intro f g w h
    simp only [List.foldl_cons]
    apply ih
    simp only [setAt]
    split <;> simp_all

theorem writeBits_congr_at (ws : List Nat) (n : Nat) (f g : Nat → Bool) (w : Nat)
    (h : f w = g w) : writeBits ws n f w = writeBits ws n g w :=
  foldl_setAt_congr (fun p ↦ Nat.testBit n p.2) _ f g w h

section outRegions
variable (v : String → Nat) (h : Layout v) (m z x y o : Nat)
include h

theorem outLabel_pp (k : Nat) (hk : k < 2 ^ (2 * v "w3")) :
    outLabel v m z x y o (v "ppBase" + k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  simpa using! cb_on (v "ppBase") 1 _ k _ hk

theorem outLabel_rail0 (k : Nat) (hk : k < v "ell" + 1) :
    outLabel v m z x y o (v "helpBase" + 3 * k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega)]
  exact cb_on _ 3 _ k _ hk

theorem outLabel_rail1 (k : Nat) (hk : k < v "ell" + 1) :
    outLabel v m z x y o (v "helpBase" + 1 + 3 * k) = o.testBit k := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  exact writeBits_stride_at _ 3 o (by decide) _ _ k hk

theorem outLabel_rail2 (k : Nat) (hk : k < v "ell" + 1) :
    outLabel v m z x y o (v "helpBase" + 2 + 3 * k) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega)]
  exact cb_on _ 3 _ k _ hk

theorem outLabel_flag : outLabel v m z x y o (flag v) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega)]
  exact cb1_on _ _

theorem outLabel_addr (t : Nat) (ht : t < 2 * v "w3") :
    outLabel v m z x y o (v "addrBase" + t) = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold outLabel flag
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
  simpa using! cb_on (v "addrBase") 1 _ t _ ht

/-- On every plain wire off the record band the entry and exit labels agree. -/
theorem in_out_agree (acc w : Nat) (hw : w < v "dim") (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w)
    (hs : w ≠ v "cb" + v "rOff") (hfl : w ≠ flag v)
    (hr : w < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ w)
    (hpp : w < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ w)
    (had : w < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ w) :
    inLabel v m z x y acc w = outLabel v m z x y o w := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  unfold inLabel outLabel flag
  unfold flag at hfl
  repeat (first
    | rw [wb1_off _ _ _ _ hs] | rw [cb1_off _ _ _ hfl]
    | rw [cb_off _ _ _ _ _ (fun i _ ↦ by omega)]
    | rw [wbs_off (v "helpBase" + 1) 3 _ _ _ _ (fun i _ ↦ by omega)]
    | fail "no outer layer")
  apply writeBits_congr_at
  apply writeBits_congr_at
  rcases hB with hlo | hhi
  · rw [wbs_off (v "cb" + bandWidth v) 1 _ _ _ _ (fun i _ ↦ by omega)]
    have e1 := writeBits_stride_at 0 1 z (by decide) (v "dim") (fun _ ↦ false) w hw
    have e2 := writeBits_stride_at 0 1 z (by decide) (v "cb") (fun _ ↦ false) w hlo
    simp only [Nat.zero_add, Nat.one_mul] at e1 e2
    rw [e1, e2]
  · have e1 := writeBits_stride_at 0 1 z (by decide) (v "dim") (fun _ ↦ false) w hw
    have e2 := writeBits_stride_at (v "cb" + bandWidth v) 1 (z >>> (v "cb" + bandWidth v))
      (by decide) (v "dim" - (v "cb" + bandWidth v))
      (writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false)) (w - (v "cb" + bandWidth v))
      (by omega)
    simp only [Nat.zero_add, Nat.one_mul] at e1 e2
    rw [show v "cb" + bandWidth v + (w - (v "cb" + bandWidth v)) = w by omega,
      Nat.testBit_shiftRight, show v "cb" + bandWidth v + (w - (v "cb" + bandWidth v)) = w by
        omega] at e2
    rw [e1, e2]

end outRegions

section digitBits
variable (v : String → Nat) (h : Layout v) (m z x y acc : Nat)
include h

theorem inLabel_resBit (i : Nat) (hi : i < v "w3") :
    inLabel v m z x y acc (v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i) = y.testBit i := by
  have hrh := h.res_help
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ek] at hrh
  exact inLabel_digit v h _ _ _ _ _ "resBase" "k" _ i hi (by omega)
    (writeBits_stride_at _ 3 _ (by decide) _ _ i hi)

theorem inLabel_dlogBit (i : Nat) (hi : i < v "w3") :
    inLabel v m z x y acc (v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i) = x.testBit i := by
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  exact inLabel_digit v h _ _ _ _ _ "dlogBase" "j" _ i hi (by omega) (by
    generalize v "k" * v "w3" = Q at *
    generalize v "j" * v "w3" = P at *
    rw [wbs_off _ _ _ _ _ _ (fun i' _ ↦ by omega)]
    exact writeBits_stride_at _ 3 _ (by decide) _ _ i hi)

end digitBits

/-- The uncopy clears an address that holds the XOR of the two copied digits. -/
theorem uncopied_addr (v : String → Nat) (h : Layout v) (G : Nat → Bool)
    (hlo : ∀ i < v "w3",
      G (v "addrBase" + i) = G (v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * i))
    (hhi : ∀ i < v "w3",
      G (v "addrBase" + v "w3" + i) = G (v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * i))
    (t : Nat) (ht : t < 2 * v "w3") :
    HoareLoop3CoherentCopies.uncopied v G (v "addrBase" + t) = false := by
  have := h.help_addr; have := h.addr_pp
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  unfold HoareLoop3CoherentCopies.uncopied HoareLoop3CoherentCopies.act
  simp only [HoareLoop3CopyContract.values, Bool.false_eq_true, ite_false, ite_true]
  by_cases hlow : t < v "w3"
  · rw [cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by simp [HoareLoop3CopyContract.values]; omega),
      show v "addrBase" + t = v "addrBase" + 1 * t by omega,
      cascActS_at _ _ _ _ _ _ t hlow
        (fun i k hi hk ↦ by simp [HoareLoop3CopyContract.values]; omega)
        (fun i k hi hk hne ↦ by simp [HoareLoop3CopyContract.values]; omega)]
    simp only [HoareLoop3CopyContract.values, Bool.false_eq_true, ite_false, Nat.one_mul]
    rw [hlo t hlow]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i, t = v "w3" + i := ⟨t - v "w3", by omega⟩
    rw [show v "addrBase" + (v "w3" + i) = (v "addrBase" + v "w3") + 1 * i by omega,
      cascActS_at _ _ _ _ _ _ i (by omega)
        (fun i k hi hk ↦ by simp [HoareLoop3CopyContract.values]; omega)
        (fun i k hi hk hne ↦ by simp [HoareLoop3CopyContract.values]; omega)]
    simp only [HoareLoop3CopyContract.values, ite_true, Nat.one_mul]
    rw [cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by simp [HoareLoop3CopyContract.values]; omega),
      cascActS_off _ _ _ _ _ _ _ (fun i' hi' ↦ by simp [HoareLoop3CopyContract.values]; omega),
      hhi i (by omega)]
    simp

/-- Off the step's record band, the step's output label is the row's exit label. -/
theorem out_label (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
    (T : Tables v aenv tb) (p : Member) (hp : p ∈ famIdx v) (q0 : R15 v) (w : Nat)
    (hw : w < v "dim") (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w) :
    HoareLoop3CoherentCopies.uncopied v (s15LabelL v aenv q0 (lsLabel v aenv (famLab v p))) w =
      outLabel v (v "m") p.1 p.2.1 p.2.2.1
        (result (v "ell") (v "modulus") (swOf v aenv p)) w := by
  have hmem := hp
  simp only [famIdx, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨_, hx, hy, hacc⟩ := hmem
  obtain ⟨hpp, hrec, hin, hcl, _⟩ := family_premises v h p hacc T.mod_le
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hsa := h.slot_above; have hst := h.slot_top; have hrd := h.rec_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  have hlkb : lkRecords v ≤ bandWidth v := by unfold lkRecords bandWidth; omega
  have hL : Meets (extCells v) (lsLabel v aenv (famLab v p)) :=
    lsLabel_meets v h aenv (fun _ ↦ 0) _ hpp hrec hin
      (fun q hq ↦ hcl q (by simp only [List.mem_append] at hq ⊢; tauto))
  obtain ⟨r, m, hsel⟩ : ∃ r m, ∀ w' < v "dim", (w' < v "cb" ∨ v "cb" + bandWidth v ≤ w') →
      s15LabelL v aenv q0 (lsLabel v aenv (famLab v p)) w' =
        s14LabelL v r m (lsLabel v aenv (famLab v p)) w' := by
    rcases q0 with ⟨m2, r, m⟩ | ⟨r, m⟩
    · exact ⟨r, m, fun w' hw' hB' ↦ s15_sel v h aenv m2 r m _ hL w' hw' hB'⟩
    · exact ⟨r, m, fun _ _ _ ↦ rfl⟩
  have hpost := s14_transfer v h r m _ hL
  obtain ⟨_, hr0, hr1, _, _⟩ := s14LabelL_facts v h r m (lsLabel v aenv (famLab v p))
  have hcar : ∀ k < v "ell" + 1, famLab v p (v "helpBase" + (3 * k + 2)) = false := hin.1
  have h0 : ∀ k < v "ell" + 1, famLab v p (v "helpBase" + 3 * k) = false := fun k hk ↦ by
    simpa using! hin.2.2.2 k hk
  have hAW := famLab_addrW v h p hx hy
  have hacW : accW v (lsLabel v aenv (famLab v p)) = swOf v aenv p := by
    rw [lsLabel_accW v h aenv _ hpp hrec h0 hcar, hAW, famLab_accW v h p]
    unfold swOf
    have hle := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
    rw [Nat.mod_eq_of_lt (show p.2.2.2 < 2 ^ (v "ell" + 1) by have := T.mod_le; omega),
      Nat.add_comm]
  have keep (q : Nat) (hq : q < v "dim") (hqB : q < v "cb" ∨ v "cb" + bandWidth v ≤ q)
      (hqh : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ q) (hqf : q ≠ flag v)
      (hqp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q) :
      s15LabelL v aenv q0 (lsLabel v aenv (famLab v p)) q = famLab v p q := by
    rw [hsel q hq hqB, s14_keep v h r m _ q hq hqB hqh hqf,
      lsLabel_keep2 v h aenv _ hpp hrec hcar q hq hqp (by omega) hqh]
  by_cases hA : v "addrBase" ≤ w ∧ w < v "addrBase" + 2 * v "w3"
  · obtain ⟨t, ht, rfl⟩ : ∃ t < 2 * v "w3", w = v "addrBase" + t :=
      ⟨w - v "addrBase", by omega, by omega⟩
    rw [outLabel_addr v h _ _ _ _ _ t ht]
    have hbits := (bitWord_eq_iff _ _ _ (by
      rw [two_mul, pow_add]; nlinarith)).mp hAW
    have gA (s : Nat) (hs : s < 2 * v "w3") :
        s15LabelL v aenv q0 (lsLabel v aenv (famLab v p)) (v "addrBase" + s) =
          (p.2.2.1 + 2 ^ v "w3" * p.2.1).testBit s := by
      rw [keep _ (by omega) (by omega) (by omega) (by unfold flag; omega) (by omega)]
      exact hbits s hs
    have gD (q : Nat) (hq : q + 1 ≤ v "helpBase") :
        s15LabelL v aenv q0 (lsLabel v aenv (famLab v p)) q =
          inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2 q := by
      rw [keep _ (by omega) (by omega) (by omega) (by unfold flag; omega) (by omega)]
      exact HoareLoop3CoherentCopies.copied_off v _ q (Or.inl (by omega))
    apply uncopied_addr v h _ _ _ t ht
    · intro i hi
      rw [gA i (by omega), gD _ (by nlinarith), inLabel_resBit v h _ _ _ _ _ i hi,
        Nat.add_comm p.2.2.1, Nat.testBit_two_pow_mul_add _ hy, ite_eq_left hi]
    · intro i hi
      rw [show v "addrBase" + v "w3" + i = v "addrBase" + (v "w3" + i) by omega,
        gA _ (by omega), gD _ (by nlinarith), inLabel_dlogBit v h _ _ _ _ _ i hi,
        Nat.add_comm p.2.2.1, Nat.testBit_two_pow_mul_add _ hy, ite_eq_right (by omega),
        show v "w3" + i - v "w3" = i by omega]
  rw [HoareLoop3CoherentCopies.uncopied_off v _ w (by omega)]
  by_cases hP : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ (2 * v "w3")
  · obtain ⟨k, hk, rfl⟩ : ∃ k < 2 ^ (2 * v "w3"), w = v "ppBase" + k :=
      ⟨w - v "ppBase", by omega, by omega⟩
    rw [hsel _ hw hB, outLabel_pp v h _ _ _ _ _ k hk]
    exact hpost (v "ppBase" + k, false) (by
      have hm : (v "ppBase" + k, false) ∈ ppZ v := (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩
      simp only [postCells, List.mem_append]; tauto)
  by_cases hH : v "helpBase" ≤ w ∧ w < v "helpBase" + 3 * (v "ell" + 1)
  · rw [hsel _ hw hB]
    obtain ⟨k, c, hc, hk, rfl⟩ : ∃ k c, c < 3 ∧ k < v "ell" + 1 ∧ w = v "helpBase" + c + 3 * k :=
      ⟨(w - v "helpBase") / 3, (w - v "helpBase") % 3, Nat.mod_lt _ (by decide),
        by omega, by omega⟩
    interval_cases c
    · rw [show v "helpBase" + 0 + 3 * k = v "helpBase" + 3 * k by omega, hr0 k hk,
        outLabel_rail0 v h _ _ _ _ _ k hk]
    · rw [show v "helpBase" + 1 + 3 * k = v "helpBase" + (3 * k + 1) by omega, hr1 k hk,
        hacW, show v "helpBase" + (3 * k + 1) = v "helpBase" + 1 + 3 * k by omega,
        outLabel_rail1 v h _ _ _ _ _ k hk]
    · rw [outLabel_rail2 v h _ _ _ _ _ k hk]
      exact hpost (v "helpBase" + 2 + 3 * k, false) (by
        have hm : (v "helpBase" + 2 + 3 * k, false) ∈ carryZ v :=
          (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, by simp⟩
        simp only [postCells, List.mem_append]; tauto)
  by_cases hF : w = flag v
  · subst hF
    rw [hsel _ hw hB, outLabel_flag v h]
    exact hpost (flag v, false) (by
      have hm : (flag v, false) ∈ flagC v := by simp [flagC]
      simp only [postCells, List.mem_append]; tauto)
  rw [keep w hw hB (by omega) hF (by omega), famLab,
    HoareLoop3CoherentCopies.copied_off v _ w (by omega)]
  by_cases hS : w = v "cb" + v "rOff"
  · subst hS
    rw [inLabel_saved v h]
    unfold outLabel
    exact (wb1_on _ _ _).symm
  · exact in_out_agree v h _ _ _ _ _ _ w hw hB hS hF (by omega) (by omega) (by omega)

#verify_clean lsLabel_keep2
#verify_clean s14_keep
#verify_clean s15_sel
#verify_clean in_out_agree
#verify_clean uncopied_addr
#verify_clean out_label

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open ReadoutGraphSupport (Meets)
open HoareLoop4LawNumeric (bind_values)
open scoped BigOperators ComplexOrder

/-! ### The coherent row -/

theorem outLabel_band (v : String → Nat) (m z x y o w : Nat) (h : Layout v)
    (hw : v "cb" ≤ w ∧ w < v "cb" + bandWidth v) : outLabel v m z x y o w = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have := h.slot_above
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  unfold outLabel flag
  generalize v "k" * v "w3" = Q at *
  generalize v "j" * v "w3" = P at *
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega)]

theorem famLab_saved (v : String → Nat) (h : Layout v) (p : Member) :
    famLab v p (v "cb" + v "rOff") = (v "m").testBit 0 := by
  have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  rw [famLab, HoareLoop3CoherentCopies.copied_off v _ _ (Or.inr (by omega))]
  exact inLabel_saved v h _ _ _ _ _

/-- The step's borrow indicator on a member is the exit phase's bit. -/
theorem famLab_wIn (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
    (T : Tables v aenv tb) (p : Member) (hp : p ∈ famIdx v) :
    wIn v (fun A ↦ v "modulus" - table2 v aenv A) (famLab v p) =
      bitN (swOf v aenv p) (v "ell") := by
  have hmem := hp
  simp only [famIdx, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨_, hx, hy, hacc⟩ := hmem
  have hA : p.2.2.1 + 2 ^ v "w3" * p.2.1 < 2 ^ (2 * v "w3") := by
    rw [two_mul, pow_add]; nlinarith
  have ht2 := T.second_lt _ hA
  have hle := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
  obtain ⟨hb, _⟩ := HoareModAddBackChain.encoded_correction_le (v "ell") (v "modulus")
    p.2.2.2 (v "modulus" - table2 v aenv (p.2.2.1 + 2 ^ v "w3" * p.2.1)) T.mod_le hacc
    (by omega)
  unfold wIn swOf bitN
  rw [famLab_accW v h p, famLab_addrW v h p hx hy,
    Nat.mod_eq_of_lt (show p.2.2.2 < 2 ^ (v "ell" + 1) by have := T.mod_le; omega),
    T.first _ hA, hb]
  by_cases hlt : p.2.2.2 < v "modulus" - table2 v aenv (p.2.2.1 + 2 ^ v "w3" * p.2.1) <;>
    simp [hlt]

/-- The candidate coherent reverse-step row at one saved reading, from the parsed callee rows. -/
theorem draft_blockAt (F Fc : Nat) (cc : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cc.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (hm2 : v "m" < 2)
    (hr : SProp'.holds gDefs (rowFuel F v) cc ResourceProof.gU3SReq.requires)
    (c : Ctx) (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel Fc (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs Fc HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs Fc cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs Fc cc (v "dim") (subCmd v)))
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows Fc (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel Fc (lookup2Values v))
      (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
      (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
    (cmpRow : underBinders gDefs (Fc + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (Fc + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (Fc + 1) cc (v "dim") (cmpCmd v)))
    (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (Fc + 2)
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
    (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    (copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (Fc + (v "w3" + 1))
      (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
      (HoareCascadeContract.command (HoareLoop3CopyContract.values v high))) :
    BlockAt ResourceProof.gU3SReq gDefs (rowFuel F v) cc (v "dim") (strictStep v aenv tb) := by
  obtain ⟨hL, T⟩ := tables_of_requires F cc v aenv tb hvR htR hbR hr
  have hp2 : 2 ≤ v "modulus" := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
    (valN_var _ _ _ _ _ (hvR "modulus")) hr.2.2.1
  have hell : 1 ≤ v "ell" := by have := hL.ell2; omega
  have hBd : ∀ w ∈ stepBand v, w < v "dim" := fun w hw ↦ by
    have := (mem_stepBand v w).mp hw; have := hL.band_top; have := hL.rec_dim; omega
  intro ρ hρ
  rw [draft_assumes] at hρ
  rw [draft_ensures]
  change satisfiesKetStab gDefs _ cc _ inKet ρ at hρ
  change satisfiesKetStab gDefs _ cc _ outKet (c_eval (strictStep v aenv tb) ρ)
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (in_names _ cc v hvR (by omega)),
    in_vector _ cc v hvR, ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [show restWires (v "dim") (Ket.wires gDefs (rowFuel F v) cc outKet) = stepBand v from
    out_rest _ cc v hvR hL (by omega), out_vector F cc v aenv hvR htR hell, ← superOf_eq_ket, hρ]
  have prem (p : Member) (hp : p ∈ famIdx v) := by
    have hmem := hp
    simp only [famIdx, Finset.mem_product, Finset.mem_range] at hmem
    exact family_premises v hL p hmem.2.2.2 T.mod_le
  let q0 : R15 v := Sum.inr (⟨0, Nat.two_pow_pos _⟩, ⟨0, by norm_num⟩)
  have hstep := step_whole Fc c v hL hv aenv ht (famIdx v)
    (fun p ↦ cc.lookupAmp "α" (famEnc v p)) (famLab v) (fun _ ↦ 0)
    (fun p hp ↦ (prem p hp).1) (fun p hp ↦ (prem p hp).2.1) (fun p hp ↦ (prem p hp).2.2.1)
    lookupRow subRow (fun p hp ↦ (prem p hp).2.2.2.1) cAB hcAB hrAB callees lookupRow2 cmpRow
    mxRow2 tb htb copyRows T.ventA T.ventB (fun p ↦ inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p _ ↦ rfl) (fun _ ↦ rfl) (fun A ↦ v "modulus" - table2 v aenv A)
    (fun A hA ↦ T.first A hA) (fun A hA ↦ by beta_reduce; have := T.second_lt A hA; omega)
    T.mod_le (fun A hA ↦ by beta_reduce; omega) (fun p hp ↦ (prem p hp).2.2.2.2) q0
  dsimp only at hstep ⊢
  rw [hstep]
  have lin {τ : Type} (Tn : Finset τ) (X : τ → DensityMat (v "dim")) :
      forgetRest (v "dim") (stepBand v) (∑ t ∈ Tn, X t) =
        ∑ t ∈ Tn, forgetRest (v "dim") (stepBand v) (X t) :=
    c_eval_finset_sum _ _ _
  unfold superOf
  simp only [lin, forgetRest_smul]
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun x' hx' ↦ ?_))
  simp only [famLab_saved v hL x, famLab_saved v hL x', famLab_wIn v hL aenv tb T x hx,
    famLab_wIn v hL aenv tb T x' hx', eq_self_iff_true, ↓reduceIte, one_mul]
  congr 1
  · have hb : (if (v "m").testBit 0 = true then (1 : Nat) else 0) = v "m" := by
      interval_cases hmv : v "m" <;> simp
    simp only [hb]
    simp only [star_mul', star_pow, star_neg, star_one]
    rw [mul_add, pow_add]
    ring
  · have hxl := (prem x hx)
    have hxl' := (prem x' hx')
    apply forgetRest_outerOf_congr _ hBd
    · intro w hw hwB
      exact out_label v hL aenv tb T x hx q0 w hw (by
        by_contra hc; push Not at hc; exact hwB ((mem_stepBand v w).mpr hc))
    · intro w hw hwB
      exact out_label v hL aenv tb T x' hx' q0 w hw (by
        by_contra hc; push Not at hc; exact hwB ((mem_stepBand v w).mpr hc))
    · intro w hw
      exact band_agree v hL aenv q0 _ _ hxl.1 hxl.2.1 hxl.2.2.1
        (fun q hq ↦ hxl.2.2.2.1 q (by simp only [List.mem_append] at hq ⊢; tauto))
        hxl'.1 hxl'.2.1 hxl'.2.2.1
        (fun q hq ↦ hxl'.2.2.2.1 q (by simp only [List.mem_append] at hq ⊢; tauto))
        (by rw [famLab_saved v hL x, famLab_saved v hL x']) w hw
    · intro w hw
      rw [outLabel_band v _ _ _ _ _ w hL ((mem_stepBand v w).mp hw),
        outLabel_band v _ _ _ _ _ w hL ((mem_stepBand v w).mp hw)]

/-- The saved-reading binder only rebinds `m`; the step command reads no `m`. -/
theorem strictStep_m (v : String → Nat) (j : Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    strictStep (Symbolic.Env.update v "m" j) aenv tb = strictStep v aenv tb := rfl

/-- The parsed callee rows the step consumes, at one binding of the row's values. -/
structure StepCallees (Fc : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) where
  hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v)
  ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)
  lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel Fc (lookupValues v (v "tOff") (v "cb")))
    (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
    (v "dim") (lookupCmd v aenv (v "tOff") (v "cb"))
  subRow : underBinders gDefs Fc HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
    SProp'.holds gDefs Fc cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs Fc cc (v "dim") (subCmd v))
  cAB : Ctx
  hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ)
  hrAB : cAB.recBase = 3 * (v "ell" + 2)
  callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows Fc (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val)
  lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel Fc (lookup2Values v))
    (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
    (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3))
  cmpRow : underBinders gDefs (Fc + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (Fc + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (Fc + 1) cc (v "dim") (cmpCmd v))
  mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (Fc + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v)
  htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)
  copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (Fc + (v "w3" + 1))
    (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
    (HoareCascadeContract.command (HoareLoop3CopyContract.values v high))

/-- The candidate coherent reverse-step row, over both saved readings and every amplitude family,
from the parsed callee rows at each binding of the saved reading. -/
theorem draft_block (F Fc : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (c : Ctx)
    (K : ∀ j < 2, StepCallees Fc c (Symbolic.Env.update v "m" j) aenv tb) :
    Block ResourceProof.gU3SReq gDefs (rowFuel F v) cRow (v "dim") (strictStep v aenv tb) := by
  unfold Block
  rw [draft_binders]
  intro j hj α hr
  simp only [valN_toN (evalF_lit_any gDefs (rowFuel F v) cRow 2)] at hj
  have hj2 : j < 2 := by simpa using! hj
  have hv' := HoareLoop4LawNumeric.bind_values cRow v hvR "m" j
  have k := K j hj2
  exact draft_blockAt F Fc _ (Symbolic.Env.update v "m" j) aenv tb (fun s ↦ hv' s) htR hbR
    (by simp [Symbolic.Env.update]; omega) hr c k.hv k.ht k.lookupRow k.subRow k.cAB k.hcAB k.hrAB
    k.callees k.lookupRow2 k.cmpRow k.mxRow2 k.htb k.copyRows

#verify_clean outLabel_band
#verify_clean famLab_saved
#verify_clean famLab_wIn
#verify_clean draft_blockAt
#verify_clean strictStep_m
#verify_clean draft_block

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells



set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gU3SReq)
open HoareUnloop3StepLowering

/-! ### The row at the parsed call's lowered command -/

/-- The lowered strict source step and the proved command have the same channel. -/
theorem command_eval (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (ρ : DensityMat (v "dim")) :
    c_eval (command v aenv tb) ρ = c_eval (strictStep v aenv tb) ρ := by
  simp only [command, strictStep, step14Cmd, suffixCmd, uncopyCmd, c_eval_useq]

/-- A parsed row holds for a command with the same channel as one it holds for. -/
theorem block_of_eval_eq {bl : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C D : BaseCom dim} (h : ∀ ρ, c_eval C ρ = c_eval D ρ) (hC : Block bl de fuel c dim C) :
    Block bl de fuel c dim D := by
  have he : c_eval C = c_eval D := funext h
  have hf : (fun cc ↦ SProp'.holds de fuel cc bl.requires → BlockAt bl de fuel cc dim C) =
      (fun cc ↦ SProp'.holds de fuel cc bl.requires → BlockAt bl de fuel cc dim D) := by
    funext cc
    simp only [BlockAt, Triple, he]
  unfold Block at hC ⊢
  rwa [hf] at hC

/-- The coherent reverse-step source row, at the lowered parsed body, from the parsed callee
rows at each binding of the saved reading. -/
theorem source_row (F Fc : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (c : Ctx)
    (K : ∀ j < 2, StepCallees Fc c (Symbolic.Env.update v "m" j) aenv tb) :
    SourceRow gU3SReq gDefs (rowFuel F v) cRow (v "dim") (command v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr
    (block_of_eval_eq (fun ρ ↦ (command_eval v aenv tb ρ).symm)
      (draft_block F Fc cRow v aenv tb hvR htR hbR c K))

#verify_clean command_eval
#verify_clean block_of_eval_eq
#verify_clean source_row

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells



set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gU3SReq)
open HoareUnloop3StepLowering
open HoareLoop4LawNumeric (bind_values)

/-! ### Every callee row of the step, from its proved parsed row -/

/-- The row context with the subtraction placement bound; arrays and amplitudes are kept. -/
def calleeCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("bits", (v "ell" : ℂ)),
      ("base", (v "helpBase" : ℂ)), ("cb", (release v : ℂ))] ++ c.vars }

/-- The add-back placement at one binding of the saved reading. -/
def addbackCtx (c : Ctx) (v : String → Nat) (j : Nat) : Ctx :=
  { c.withVar "m" (j : ℂ) with
    vars := (["base", "bits", "p", "cb", "rOff"].map
      (fun n ↦ (n, (addbackValues (Symbolic.Env.update v "m" j) n : ℂ)))) ++
        (c.withVar "m" (j : ℂ)).vars,
    rbase := 3 * (Symbolic.Env.update v "m" j "ell" + 2) }

theorem addback_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (j : Nat) :
    ∀ n, (addbackCtx c v j).lookupVar n = (addbackValues (Symbolic.Env.update v "m" j) n : ℂ) := by
  intro n
  by_cases h0 : n = "base"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  by_cases h1 : n = "bits"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  by_cases h2 : n = "p"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  by_cases h3 : n = "cb"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  by_cases h4 : n = "rOff"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  have hb := bind_values c v hv "m" j n
  simp only [Ctx.withVar, Ctx.lookupVar] at hb
  simpa [addbackCtx, addbackValues, Ctx.withVar, Ctx.lookupVar, h0, h1, h2, h3, h4,
    Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] using! hb

/-- The fourteen parsed callee rows of the step at one binding of the saved reading, each from
its proved parsed row: lookups, subtraction, add-back, comparison, readout and copies. -/
noncomputable def callees_at (Fc : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat)
    (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (j : Nat) :
    StepCallees Fc (calleeCtx cRow v) (Symbolic.Env.update v "m" j) aenv tb := by
  set w := Symbolic.Env.update v "m" j with hw
  set c := calleeCtx cRow v with hc
  have hv : HoareModAddSubCoherent.Values c (w "dim") (w "helpBase") (w "ell") (release w) := by
    constructor <;> simp [hc, hw, calleeCtx, Ctx.lookupVar, Symbolic.Env.update, release]
  have ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ) := fun k ↦ htR k
  exact
    { hv := hv
      ht := ht
      lookupRow := HoareLookupContract.block Fc
        (HoareLookupWriters.argumentCtx c (lookupValues w (w "tOff") (w "cb")))
        (lookupValues w (w "tOff") (w "cb"))
        (HoareLookupWriters.argumentCtx_values c _) (arrAt aenv "Tanf") (fun k ↦ ht k)
      subRow := HoareModAddSubCoherent.placed Fc c (w "dim") (w "helpBase") (w "ell")
        (release w) hv
      cAB := addbackCtx cRow v j
      hcAB := addback_values cRow v hvR j
      hrAB := rfl
      callees := fun _ _ ↦ HoareModAddBackConditional.child_rows Fc _ _
      lookupRow2 := HoareLookupContract.block Fc
        (HoareLookupWriters.argumentCtx c (lookup2Values w)) (lookup2Values w)
        (HoareLookupWriters.argumentCtx_values c _) (arrAt aenv "Tanf") (fun k ↦ ht k)
      cmpRow := HoareCompareCoherent.placed Fc (cmpCtx c w) (w "dim") (w "helpBase")
        (w "ell" + 1) (records w + 3 * w "ell" + 3) (cmp_values c w)
      mxRow2 := ReadoutGraphSemantic.state_rows Fc
        (ReadoutGraphSemantic.absoluteContext c (mxVal w (rec2 w)))
        (ReadoutGraphSemantic.absoluteValues (mxVal w (rec2 w)))
        (ReadoutGraphSemantic.absolute_values c (mxVal w (rec2 w))) rfl
      htb := fun k ↦ hbR k
      copyRows := fun high ↦
        HoareCascadeContract.block Fc c (HoareLoop3CopyContract.values w high) }

/-- The `gUnloop3Step` source row with no callee premise: the coherent reverse-step row at
the lowered parsed body, every callee row discharged by its proved parsed row. -/
theorem source_row_closed (F : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) :
    SourceRow gU3SReq gDefs (rowFuel F v) cRow (v "dim") (command v aenv tb) :=
  source_row F F cRow v aenv tb hvR htR hbR (calleeCtx cRow v)
    (fun j _ ↦ callees_at F cRow v aenv tb hvR htR hbR j)

#verify_clean addback_values
#verify_clean callees_at
#verify_clean source_row_closed

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
