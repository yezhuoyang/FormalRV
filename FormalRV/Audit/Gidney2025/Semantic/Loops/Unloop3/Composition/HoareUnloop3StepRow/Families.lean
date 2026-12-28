import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictWhole
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4LawNumeric
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.SubmaskIsPowerProduct
import FormalRV.QParamSpec.Hoare.SourceRows
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupRow

/-!
# The families of the `gUnloop3Step` row

The writer families of the reverse step's coherent row, parsed from the program: `inWriter`,
`outWriter`, `inKet` and `outKet`, their basis labels `inLabel` and `outLabel`, the families as
finite superpositions, and the wires they name. `HoareUnloop3StepRow` proves the row over them.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Core
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open HoareUnloop3StepLowering (flag)
open HoareLoop4LawNumeric (bind_values allLt_iff)
open FormalRV.QParamSpec.Hoare (evalF_amp lookupAmp_withVar)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)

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

theorem stepRow_binders : ResourceProof.gU3SReq.binders = [("m", some (.lit 2)), ("α", none)] := rfl
theorem stepRow_assumes : ResourceProof.gU3SReq.assumes = some { ket := inKet } := rfl
theorem stepRow_ensures : ResourceProof.gU3SReq.ensures = some { ket := outKet } := rfl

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
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv idx) (vv "w3"))))
      (lit 1))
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
  simpa using! rail_wires F cc w hw 0 _ _ (by simpa using valN_var _ _ _ _ _ (hw "helpBase"))
    (by simpa using railTop_value F cc w hw)

theorem rail1_wires :
    rail1Band.wires gDefs F cc = strideWires (w "helpBase" + 1) 3 (w "ell" + 1) :=
  rail_wires F cc w hw 1 _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "helpBase"))
    (evalF_lit_any _ _ _ 1))
    (evalF_add_nat _ _ _ _ _ _ _ (railTop_value F cc w hw) (evalF_lit_any _ _ _ 1))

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
  have hp : HoareLoop3StepWriters.productBand.wires gDefs F cc = strideWires (w "ppBase") 1
    (2 ^ (2 * w "w3")) := by
    simpa using! range_wires F cc w hw _ _ (w "ppBase") (w "ppBase" + 2 ^ (2 * w "w3"))
      (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 _ (lit 2)
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))))
  have hr : recBand.wires gDefs F cc = strideWires (w "cb") 1 (bandWidth w) := by
    simpa using! range_wires F cc w hw _ _ (w "cb") (w "cb" + bandWidth w) (vv "cb")
      (cb_width_value F cc w hw)
  have hf : flagBand.wires gDefs F cc = [flag w] := wires_one_q _ _ _ _ _ (by
    unfold flag
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1))))
      (lit 2))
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
  have hp : HoareLoop3StepWriters.productBand.wires gDefs F cc = strideWires (w "ppBase") 1
    (2 ^ (2 * w "w3")) := by
    simpa using! range_wires F cc w hw _ _ (w "ppBase") (w "ppBase" + 2 ^ (2 * w "w3"))
      (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 _ (lit 2)
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))))
  have hf : flagBand.wires gDefs F cc = [flag w] := wires_one_q _ _ _ _ _ (by
    unfold flag
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1))))
      (lit 2))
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
  Symbolic.Env.update (Symbolic.Env.update
    (Symbolic.Env.update (Symbolic.Env.update v "z" p.1) "x" p.2.1) "y" p.2.2.1) "acc"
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
    valN_pow gDefs F cc (.lit 2) (.var s) 2 (u s) (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hu s))
  unfold famKet pw3
  rw [sum_toVec _ _ _ _ _ _ _ _ (pw c v hv "dim")]
  simp only [famIdx, Finset.sum_product]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  have h1 := bind_values c v hv "z" z
  rw [sum_toVec _ _ _ _ _ _ _ (2 ^ v "w3") (by simpa [Symbolic.Env.update] using pw _ _ h1 "w3")]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  have h2 := bind_values _ _ h1 "x" x
  rw [sum_toVec _ _ _ _ _ _ _ (2 ^ v "w3") (by simpa [Symbolic.Env.update] using pw _ _ h2 "w3")]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  have h3 := bind_values _ _ h2 "y" y
  rw [sum_toVec _ _ _ _ _ _ _ (v "modulus")
    (by simpa [Symbolic.Env.update] using valN_var gDefs F _ _ _ (h3 "modulus"))]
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
        famVals v p "acc")) : Nat) : ℂ) := evalF_add_nat _ _ _ _ _ _ _ (vv "z")
        (evalF_mul_nat _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "dim")) (evalF_add_nat _ _ _ _ _ _ _ (vv "x")
      (evalF_mul_nat _ _ _ _ _ _ _ pv (evalF_add_nat _ _ _ _ _ _ _ (vv "y")
        (evalF_mul_nat _ _ _ _ _ _ _ pv (vv "acc"))))))
  rw [evalF_amp, hi, toN_natCast]
  simp [famEnc, famVals, Symbolic.Env.update, famCtx, lookupAmp_withVar]

theorem inLabel_vals (v : String → Nat) (p : Member) :
    inLabel (famVals v p) (famVals v p "m") (famVals v p "z") (famVals v p "x")
      (famVals v p "y") (famVals v p "acc") = inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [inLabel, famVals, Symbolic.Env.update, bandWidth, flag, String.reduceEq, ite_false,
    ite_true]

/-- The parsed entry family as the amplitude-weighted sum of its members. -/
theorem in_vector (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    Ket.toVec gDefs F c (v "dim") inKet = ∑ p ∈ famIdx v, c.lookupAmp "α" (famEnc v p) •
      Core.f_to_vec (v "dim") (inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2) := by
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
      (hs : Symbolic.Env.update
      (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update v "cube" k) "b" b) "mL" lo)
      "mH" hi s = n) : SExpr.evalF gDefs F cc (.var s) = (n : ℂ) :=
    valN_var gDefs F cc s n ((hvc s).trans (by rw [hs]))
  have vo : SExpr.evalF gDefs F cc (.add (.var "tOff")
      (.mul (.var "cube") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))) =
      ((v "tOff" + k * 2 ^ (2 * v "w3") : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (lv "tOff" _ (by simp [Symbolic.Env.update]))
      (evalF_mul_nat _ _ _ _ _ _ _ (lv "cube" _ (by simp [Symbolic.Env.update]))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
          (lv "w3" _ (by simp [Symbolic.Env.update])))))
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
    simpa using this
  · have := vent_of_holds (F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2)
      c v _ tb hv ht hb hvent 1 (by omega)
    simpa using this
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
      evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
        (lv fl "w3" _ (by simp [Symbolic.Env.update]))
    have hW (fl : Nat) : SExpr.evalF gDefs fl ca (.add (.var "ell") (.lit 1)) =
        ((v "ell" + 1 : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (lv fl "ell" _ (by simp [Symbolic.Env.update]))
        (evalF_lit_any _ _ _ 1)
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
    evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
      (lv fl "w3" _ (by simp [famVals, Symbolic.Env.update]))
  have hE1 (fl : Nat) : SExpr.evalF gDefs fl (famCtx c p) (.add (.var "ell") (.lit 1)) =
      ((v "ell" + 1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (lv fl "ell" _ (by simp [famVals, Symbolic.Env.update]))
      (evalF_lit_any _ _ _ 1)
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
      hJ, Nat.succ_eq_add_one, ite_mul, one_mul, zero_mul] using he
  · have hb := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + AnfFold.anfFuel (2 * v "w3")
      (v "ell" + 1) (2 ^ (2 * v "w3")) + 2) (famCtx c p) sumWord (.var "ell") sw (v "ell") hsw
      (lv _ "ell" _ (by simp [famVals, Symbolic.Env.update]))
    have hm := lv (rowFuel F v) "m" (v "m") (by simp [famVals, Symbolic.Env.update])
    unfold phaseE
    rw [evalF_pow_any, evalF_neg_any, evalF_lit_any, show rowFuel F v = F + AnfFold.anfFuel
      (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2 + 1 by unfold rowFuel; omega,
      evalF_mul_nat _ _ _ _ _ _ _ (by simpa [rowFuel] using hm) hb, toI_natCast]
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
        Core.f_to_vec (v "dim") (outLabel v (v "m") p.1 p.2.1 p.2.2.1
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
    simpa [Symbolic.Env.update] using valN_toN (valN_var gDefs F _ _ _ (h3 z x y "modulus"))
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
    HoareLoop3StepWriters.productBand.wires gDefs F cc = strideWires (v "ppBase") 1
      (2 ^ (2 * v "w3")) ∧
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
  · simpa [e "dlogBase" (by decide), e "j" (by decide), e "w3" (by decide)] using
      digit_wires F cc _ hw "dlogBase" "j"
  · simpa [e "resBase" (by decide), e "k" (by decide), e "w3" (by decide)] using
      digit_wires F cc _ hw "resBase" "k"
  · simpa [e "addrBase" (by decide), e "w3" (by decide)] using!
      range_wires F cc _ hw _ _ _ (famVals v p "addrBase" + 2 * famVals v p "w3")
        (vv "addrBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
          (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")))
  · simpa [e "ppBase" (by decide), e "w3" (by decide)] using!
      range_wires F cc _ hw _ _ _ (famVals v p "ppBase" + 2 ^ (2 * famVals v p "w3"))
        (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 _ (lit 2)
          (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))))
  · simpa [e "helpBase" (by decide), e "ell" (by decide)] using rail0_wires F cc _ hw
  · simpa [e "helpBase" (by decide), e "ell" (by decide)] using rail1_wires F cc _ hw
  · simpa [e "helpBase" (by decide), e "ell" (by decide)] using carry_wires F cc _ hw
  · unfold flagBand
    rw [wires_one_q gDefs F cc _ (flag v) (by
      unfold flag
      rw [← e "helpBase" (by decide), ← e "ell" (by decide)]
      exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1))))
        (lit 2))]
  · simpa [e "cb" (by decide), e "rOff" (by decide)] using saved_wires F cc _ hw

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
    simp only [mem_strideWires,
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
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisCascade
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open scoped BigOperators ComplexOrder

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
