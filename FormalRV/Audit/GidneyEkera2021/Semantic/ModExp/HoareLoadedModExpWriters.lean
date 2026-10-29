import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateSource
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateAction
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue

/-!
# The outer modular-exponentiation quantum assertions as a finite family

This module reads the outer modular-exponentiation quantum assertions of the source, with all complex
amplitudes, both arithmetic words, the full exponent word and correlated spectators, through the common
finite-family writer envelope. `familyKet` and `familyContext` are the parsed family and its context,
`familyKet_toVec` evaluates it, and `familyKet_density` shows it denotes the coherent density family
`writerFamily`. The band endpoints (`pEnd`, `zoneEnd`, `recordEnd`), the writer values
(`sourceWriter`, `normalValue`) and the decoded `Layout` with `Layout.family` give its normal form.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpWriters

open scoped BigOperators
open Matrix
open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open ResourceProof (geDefs geModExpReq)

private def exponentWidth : SExpr := .mul (.var "numMults") (.var "wExp")
private def amplitudeIndex : SExpr :=
  .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
    (.add (.var "e") (.mul (.pow (.lit 2) exponentWidth)
      (.add (.var "x") (.mul (.pow (.lit 2) (.var "bits")) (.var "y"))))))

def familyKet (writer : Writer) : Ket := fourSum "z" "e" "x" "y"
  (.pow (.lit 2) (.var "dim")) (.pow (.lit 2) exponentWidth)
  (.pow (.lit 2) (.var "bits")) (.pow (.lit 2) (.var "bits"))
  (.amp "α" amplitudeIndex) writer

abbrev familyContext (c : Ctx) (z e x y : Nat) : Ctx := context4 c "z" "e" "x" "y" z e x y

theorem amplitude_value (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String → Nat)
    (z e x y : Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    SExpr.evalF de fuel (familyContext c z e x y) (.amp "α" amplitudeIndex) =
      c.lookupAmp "α" (z + 2 ^ v "dim" *
        (e + 2 ^ (v "numMults" * v "wExp") * (x + 2 ^ v "bits" * y))) := by
  let cx := familyContext c z e x y
  have hd : cx.lookupVar "dim" = (v "dim" : ℂ) := by
    simpa [cx, familyContext, context4, Ctx.withVar, Ctx.lookupVar] using hv "dim"
  have hm : cx.lookupVar "numMults" = (v "numMults" : ℂ) := by
    simpa [cx, familyContext, context4, Ctx.withVar, Ctx.lookupVar] using hv "numMults"
  have hw : cx.lookupVar "wExp" = (v "wExp" : ℂ) := by
    simpa [cx, familyContext, context4, Ctx.withVar, Ctx.lookupVar] using hv "wExp"
  have hn : cx.lookupVar "bits" = (v "bits" : ℂ) := by
    simpa [cx, familyContext, context4, Ctx.withVar, Ctx.lookupVar] using hv "bits"
  have hz : cx.lookupVar "z" = (z : ℂ) := by simp [cx, context4, Ctx.withVar, Ctx.lookupVar]
  have he : cx.lookupVar "e" = (e : ℂ) := by simp [cx, context4, Ctx.withVar, Ctx.lookupVar]
  have hx : cx.lookupVar "x" = (x : ℂ) := by simp [cx, context4, Ctx.withVar, Ctx.lookupVar]
  have hy : cx.lookupVar "y" = (y : ℂ) := by simp [cx, context4, Ctx.withVar, Ctx.lookupVar]
  have hindex : SExpr.evalF de fuel cx amplitudeIndex =
      ((z + 2 ^ v "dim" *
        (e + 2 ^ (v "numMults" * v "wExp") * (x + 2 ^ v "bits" * y)) : Nat) : ℂ) := by
    apply evalF_add_nat _ _ _ _ _ z _ (valN_var _ _ _ _ _ hz)
    apply evalF_mul_nat
    · exact valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd)
    · apply evalF_add_nat _ _ _ _ _ e _ (valN_var _ _ _ _ _ he)
      apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 (v "numMults" * v "wExp") (evalF_lit_any _ _ _ _)
          (evalF_mul_nat _ _ _ _ _ (v "numMults") (v "wExp")
            (valN_var _ _ _ _ _ hm) (valN_var _ _ _ _ _ hw))
      · exact evalF_add_nat _ _ _ _ _ x _ (valN_var _ _ _ _ _ hx)
          (evalF_mul_nat _ _ _ _ _ (2 ^ v "bits") y
            (valN_pow _ _ _ _ _ 2 (v "bits") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
            (valN_var _ _ _ _ _ hy))
  have heval : SExpr.evalF de fuel cx (.amp "α" amplitudeIndex) =
      cx.lookupAmp "α" (toN (SExpr.evalF de fuel cx amplitudeIndex)) := by
    simp only [SExpr.evalF]
  change SExpr.evalF de fuel cx (.amp "α" amplitudeIndex) = _
  rw [heval, valN_toN hindex]
  rfl

/-- The common writer helper expands the complete parsed envelope, including
correlations between spectators, exponent, and the two data words. -/
theorem familyKet_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String → Nat)
    (writer : Writer) (hw : isBasisWriter writer = true)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    Ket.toVec de fuel c dim (familyKet writer) =
      ∑ z ∈ Finset.range (2 ^ v "dim"),
        ∑ e ∈ Finset.range (2 ^ (v "numMults" * v "wExp")),
          ∑ x ∈ Finset.range (2 ^ v "bits"), ∑ y ∈ Finset.range (2 ^ v "bits"),
            c.lookupAmp "α" (z + 2 ^ v "dim" *
              (e + 2 ^ (v "numMults" * v "wExp") * (x + 2 ^ v "bits" * y))) •
                f_to_vec dim (basisOf de fuel (familyContext c z e x y) writer (fun _ => false)) := by
  apply fourSum_toVec de fuel dim c "z" "e" "x" "y" _ _ _ _ _ writer
    (2 ^ v "dim") (2 ^ (v "numMults" * v "wExp")) (2 ^ v "bits") (2 ^ v "bits") _ hw
  · exact valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv _))
  · intro z _
    exact valN_pow _ _ _ _ _ 2 (v "numMults" * v "wExp") (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ (v "numMults") (v "wExp")
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv "numMults"))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv "wExp")))
  · intro z _ e _
    exact valN_pow _ _ _ _ _ 2 (v "bits") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv "bits"))
  · intro z _ e _ x _
    exact valN_pow _ _ _ _ _ 2 (v "bits") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hv "bits"))
  · intro z _ e _ x _ y _
    exact amplitude_value de fuel c v z e x y hv

def familyIndices (v : String → Nat) : Finset Index4 :=
  indices4 (2 ^ v "dim") (2 ^ (v "numMults" * v "wExp")) (2 ^ v "bits") (2 ^ v "bits")

noncomputable def familyAmplitude (c : Ctx) (v : String → Nat) (p : Index4) : ℂ :=
  c.lookupAmp "α" (p.1 + 2 ^ v "dim" *
    (p.2.1 + 2 ^ (v "numMults" * v "wExp") * (p.2.2.1 + 2 ^ v "bits" * p.2.2.2)))

noncomputable def writerFamily (de : DefEnv) (fuel : Nat) (c : Ctx) (writer : Writer)
    (p : Index4) : Nat → Bool :=
  basisOf de fuel (familyContext c p.1 p.2.1 p.2.2.1 p.2.2.2) writer (fun _ => false)

/-- This is a full coherent density, retaining every off-diagonal term. -/
theorem familyKet_density (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String → Nat)
    (writer : Writer) (hw : isBasisWriter writer = true)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    Ket.toVec de fuel c dim (familyKet writer) * (Ket.toVec de fuel c dim (familyKet writer))ᴴ =
      superOf dim (familyIndices v) (familyAmplitude c v) (writerFamily de fuel c writer) := by
  rw [superOf_eq_ket, familyKet_toVec de fuel dim c v writer hw hv]
  simp only [familyIndices, indices4, Finset.product_eq_sprod, Finset.sum_product,
    familyAmplitude, writerFamily]

#verify_clean amplitude_value
#verify_clean familyKet_toVec
#verify_clean familyKet_density

private def pEnd : SExpr := .add (.var "pBase") HoareSourceLayoutValue.registerWidth
private def wEnd : SExpr := .add (.var "wBase") HoareSourceLayoutValue.registerWidth
private def zoneEnd : SExpr := .add (.var "addrZone")
  (.mul (.var "numWinMul") (.app "zoneStride" [.var "wExp", .var "wMul"]))
private def exponentEnd : SExpr := .add (.var "expWire") exponentWidth
private def recordEnd : SExpr := .add (.var "cb")
  (.app "measLaChain" [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
private def controlEnd : SExpr := .add (.var "ctrl") (.lit 1)
private abbrev rangeValue (e lo hi : SExpr) : Writer := .ketE e (.range .q lo hi)
private abbrev rangeZero (lo hi : SExpr) : Writer := .ketConst false (.range .q lo hi)
private abbrev rangeSlice (lo hi : SExpr) : Writer := rangeValue (.shr (.var "z") lo) lo hi

/-- The actual tensor, parameterized only by its two changed data leaves and
the fresh-record leaf. All spectator intervals remain explicit. -/
def sourceWriter (p w : SExpr) (fresh : Bool) : Writer :=
  let a := rangeValue (.var "z") (.lit 0) (.var "pBase")
  let a := .tensor a (rangeValue p (.var "pBase") pEnd)
  let a := .tensor a (rangeSlice pEnd (.var "wBase"))
  let a := .tensor a (rangeValue w (.var "wBase") wEnd)
  let a := .tensor a (rangeSlice wEnd (.var "addrZone"))
  let a := .tensor a (rangeZero (.var "addrZone") zoneEnd)
  let a := .tensor a (rangeSlice zoneEnd (.var "expWire"))
  let a := .tensor a (rangeValue (.var "e") (.var "expWire") exponentEnd)
  let a := .tensor a (rangeSlice exponentEnd (.var "ctrl"))
  let a := .tensor a (.ketConst true (.one .q (.var "ctrl")))
  let a := .tensor a (rangeSlice controlEnd (.var "cb"))
  let a := if fresh then .tensor a (rangeZero (.var "cb") recordEnd) else a
  .tensor a (rangeSlice recordEnd (.var "dim"))

/-- A derived numeric normal form for the ordered source tensor. -/
private def tensorValue (fresh : Bool)
    (dim pb pe wb we az ze eb ee ct cb re z e p w q : Nat) : Bool :=
      if re ≤ q ∧ q < dim then z.testBit q else
      if fresh && decide (cb ≤ q ∧ q < re) then false else
      if ct + 1 ≤ q ∧ q < cb then z.testBit q else
      if q = ct then true else
      if ee ≤ q ∧ q < ct then z.testBit q else
      if eb ≤ q ∧ q < ee then e.testBit (q - eb) else
      if ze ≤ q ∧ q < eb then z.testBit q else
      if az ≤ q ∧ q < ze then false else
      if we ≤ q ∧ q < az then z.testBit q else
      if wb ≤ q ∧ q < we then w.testBit (q - wb) else
      if pe ≤ q ∧ q < wb then z.testBit q else
      if pb ≤ q ∧ q < pe then p.testBit (q - pb) else
      if q < pb then z.testBit q else false

def zoneStop (v : String → Nat) : Nat := v "addrZone" + v "numWinMul" *
  HoareLoadedPass.zoneSpan (v "wExp") (v "wMul")
def exponentStop (v : String → Nat) : Nat := v "expWire" + v "numMults" * v "wExp"
def recordStop (v : String → Nat) : Nat := v "cb" + ResourceProof.measLaChainN
  (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul")

/-- Supported source layout. These are geometry/encoding premises, not an
arithmetic output law; their source-requires decoder is a separate interface. -/
structure Layout (v : String → Nat) : Prop where
  bits_pos : 0 < v "bits"
  gap : v "gSep" = v "bits"
  piece : v "pieceLen" = v "bits"
  source_cover : v "bits" ≤ v "numWinMul" * v "wMul"
  source_fits : v "numWinMul" * v "wMul" ≤ 2 * v "bits" + 1
  data_order : v "pBase" + (2 * v "bits" + 1) ≤ v "wBase"
  data_zones : v "wBase" + (2 * v "bits" + 1) ≤ v "addrZone"
  zones_exponent : zoneStop v ≤ v "expWire"
  exponent_control : exponentStop v ≤ v "ctrl"
  control_records : v "ctrl" < v "cb"
  records_fit : recordStop v ≤ v "dim"

private def normalValue (v : String → Nat) (p w : Nat) (fresh : Bool) (q : Nat) : Bool :=
  tensorValue fresh (v "dim") (v "pBase") (v "pBase" + (2 * v "bits" + 1))
    (v "wBase") (v "wBase" + (2 * v "bits" + 1)) (v "addrZone") (zoneStop v)
    (v "expWire") (exponentStop v) (v "ctrl") (v "cb") (recordStop v)
    (v "z") (v "e") p w q

/-- This equality concerns basisOf with zero background only. The fresh record
leaf remains essential in the input assertion's projector/ownership meaning. -/
private theorem normalValue_fresh (v : String → Nat) (h : Layout v) (p w q : Nat) :
    normalValue v p w true q = normalValue v p w false q := by
  rcases h with ⟨hn, hg, hp, hcover, hfit, hpw, hwz, hze, hec, hcr, hdim⟩
  have hz : v "addrZone" ≤ zoneStop v := by simp [zoneStop]
  have he : v "expWire" ≤ exponentStop v := by simp [exponentStop]
  have hr : v "cb" ≤ recordStop v := by simp [recordStop]
  unfold normalValue tensorValue
  simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false, decide_eq_true_eq]
  by_cases hrec : v "cb" ≤ q ∧ q < recordStop v
  · have hlast : ¬ (recordStop v ≤ q ∧ q < v "dim") := by omega
    simp only [if_neg hlast, if_pos hrec]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  · simp only [if_neg hrec]

private theorem normalValue_nondata (v : String → Nat) (h : Layout v)
    (p w p' w' q : Nat)
    (hp : ¬ (v "pBase" ≤ q ∧ q < v "pBase" + (2 * v "bits" + 1)))
    (hw : ¬ (v "wBase" ≤ q ∧ q < v "wBase" + (2 * v "bits" + 1))) :
    normalValue v p w true q = normalValue v p' w' false q := by
  rw [normalValue_fresh v h p w q]
  simp only [normalValue, tensorValue, hp, hw, if_false]

def familyValues (v : String → Nat) (z e x y : Nat) : String → Nat :=
  Function.update (Function.update (Function.update (Function.update v "z" z) "e" e) "x" x) "y" y

theorem family_lookup (c : Ctx) (v : String → Nat) (z e x y : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    ∀ name, (familyContext c z e x y).lookupVar name = (familyValues v z e x y name : ℂ) := by
  intro name
  by_cases hy : name = "y"
  · subst name; simp [context4, Ctx.withVar, Ctx.lookupVar, familyValues]
  by_cases hx : name = "x"
  · subst name; simp [context4, Ctx.withVar, Ctx.lookupVar, familyValues]
  by_cases he : name = "e"
  · subst name; simp [context4, Ctx.withVar, Ctx.lookupVar, familyValues]
  by_cases hz : name = "z"
  · subst name; simp [context4, Ctx.withVar, Ctx.lookupVar, familyValues]
  simpa [context4, Ctx.withVar, Ctx.lookupVar, familyValues, Function.update_apply,
    hy, hx, he, hz, Ne.symm hy, Ne.symm hx, Ne.symm he, Ne.symm hz] using hv name

theorem Layout.family (v : String → Nat) (h : Layout v) (z e x y : Nat) :
    Layout (familyValues v z e x y) := by
  rcases h with ⟨hn, hg, hp, hcover, hfit, hpw, hwz, hze, hec, hcr, hdim⟩
  constructor
  · simpa [familyValues] using hn
  · simpa [familyValues] using hg
  · simpa [familyValues] using hp
  · simpa [familyValues] using hcover
  · simpa [familyValues] using hfit
  · simpa [familyValues] using hpw
  · simpa [familyValues] using hwz
  · simpa [familyValues, zoneStop] using hze
  · simpa [familyValues, exponentStop] using hec
  · simpa [familyValues] using hcr
  · simpa [familyValues, recordStop] using hdim

#verify_clean normalValue_fresh
#verify_clean normalValue_nondata
#verify_clean family_lookup
#verify_clean Layout.family

end FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpWriters
