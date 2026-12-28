import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.MeasAdderShared
import FormalRV.QParamSpec.Hoare.RangeBasisContract
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareRelClassCore
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.PlacedWords

/-!
# Source-bound forward-adder rows

This module proves the source-bound rows of the forward adder cells. `gidneyFirst`, `gidneyInterior`
and `finalCxCascade` carry placed full-register rows `∀ base < dim .`
`Σ z < 2^dim . α(z) * |z⟩_q[0, dim)` → `|z % 2^base + 2^base * f(z >> base)⟩_q[0, dim)`, proved from
their own `CCX`/`CX` gates shifted by the placement (`gidneyFirst_block`, `gidneyInterior_block`,
`finalCxCascade_block`). `gidneyForwardProp`'s placed row (`gidneyForwardProp_block`) is proved from
its callees' placed rows alone, their word actions composed along its loop, and `gidneyForward`'s
basis row (`gidneyForward_block`) from its own gates. The `_parsed` theorems bind each row to the
parsed gadget.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareForwardSource

open FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
open scoped Matrix
open FormalRV.Core FormalRV.Arithmetic FormalRV.QParam
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.MeasAdder

open FormalRV.Audit.Shared.WordContract (PairAction fullKet ampCtx)
open HoareRelClassCore (testBit_cxNat_fun testBit_ccxNat_fun)
open ResourceProof (gDefs gGadgets)
open FormalRV.Audit.Gidney2025.PlacedWords
open FormalRV.Arithmetic (shiftGate)

qparmspec_def gidneyFirstRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyFirst"
qparmspec_def gidneyInteriorRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyInterior"
qparmspec_def gidneyLastRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyLast"
qparmspec_def finalCxCascadeRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "finalCxCascade"
qparmspec_def gidneyForwardPropRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyForwardProp"
qparmspec_def gidneyForwardRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyForward"

def names : List String :=
  ["bit", "flip", "xorInto", "cxV", "ccxV", "vFirst", "vInt", "vLast", "vFwd", "vCas"]

theorem definitions_agree : DefAgreeOn maDefs gDefs names := by
  intro name hn
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem definitions_closed : DefClosedOn maDefs names := by
  intro name hn d hd x hx
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold maDefs at hd
    simp at hd
    subst d
    simp_all [SExpr.appsOf, names] <;> aesop

theorem gidneyLast_transport (F dim : Nat) (c : Ctx) (C : BaseCom dim)
    (h : specTriple maGidneyLastReq maDefs F c dim C) :
    specTriple gidneyLastRow gDefs F c dim C := by
  apply specTriple_of_fields maGidneyLastReq _ _ _ _ _ _ rfl rfl rfl
  apply (specTriple_defEnv_congr maDefs gDefs names definitions_agree definitions_closed
    F maGidneyLastReq ?_ dim C c).mp h
  intro x hx
  unfold maGidneyLastReq at hx
  simp_all [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
    Writer.appsOf, Band.appsOf, SExpr.appsOf, names]

theorem gidneyForward_transport (F dim : Nat) (c : Ctx) (C : BaseCom dim)
    (h : specTriple maGidneyForwardReq maDefs F c dim C) :
    specTriple gidneyForwardRow gDefs F c dim C := by
  apply specTriple_of_fields maGidneyForwardReq _ _ _ _ _ _ rfl rfl rfl
  apply (specTriple_defEnv_congr maDefs gDefs names definitions_agree definitions_closed
    F maGidneyForwardReq ?_ dim C c).mp h
  intro x hx
  unfold maGidneyForwardReq at hx
  simp_all [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
    Writer.appsOf, Band.appsOf, SExpr.appsOf, names] <;> aesop

/-- Gate views used only for pair action and locality; the arithmetic rows remain shared. -/
def firstGate : Gate :=
  .seq (.CCX 0 1 2) (.seq (.CX 2 3) (.CX 2 4))

def interiorGate (i : Nat) : Gate :=
  .seq (.CCX (3*i) (3*i+1) (3*i+2))
    (.seq (.CX (3*(i-1)+2) (3*i+2))
      (.seq (.CX (3*i+2) (3*(i+1))) (.CX (3*i+2) (3*(i+1)+1))))

def lastGate (i : Nat) : Gate :=
  .seq (.CCX (3*i) (3*i+1) (3*i+2)) (.CX (3*(i-1)+2) (3*i+2))

def propCellGate : Nat → Gate
  | 0 => firstGate
  | i+1 => interiorGate (i+1)

def propGate (m : Nat) : Gate := ascGate propCellGate m

def forwardGate (j : Nat) : Gate := .seq (propGate (j+1)) (lastGate (j+1))

def cascadeGate (n : Nat) : Gate := ascGate (fun i ↦ .CX (3*i) (3*i+1)) n

theorem first_geometry (dim : Nat) (hd : 5 ≤ dim) :
    Gate.WellTyped dim firstGate ∧ gIn (fun q ↦ q < 5) firstGate := by
  simp [firstGate, Gate.WellTyped, gIn] <;> omega

theorem interior_geometry (dim i : Nat) (hi : 1 ≤ i) (hd : 3*i+5 ≤ dim) :
    Gate.WellTyped dim (interiorGate i) ∧
      gIn (fun q ↦ q < 3*i+5) (interiorGate i) := by
  simp [interiorGate, Gate.WellTyped, gIn] <;> omega

theorem last_geometry (dim i : Nat) (hi : 1 ≤ i) (hd : 3*i+3 ≤ dim) :
    Gate.WellTyped dim (lastGate i) ∧ gIn (fun q ↦ q < 3*i+3) (lastGate i) := by
  simp [lastGate, Gate.WellTyped, gIn] <;> omega

theorem prop_geometry (dim m : Nat) (hd : 3*m+2 ≤ dim) :
    Gate.WellTyped dim (propGate m) ∧ gIn (fun q ↦ q < 3*m+2) (propGate m) := by
  constructor
  · apply ascGate_wellTyped _ (by omega)
    intro k hk
    cases k with
    | zero => exact (first_geometry dim (by omega)).1
    | succ k => exact (interior_geometry dim (k+1) (by omega) (by omega)).1
  · apply gIn_ascGate
    intro k hk
    cases k <;> simp [propCellGate, firstGate, interiorGate, gIn] <;> omega

theorem forward_geometry (dim j : Nat) (hd : 3*(j+2) ≤ dim) :
    Gate.WellTyped dim (forwardGate j) ∧
      gIn (fun q ↦ q < 3*(j+2)) (forwardGate j) := by
  constructor
  · exact ⟨(prop_geometry dim (j+1) (by omega)).1,
      (last_geometry dim (j+1) (by omega) (by omega)).1⟩
  · constructor
    · apply gIn_ascGate
      intro k hk
      cases k <;> simp [propCellGate, firstGate, interiorGate, gIn] <;> omega
    · simp [lastGate, gIn] <;> omega

theorem cascade_geometry (dim n : Nat) (hn : 1 ≤ n) (hd : 3*n-1 ≤ dim) :
    Gate.WellTyped dim (cascadeGate n) ∧
      gIn (fun q ↦ q < 3*n-1) (cascadeGate n) := by
  constructor
  · apply ascGate_wellTyped _ (by omega)
    intro k hk
    simp [Gate.WellTyped] <;> omega
  · apply gIn_ascGate
    intro k hk
    simp [gIn] <;> omega

theorem prop_command (dim m : Nat) : gateCom dim (propGate m) =
    (List.range m).foldl (fun acc k ↦ Com.useq acc (fpCell dim 0 k)) Com.cskip := by
  rw [propGate, gateCom_ascGate_eq_foldl]
  congr 1
  funext acc k
  cases k <;> simp [propCellGate, firstGate, interiorGate, gateCom, fpCell]

theorem forward_command (dim j : Nat) : gateCom dim (forwardGate j) =
    Com.useq ((List.range (j+1)).foldl
      (fun acc k ↦ Com.useq acc (fpCell dim 0 k)) Com.cskip) (glCell dim 0 (j+1)) := by
  rw [forwardGate, gateCom, prop_command]
  simp [lastGate, gateCom, glCell]

/-! ### The word maps of the gates -/

theorem first_bits (z : Nat) :
    Nat.testBit (vFwdNat 0 z) = Gate.applyNat firstGate (Nat.testBit z) := by
  simp only [vFwdNat, testBit_cxNat_fun, testBit_ccxNat_fun]
  rfl

theorem interior_bits (i z : Nat) :
    Nat.testBit (vIntNat i z) = Gate.applyNat (interiorGate i) (Nat.testBit z) := by
  simp only [vIntNat, testBit_cxNat_fun, testBit_ccxNat_fun]
  rfl

theorem cascade_bits (n z : Nat) :
    Nat.testBit (vCasNat n z) = Gate.applyNat (cascadeGate n) (Nat.testBit z) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [vCasNat, testBit_cxNat_fun, ih]
    rfl

theorem lt_of_local {dim W : Nat} (π : (Nat → Bool) → Nat → Bool) (e : Nat → Nat)
    (hloc : WindowLocal (fun q ↦ q < W) π) (hW : W ≤ dim)
    (he : ∀ z, Nat.testBit (e z) = π (Nat.testBit z)) (z : Nat) (hz : z < 2 ^ dim) :
    e z < 2 ^ dim :=
  FormalRV.Audit.Shared.WordContract.lt_of_bits (fun q hq ↦ by
    rw [he, hloc.2 _ q (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) hq)))

/-! ### The full-register leaf rows, from their gates -/

theorem z_value (de : DefEnv) (F : Nat) (c : Ctx) (a : Nat → ℂ) (z : Nat) :
    SExpr.evalF de F ((ampCtx c a).withVar "z" (z : ℂ)) (.var "z") = ((z : Nat) : ℂ) :=
  valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)

theorem var_value (de : DefEnv) (F : Nat) (c : Ctx) (a : Nat → ℂ) (z : Nat) (s : String)
    (n : Nat) (hs : s ≠ "z") (h : c.lookupVar s = (n : ℂ)) :
    SExpr.evalF de F ((ampCtx c a).withVar "z" (z : ℂ)) (.var s) = (n : ℂ) :=
  valN_var _ _ _ _ _ (by rw [lookupVar_withVar_ne' _ _ _ _ (Ne.symm hs)]; exact h)

/-- `gidneyFirst`'s placed row, from its own gates shifted by the placement. -/
theorem gidneyFirst_block (F dim : Nat) (c : Ctx) (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    PlacedRow gidneyFirstRow gDefs (F+7) c dim
      (fun off ↦ gateCom dim (shiftGate off firstGate)) := by
  apply placedRow_of_blocks gidneyFirstRow gDefs (F+7) c dim [("α", none)] rfl
  intro off _
  apply FormalRV.Audit.Shared.WordContract.block_of_pairAction _ gDefs (F+7) dim _ _ (.var "z")
    (placedE "vFirst" []) (fun z ↦ z) (placeW off (vFwdNat 0)) rfl rfl rfl
    (dim_value c off dim hdim) (fun a z ↦ z_value gDefs _ _ a z)
  · intro a z
    rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed (F+7) _
      (by simp [CallsWithin, SExpr.appsOf, names, placedE]) _]
    exact placed_value (F+7) _ a off z "vFirst" [] (vFwdNat 0) (base_value c off)
      (ma_vFirst_value F _ _ _ (shr_value _ _ a off z (base_value c off)))
  · intro a hr
    have hda : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "dim" = (dim : ℂ) :=
      dim_value c off dim hdim
    have hba : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "base" = (off : ℂ) :=
      base_value c off
    have hd : off + 5 ≤ dim := le_of_holds _ _ _ _ _ _ dim
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hba) (evalF_lit_any _ _ _ _))
      (valN_var _ _ _ _ _ hda) hr
    exact FormalRV.Audit.SharedGadgets.WordContract.gate_pairAction dim (shiftGate off firstGate)
      (shift_wellTyped off dim 5 firstGate hd (first_geometry 5 le_rfl).1)
      (placeW off (vFwdNat 0)) (fun z q _ ↦ shift_bits off firstGate _ first_bits z q)

/-- `gidneyInterior`'s placed row, from its own gates shifted by the placement. -/
theorem gidneyInterior_block (F dim i : Nat) (c : Ctx) (hc : c.lookupVar "i" = (i : ℂ))
    (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    PlacedRow gidneyInteriorRow gDefs (F+8) c dim
      (fun off ↦ gateCom dim (shiftGate off (interiorGate i))) := by
  apply placedRow_of_blocks gidneyInteriorRow gDefs (F+8) c dim [("α", none)] rfl
  intro off _
  have hci : (c.withVar "base" (off : ℂ)).lookupVar "i" = (i : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hc
  by_cases hi : 1 ≤ i
  · apply FormalRV.Audit.Shared.WordContract.block_of_pairAction _ gDefs (F+8) dim _ _ (.var "z")
      (placedE "vInt" [.var "i"]) (fun z ↦ z) (placeW off (vIntNat i)) rfl rfl rfl
      (dim_value c off dim hdim) (fun a z ↦ z_value gDefs _ _ a z)
    · intro a z
      rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed (F+8) _
        (by simp [CallsWithin, SExpr.appsOf, names, placedE]) _]
      exact placed_value (F+8) _ a off z "vInt" [.var "i"] (vIntNat i) (base_value c off)
        (ma_vInt_value F _ _ _ i _ (var_value _ _ _ a z "i" i (by decide) hci)
          (shr_value _ _ a off z (base_value c off)) hi)
    · intro a hr
      have hda : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "dim" = (dim : ℂ) :=
        dim_value c off dim hdim
      have hba : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "base" = (off : ℂ) :=
        base_value c off
      have hia : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "i" = (i : ℂ) := hci
      have hd : off + 3*i + 5 ≤ dim := le_of_holds _ _ _ _ _ _ dim
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hba)
          (evalF_mul_nat _ _ _ _ _ 3 i (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hia)))
          (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hda) hr.2
      exact WordContract.gate_pairAction dim (shiftGate off (interiorGate i))
        (shift_wellTyped off dim (3*i+5) _ (by omega)
          (interior_geometry (3*i+5) i hi le_rfl).1)
        (placeW off (vIntNat i)) (fun z q _ ↦ shift_bits off _ _ (interior_bits i) z q)
  · apply FormalRV.Audit.SharedGadgets.WordContract.block_of_not_req _ gDefs _ dim _ _ rfl
    intro a hr
    have hia : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "i" = (i : ℂ) := hci
    exact hi (le_of_holds _ _ _ _ _ 1 i (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hia) hr.1)

/-- `finalCxCascade`'s placed row, from its own gates shifted by the placement. -/
theorem finalCxCascade_block (F dim n : Nat) (c : Ctx) (hc : c.lookupVar "n" = (n : ℂ))
    (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    PlacedRow finalCxCascadeRow gDefs (F+(2*n+5)) c dim
      (fun off ↦ gateCom dim (shiftGate off (cascadeGate n))) := by
  apply placedRow_of_blocks finalCxCascadeRow gDefs _ c dim [("α", none)] rfl
  intro off _
  have hcn : (c.withVar "base" (off : ℂ)).lookupVar "n" = (n : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hc
  by_cases hn : 1 ≤ n
  · apply WordContract.block_of_pairAction _ gDefs (F+(2*n+5)) dim _ _ (.var "z")
      (placedE "vCas" [.var "n"]) (fun z ↦ z) (placeW off (vCasNat n)) rfl rfl rfl
      (dim_value c off dim hdim) (fun a z ↦ z_value gDefs _ _ a z)
    · intro a z
      rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed _ _
        (by simp [CallsWithin, SExpr.appsOf, names, placedE]) _]
      exact placed_value _ _ a off z "vCas" [.var "n"] (vCasNat n) (base_value c off)
        (ma_vCas_value _ n F _ _ _ (fun f ↦ var_value _ f _ a z "n" n (by decide) hcn)
          (fun f ↦ shr_value f _ a off z (base_value c off)))
    · intro a hr
      have hda : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "dim" = (dim : ℂ) :=
        dim_value c off dim hdim
      have hba : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "base" = (off : ℂ) :=
        base_value c off
      have hna : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "n" = (n : ℂ) := hcn
      have hd : off + 3*n - 1 ≤ dim := le_of_holds _ _ _ _ _ _ dim
        (valN_sub _ _ _ _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hba)
          (evalF_mul_nat _ _ _ _ _ 3 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hna)))
          (evalF_lit_any _ _ _ _) (by omega)) (valN_var _ _ _ _ _ hda) hr.2
      exact WordContract.gate_pairAction dim (shiftGate off (cascadeGate n))
        (shift_wellTyped off dim (3*n-1) _ (by omega)
          (cascade_geometry (3*n-1) n hn le_rfl).1)
        (placeW off (vCasNat n)) (fun z q _ ↦ shift_bits off _ _ (cascade_bits n) z q)
  · apply FormalRV.Audit.SharedGadgets.WordContract.block_of_not_req _ gDefs _ dim _ _ rfl
    intro a hr
    have hna : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "n" = (n : ℂ) := hcn
    exact hn (le_of_holds _ _ _ _ _ 1 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hna) hr.1)

/-! ### `gidneyForwardProp`, from its callees' rows -/

/-- the context of the loop's trip `k` call -/
def tripContext (c : Ctx) (dim k : Nat) : Ctx :=
  { c with vars := [("dim", (dim : ℂ)), ("i", (k : ℂ))] ++ c.vars }

theorem tripContext_dim (c : Ctx) (dim k : Nat) :
    (tripContext c dim k).lookupVar "dim" = (dim : ℂ) := by simp [tripContext, Ctx.lookupVar]

theorem tripContext_i (c : Ctx) (dim k : Nat) :
    (tripContext c dim k).lookupVar "i" = (k : ℂ) := by simp [tripContext, Ctx.lookupVar]

/-- the word map of trip `k` -/
def tripWord (k : Nat) : Nat → Nat := if k = 0 then vFwdNat 0 else vIntNat k

theorem foldWord_trips (m z : Nat) :
    WordContract.foldWord (fun k ↦ tripWord k) (m + 1) z = vFwdNat m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [FormalRV.Audit.SharedGadgets.WordContract.foldWord_succ, ih]
    simp [tripWord, vFwdNat]

theorem gidneyFirst_pairs (F dim off : Nat) (c : Ctx) (C : BaseCom dim) (hd : off + 5 ≤ dim)
    (hdim : c.lookupVar "dim" = (dim : ℂ))
    (hrow : Block { gidneyFirstRow with binders := [("α", none)] } gDefs (F+7)
      (c.withVar "base" (off : ℂ)) dim C) :
    PairAction C (fun z ↦ z) (fun z ↦ WordContract.word dim (placeW off (vFwdNat 0) z)) :=
  WordContract.pairAction_of_block { gidneyFirstRow with binders := [("α", none)] } gDefs
    (F+7) dim _ C (.var "z") (placedE "vFirst" []) (fun z ↦ z) (placeW off (vFwdNat 0))
    rfl rfl rfl (dim_value c off dim hdim) (fun a z ↦ z_value gDefs _ _ a z)
    (fun a z ↦ by
      rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed (F+7) _
        (by simp [CallsWithin, SExpr.appsOf, names, placedE]) _]
      exact placed_value (F+7) _ a off z "vFirst" [] (vFwdNat 0) (base_value c off)
        (ma_vFirst_value F _ _ _ (shr_value _ _ a off z (base_value c off))))
    (fun a ↦ holds_le _ _ _ _ _ _ dim
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (base_value c off)) (evalF_lit_any _ _ _ _))
      (valN_var _ _ _ _ _ (dim_value c off dim hdim)) hd) hrow

theorem gidneyInterior_pairs (F dim off k : Nat) (c : Ctx) (C : BaseCom dim) (hk : 1 ≤ k)
    (hd : off + 3*k + 5 ≤ dim) (hdim : c.lookupVar "dim" = (dim : ℂ))
    (hci : c.lookupVar "i" = (k : ℂ))
    (hrow : Block { gidneyInteriorRow with binders := [("α", none)] } gDefs (F+8)
      (c.withVar "base" (off : ℂ)) dim C) :
    PairAction C (fun z ↦ z) (fun z ↦ WordContract.word dim (placeW off (vIntNat k) z)) := by
  have hci' : (c.withVar "base" (off : ℂ)).lookupVar "i" = (k : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hci
  exact WordContract.pairAction_of_block { gidneyInteriorRow with binders := [("α", none)] }
    gDefs (F+8) dim _ C (.var "z") (placedE "vInt" [.var "i"]) (fun z ↦ z)
    (placeW off (vIntNat k)) rfl rfl rfl (dim_value c off dim hdim)
    (fun a z ↦ z_value gDefs _ _ a z)
    (fun a z ↦ by
      rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed (F+8) _
        (by simp [CallsWithin, SExpr.appsOf, names, placedE]) _]
      exact placed_value (F+8) _ a off z "vInt" [.var "i"] (vIntNat k) (base_value c off)
        (ma_vInt_value F _ _ _ k _ (var_value _ _ _ a z "i" k (by decide) hci')
          (shr_value _ _ a off z (base_value c off)) hk))
    (fun a ↦ ⟨holds_le _ _ _ _ _ 1 k (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hci') hk,
      holds_le _ _ _ _ _ _ dim (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (base_value c off)) (evalF_mul_nat _ _ _ _ _ 3 k (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ hci'))) (evalF_lit_any _ _ _ _))
        (valN_var _ _ _ _ _ (dim_value c off dim hdim)) hd⟩) hrow

/-- `gidneyForwardProp`'s placed row, at one placement, from its callees' placed rows: the
loop body's trip `k` is the call whose command is `cell k`; only the callees' parsed rows are
consumed. -/
theorem forwardProp_of_rows (F dim m off : Nat) (c : Ctx) (cell : Nat → BaseCom dim)
    (hc : c.lookupVar "nSeg" = (m : ℂ)) (hdim : c.lookupVar "dim" = (dim : ℂ))
    (hfirst : off + 3*m+2 ≤ dim → 1 ≤ m →
      Block { gidneyFirstRow with binders := [("α", none)] } gDefs (F+7)
        ((tripContext c dim 0).withVar "base" (off : ℂ)) dim (cell 0))
    (hint : ∀ k, 1 ≤ k → k < m → off + 3*m+2 ≤ dim →
      Block { gidneyInteriorRow with binders := [("α", none)] } gDefs (F+8)
        ((tripContext c dim k).withVar "base" (off : ℂ)) dim (cell k)) :
    Block { gidneyForwardPropRow with binders := [("α", none)] } gDefs (F+(2*(m-1)+8))
      (c.withVar "base" (off : ℂ)) dim
      ((List.range m).foldl (fun acc k ↦ Com.useq acc (cell k)) Com.cskip) := by
  have hcm : (c.withVar "base" (off : ℂ)).lookupVar "nSeg" = (m : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hc
  by_cases hm : 1 ≤ m ∧ off + 3*m+2 ≤ dim
  · obtain ⟨hm1, hmd⟩ := hm
    apply FormalRV.Audit.Shared.WordContract.block_of_pairAction _ gDefs (F+(2*(m-1)+8)) dim _ _
      (.var "z") (placedE "vFwd" [.sub (.var "nSeg") (.lit 1)]) (fun z ↦ z)
      (placeW off (vFwdNat (m-1))) rfl rfl rfl (dim_value c off dim hdim)
      (fun a z ↦ z_value gDefs _ _ a z)
    · intro a z
      rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed _ _
        (by simp [CallsWithin, SExpr.appsOf, names, placedE]) _]
      exact placed_value _ _ a off z "vFwd" [.sub (.var "nSeg") (.lit 1)] (vFwdNat (m-1))
        (base_value c off)
        (ma_vFwd_value _ (m-1) F _ _ _
          (fun f ↦ valN_sub _ _ _ _ _ m 1 (var_value _ f _ a z "nSeg" m (by decide) hcm)
            (evalF_lit_any _ _ _ _) hm1)
          (fun f ↦ shr_value f _ a off z (base_value c off)))
    · intro a _
      have hcells : ∀ k, k < m → PairAction (cell k) (fun z ↦ z)
          (fun z ↦ FormalRV.Audit.Shared.WordContract.word dim (placeW off (tripWord k) z)) := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0
          simpa [tripWord] using gidneyFirst_pairs F dim off _ (cell 0) (by omega)
            (tripContext_dim c dim 0) (hfirst hmd hm1)
        · simpa [tripWord, hk0] using gidneyInterior_pairs F dim off k _ (cell k) (by omega)
            (by omega) (tripContext_dim c dim k) (tripContext_i c dim k)
            (hint k (by omega) hk hmd)
      have hs : ∀ k z, k < m → z < 2 ^ dim → placeW off (tripWord k) z < 2 ^ dim := by
        intro k z hk hz
        apply placeW_lt dim off _ z (by omega)
        have hw := div_lt_of_lt dim off z (by omega) hz
        by_cases hk0 : k = 0
        · subst hk0
          simp only [tripWord]
          exact lt_of_local (Gate.applyNat firstGate) (vFwdNat 0)
            (WindowLocal.ofGIn _ _ (first_geometry (dim - off) (by omega)).2) (by omega)
            first_bits _ hw
        · simp only [tripWord, ite_eq_right hk0]
          exact lt_of_local (Gate.applyNat (interiorGate k)) (vIntNat k)
            (WindowLocal.ofGIn _ _ (interior_geometry (dim - off) k (by omega) (by omega)).2)
            (by omega) (interior_bits k) _ hw
      have hr := PairAction.range cell (fun k ↦ placeW off (tripWord k)) m
        hcells hs
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      refine hr.congr (fun z _ ↦ ?_)
      have hfold : ∀ t, WordContract.foldWord (fun k ↦ placeW off (tripWord k)) t z =
          placeW off (WordContract.foldWord (fun k ↦ tripWord k) t) z := by
        intro t
        induction t with
        | zero =>
          show z = z % 2 ^ off + 2 ^ off * (z / 2 ^ off)
          exact (Nat.mod_add_div z (2 ^ off)).symm
        | succ t ih =>
          rw [FormalRV.Audit.SharedGadgets.WordContract.foldWord_succ, ih, placeW_comp]
          congr 1
          funext w
          rw [FormalRV.Audit.SharedGadgets.WordContract.foldWord_succ]
      rw [hfold, Nat.add_sub_cancel]
      congr 1
      unfold placeW
      rw [foldWord_trips]
  · apply FormalRV.Audit.SharedGadgets.WordContract.block_of_not_req _ gDefs _ dim _ _ rfl
    intro a hr
    have hda : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "dim" = (dim : ℂ) :=
      dim_value c off dim hdim
    have hba : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "base" = (off : ℂ) :=
      base_value c off
    have hma : (ampCtx (c.withVar "base" (off : ℂ)) a).lookupVar "nSeg" = (m : ℂ) := hcm
    apply hm
    exact ⟨le_of_holds _ _ _ _ _ 1 m (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hma) hr.1,
      le_of_holds _ _ _ _ _ _ dim (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ hba) (evalF_mul_nat _ _ _ _ _ 3 m (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ hma))) (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hda) hr.2⟩

theorem prop_cells (dim : Nat) (k : Nat) : gateCom dim (propCellGate k) = fpCell dim 0 k := by
  cases k <;> simp [propCellGate, firstGate, interiorGate, gateCom, fpCell]

theorem prop_cells_at (dim off k : Nat) :
    gateCom dim (shiftGate off (propCellGate k)) = fpCell dim off k := by
  cases k with
  | zero => simp [propCellGate, firstGate, gateCom, fpCell, shiftGate, Nat.add_comm]
  | succ j => simp [propCellGate, interiorGate, gateCom, fpCell, shiftGate, Nat.add_comm]

/-- `gidneyForwardProp`'s placed row at its lowered loop, from the placed rows of
`gidneyFirst` and `gidneyInterior` (proved above from their own gates). -/
theorem gidneyForwardProp_block (F dim m : Nat) (c : Ctx)
    (hc : c.lookupVar "nSeg" = (m : ℂ)) (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    PlacedRow gidneyForwardPropRow gDefs (F+(2*(m-1)+8)) c dim
      (fun off ↦ (List.range m).foldl (fun acc k ↦ Com.useq acc (fpCell dim off k)) Com.cskip) := by
  apply placedRow_of_blocks gidneyForwardPropRow gDefs _ c dim [("α", none)] rfl
  intro off hoff
  exact forwardProp_of_rows F dim m off c (fpCell dim off) hc hdim
    (fun _ _ ↦ by
      rw [← prop_cells_at]
      exact block_of_placedRow gidneyFirstRow gDefs (F+7) _ dim [("α", none)] rfl _
        (gidneyFirst_block F dim _ (tripContext_dim c dim 0)) off hoff)
    (fun k hk _ _ ↦ by
      rw [← prop_cells_at]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact block_of_placedRow gidneyInteriorRow gDefs (F+8) _ dim [("α", none)] rfl _
        (gidneyInterior_block F dim (j+1) _ (tripContext_i c dim (j+1))
          (tripContext_dim c dim (j+1))) off hoff)

theorem gidneyLast_block (F dim i : Nat) (c : Ctx)
    (hc : c.lookupVar "i" = (i : ℂ)) (hi : 1 ≤ i) (hd : 3*i+3 ≤ dim) :
    Block gidneyLastRow gDefs (F+6) c dim (gateCom dim (lastGate i)) := by
  have hg := last_geometry dim i hi hd
  apply block_of_range_basis (W := 3*i+3) rfl rfl (IsPairChannel.gateCom _ _ hg.1)
    (gidneyLast_transport _ _ _ _ (gidneyLast_correct F c dim i hc hi hd)) hd
    (WindowLocal.ofGIn _ _ hg.2)
  intro x hx hr
  simp [evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any,
    Ctx.withVar, Ctx.lookupVar, Nat.cast_add, Nat.cast_mul] <;>
      simpa [Ctx.lookupVar, Nat.cast_add] using hc

theorem gidneyForward_block (F dim j : Nat) (c : Ctx)
    (hc : c.lookupVar "n" = ((j+2 : Nat) : ℂ)) (hd : 3*(j+2) ≤ dim) :
    Block gidneyForwardRow gDefs (F+(2*j+9)) c dim (gateCom dim (forwardGate j)) := by
  have hg := forward_geometry dim j hd
  have hrow : specTriple gidneyForwardRow gDefs (F+(2*j+9)) c dim
      (gateCom dim (forwardGate j)) := by
    rw [forward_command]
    exact gidneyForward_transport _ _ _ _ (gidneyForward_correct F c dim j hc hd)
  apply block_of_range_basis (W := 3*(j+2)) rfl rfl (IsPairChannel.gateCom _ _ hg.1)
    hrow hd (WindowLocal.ofGIn _ _ hg.2)
  intro x hx hr
  simp [evalF_mul_any, evalF_var_any, evalF_lit_any,
    Ctx.withVar, Ctx.lookupVar, Nat.cast_add, Nat.cast_mul] <;>
      simpa [Ctx.lookupVar, Nat.cast_add] using hc

#verify_clean gidneyFirst_block
#verify_clean gidneyInterior_block
#verify_clean gidneyLast_block
#verify_clean finalCxCascade_block
#verify_clean forwardProp_of_rows
#verify_clean gidneyForwardProp_block
#verify_clean gidneyForward_block

theorem shiftGate_ascGate (off : Nat) (g : Nat → Gate) :
    ∀ n, shiftGate off (ascGate g n) = ascGate (fun i ↦ shiftGate off (g i)) n
  | 0 => rfl
  | n + 1 => by
      show Gate.seq (shiftGate off (ascGate g n)) (shiftGate off (g n)) = _
      rw [shiftGate_ascGate off g n]
      rfl

/-- Parsed source gadget, parsed placed row and checked lowering at every placement. -/
theorem gidneyFirst_parsed (F dim : Nat) (c : Ctx) (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyFirst" = some d ∧
      gidneyFirstRow.unit = d.name ∧
      (∀ off, (elabAt gGadgets [] 8 [] (.call d.name [] .idM)).toBaseCom [] dim [] off =
        some (gateCom dim (shiftGate off firstGate))) ∧
      PlacedRow gidneyFirstRow gDefs (F+7) c dim
        (fun off ↦ gateCom dim (shiftGate off firstGate)) := by
  refine ⟨_, rfl, rfl, fun off ↦ ?_, gidneyFirst_block F dim c hdim⟩
  have same : elabAt gGadgets [] 8 [] (.call "gidneyFirst" [] .idM) =
      elabAt maGadgets [] 8 [] (.call "gidneyFirst" [] .idM) := rfl
  change (elabAt gGadgets [] 8 []
    (.call "gidneyFirst" [] .idM)).toBaseCom [] dim [] off = _
  rw [same, gidneyFirst_lower dim off []]
  simp [firstGate, gateCom, shiftGate, Nat.add_comm]

#verify_clean gidneyFirst_parsed

/-- Parsed source gadget, parsed placed row and checked lowering at every placement. -/
theorem gidneyInterior_parsed (F dim i : Nat) (c : Ctx)
    (hc : c.lookupVar "i" = (i : ℂ)) (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyInterior" = some d ∧
      gidneyInteriorRow.unit = d.name ∧
      (∀ off, (elabAt gGadgets [] 8 [("i", i)] (.call d.name [.var "i"] .idM)).toBaseCom
        [] dim [("i", i)] off = some (gateCom dim (shiftGate off (interiorGate i)))) ∧
      PlacedRow gidneyInteriorRow gDefs (F+8) c dim
        (fun off ↦ gateCom dim (shiftGate off (interiorGate i))) := by
  refine ⟨_, rfl, rfl, fun off ↦ ?_, gidneyInterior_block F dim i c hc hdim⟩
  have same : elabAt gGadgets [] 8 [("i", i)] (.call "gidneyInterior" [.var "i"] .idM) =
      elabAt maGadgets [] 8 [("i", i)] (.call "gidneyInterior" [.var "i"] .idM) := rfl
  change (elabAt gGadgets [] 8 [("i", i)]
    (.call "gidneyInterior" [.var "i"] .idM)).toBaseCom [] dim [("i", i)] off = _
  rw [same, gidneyInterior_lower dim off i]
  simp [interiorGate, gateCom, shiftGate, Nat.add_comm]

#verify_clean gidneyInterior_parsed

/-- Parsed source gadget, parsed row and checked lowering in one local contract. -/
theorem gidneyLast_parsed (F dim j : Nat) (c : Ctx)
    (hc : c.lookupVar "i" = ((j+1 : Nat) : ℂ)) (hd : 3*(j+1)+3 ≤ dim) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyLast" = some d ∧
      gidneyLastRow.unit = d.name ∧ ∃ C : BaseCom dim,
        (elabAt gGadgets [] 8 [("i", j+1)]
          (.call d.name [.var "i"] .idM)).toBaseCom [] dim [("i", j+1)] 0 = some C ∧
        Block gidneyLastRow gDefs (F+6) c dim C := by
  refine ⟨_, rfl, rfl, gateCom dim (lastGate (j+1)), ?_,
    gidneyLast_block F dim (j+1) c hc (by omega) hd⟩
  have same : elabAt gGadgets [] 8 [("i", j+1)] (.call "gidneyLast" [.var "i"] .idM) =
      elabAt maGadgets [] 8 [("i", j+1)] (.call "gidneyLast" [.var "i"] .idM) := rfl
  change (elabAt gGadgets [] 8 [("i", j+1)]
    (.call "gidneyLast" [.var "i"] .idM)).toBaseCom [] dim [("i", j+1)] 0 = _
  rw [same, gidneyLast_lower dim 0 j]
  simp [lastGate, gateCom]

#verify_clean gidneyLast_parsed

/-- Parsed source gadget, parsed placed row and checked lowering at every placement. -/
theorem finalCxCascade_parsed (F dim n : Nat) (c : Ctx)
    (hc : c.lookupVar "n" = (n : ℂ)) (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "finalCxCascade" = some d ∧
      finalCxCascadeRow.unit = d.name ∧
      (∀ off, (elabAt gGadgets [] 8 [("n", n)] (.call d.name [.var "n"] .idM)).toBaseCom
        [] dim [("n", n)] off = some (gateCom dim (shiftGate off (cascadeGate n)))) ∧
      PlacedRow finalCxCascadeRow gDefs (F+(2*n+5)) c dim
        (fun off ↦ gateCom dim (shiftGate off (cascadeGate n))) := by
  refine ⟨_, rfl, rfl, fun off ↦ ?_, finalCxCascade_block F dim n c hc hdim⟩
  have same : elabAt gGadgets [] 8 [("n", n)] (.call "finalCxCascade" [.var "n"] .idM) =
      elabAt maGadgets [] 8 [("n", n)] (.call "finalCxCascade" [.var "n"] .idM) := rfl
  change (elabAt gGadgets [] 8 [("n", n)]
    (.call "finalCxCascade" [.var "n"] .idM)).toBaseCom [] dim [("n", n)] off = _
  rw [same, finalCxCascade_lower dim off n]
  rw [cascadeGate, shiftGate_ascGate, gateCom_ascGate_eq_foldl]
  simp [gateCom, shiftGate, Nat.add_comm]

#verify_clean finalCxCascade_parsed

/-- Parsed source gadget, parsed placed row and checked lowering at every placement. -/
theorem gidneyForwardProp_parsed (F dim m : Nat) (c : Ctx)
    (hc : c.lookupVar "nSeg" = (m : ℂ)) (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyForwardProp" = some d ∧
      gidneyForwardPropRow.unit = d.name ∧
      (∀ off, (elabAt gGadgets [] 8 [("m", m)] (.call d.name [.var "m"] .idM)).toBaseCom
        [] dim [("m", m)] off =
          some ((List.range m).foldl (fun acc k ↦ Com.useq acc (fpCell dim off k)) Com.cskip)) ∧
      PlacedRow gidneyForwardPropRow gDefs (F+(2*(m-1)+8)) c dim
        (fun off ↦ (List.range m).foldl (fun acc k ↦ Com.useq acc (fpCell dim off k))
          Com.cskip) := by
  refine ⟨_, rfl, rfl, fun off ↦ ?_, gidneyForwardProp_block F dim m c hc hdim⟩
  have same : elabAt gGadgets [] 8 [("m", m)] (.call "gidneyForwardProp" [.var "m"] .idM) =
      elabAt maGadgets [] 8 [("m", m)] (.call "gidneyForwardProp" [.var "m"] .idM) := rfl
  change (elabAt gGadgets [] 8 [("m", m)]
    (.call "gidneyForwardProp" [.var "m"] .idM)).toBaseCom [] dim [("m", m)] off = _
  rw [same, gidneyForwardProp_lower dim off m]

#verify_clean gidneyForwardProp_parsed

/-- Parsed source gadget, parsed row and checked lowering in one local contract. -/
theorem gidneyForward_parsed (F dim j : Nat) (c : Ctx)
    (hc : c.lookupVar "n" = ((j+2 : Nat) : ℂ)) (hd : 3*(j+2) ≤ dim) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyForward" = some d ∧
      gidneyForwardRow.unit = d.name ∧ ∃ C : BaseCom dim,
        (elabAt gGadgets [] 8 [("n", j+2)]
          (.call d.name [.var "n"] .idM)).toBaseCom [] dim [("n", j+2)] 0 = some C ∧
        Block gidneyForwardRow gDefs (F+(2*j+9)) c dim C := by
  refine ⟨_, rfl, rfl, gateCom dim (forwardGate j), ?_, gidneyForward_block F dim j c hc hd⟩
  have same : elabAt gGadgets [] 8 [("n", j+2)] (.call "gidneyForward" [.var "n"] .idM) =
      elabAt maGadgets [] 8 [("n", j+2)] (.call "gidneyForward" [.var "n"] .idM) := rfl
  change (elabAt gGadgets [] 8 [("n", j+2)]
    (.call "gidneyForward" [.var "n"] .idM)).toBaseCom [] dim [("n", j+2)] 0 = _
  rw [same, gidneyForward_lower dim 0 j]
  rw [forward_command]

#verify_clean gidneyForward_parsed

end FormalRV.Audit.Gidney2025.HoareForwardSource
