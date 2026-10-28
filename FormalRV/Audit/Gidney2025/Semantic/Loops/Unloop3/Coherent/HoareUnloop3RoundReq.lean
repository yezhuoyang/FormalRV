import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableMeaning
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareL3PairSpecR
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3HalfReqOf
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3InvValue
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3HalfARow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3RoundCells

/-!
# Coherent gUnloop3Round requires read as numbers

This module reads the coherent `gUnloop3Round` row's parsed `requires` as numbers (`RoundNum`, `round_num`).
The old conjuncts give the round's geometry (`HoareUnloop3RoundCells.geometry_of_pieces`). The new ones give
the prime, the two halves' table laws at every trip (`tabsAt_of_tripTables`), the round's table values (the
first half's inverse terms, the second half's negated forward terms; `roundVal_read`) and the forward records'
base. The prime and generator are the context's tables (`T.At c`); `2 ≤ pAt(i)` and the Fermat clause
`powMod(gpAt(i), pAt(i) - 1, pAt(i)) = 1` are read off the row's own `requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open HoareDlogTables (Tables)
open HoareLoop4LawNumeric (bindValues bind_values)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3HalfLowering (trip)
open HoareUnloop3HalfCells (StepReq withK2 k2_values blockBody)
open HoareUnloop3RoundCells (Geometry geometry_of_pieces railsS resHelpS cbB bandE)

/-- The old conjuncts, transported to the production table. -/
theorem round_old (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds l3Defs F c draftRound.requires) : Geometry v := by
  obtain ⟨h1, hA, -, -, h5, -, hB, h8, h9, -⟩ := hr
  have tr (p : SProp') (hp : ∀ name ∈ SProp'.appsOf p, name ∈ tabNames)
      (h : SProp'.holds l3Defs F c p) : SProp'.holds gDefs F c p :=
    (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed F p hp c).mpr h
  have hAc := tr _ (by
    simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
      HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
      HoareUnloop3HalfCells.slotAS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
      HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE]) hA
  have hBc := tr _ (by
    simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
      HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
      HoareUnloop3HalfCells.slotBS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
      HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE, cbB]) hB
  exact geometry_of_pieces F c v hv (.var "cb") (v "cb")
    (fun k2 ↦ valN_var _ _ _ _ _
      (by rw [k2_values c v hv k2 "cb", HoareUnloop3HalfCells.withK2_ne v k2 "cb" (by decide)]))
    (valN_var _ _ _ _ _ (hv "cb")) v rfl (fun _ _ ↦ rfl)
    (tr _ (by simp [SProp'.appsOf, SExpr.appsOf]) h1) hAc
    (tr _ (by simp [SProp'.appsOf, SExpr.appsOf, railsS]) h5) hBc
    (tr _ (by simp [SProp'.appsOf, SExpr.appsOf, resHelpS]) h8)
    (tr _ (by simp [SProp'.appsOf, SExpr.appsOf, bandE, HoareUnloop3StepCells.widthE,
      HoareUnloop3StepCells.lkE, HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE]) h9)

#verify_clean round_old

/-! ### The round's table values, one window at a time -/

/-- The first half's table base for window `k`. -/
def tAk (w : String → Nat) (k : Nat) : Nat :=
  w "tOff" + 2 * ((w "W3a" - 1 - w "u2") * (2 * w "W3b") + k) * 2 ^ (2 * w "w3")

/-- The second half's table base for window `k`. -/
def tBk (w : String → Nat) (k : Nat) : Nat :=
  w "tOff" + 2 * ((w "W3a" - 1 - w "u2") * (2 * w "W3b") + w "W3b" + k) * 2 ^ (2 * w "w3")

/-- `lookup3aInvVal` at the natural numbers. -/
def l3iN (T : Tables) (w i j k a : Nat) : Nat :=
  ((a % 2 ^ w * 2 ^ (k * w)) % T.pr i *
    (((T.gr i) ^ (T.pr i - 2) % T.pr i) ^ ((a / 2 ^ w) * 2 ^ (j * w)) % T.pr i)) % T.pr i

def pow2wE : SExpr := (SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "w3"))
def jE : SExpr := ((SExpr.var "W3a").sub (.lit 1)).sub (.var "u2")

def tAkE : SExpr :=
  ((SExpr.var "tOff").add (((SExpr.lit 2).mul ((jE.mul ((SExpr.lit 2).mul (.var "W3b"))).add
    (.var "k"))).mul pow2wE)).add pow2wE

def tBkE : SExpr :=
  ((SExpr.var "tOff").add (((SExpr.lit 2).mul (((jE.mul ((SExpr.lit 2).mul (.var "W3b"))).add
    (.var "W3b")).add (.var "k"))).mul pow2wE)).add pow2wE

def lvArgs (te : SExpr) : List SExpr :=
  [(SExpr.lit 2).mul (.var "w3"), (SExpr.var "ell").add (.lit 1), te, .var "addr"]

def l3Args : List SExpr := [.var "w3", .var "i", jE, .var "k", .var "addr"]

/-- The round-values body at one window and one address, as the parse spells it. -/
def roundValBody : SProp' :=
  .and (.cmp .eq (.app "lookupVal" (lvArgs tAkE)) (.app "lookup3aInvVal" l3Args))
    (.cmp .eq (.app "lookupVal" (lvArgs tBkE))
      (((SExpr.app "pAt" [.var "i"]).sub (.app "lookup3aVal" l3Args)).mod
        (.app "pAt" [.var "i"])))

/-- The round-values body as numbers. -/
theorem roundVal_read (G : Nat) (ck : Ctx) (w : String → Nat) (tanf : Nat → Nat)
    (hw : ∀ s, ck.lookupVar s = (w s : ℂ))
    (ht : ∀ n, ck.lookupArr "Tanf" n = (tanf n : ℂ)) (T : Tables) (hT : T.At ck)
    (hp1 : 1 < T.pr (w "i")) (hj : 2 ≤ w "W3a" - 1 - w "u2")
    (h : SProp'.holds l3Defs
      (G + AnfFold.anfFuel (2 * w "w3") (w "ell" + 1) (2 ^ (2 * w "w3")) + 9) ck
      roundValBody) :
    AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1) (tAk w (w "k") + 2 ^ (2 * w "w3"))
        (w "addr") (2 ^ (2 * w "w3")) =
      l3iN T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k") (w "addr") ∧
    AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1) (tBk w (w "k") + 2 ^ (2 * w "w3"))
        (w "addr") (2 ^ (2 * w "w3")) =
      (T.pr (w "i") - HoareLoop3TableAgreement.contribution T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k") (w "addr")) %
        T.pr (w "i") := by
  set K := AnfFold.anfFuel (2 * w "w3") (w "ell" + 1) (2 ^ (2 * w "w3")) with hK
  have vv (f : Nat) (s : String) := valN_var l3Defs f ck s (w s) (hw s)
  have lit (f n : Nat) := evalF_lit_any l3Defs f ck n
  have hp2 (f : Nat) : SExpr.evalF l3Defs f ck pow2wE = ((2 ^ (2 * w "w3") : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (lit f 2) (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2) (vv f "w3"))
  have hjE (f : Nat) : SExpr.evalF l3Defs f ck jE = ((w "W3a" - 1 - w "u2" : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv f "W3a") (lit f 1) (by omega)) (vv f "u2")
      (by omega)
  have htA (f : Nat) : SExpr.evalF l3Defs f ck tAkE =
      ((tAk w (w "k") + 2 ^ (2 * w "w3") : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv f "tOff") (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2) (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (hjE f) (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2) (vv f "W3b"))) (vv f "k"))) (hp2 f)))
      (hp2 f)
  have htB (f : Nat) : SExpr.evalF l3Defs f ck tBkE =
      ((tBk w (w "k") + 2 ^ (2 * w "w3") : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv f "tOff") (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2) (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (hjE f) (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2) (vv f "W3b")))
        (vv f "W3b")) (vv f "k"))) (hp2 f))) (hp2 f)
  have hLV (te : SExpr) (tv : Nat) (hte : ∀ f, SExpr.evalF l3Defs f ck te = (tv : ℂ)) :
      SExpr.evalF l3Defs (G + K + 9) ck (.app "lookupVal" (lvArgs te)) =
        ((AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1) tv (w "addr") (2 ^ (2 * w "w3")) :
          Nat) : ℂ) := by
    rw [show G + K + 9 = (G + K + 8) + 1 by omega,
      FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr l3Defs _ ck "lookupVal" _
        [.lit (2 * w "w3"), .lit (w "ell" + 1), .lit tv, .lit (w "addr")] (by
        simp only [lvArgs, List.map_cons, List.map_nil, evalF_lit_any, hte, vv _ "addr"]
        rw [evalF_mul_nat _ _ _ _ _ _ _ (lit _ 2) (vv _ "w3"),
          evalF_add_nat _ _ _ _ _ _ _ (vv _ "ell") (lit _ 1)]),
      show (G + K + 8) + 1 = (G + 7) + AnfFold.anfFuel (2 * w "w3") (w "ell" + 1)
        (2 ^ (2 * w "w3")) + 2 by omega]
    exact lookupVal_l3 tanf _ _ _ _ _ ck ht
  have hInv : SExpr.evalF l3Defs (G + K + 9) ck (.app "lookup3aInvVal" l3Args) =
      ((l3iN T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k") (w "addr") : Nat) : ℂ) := by
    rw [show G + K + 9 = (G + K + 3) + 6 by omega]
    exact lookup3aInv_app_value _ ck _ _ _ _ _ _ _ _ _ _ (vv _ "w3") (vv _ "i") (hjE _)
      (vv _ "k") (vv _ "addr") T hT hp1
  have hp (f : Nat) : SExpr.evalF l3Defs (f + 2) ck (.app "pAt" [.var "i"]) =
      ((T.pr (w "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames])]
    exact pAt_app_value f ck (.var "i") (w "i") (valN_var _ _ _ _ _ (hw "i")) T.pr hT.1
  have hL3 : SExpr.evalF l3Defs (G + K + 9) ck (.app "lookup3aVal" l3Args) =
      ((HoareLoop3TableAgreement.contribution T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k") (w "addr") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames, l3Args, jE]),
      show G + K + 9 = (G + K + 5) + 4 by omega]
    have e (s : String) : SExpr.evalF gDefs (G + K + 5 + 3) ck (.var s) = (w s : ℂ) :=
      valN_var _ _ _ _ _ (hw s)
    have hjg : SExpr.evalF gDefs (G + K + 5 + 3) ck jE = ((w "W3a" - 1 - w "u2" : Nat) : ℂ) :=
      valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (e "W3a") (evalF_lit_any _ _ _ 1) (by omega))
        (e "u2") (by omega)
    exact HoareLoop3Values.lookup3a_app_value _ ck _ _ _ _ _ _ _ _ _ _ (e "w3") (e "i") hjg
      (e "k") (e "addr") T hT hp1
  have hpr := hp1
  have hlt : HoareLoop3TableAgreement.contribution T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k") (w "addr") ≤ T.pr (w "i") :=
    (Nat.mod_lt _ (by omega)).le
  obtain ⟨hA, hB⟩ := h
  refine ⟨eq_of_holds _ _ _ _ _ _ _ (hLV _ _ htA) hInv hA,
    eq_of_holds _ _ _ _ _ _ _ (hLV _ _ htB) ?_ hB⟩
  exact valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (by
      rw [show G + K + 9 = (G + K + 7) + 2 by omega]; exact hp _)
    hL3 hlt)
    (by rw [show G + K + 9 = (G + K + 7) + 2 by omega]; exact hp _) (by omega)

#verify_clean roundVal_read

/-! ### The whole `requires`, as numbers -/

/-- The per-trip table conjunct, read as the two halves' numeric table laws. -/
theorem tabsAt_of_tripTables (F : Nat) (ck : Ctx) (w : String → Nat) (tanf tb : Nat → Nat)
    (hw : ∀ s, ck.lookupVar s = (w s : ℂ))
    (ht : ∀ n, ck.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, ck.lookupArr "Tbar" n = (tb n : ℂ)) (k2 : Nat) (hk2v : w "k2" = k2)
    (hk2 : k2 < w "W3b") (hj : 2 ≤ w "W3a" - 1 - w "u2")
    (h : SProp'.holds gDefs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w) ck tripTables) :
    w "modulus" ≤ 2 ^ w "ell" ∧ TabsAt w tanf tb k2 := by
  obtain ⟨hm, htA, hvA, -, htB, hvB⟩ := h
  have hmod : w "modulus" ≤ 2 ^ w "ell" :=
    le_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "modulus"))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hw "ell"))) hm
  have tab (high : Bool) (hh : SProp'.holds gDefs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w) ck
      (tabAddr (if high then tripTEB else tripTEA))) :
      TabNum w tanf (HoareUnloop3HalfLowering.trip w high k2 "tOff") :=
    (tabAddr_iff F ck w tanf hw ht hmod _ _ (fun f a ↦ by
      exact tripTE_value high f _ w k2 (fun s hs ↦ by
        have := bind_values ck w hw "addr" a s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [bindValues] using this)
        hk2v hk2 hj)).mp hh
  have vent (high : Bool) (hh : SProp'.holds gDefs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w) ck
      (ventLaw (if high then tripTEB else tripTEA))) :
      VentNum w tanf tb (HoareUnloop3HalfLowering.trip w high k2 "tOff") := by
    have hf : FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w = (F + AnfFold.anfFuel (2 * w "w3") (w "ell" + 1)
        (2 ^ (2 * w "w3")) + 2) + 1 := by unfold FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
    rw [hf] at hh
    exact (ventLaw_iff _ ck w tanf tb hw ht hb _ _ (fun f k b lo hi ↦ by
      exact tripTE_value high f _ w k2 (fun s hs ↦ by
        have := bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values ck w hw "cube" k)
          "b" b) "mL" lo) "mH" hi s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [bindValues] using this)
        hk2v hk2 hj)).mp hh
  exact ⟨hmod, tab false htA, vent false hvA, tab true htB, vent true hvB⟩

theorem tabsAt_unk2 (v : String → Nat) (tanf tb : Nat → Nat) (k2 : Nat)
    (h : TabsAt (withK2 v k2) tanf tb k2) : TabsAt v tanf tb k2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- The round's `requires`, as numbers. -/
structure RoundNum (T : Tables) (v : String → Nat) (tanf tb : Nat → Nat) : Prop where
  geo : Geometry v
  mod_p : v "modulus" = T.pr (v "i")
  p_le : T.pr (v "i") ≤ 2 ^ v "ell"
  p_two : 2 ≤ T.pr (v "i")
  ferm : T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") = 1
  ell_le : v "ell" ≤ v "W3b" * v "w3"
  mod_le : v "modulus" ≤ 2 ^ v "ell"
  tabs : ∀ k2 < v "W3b", TabsAt v tanf tb k2
  valA : ∀ k < v "W3b", ∀ addr < 2 ^ (2 * v "w3"),
    AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (tAk v k + 2 ^ (2 * v "w3")) addr
      (2 ^ (2 * v "w3")) = l3iN T (v "w3") (v "i") (v "W3a" - 1 - v "u2") k addr
  valB : ∀ k < v "W3b", ∀ addr < 2 ^ (2 * v "w3"),
    AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (tBk v k + 2 ^ (2 * v "w3")) addr
      (2 ^ (2 * v "w3")) =
      (T.pr (v "i") - HoareLoop3TableAgreement.contribution T (v "w3") (v "i") (v "W3a" - 1 - v "u2") k addr) % T.pr (v "i")

/-- The round row's evaluation fuel (the halves' rows run at it). -/
def roundFuel (F : Nat) (v : String → Nat) : Nat := FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel (F + 2 * v "W3b" + 9) v

theorem round_num (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At c)
    (hr : SProp'.holds l3Defs (roundFuel F v) c draftRound.requires) : RoundNum T v tanf tb := by
  have geo := round_old _ c v hv hr
  have hj : 2 ≤ v "W3a" - 1 - v "u2" := by
    have := (geo.reqA 0 geo.pos).j2
    simpa [HoareUnloop3HalfLowering.trip_j] using this
  obtain ⟨-, -, -, -, -, -, -, -, -, e1, e2, e3, e4, e5, erv, eht, -⟩ := hr
  set fl := roundFuel F v with hfl
  have hfl2 : fl = (fl - 2) + 2 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hfl3 : fl = (fl - 3) + 3 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have vv (s : String) := valN_var l3Defs fl c s (v s) (hv s)
  have hpv : SExpr.evalF l3Defs fl c (.app "pAt" [.var "i"]) = ((T.pr (v "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl2]
    exact pAt_app_value _ c (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i")) T.pr hT.1
  have hp2 : 2 ≤ T.pr (v "i") := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) hpv e4
  have hferm : T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") = 1 := by
    have hpw : SExpr.evalF l3Defs fl c (.app "powMod" [.app "gpAt" [.var "i"],
        .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) =
        ((T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") : Nat) : ℂ) := by
      rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl3]
      have vi : SExpr.evalF gDefs (fl - 3 + 1) c (.var "i") = (v "i" : ℂ) :=
        valN_var _ _ _ _ _ (hv "i")
      have vp := pAt_app_value (fl - 3) c (.var "i") (v "i") vi T.pr hT.1
      exact powMod_app_value (fl - 3 + 2) c _ _ _ (T.gr (v "i")) (T.pr (v "i") - 1)
        (T.pr (v "i")) (gpAt_app_value (fl - 3) c (.var "i") (v "i") vi T.gr hT.2.1)
        (valN_sub _ _ _ _ _ _ 1 vp (evalF_lit_any _ _ _ _) (by omega)) vp (by omega)
    exact eq_of_holds _ _ _ _ _ _ _ hpw (evalF_lit_any _ _ _ 1) e5
  have hmodp := eq_of_holds _ _ _ _ _ _ _ (vv "modulus") hpv e1
  have hple := le_of_holds _ _ _ _ _ _ _ hpv
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "ell")) e2
  have hell := le_of_holds _ _ _ _ _ _ _ (vv "ell")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (vv "w3")) e3
  have vW := vv "W3b"
  change SProp'.holds l3Defs fl c (.allLt "k" (.var "W3b") (.allLt "addr" pow2wE roundValBody))
    at erv
  change SProp'.holds l3Defs fl c (.allLt "k2" (.var "W3b") tripTables) at eht
  rw [allLt_iff_de _ _ _ _ _ _ _ vW] at erv eht
  have hmod : v "modulus" ≤ 2 ^ v "ell" := by omega
  have vals (k : Nat) (hk : k < v "W3b") (addr : Nat) (ha : addr < 2 ^ (2 * v "w3")) :=
    by
    have hk1 := bind_values c v hv "k" k
    have hp2 : SExpr.evalF l3Defs fl (c.withVar "k" (k : ℂ)) pow2wE =
        ((2 ^ (2 * v "w3") : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
        (valN_var _ _ _ _ _ (by simpa [bindValues] using hk1 "w3")))
    have h1 := erv k hk
    rw [allLt_iff_de _ _ _ _ _ _ _ hp2] at h1
    have h2 := h1 addr ha
    have hk2 := bind_values _ _ hk1 "addr" addr
    have hf : fl = (F + 2 * v "W3b" + 3) +
        AnfFold.anfFuel (2 * bindValues (bindValues v "k" k) "addr" addr "w3")
          (bindValues (bindValues v "k" k) "addr" addr "ell" + 1)
          (2 ^ (2 * bindValues (bindValues v "k" k) "addr" addr "w3")) + 9 := by
      simp only [hfl, roundFuel, FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel, bindValues]; simp; omega
    rw [hf] at h2
    have r := roundVal_read _ _ (bindValues (bindValues v "k" k) "addr" addr) tanf hk2
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using ht n) T hT
      (by simp only [bindValues]; simp; omega)
      (by simpa [bindValues] using hj) h2
    simp only [tAk, tBk, bindValues] at r
    simpa using r
  refine ⟨geo, hmodp, hple, hp2, hferm, hell, hmod, fun k2 hk2 ↦ ?_,
 fun k hk addr ha ↦ ?_,
    fun k hk addr ha ↦ ?_⟩
  · have hvk := k2_values c v hv k2
    have h := (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl
      _ tripTables_calls _).mpr (eht k2 hk2)
    have hf : fl = FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel (F + 2 * v "W3b" + 9) (withK2 v k2) := rfl
    rw [hf] at h
    exact tabsAt_unk2 v tanf tb k2 (tabsAt_of_tripTables _ _ (withK2 v k2) tanf tb hvk
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using ht n)
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using hb n) k2 (by simp [withK2])
      (by simpa [withK2] using hk2) (by simpa [withK2] using hj) h).2
  · simpa [tAk] using (vals k hk addr ha).1
  · simpa [tBk] using (vals k hk addr ha).2

#verify_clean tabsAt_of_tripTables
#verify_clean round_num

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
