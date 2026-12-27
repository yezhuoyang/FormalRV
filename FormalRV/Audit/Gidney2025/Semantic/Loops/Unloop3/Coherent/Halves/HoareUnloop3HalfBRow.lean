import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3HalfARow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3HalfBTrips

/-!
# Coherent gUnloop3HalfB source row

This module proves the coherent `gUnloop3HalfB` source row (saved bits `∀ ms`) at the lowered half from the
parsed `gUnloop3Step` row at every trip (`source_row_closed`, no premise). The families are read at the
`l3Defs` `define` table: `u3Acc` and `u3Wrap` by the recursion of `u3Acc` (`u3AccB_value`, `u3Wrap_value`),
and `lookupVal`, `modAddBackVal` and `bit` transported from the production table. `hb_sign_value` shows that
the parsed sign at a member is the product of the trips' row phases, and `hb_blockAt`, `hb_block` and
`hb_source_row` are the row at one saved word and amplitude table, over its parsed binders, and at the lowered
half.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open HoareUnloop3StepCells (bandWidth widthE lkE ellE relE addrBand carryBand flagBand rail0Band rail1Band)
open HoareUnloop3StepLowering (flag)
open HoareUnloop3HalfLowering (trip)
open HoareUnloop3HalfCells (jS kS)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLookupWriters (clearBand)
open scoped BigOperators ComplexOrder

/-! ### `u3Acc` and `u3Wrap` from a general start, by the recursion -/

/-- HalfB's table base. -/
def tBv (v : String → Nat) : Nat :=
  v "tOff" + 2 * ((v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b") * 2 ^ (2 * v "w3")

theorem tB_trip (v : String → Nat) (n : Nat) (hn : n < v "W3b") :
    tBv v + 2 * (v "W3b" - 1 - n) * 2 ^ (2 * v "w3") = trip v true n "tOff" := by
  rw [trip_tOff_true]
  unfold tBv
  have e : (v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" + v "W3b" - 1 - n =
      (v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" + (v "W3b" - 1 - n) := by omega
  rw [e]; ring

/-- The body context of one `u3Acc` call with its nine argument values. -/
def accVals (v : String → Nat) (n a0 x r : Nat) : List ℂ :=
  [(n : ℂ), (v "w3" : ℂ), (v "ell" : ℂ), (v "modulus" : ℂ), (v "W3b" : ℂ), (tBv v : ℂ),
    (a0 : ℂ), (x : ℂ), (r : ℂ)]

section accB
variable (v : String → Nat) (tanf : Nat → Nat) (a0 x r F : Nat)

/-- Fuel of `u3Acc(n, …)`'s body. -/
def accFuel (n : Nat) : Nat :=
  F + 2 * n + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3

/-- The lookup call at trip `n`, in any context reading the `u3Acc` body values. -/
theorem lk_body_value (n : Nat) (hn : n < v "W3b") (c' : Ctx)
    (vw : ∀ f, SExpr.evalF l3Defs f c' (.var "wW") = (v "w3" : ℂ))
    (vl : ∀ f, SExpr.evalF l3Defs f c' (.var "lW") = (v "ell" : ℂ))
    (vW : ∀ f, SExpr.evalF l3Defs f c' (.var "WB") = (v "W3b" : ℂ))
    (vt : ∀ f, SExpr.evalF l3Defs f c' (.var "tB") = (tBv v : ℂ))
    (vx : ∀ f, SExpr.evalF l3Defs f c' (.var "x") = (x : ℂ))
    (vr : ∀ f, SExpr.evalF l3Defs f c' (.var "r") = (r : ℂ))
    (vn1 : ∀ f, SExpr.evalF l3Defs f c' ((SExpr.var "n").sub (.lit 1)) = (n : ℂ))
    (harr : ∀ j, c'.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ)) (G : Nat) :
    SExpr.evalF l3Defs (G + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3)
      c' (.app "lookupVal" lkArgs) = ((lkB v tanf n x r : Nat) : ℂ) := by
  have hkk (f : Nat) : SExpr.evalF l3Defs f c' kkE = ((v "W3b" - 1 - n : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vW f) (evalF_lit_any _ _ _ 1) (by omega))
      (vn1 f) (by omega)
  have hpw (f : Nat) : SExpr.evalF l3Defs f c' ((SExpr.lit 2).pow (.var "wW")) =
      ((2 ^ v "w3" : Nat) : ℂ) := valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw f)
  have hT (f : Nat) : SExpr.evalF l3Defs f c' ((SExpr.var "tB").add (((SExpr.lit 2).mul kkE).mul
      ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW"))))) =
      ((trip v true n "tOff" : Nat) : ℂ) := by
    rw [← tB_trip v n hn]
    exact evalF_add_nat _ _ _ _ _ _ _ (vt f) (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (hkk f))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
        (vw f))))
  have hA (f : Nat) : SExpr.evalF l3Defs f c' ((((SExpr.var "r").shr (kkE.mul (.var "wW"))).mod
      ((SExpr.lit 2).pow (.var "wW"))).add (((SExpr.lit 2).pow (.var "wW")).mul (.var "x"))) =
      ((winR v n r + 2 ^ v "w3" * x : Nat) : ℂ) := by
    unfold winR
    exact evalF_add_nat _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ (vr f)
      (evalF_mul_nat _ _ _ _ _ _ _ (hkk f) (vw f))) (hpw f) (Nat.two_pow_pos _))
      (evalF_mul_nat _ _ _ _ _ _ _ (hpw f) (vx f))
  have hargsL (f : Nat) : lkArgs.map (SExpr.evalF l3Defs f c') =
      [SExpr.lit (2 * v "w3"), .lit (v "ell" + 1), .lit (trip v true n "tOff"),
        .lit (winR v n r + 2 ^ v "w3" * x)].map (SExpr.evalF l3Defs f c') := by
    simp only [lkArgs, List.map_cons, List.map_nil, evalF_lit_any, hT, hA]
    rw [evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw f),
      evalF_add_nat _ _ _ _ _ _ _ (vl f) (evalF_lit_any _ _ _ 1)]
  rw [show G + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3 =
      (G + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2) + 1 by omega,
    FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr l3Defs _ c' "lookupVal" _ _
      (hargsL _),
    show (G + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2) + 1 =
      (G + 1) + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2 by omega]
  exact lookupVal_l3 tanf _ _ _ _ _ c' harr

/-- `u3Acc(n, …, a0, x, r)` at the `l3Defs` table is HalfB's accumulator after `n` trips. -/
theorem u3AccB_value (hl : 1 ≤ v "ell") : ∀ n, n ≤ v "W3b" → ∀ (c : Ctx) (args : List SExpr),
    (∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ)) →
    args.map (SExpr.evalF l3Defs (accFuel v F n) c) = accVals v n a0 x r →
    SExpr.evalF l3Defs (accFuel v F n + 1) c (.app "u3Acc" args) = (accNB v tanf a0 x r n : ℂ)
  | 0, _, c, args, _, hargs => by
    rw [evalF_app_any l3Defs _ c "u3Acc" "u3Acc" args _ u3Acc_body, hargs]
    rw [evalF_iteCmp_any]
    simp [SExpr.evalF, Ctx.lookupVar, cmpHolds, accNB, accVals]
  | n + 1, hn, c, args, harr, hargs => by
    have hk : n < v "W3b" := by omega
    rw [evalF_app_any l3Defs _ c "u3Acc" "u3Acc" args _ u3Acc_body, hargs]
    set c' := u3Ctx c (accVals v (n + 1) a0 x r) with hc'
    change SExpr.evalF l3Defs (accFuel v F (n + 1)) c' _ = _
    have hvar (s : String) (val : Nat) (hs : c'.lookupVar s = (val : ℂ)) (fl : Nat) :
        SExpr.evalF l3Defs fl c' (.var s) = (val : ℂ) := valN_var _ _ _ _ _ hs
    have vn := hvar "n" (n + 1) (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have vw := hvar "wW" (v "w3") (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have vl := hvar "lW" (v "ell") (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have vm := hvar "md" (v "modulus") (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have vW := hvar "WB" (v "W3b") (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have vt := hvar "tB" (tBv v) (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have va := hvar "a0" a0 (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have vx := hvar "x" x (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have vr := hvar "r" r (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
    have harr' : ∀ j, c'.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ) := harr
    rw [evalF_iteCmp_any, vn, evalF_lit_any,
      ite_eq_right (by simp [cmpHolds]; exact_mod_cast Nat.succ_ne_zero n)]
    have hsub1 (f : Nat) : SExpr.evalF l3Defs f c' ((SExpr.var "n").sub (.lit 1)) = (n : ℂ) := by
      have := valN_sub l3Defs f c' _ _ _ _ (vn f) (evalF_lit_any _ _ _ 1) (by omega)
      simpa using! this
    have hL := lk_body_value v tanf x r n hk c' vw vl vW vt vx vr hsub1 harr'
      (F + 2 * n + 1)
    have hR : SExpr.evalF l3Defs (accFuel v F n + 1) c' (.app "u3Acc" recArgs) =
        (accNB v tanf a0 x r n : ℂ) := by
      apply u3AccB_value hl n (by omega) c' recArgs harr'
      simp only [recArgs, List.map_cons, List.map_nil, hsub1, vw, vl, vm, vW, vt, va, vx, vr,
        accVals]
    have e1 : accFuel v F n + 1 = F + 2 * n + 1 +
        AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3 := by
      unfold accFuel; omega
    rw [e1] at hR
    have hS : SExpr.evalF l3Defs (F + 2 * n + 1 +
        AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3) c' sumE =
        (((accNB v tanf a0 x r n + lkB v tanf n x r) % 2 ^ (v "ell" + 1) : Nat) : ℂ) :=
      valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hR hL)
        (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (evalF_add_nat _ _ _ _ _ _ _ (vl _)
          (evalF_lit_any _ _ _ 1))) (Nat.two_pow_pos _)
    rw [show accFuel v F (n + 1) = (F + 2 * n + 1 +
        AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3) + 1 by
        unfold accFuel; omega,
      FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr l3Defs _ c' "modAddBackVal" _
        [.lit (v "ell" - 1 + 1), .lit (v "modulus"),
          .lit ((accNB v tanf a0 x r n + lkB v tanf n x r) % 2 ^ (v "ell" + 1))] (by
        simp only [List.map_cons, List.map_nil, evalF_lit_any, vl, vm, hS]
        rw [show v "ell" - 1 + 1 = v "ell" by omega]),
      show (F + 2 * n + 1 + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3) +
        1 = (F + 2 * n + 1 + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
          (2 ^ (2 * v "w3")) + 2) + 2 by omega, modAddBack_l3, accNB,
      result_eq_mab _ _ _ hl]

end accB

/-! ### `u3Wrap` and the phase -/

def wrapBody : SExpr :=
  .app "bit" [((SExpr.app "u3Acc" [.var "n", .var "wW", .var "lW", .var "md", .var "WB",
      .var "tB", .var "a0", .var "x", .var "r"]).add
    (.app "lookupVal" [(SExpr.lit 2).mul (.var "wW"), (SExpr.var "lW").add (.lit 1),
      (SExpr.var "tB").add (((SExpr.lit 2).mul (((SExpr.var "WB").sub (.lit 1)).sub (.var "n"))).mul
        ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))),
      (((SExpr.var "r").shr ((((SExpr.var "WB").sub (.lit 1)).sub (.var "n")).mul
        (.var "wW"))).mod ((SExpr.lit 2).pow (.var "wW"))).add
        (((SExpr.lit 2).pow (.var "wW")).mul (.var "x"))])).mod
    ((SExpr.lit 2).pow ((SExpr.var "lW").add (.lit 1))), .var "lW"]

theorem u3Wrap_body :
    (l3Defs.find? (fun p => p.1 == "u3Wrap")) = some ("u3Wrap",
      { params := ["n", "wW", "lW", "md", "WB", "tB", "a0", "x", "r"], body := wrapBody }) := rfl

/-- The lookup call of `u3Wrap(n, …)`'s body. -/
theorem lk_wrap_value (v : String → Nat) (tanf : Nat → Nat) (x r n : Nat) (hn : n < v "W3b")
    (c' : Ctx)
    (vn : ∀ f, SExpr.evalF l3Defs f c' (.var "n") = (n : ℂ))
    (vw : ∀ f, SExpr.evalF l3Defs f c' (.var "wW") = (v "w3" : ℂ))
    (vl : ∀ f, SExpr.evalF l3Defs f c' (.var "lW") = (v "ell" : ℂ))
    (vW : ∀ f, SExpr.evalF l3Defs f c' (.var "WB") = (v "W3b" : ℂ))
    (vt : ∀ f, SExpr.evalF l3Defs f c' (.var "tB") = (tBv v : ℂ))
    (vx : ∀ f, SExpr.evalF l3Defs f c' (.var "x") = (x : ℂ))
    (vr : ∀ f, SExpr.evalF l3Defs f c' (.var "r") = (r : ℂ))
    (harr : ∀ j, c'.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ)) (G : Nat) :
    SExpr.evalF l3Defs (G + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3)
      c' (.app "lookupVal" [(SExpr.lit 2).mul (.var "wW"), (SExpr.var "lW").add (.lit 1),
        (SExpr.var "tB").add (((SExpr.lit 2).mul (((SExpr.var "WB").sub (.lit 1)).sub
          (.var "n"))).mul ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))),
        (((SExpr.var "r").shr ((((SExpr.var "WB").sub (.lit 1)).sub (.var "n")).mul
          (.var "wW"))).mod ((SExpr.lit 2).pow (.var "wW"))).add
          (((SExpr.lit 2).pow (.var "wW")).mul (.var "x"))]) =
      ((lkB v tanf n x r : Nat) : ℂ) := by
  have hkk (f : Nat) : SExpr.evalF l3Defs f c' (((SExpr.var "WB").sub (.lit 1)).sub (.var "n")) =
      ((v "W3b" - 1 - n : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vW f) (evalF_lit_any _ _ _ 1) (by omega))
      (vn f) (by omega)
  have hpw (f : Nat) : SExpr.evalF l3Defs f c' ((SExpr.lit 2).pow (.var "wW")) =
      ((2 ^ v "w3" : Nat) : ℂ) := valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw f)
  have hT (f : Nat) : SExpr.evalF l3Defs f c' ((SExpr.var "tB").add (((SExpr.lit 2).mul
      (((SExpr.var "WB").sub (.lit 1)).sub (.var "n"))).mul
      ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW"))))) =
      ((trip v true n "tOff" : Nat) : ℂ) := by
    rw [← tB_trip v n hn]
    exact evalF_add_nat _ _ _ _ _ _ _ (vt f) (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (hkk f))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
        (vw f))))
  have hA (f : Nat) : SExpr.evalF l3Defs f c' ((((SExpr.var "r").shr
      ((((SExpr.var "WB").sub (.lit 1)).sub (.var "n")).mul (.var "wW"))).mod
      ((SExpr.lit 2).pow (.var "wW"))).add (((SExpr.lit 2).pow (.var "wW")).mul (.var "x"))) =
      ((winR v n r + 2 ^ v "w3" * x : Nat) : ℂ) := by
    unfold winR
    exact evalF_add_nat _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ (vr f)
      (evalF_mul_nat _ _ _ _ _ _ _ (hkk f) (vw f))) (hpw f) (Nat.two_pow_pos _))
      (evalF_mul_nat _ _ _ _ _ _ _ (hpw f) (vx f))
  rw [show G + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3 =
      (G + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2) + 1 by omega,
    FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr l3Defs _ c' "lookupVal" _
      [SExpr.lit (2 * v "w3"), .lit (v "ell" + 1), .lit (trip v true n "tOff"),
        .lit (winR v n r + 2 ^ v "w3" * x)] (by
      simp only [List.map_cons, List.map_nil, evalF_lit_any, hT, hA]
      rw [evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw _),
        evalF_add_nat _ _ _ _ _ _ _ (vl _) (evalF_lit_any _ _ _ 1)]),
    show (G + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2) + 1 =
      (G + 1) + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2 by omega]
  exact lookupVal_l3 tanf _ _ _ _ _ c' harr

/-- `u3Wrap(n, …, a0, x, r)` at the `l3Defs` table is trip `n`'s wrap bit. -/
theorem u3Wrap_value (v : String → Nat) (tanf : Nat → Nat) (a0 x r F : Nat) (hl : 1 ≤ v "ell")
    (n : Nat) (hn : n < v "W3b") (c : Ctx) (args : List SExpr)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ))
    (hargs : args.map (SExpr.evalF l3Defs (accFuel v F n + 2) c) = accVals v n a0 x r) :
    SExpr.evalF l3Defs (accFuel v F n + 3) c (.app "u3Wrap" args) =
      ((bitN ((accNB v tanf a0 x r n + lkB v tanf n x r) % 2 ^ (v "ell" + 1)) (v "ell") :
        Nat) : ℂ) := by
  rw [evalF_app_any l3Defs _ c "u3Wrap" "u3Wrap" args _ u3Wrap_body, hargs]
  set c' := u3Ctx c (accVals v n a0 x r) with hc'
  change SExpr.evalF l3Defs (accFuel v F n + 2) c' wrapBody = _
  have hvar (s : String) (val : Nat) (hs : c'.lookupVar s = (val : ℂ)) (fl : Nat) :
      SExpr.evalF l3Defs fl c' (.var s) = (val : ℂ) := valN_var _ _ _ _ _ hs
  have vn := hvar "n" n (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have vw := hvar "wW" (v "w3") (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have vl := hvar "lW" (v "ell") (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have vm := hvar "md" (v "modulus") (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have vW := hvar "WB" (v "W3b") (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have vt := hvar "tB" (tBv v) (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have va := hvar "a0" a0 (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have vx := hvar "x" x (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have vr := hvar "r" r (by simp [hc', u3Ctx, accVals, Ctx.lookupVar])
  have harr' : ∀ j, c'.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ) := harr
  have hR : SExpr.evalF l3Defs (accFuel v F n + 1) c' (.app "u3Acc" [.var "n", .var "wW",
      .var "lW", .var "md", .var "WB", .var "tB", .var "a0", .var "x", .var "r"]) =
      (accNB v tanf a0 x r n : ℂ) := by
    apply u3AccB_value v tanf a0 x r F hl n (by omega) c' _ harr'
    simp only [List.map_cons, List.map_nil, vn, vw, vl, vm, vW, vt, va, vx, vr, accVals]
  have hL := lk_wrap_value v tanf x r n hn c' vn vw vl vW vt vx vr harr' (F + 2 * n + 1)
  have e1 : accFuel v F n + 1 = F + 2 * n + 1 +
      AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3 := by
    unfold accFuel; omega
  rw [e1] at hR
  have hS := valN_mod l3Defs _ c' _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hR hL)
    (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (evalF_add_nat _ _ _ _ _ _ _ (vl _)
      (evalF_lit_any _ _ _ 1))) (Nat.two_pow_pos (v "ell" + 1))
  rw [show accFuel v F n + 2 = (F + 2 * n + 1 +
      AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3) + 1 by
      unfold accFuel; omega]
  exact bit_value_gen l3Defs bit_l3 _ c' _ _ _ _ hS (vl _)

/-! ### The sign as the product of the trip phases -/

theorem pow_fold_phi (v : String → Nat) (tanf : Nat → Nat) (ms a0 x r : Nat) : ∀ n,
    (-1 : ℂ) ^ ((List.range n).foldl (fun acc k ↦ acc + bitN ms (v "W3b" - 1 - k) *
      bitN ((accNB v tanf a0 x r k + lkB v tanf k x r) % 2 ^ (v "ell" + 1)) (v "ell")) 0) =
      phiK v tanf ms a0 x r n
  | 0 => by simp [phiK]
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_add,
      pow_fold_phi v tanf ms a0 x r n, phiK]
    rfl

/-! ### The half's parsed families as finite superpositions -/

/-- The half's members `(z, x, r, a)`. -/
def hbIdxS (v : String → Nat) : Finset (Nat × Nat × Nat × Nat) :=
  Finset.range (2 ^ v "dim") ×ˢ (Finset.range (2 ^ v "w3") ×ˢ
    (Finset.range (2 ^ (v "W3b" * v "w3")) ×ˢ Finset.range (v "modulus")))

def hbEnc (v : String → Nat) (p : Nat × Nat × Nat × Nat) : Nat :=
  p.1 + 2 ^ v "dim" * (p.2.1 + 2 ^ v "w3" * (p.2.2.1 + 2 ^ (v "W3b" * v "w3") * p.2.2.2))

def hbmCtx (c : Ctx) (p : Nat × Nat × Nat × Nat) : Ctx :=
  (((c.withVar "z" (p.1 : ℂ)).withVar "x" (p.2.1 : ℂ)).withVar "r" (p.2.2.1 : ℂ)).withVar "a"
    (p.2.2.2 : ℂ)

def hbmVals (v : String → Nat) (p : Nat × Nat × Nat × Nat) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update v "z" p.1) "x" p.2.1) "r" p.2.2.1) "a" p.2.2.2

theorem hbm_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Nat × Nat × Nat × Nat) : ∀ s, (hbmCtx c p).lookupVar s = (hbmVals v p s : ℂ) :=
  bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values c v hv _ _) _ _) _ _) _ _

theorem hb_vector (fl : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (body : Ket) (g : Nat × Nat × Nat × Nat → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ)
    (hbody : ∀ p ∈ hbIdxS v, Ket.toVec l3Defs fl (hbmCtx c p) (v "dim")
      (.smul (.amp "α" hbIdx) body) = g p) :
    Ket.toVec l3Defs fl c (v "dim") (hbFam body) = ∑ p ∈ hbIdxS v, g p := by
  have h1 (z : Nat) := bind_values c v hv "z" z
  have h2 (z x : Nat) := bind_values _ _ (h1 z) "x" x
  have h3 (z x r : Nat) := bind_values _ _ (h2 z x) "r" r
  unfold hbFam
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
    (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [hbIdxS, Finset.sum_product]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
    (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h1 z "w3")))]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h2 z x "W3b"))
      (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h2 z x "w3"))))]
  refine Finset.sum_congr rfl (fun r _ ↦ ?_)
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h3 z x r "modulus"))]
  refine Finset.sum_congr rfl (fun a ha ↦ ?_)
  exact hbody (z, x, r, a) (by simp_all [hbIdxS])

theorem hb_amp (fl : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Nat × Nat × Nat × Nat) :
    SExpr.evalF l3Defs fl (hbmCtx c p) (.amp "α" hbIdx) = c.lookupAmp "α" (hbEnc v p) := by
  have hw := hbm_values c v hv p
  have vv (s : String) := valN_var l3Defs fl _ s _ (hw s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl (hbmCtx c p) n
  have hi : SExpr.evalF l3Defs fl (hbmCtx c p) hbIdx = ((hbmVals v p "z" + 2 ^ hbmVals v p "dim" *
      (hbmVals v p "x" + 2 ^ hbmVals v p "w3" * (hbmVals v p "r" +
        2 ^ (hbmVals v p "W3b" * hbmVals v p "w3") * hbmVals v p "a")) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv "z") (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "dim")) (evalF_add_nat _ _ _ _ _ _ _ (vv "x")
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w3"))
          (evalF_add_nat _ _ _ _ _ _ _ (vv "r") (evalF_mul_nat _ _ _ _ _ _ _
            (valN_pow _ _ _ _ _ 2 _ (lit 2) (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (vv "w3")))
            (vv "a"))))))
  rw [evalF_amp, hi, toN_natCast]
  simp [hbEnc, hbmVals, Symbolic.Env.update, hbmCtx, lookupAmp_withVar]

section valsB
variable (v : String → Nat) (p : Nat × Nat × Nat × Nat)
theorem hbv_z : hbmVals v p "z" = p.1 := by simp [hbmVals, Symbolic.Env.update]
theorem hbv_x : hbmVals v p "x" = p.2.1 := by simp [hbmVals, Symbolic.Env.update]
theorem hbv_r : hbmVals v p "r" = p.2.2.1 := by simp [hbmVals, Symbolic.Env.update]
theorem hbv_a : hbmVals v p "a" = p.2.2.2 := by simp [hbmVals, Symbolic.Env.update]
theorem hbv_ne (s : String) (h1 : s ≠ "z") (h2 : s ≠ "x") (h3 : s ≠ "r") (h4 : s ≠ "a") :
    hbmVals v p s = v s := by simp [hbmVals, Symbolic.Env.update, h1, h2, h3, h4]
theorem hLabB_hm : hLabB (hbmVals v p) = hLabB v := by
  funext ms z x r a; simp [hLabB, hbmVals, Symbolic.Env.update, slotB0, hEnd, dlogLo, flag, bandWidth]
theorem hInLabB_hm : hInLabB (hbmVals v p) = hInLabB v := by
  funext ms z x r a; simp [hInLabB, hbmVals, Symbolic.Env.update, slotB0, hEnd, dlogLo, flag, bandWidth]
end valsB

theorem saved_wires (fl : Nat) (cc : Ctx) (w : String → Nat)
    (hw : ∀ s, cc.lookupVar s = (w s : ℂ)) (hj : 2 ≤ w "W3a" - 1 - w "u2") :
    savedBandB.wires l3Defs fl cc = strideWires (slotB0 w) 1 (w "W3b") := by
  have vv (s : String) := valN_var l3Defs fl cc s (w s) (hw s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl cc n
  have e3 := valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 3) (by omega))
    (vv "u2") (by omega)
  have e2 := valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) (by omega))
    (vv "u2") (by omega)
  rw [savedBandB, wires_range_q l3Defs fl cc _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (vv "recBase") (evalF_mul_nat _ _ _ _ _ _ _ e3 (vv "W3b")))
    (evalF_add_nat _ _ _ _ _ _ _ (vv "recBase") (evalF_mul_nat _ _ _ _ _ _ _ e2 (vv "W3b")))]
  unfold slotB0
  congr 1
  have e : w "W3a" - 2 - w "u2" = (w "W3a" - 3 - w "u2") + 1 := by omega
  rw [e, Nat.succ_mul]
  omega

theorem hb_in_basis (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLayB v) (p : Nat × Nat × Nat × Nat) :
    basisOf l3Defs fl (hbmCtx c p) hbInW (fun _ ↦ false) =
      hInLabB v (v "ms") p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hw := hbm_values c v hv p
  have hj : 2 ≤ hbmVals v p "W3a" - 1 - hbmVals v p "u2" := by
    rw [hbv_ne v p "W3a" (by decide) (by decide) (by decide) (by decide),
      hbv_ne v p "u2" (by decide) (by decide) (by decide) (by decide)]; exact h.j2
  obtain ⟨b0, -, -, bd, br, ba, bp, b0r, b1r, b2r, bf, bh, -⟩ :=
    ha_bands fl (hbmCtx c p) (hbmVals v p) hw hj
  have bs := saved_wires fl (hbmCtx c p) (hbmVals v p) hw hj
  rw [← hInLabB_hm v p, ← hbv_z v p, ← hbv_x v p, ← hbv_r v p, ← hbv_a v p,
    ← hbv_ne v p "ms" (by decide) (by decide) (by decide) (by decide)]
  simp only [hbInW, basisOf, evalF_var_any, hw, toN_natCast, b0, bd, br, ba, bp, b0r, b1r, b2r,
    bf, bh, bs, hInLabB, clearBand]

theorem hb_out_basis (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLayB v) (p : Nat × Nat × Nat × Nat) (o : Nat)
    (ho : SExpr.evalF l3Defs fl (hbmCtx c p) accBE = (o : ℂ)) :
    basisOf l3Defs fl (hbmCtx c p) hbOutW (fun _ ↦ false) =
      hLabB v (v "ms") p.1 p.2.1 p.2.2.1 o := by
  have hw := hbm_values c v hv p
  have hj : 2 ≤ hbmVals v p "W3a" - 1 - hbmVals v p "u2" := by
    rw [hbv_ne v p "W3a" (by decide) (by decide) (by decide) (by decide),
      hbv_ne v p "u2" (by decide) (by decide) (by decide) (by decide)]; exact h.j2
  obtain ⟨-, bl, bhi, bd, br, ba, bp, b0r, b1r, b2r, bf, -, -⟩ :=
    ha_bands fl (hbmCtx c p) (hbmVals v p) hw hj
  have bs := saved_wires fl (hbmCtx c p) (hbmVals v p) hw hj
  have ez := valN_var l3Defs fl (hbmCtx c p) "z" _ (hw "z")
  have hhe : SExpr.evalF l3Defs fl (hbmCtx c p) halfEndE = ((hEnd (hbmVals v p) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "cb")) (evalF_mul_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (hw "W3b")) (widthE_l3 fl _ _ hw))
  have hz := valN_shr l3Defs fl (hbmCtx c p) (.var "z") halfEndE _ _ ez hhe
  rw [← hLabB_hm v p, ← hbv_z v p, ← hbv_x v p, ← hbv_r v p,
    ← hbv_ne v p "ms" (by decide) (by decide) (by decide) (by decide)]
  simp only [hbOutW, basisOf, evalF_var_any, hw, toN_natCast, bl, bhi, bd, br, ba, bp, b0r, b1r,
    b2r, bf, bs, ho, valN_toN hz, Nat.shiftRight_eq_div_pow, hLabB, clearBand]

/-! ### The half's row -/

theorem hb_in_vector (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLayB v) :
    Ket.toVec l3Defs fl c (v "dim") hbInKet = ∑ p ∈ hbIdxS v, c.lookupAmp "α" (hbEnc v p) •
      f_to_vec (v "dim") (hLabB v (v "ms") p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  apply hb_vector fl c v hv
  intro p _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, hb_amp fl c v hv p,
    hb_in_basis fl c v hv h p, hInLabB_eq v h]

theorem hb_vals_ne (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Nat × Nat × Nat × Nat) (fl : Nat) (s : String)
    (hs : s ≠ "z" ∧ s ≠ "x" ∧ s ≠ "r" ∧ s ≠ "a") :
    SExpr.evalF l3Defs fl (hbmCtx c p) (.var s) = (v s : ℂ) :=
  valN_var _ _ _ _ _ ((hbm_values c v hv p s).trans
    (by rw [hbv_ne v p s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]))

theorem tBE_value (fl : Nat) (cc : Ctx) (v : String → Nat)
    (vv : ∀ s, s ∈ ["tOff", "W3a", "u2", "W3b", "w3"] →
      SExpr.evalF l3Defs fl cc (.var s) = (v s : ℂ)) (hj : 2 ≤ v "W3a" - 1 - v "u2") :
    SExpr.evalF l3Defs fl cc tBE = ((tBv v : Nat) : ℂ) := by
  have hjS : SExpr.evalF l3Defs fl cc jS = ((v "W3a" - 1 - v "u2" : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a" (by simp)) (evalF_lit_any _ _ _ 1)
      (by omega)) (vv "u2" (by simp)) (by omega)
  exact evalF_add_nat _ _ _ _ _ _ _ (vv "tOff" (by simp)) (evalF_mul_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ hjS (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
        (vv "W3b" (by simp)))) (vv "W3b" (by simp))))
    (pow2E_value l3Defs fl _ (v "w3") (vv "w3" (by simp))))

theorem hb_acc_value (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (h : HLayB v)
    (p : Nat × Nat × Nat × Nat) :
    SExpr.evalF l3Defs (roundFuel F v) (hbmCtx c p) accBE =
      (accNB v (arrAt aenv "Tanf") p.2.2.2 p.2.1 p.2.2.1 (v "W3b") : ℂ) := by
  have hh := h.all
  have hf : roundFuel F v = accFuel v (F + 8) (v "W3b") + 1 := by
    unfold roundFuel HoareUnloop3StepCells.rowFuel accFuel; omega
  rw [hf]
  apply u3AccB_value v (arrAt aenv "Tanf") p.2.2.2 p.2.1 p.2.2.1 (F + 8) (by omega) (v "W3b")
    le_rfl (hbmCtx c p) _ (fun j ↦ ht j)
  have vv (s : String) (hs : s ≠ "z" ∧ s ≠ "x" ∧ s ≠ "r" ∧ s ≠ "a") :=
    hb_vals_ne c v hv p (accFuel v (F + 8) (v "W3b")) s hs
  simp only [accBE, List.map_cons, List.map_nil, vv "W3b" (by decide), vv "w3" (by decide),
    vv "ell" (by decide), vv "modulus" (by decide),
    tBE_value _ _ v (fun s hs ↦ vv s (by simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
      <;> decide)) h.j2, accVals]
  rw [valN_var _ _ _ _ _ ((hbm_values c v hv p "a").trans (by rw [hbv_a])),
    valN_var _ _ _ _ _ ((hbm_values c v hv p "x").trans (by rw [hbv_x])),
    valN_var _ _ _ _ _ ((hbm_values c v hv p "r").trans (by rw [hbv_r]))]

/-- The parsed sign at a member is the product of the trips' row phases. -/
theorem hb_sign_value (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (h : HLayB v)
    (p : Nat × Nat × Nat × Nat) :
    SExpr.evalF l3Defs (roundFuel F v) (hbmCtx c p) signBE =
      phiK v (arrAt aenv "Tanf") (v "ms") p.2.2.2 p.2.1 p.2.2.1 (v "W3b") := by
  have hh := h.all
  set tanf := arrAt aenv "Tanf"
  set fl := roundFuel F v with hfl
  have vW := hb_vals_ne c v hv p fl "W3b" (by decide)
  have hsum : SExpr.evalF l3Defs fl (hbmCtx c p) (.sum "k2" (.var "W3b")
      ((SExpr.app "bit" [.var "ms", kS]).mul wrapBE)) =
      (((List.range (v "W3b")).foldl (fun acc k ↦ acc + bitN (v "ms") (v "W3b" - 1 - k) *
        bitN ((accNB v tanf p.2.2.2 p.2.1 p.2.2.1 k + lkB v tanf k p.2.1 p.2.2.1) %
          2 ^ (v "ell" + 1)) (v "ell")) 0 : Nat) : ℂ) := by
    apply valN_sum l3Defs fl _ "k2" _ _ (v "W3b") _ vW
    intro k hk
    set ck := (hbmCtx c p).withVar "k2" (k : ℂ) with hck
    have hvk := bind_values _ _ (hbm_values c v hv p) "k2" k
    have vk (f : Nat) : SExpr.evalF l3Defs f ck (.var "k2") = (k : ℂ) :=
      valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! hvk "k2")
    have vs (f : Nat) (s : String) (hs : s ≠ "z" ∧ s ≠ "x" ∧ s ≠ "r" ∧ s ≠ "a" ∧ s ≠ "k2") :
        SExpr.evalF l3Defs f ck (.var s) = (v s : ℂ) :=
      valN_var _ _ _ _ _ ((hvk s).trans (by
        simp [Symbolic.Env.update, hs.2.2.2.2, hbv_ne v p s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1]))
    have hfb : fl = (fl - 1) + 1 := by unfold roundFuel HoareUnloop3StepCells.rowFuel at hfl; omega
    have hbitm : SExpr.evalF l3Defs fl ck (.app "bit" [.var "ms", kS]) =
        ((bitN (v "ms") (v "W3b" - 1 - k) : Nat) : ℂ) := by
      rw [hfb]
      exact bit_value_gen l3Defs bit_l3 _ ck _ _ _ _ (vs _ "ms" (by decide))
        (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vs _ "W3b" (by decide))
          (evalF_lit_any _ _ _ 1) (by omega)) (vk _) (by omega))
    have hfw : fl = accFuel v (F + 6 + 2 * (v "W3b" - k)) k + 3 := by
      unfold roundFuel HoareUnloop3StepCells.rowFuel accFuel at *; omega
    have hwrap : SExpr.evalF l3Defs fl ck wrapBE =
        ((bitN ((accNB v tanf p.2.2.2 p.2.1 p.2.2.1 k + lkB v tanf k p.2.1 p.2.2.1) %
          2 ^ (v "ell" + 1)) (v "ell") : Nat) : ℂ) := by
      rw [hfw]
      apply u3Wrap_value v tanf p.2.2.2 p.2.1 p.2.2.1 _ (by omega) k hk ck _ (fun j ↦ ht j)
      set g := accFuel v (F + 6 + 2 * (v "W3b" - k)) k + 2
      have vm (s : String) (n : Nat) (hs : Symbolic.Env.update (hbmVals v p) "k2" k s = n) :
          SExpr.evalF l3Defs g ck (.var s) = (n : ℂ) :=
        valN_var _ _ _ _ _ ((hvk s).trans (by rw [hs]))
      simp only [wrapBE, List.map_cons, List.map_nil, vk, vs _ "w3" (by decide),
        vs _ "ell" (by decide), vs _ "modulus" (by decide), vs _ "W3b" (by decide),
        tBE_value g ck v (fun s hs ↦ vs g s (by
          simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide)) h.j2,
        vm "a" p.2.2.2 (by simp [Symbolic.Env.update, hbv_a]), vm "x" p.2.1 (by simp [Symbolic.Env.update, hbv_x]),
        vm "r" p.2.2.1 (by simp [Symbolic.Env.update, hbv_r]), accVals]
    exact evalF_mul_nat _ _ _ _ _ _ _ hbitm hwrap
  rw [signBE, evalF_pow_any, evalF_neg_any, evalF_lit_any, hsum, toI_natCast, zpow_natCast,
    ← pow_fold_phi]
  norm_num

theorem hb_out_vector (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (h : HLayB v) :
    Ket.toVec l3Defs (roundFuel F v) c (v "dim") hbOutKet = ∑ p ∈ hbIdxS v,
      (c.lookupAmp "α" (hbEnc v p) *
        phiK v (arrAt aenv "Tanf") (v "ms") p.2.2.2 p.2.1 p.2.2.1 (v "W3b")) •
        f_to_vec (v "dim") (hLabB v (v "ms") p.1 p.2.1 p.2.2.1
          (accNB v (arrAt aenv "Tanf") p.2.2.2 p.2.1 p.2.2.1 (v "W3b"))) := by
  apply hb_vector _ c v hv
  intro p _
  rw [toVec_smul, toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, hb_amp _ c v hv p,
    hb_sign_value F c v aenv hv ht h p,
    hb_out_basis _ c v hv h p _ (hb_acc_value F c v aenv hv ht h p), smul_smul]

theorem hb_wires_mem (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (body : Ket) (W : Writer)
    (hbody : ∀ cc, Ket.wires l3Defs fl cc body = Writer.wires l3Defs fl cc W) (q : Nat) :
    q ∈ Ket.wires l3Defs fl c (hbFam body) ↔
      ∃ p ∈ hbIdxS v, q ∈ Writer.wires l3Defs fl (hbmCtx c p) W := by
  have h1 (z : Nat) := bind_values c v hv "z" z
  have h2 (z x : Nat) := bind_values _ _ (h1 z) "x" x
  have h3 (z x r : Nat) := bind_values _ _ (h2 z x) "r" r
  have e0 := valN_pow l3Defs fl c (.lit 2) (.var "dim") 2 _ (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hv "dim"))
  have e1 (z : Nat) := valN_pow l3Defs fl (c.withVar "z" (z : ℂ)) (.lit 2)
    (.var "w3") 2 (v "w3") (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h1 z "w3"))
  have e2 (z x : Nat) := valN_pow l3Defs fl ((c.withVar "z" (z : ℂ)).withVar "x"
    (x : ℂ)) (.lit 2) ((SExpr.var "W3b").mul (.var "w3")) 2 (v "W3b" * v "w3")
    (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h2 z x "W3b"))
      (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h2 z x "w3")))
  have e3 (z x r : Nat) := valN_var l3Defs fl (((c.withVar "z" (z : ℂ)).withVar "x"
    (x : ℂ)).withVar "r" (r : ℂ)) "modulus" (v "modulus")
    (by simpa [Symbolic.Env.update] using! h3 z x r "modulus")
  have hcast (n : Nat) : (do let j ← List.range n; pure (j : ℂ) : List ℂ) =
      (List.range n).map (fun j : Nat ↦ (j : ℂ)) := List.flatMap_pure_eq_map _ _
  simp only [hbFam, Ket.wires, hcast, List.flatMap_map, e0, e1, e2, e3, toN_natCast,
    List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, x, hx, r, hr, a, ha, hq⟩
    refine ⟨(z, x, r, a), by simp [hbIdxS, hz, hx, hr, ha], ?_⟩
    rw [← hbody]; exact hq
  · rintro ⟨⟨z, x, r, a⟩, hp, hq⟩
    simp only [hbIdxS, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨z, hp.1, x, hp.2.1, r, hp.2.2.1, a, hp.2.2.2, by rw [hbody]; exact hq⟩

theorem hb_in_rest (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLayB v) (hmod : 0 < v "modulus") :
    restWires (v "dim") (Ket.wires l3Defs fl c hbInKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [hbInKet, hb_wires_mem fl c v hv _ hbInW (fun _ ↦ rfl)]
  refine ⟨(0, 0, 0, 0), by simp [hbIdxS, hmod], ?_⟩
  have hw := hbm_values c v hv (0, 0, 0, 0)
  have hj : 2 ≤ hbmVals v (0, 0, 0, 0) "W3a" - 1 - hbmVals v (0, 0, 0, 0) "u2" := by
    rw [hbv_ne v _ "W3a" (by decide) (by decide) (by decide) (by decide),
      hbv_ne v _ "u2" (by decide) (by decide) (by decide) (by decide)]; exact h.j2
  obtain ⟨b0, -⟩ := ha_bands fl _ _ hw hj
  simp only [hbInW, Writer.wires, List.mem_append]
  iterate 10 left
  rw [b0, FormalRV.QParamSpec.BasisRail.mem_stride1,
    hbv_ne v _ "dim" (by decide) (by decide) (by decide) (by decide)]
  omega

theorem hb_out_rest (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLayB v) (hmod : 0 < v "modulus") :
    restWires (v "dim") (Ket.wires l3Defs fl c hbOutKet) =
      recs (v "cb") (v "W3b" * bandWidth v) := by
  have hh := h.all
  apply HoareUnloop3StepCells.restWires_eq_recs _ _ _ _ (by unfold hEnd slotB0 at hh; omega)
  intro q hq
  rw [hbOutKet, hb_wires_mem fl c v hv _ hbOutW (fun _ ↦ rfl)]
  have hjp (p : Nat × Nat × Nat × Nat) : 2 ≤ hbmVals v p "W3a" - 1 - hbmVals v p "u2" := by
    rw [hbv_ne v _ "W3a" (by decide) (by decide) (by decide) (by decide),
      hbv_ne v _ "u2" (by decide) (by decide) (by decide) (by decide)]; exact h.j2
  have bands (p : Nat × Nat × Nat × Nat) := ha_bands fl _ _ (hbm_values c v hv p) (hjp p)
  have bandsS (p : Nat × Nat × Nat × Nat) := saved_wires fl _ _ (hbm_values c v hv p) (hjp p)
  have hvv (p : Nat × Nat × Nat × Nat) (s : String) (h1 : s ≠ "z") (h2 : s ≠ "x")
      (h3 : s ≠ "r") (h4 : s ≠ "a") := hbv_ne v p s h1 h2 h3 h4
  have ehE (p : Nat × Nat × Nat × Nat) : hEnd (hbmVals v p) = hEnd v := by
    simp [hEnd, hbmVals, Symbolic.Env.update, bandWidth]
  have edl (p : Nat × Nat × Nat × Nat) : dlogLo (hbmVals v p) = dlogLo v := by
    simp [dlogLo, hbmVals, Symbolic.Env.update]
  have esl (p : Nat × Nat × Nat × Nat) : slotB0 (hbmVals v p) = slotB0 v := by
    simp [slotB0, hbmVals, Symbolic.Env.update]
  have efl (p : Nat × Nat × Nat × Nat) : flag (hbmVals v p) = flag v := by
    simp [flag, hbmVals, Symbolic.Env.update]
  simp only [hbOutW, Writer.wires, List.mem_append]
  constructor
  · intro hn
    by_contra hc
    apply hn
    refine ⟨(0, 0, 0, 0), by simp [hbIdxS, hmod], ?_⟩
    obtain ⟨-, bl, bhi, -⟩ := bands (0, 0, 0, 0)
    by_cases hq' : q < v "cb"
    · iterate 10 left
      rw [bl, FormalRV.QParamSpec.BasisRail.mem_stride1,
        hvv _ "cb" (by decide) (by decide) (by decide) (by decide)]
      omega
    · iterate 9 left
      right
      rw [bhi, FormalRV.QParamSpec.BasisRail.mem_stride1, ehE,
        hvv _ "dim" (by decide) (by decide) (by decide) (by decide)]
      unfold hEnd at *
      omega
  · rintro ⟨hlo, hhi⟩ ⟨p, _, hmem⟩
    obtain ⟨-, bl, bhi, bd, br, ba, bp, b0r, b1r, b2r, bf, -, -⟩ := bands p
    have bs := bandsS p
    rw [bl, bhi, bd, br, ba, bp, b0r, b1r, b2r, bf, bs, ehE, edl, esl, efl] at hmem
    simp only [FormalRV.QParamSpec.BasisRail.mem_stride1, mem_strideWires,
      List.mem_singleton, hvv p "cb" (by decide) (by decide) (by decide) (by decide),
      hvv p "dim" (by decide) (by decide) (by decide) (by decide),
      hvv p "w3" (by decide) (by decide) (by decide) (by decide),
      hvv p "resBase" (by decide) (by decide) (by decide) (by decide),
      hvv p "W3b" (by decide) (by decide) (by decide) (by decide),
      hvv p "addrBase" (by decide) (by decide) (by decide) (by decide),
      hvv p "ppBase" (by decide) (by decide) (by decide) (by decide),
      hvv p "helpBase" (by decide) (by decide) (by decide) (by decide),
      hvv p "ell" (by decide) (by decide) (by decide) (by decide)] at hmem
    unfold hEnd slotB0 at *
    rcases hmem with ((((((((((h1 | h1) | ⟨i, hi, h1⟩) | ⟨i, hi, h1⟩) | h1) | h1) |
      ⟨i, hi, h1⟩) | ⟨i, hi, h1⟩) | ⟨i, hi, h1⟩) | h1) | h1) <;> omega

/-- The row at one saved word and one amplitude table, at the lowered half. -/
theorem hb_blockAt (F : Nat) (cc : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (v s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : SProp'.holds l3Defs (roundFuel F v) cc draftHB.requires) :
    BlockAt draftHB l3Defs (roundFuel F v) cc (v "dim")
      (HoareUnloop3HalfLowering.command v true aenv tb) := by
  obtain ⟨hW, hf⟩ := halfB_facts (F + 2 * v "W3b" + 9) cc v _ tb hv ht hb hr
  have h := hlayB_of_facts v _ tb hW hf
  have hmod : 0 < v "modulus" := by have := h.mod2; omega
  intro ρ hρ
  rw [hb_assumes] at hρ
  rw [hb_ensures]
  change satisfiesKetStab l3Defs _ cc _ hbInKet ρ at hρ
  change satisfiesKetStab l3Defs _ cc _ hbOutKet
    (c_eval (HoareUnloop3HalfLowering.command v true aenv tb) ρ)
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (hb_in_rest _ cc v hv h hmod),
    hb_in_vector _ cc v hv h, ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [hb_out_rest _ cc v hv h hmod, hb_out_vector F cc v aenv hv ht h, ← superOf_eq_ket, hρ,
    command_tripsB]
  exact tripsB cc v aenv tb hv ht hb h hf (v "ms") (hbIdxS v)
    (fun p ↦ cc.lookupAmp "α" (hbEnc v p)) id
    (fun p hp ↦ by
      simp only [hbIdxS, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩) (v "W3b") le_rfl

/-- The coherent `gUnloop3HalfB` row over its parsed binders `∀ ms ∀α`. -/
theorem hb_block (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) :
    Block draftHB l3Defs (roundFuel F v) c (v "dim")
      (HoareUnloop3HalfLowering.command v true aenv tb) := by
  unfold Block
  rw [hb_binders]
  intro ms _ g hr
  let cc : Ctx := { c.withVar "ms" (ms : ℂ) with amps := ("α", g) :: (c.withVar "ms"
    (ms : ℂ)).amps }
  have hvv : ∀ s, cc.lookupVar s = (Symbolic.Env.update v "ms" ms s : ℂ) :=
    fun s ↦ bind_values c v hv "ms" ms s
  exact hb_blockAt F cc (Symbolic.Env.update v "ms" ms) aenv tb hvv (fun n ↦ ht n) (fun n ↦ hb n) hr

/-- The coherent `gUnloop3HalfB` source row at the lowered half, from the proved
parsed `gUnloop3Step` row at every trip; no premise. -/
theorem hb_source_row (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) :
    SourceRow draftHB l3Defs (roundFuel F v) c (v "dim")
      (HoareUnloop3HalfLowering.command v true aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ hb_given).mpr (hb_block F c v aenv tb hv ht hb)

#verify_clean u3AccB_value
#verify_clean u3Wrap_value
#verify_clean pow_fold_phi
#verify_clean hb_in_basis
#verify_clean hb_out_basis
#verify_clean hb_sign_value
#verify_clean hb_out_vector
#verify_clean hb_out_rest
#verify_clean hb_blockAt
#verify_clean hb_block
#verify_clean hb_source_row

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
