import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3HalfATrips

/-!
# Coherent gUnloop3HalfA source row

This module proves the coherent `gUnloop3HalfA` source row at the lowered half from the parsed `gUnloop3Step`
row at every trip (`HoareUnloop3StepCells.source_row_closed`, no premise). The half's parsed families are read
at the `l3Defs` `define` table (`u3Acc` evaluated by its recursion, `u3Acc_value`; `lookupVal`,
`modAddBackVal` and `bit` transported from the production table on the names they reach). `ha_in_vector` and
`ha_out_vector` read the families, and `ha_blockAt`, `ha_block` and `ha_source_row` are the row at one
amplitude table, over its parsed binder, and at the lowered half.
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
open HoareUnloop3HalfCells (jS slotAS)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLookupWriters (clearBand)
open scoped BigOperators ComplexOrder

/-! ### The `l3Defs` table on the names its rows reach -/

/-- An expression calling no `define` evaluates alike at the two tables. -/
theorem evalF_nocall (fl : Nat) (c : Ctx) (e : SExpr) (he : SExpr.appsOf e = []) :
    SExpr.evalF l3Defs fl c e = SExpr.evalF gDefs fl c e :=
  (evalF_defEnv_congr gDefs l3Defs [] (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fl e (by intro x hx; rw [he] at hx; exact hx) c).symm

theorem widthE_l3 (fl : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF l3Defs fl c widthE = ((bandWidth v : Nat) : ℂ) := by
  rw [evalF_nocall _ _ _ (by simp [SExpr.appsOf, widthE, lkE, ellE, relE])]
  exact HoareUnloop3StepCells.width_value fl c v hv

/-- `lookupVal` at the `l3Defs` table, at literal arguments. -/
theorem lookupVal_l3 (tanf : Nat → Nat) (a W T addr F : Nat) (c : Ctx)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ)) :
    SExpr.evalF l3Defs (F + AnfFold.anfFuel a W (2 ^ a) + 2) c
        (.app "lookupVal" [.lit a, .lit W, .lit T, .lit addr]) =
      ((AnfFold.anfFoldN tanf a W T addr (2 ^ a) : Nat) : ℂ) := by
  rw [← evalF_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed _ _
    (by intro x hx; simp [SExpr.appsOf] at hx; simp [tabNames, hx]) c]
  exact AnfFold.lookupVal_value_at tanf a W T addr F c harr _ _ _ _
    (fun f ↦ evalF_lit_any _ _ _ _) (fun f ↦ evalF_lit_any _ _ _ _) (fun f ↦ evalF_lit_any _ _ _ _)
    (fun f ↦ evalF_lit_any _ _ _ _)

def mbNames : List String := ["modAddBackVal", "bit"]

theorem mb_agree : DefAgreeOn gDefs l3Defs mbNames := by
  intro nm hnm
  simp only [mbNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl <;> rfl

theorem mb_closed : DefClosedOn gDefs mbNames := by
  intro nm hnm d hd
  simp only [mbNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl <;>
    (conv at hd => lhs; whnf) <;> cases hd <;> simp [SExpr.appsOf, mbNames]

/-- `modAddBackVal` at the `l3Defs` table, at literal arguments. -/
theorem modAddBack_l3 (F : Nat) (c : Ctx) (J P b : Nat) :
    SExpr.evalF l3Defs (F + 2) c (.app "modAddBackVal" [.lit (J + 1), .lit P, .lit b]) =
      ((ModAddBackRow.modAddBackValNat J P b : Nat) : ℂ) := by
  rw [← evalF_defEnv_congr gDefs l3Defs mbNames mb_agree mb_closed _ _
    (by intro x hx; simp [SExpr.appsOf] at hx; simp [mbNames, hx]) c]
  exact ModAddBackRow.gModAddBackVal_value F c _ _ _ J P b (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
    (evalF_lit_any _ _ _ _)

theorem result_eq_mab (ell P b : Nat) (hl : 1 ≤ ell) :
    HoareModAddBackChain.result ell P b = ModAddBackRow.modAddBackValNat (ell - 1) P b := by
  unfold HoareModAddBackChain.result HoareModAddBackChain.wrap ModAddBackRow.modAddBackValNat
  rw [show ell - 1 + 1 = ell by omega, show ell - 1 + 2 = ell + 1 by omega]
  split_ifs <;> simp

/-! ### `u3Acc`, by its recursion -/

/-- The half's table base. -/
def tA (v : String → Nat) : Nat :=
  v "tOff" + 2 * ((v "W3a" - 1 - v "u2") * (2 * v "W3b")) * 2 ^ (2 * v "w3")

theorem tA_trip (v : String → Nat) (n : Nat) (hn : n < v "W3b") :
    tA v + 2 * (v "W3b" - 1 - n) * 2 ^ (2 * v "w3") = trip v false n "tOff" := by
  rw [trip_tOff_false]
  unfold tA
  have e : (v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" - 1 - n =
      (v "W3a" - 1 - v "u2") * (2 * v "W3b") + (v "W3b" - 1 - n) := by omega
  rw [e]; ring

/-- The body context of one `u3Acc` call. -/
def u3Ctx (c : Ctx) (vals : List ℂ) : Ctx :=
  { c with vars := ["n", "wW", "lW", "md", "WB", "tB", "a0", "x", "r"].zip vals ++ c.vars }

/-- The recursive call's arguments and the lookup's arguments, as the parsed body spells them. -/
def recArgs : List SExpr :=
  [(SExpr.var "n").sub (.lit 1), .var "wW", .var "lW", .var "md", .var "WB", .var "tB",
    .var "a0", .var "x", .var "r"]
def kkE : SExpr := ((SExpr.var "WB").sub (.lit 1)).sub ((SExpr.var "n").sub (.lit 1))
def lkArgs : List SExpr :=
  [(SExpr.lit 2).mul (.var "wW"), (SExpr.var "lW").add (.lit 1),
    (SExpr.var "tB").add (((SExpr.lit 2).mul kkE).mul ((SExpr.lit 2).pow ((SExpr.lit 2).mul
      (.var "wW")))),
    (((SExpr.var "r").shr (kkE.mul (.var "wW"))).mod ((SExpr.lit 2).pow (.var "wW"))).add
      (((SExpr.lit 2).pow (.var "wW")).mul (.var "x"))]
def sumE : SExpr :=
  ((SExpr.app "u3Acc" recArgs).add (.app "lookupVal" lkArgs)).mod
    ((SExpr.lit 2).pow ((SExpr.var "lW").add (.lit 1)))

theorem u3Acc_body :
    (l3Defs.find? (fun p => p.1 == "u3Acc")) = some ("u3Acc",
      { params := ["n", "wW", "lW", "md", "WB", "tB", "a0", "x", "r"],
        body := .iteCmp .eq (.var "n") (.lit 0) (.var "a0")
          (.app "modAddBackVal" [.var "lW", .var "md", sumE]) }) := rfl

/-- `u3Acc(n, …)` at the `l3Defs` table is the half's accumulator after `n` trips. -/
theorem u3Acc_value (v : String → Nat) (tanf : Nat → Nat) (x r F : Nat) (hl : 1 ≤ v "ell") :
    ∀ n, n ≤ v "W3b" → ∀ (c : Ctx) (args : List SExpr),
      (∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ)) →
      args.map (SExpr.evalF l3Defs (F + 2 * n + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
          (2 ^ (2 * v "w3")) + 3) c) =
        [(n : ℂ), (v "w3" : ℂ), (v "ell" : ℂ), (v "modulus" : ℂ), (v "W3b" : ℂ),
          (tA v : ℂ), ((0 : Nat) : ℂ), (x : ℂ), (r : ℂ)] →
      SExpr.evalF l3Defs (F + 2 * n + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
          (2 ^ (2 * v "w3")) + 4) c (.app "u3Acc" args) = (accN v tanf x r n : ℂ)
  | 0, _, c, args, _, hargs => by
    set K := AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3"))
    rw [show F + 2 * 0 + K + 4 = (F + 2 * 0 + K + 3) + 1 by omega,
      evalF_app_any l3Defs _ c "u3Acc" "u3Acc" args _ u3Acc_body, hargs]
    rw [evalF_iteCmp_any]
    simp [SExpr.evalF, Ctx.lookupVar, cmpHolds, accN]
  | n + 1, hn, c, args, harr, hargs => by
    set K := AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) with hK
    have hk : n < v "W3b" := by omega
    rw [show F + 2 * (n + 1) + K + 4 = (F + 2 * (n + 1) + K + 3) + 1 by omega,
      evalF_app_any l3Defs _ c "u3Acc" "u3Acc" args _ u3Acc_body, hargs]
    set c' := u3Ctx c [((n + 1 : Nat) : ℂ), (v "w3" : ℂ), (v "ell" : ℂ), (v "modulus" : ℂ),
      (v "W3b" : ℂ), (tA v : ℂ), ((0 : Nat) : ℂ), (x : ℂ), (r : ℂ)] with hc'
    change SExpr.evalF l3Defs (F + 2 * (n + 1) + K + 3) c' _ = _
    have hvar (s : String) (val : Nat) (hs : c'.lookupVar s = (val : ℂ)) (fl : Nat) :
        SExpr.evalF l3Defs fl c' (.var s) = (val : ℂ) := valN_var _ _ _ _ _ hs
    have vn := hvar "n" (n + 1) (by simp [hc', u3Ctx, Ctx.lookupVar])
    have vw := hvar "wW" (v "w3") (by simp [hc', u3Ctx, Ctx.lookupVar])
    have vl := hvar "lW" (v "ell") (by simp [hc', u3Ctx, Ctx.lookupVar])
    have vm := hvar "md" (v "modulus") (by simp [hc', u3Ctx, Ctx.lookupVar])
    have vW := hvar "WB" (v "W3b") (by simp [hc', u3Ctx, Ctx.lookupVar])
    have vt := hvar "tB" (tA v) (by simp [hc', u3Ctx, Ctx.lookupVar])
    have va := hvar "a0" 0 (by simp [hc', u3Ctx, Ctx.lookupVar])
    have vx := hvar "x" x (by simp [hc', u3Ctx, Ctx.lookupVar])
    have vr := hvar "r" r (by simp [hc', u3Ctx, Ctx.lookupVar])
    have harr' : ∀ j, c'.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ) := harr
    rw [evalF_iteCmp_any, vn, evalF_lit_any,
      ite_eq_right (by simp [cmpHolds]; exact_mod_cast Nat.succ_ne_zero n)]
    set g := F + 2 * n + K + 4 with hg
    have hsub1 (f : Nat) : SExpr.evalF l3Defs f c' ((SExpr.var "n").sub (.lit 1)) = (n : ℂ) := by
      have := valN_sub l3Defs f c' _ _ _ _ (vn f) (evalF_lit_any _ _ _ 1) (by omega)
      simpa using! this
    have hkk (f : Nat) : SExpr.evalF l3Defs f c' kkE = ((v "W3b" - 1 - n : Nat) : ℂ) :=
      valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vW f) (evalF_lit_any _ _ _ 1) (by omega))
        (hsub1 f) (by omega)
    have hpw (f : Nat) : SExpr.evalF l3Defs f c' ((SExpr.lit 2).pow (.var "wW")) =
        ((2 ^ v "w3" : Nat) : ℂ) := valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw f)
    have hT (f : Nat) : SExpr.evalF l3Defs f c' ((SExpr.var "tB").add (((SExpr.lit 2).mul kkE).mul
        ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW"))))) =
        ((trip v false n "tOff" : Nat) : ℂ) := by
      rw [← tA_trip v n hk]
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
        [SExpr.lit (2 * v "w3"), .lit (v "ell" + 1), .lit (trip v false n "tOff"),
          .lit (winR v n r + 2 ^ v "w3" * x)].map (SExpr.evalF l3Defs f c') := by
      simp only [lkArgs, List.map_cons, List.map_nil, evalF_lit_any, hT, hA]
      rw [evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw f),
        evalF_add_nat _ _ _ _ _ _ _ (vl f) (evalF_lit_any _ _ _ 1)]
    have hL : SExpr.evalF l3Defs g c' (.app "lookupVal" lkArgs) =
        ((AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (trip v false n "tOff")
          (winR v n r + 2 ^ v "w3" * x) (2 ^ (2 * v "w3")) : Nat) : ℂ) := by
      rw [show g = (F + 2 * n + K + 3) + 1 by omega,
        FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr l3Defs _ c' "lookupVal" _ _
          (hargsL _),
        show (F + 2 * n + K + 3) + 1 = (F + 2 * n + 2) + K + 2 by omega]
      exact lookupVal_l3 tanf _ _ _ _ _ c' harr'
    have hR : SExpr.evalF l3Defs g c' (.app "u3Acc" recArgs) = (accN v tanf x r n : ℂ) := by
      apply u3Acc_value v tanf x r F hl n (by omega) c' recArgs harr'
      simp only [recArgs, List.map_cons, List.map_nil, hsub1, vw, vl, vm, vW, vt, va, vx, vr]
    have hS : SExpr.evalF l3Defs g c' sumE = (((accN v tanf x r n +
        AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (trip v false n "tOff")
          (winR v n r + 2 ^ v "w3" * x) (2 ^ (2 * v "w3"))) % 2 ^ (v "ell" + 1) : Nat) : ℂ) :=
      valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hR hL)
        (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (evalF_add_nat _ _ _ _ _ _ _ (vl g)
          (evalF_lit_any _ _ _ 1))) (Nat.two_pow_pos _)
    rw [show F + 2 * (n + 1) + K + 3 = g + 1 by omega,
      FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr l3Defs _ c' "modAddBackVal" _
        [.lit (v "ell" - 1 + 1), .lit (v "modulus"), .lit ((accN v tanf x r n +
          AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (trip v false n "tOff")
            (winR v n r + 2 ^ v "w3" * x) (2 ^ (2 * v "w3"))) % 2 ^ (v "ell" + 1))] (by
        simp only [List.map_cons, List.map_nil, evalF_lit_any, vl, vm, hS]
        rw [show v "ell" - 1 + 1 = v "ell" by omega]),
      show g + 1 = (F + 2 * n + K + 3) + 2 by omega, modAddBack_l3, accN,
      result_eq_mab _ _ _ hl]

/-! ### The half's parsed families as finite superpositions -/

/-- The half's members `(z, x, r)`. -/
def hIdx (v : String → Nat) : Finset (Nat × Nat × Nat) :=
  Finset.range (2 ^ v "dim") ×ˢ (Finset.range (2 ^ v "w3") ×ˢ
    Finset.range (2 ^ (v "W3b" * v "w3")))

def hEnc (v : String → Nat) (p : Nat × Nat × Nat) : Nat :=
  p.1 + 2 ^ v "dim" * (p.2.1 + 2 ^ v "w3" * p.2.2)

def hmCtx (c : Ctx) (p : Nat × Nat × Nat) : Ctx :=
  ((c.withVar "z" (p.1 : ℂ)).withVar "x" (p.2.1 : ℂ)).withVar "r" (p.2.2 : ℂ)

def hmVals (v : String → Nat) (p : Nat × Nat × Nat) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update v "z" p.1) "x" p.2.1) "r" p.2.2

theorem hm_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Nat × Nat × Nat) : ∀ s, (hmCtx c p).lookupVar s = (hmVals v p s : ℂ) :=
  bind_values _ _ (bind_values _ _ (bind_values c v hv _ _) _ _) _ _

/-- The three family sums of a parsed half row, as one sum over the members. -/
theorem ha_vector (fl : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (W : Writer) (g : Nat × Nat × Nat → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ)
    (hbody : ∀ p ∈ hIdx v, Ket.toVec l3Defs fl (hmCtx c p) (v "dim")
      (.smul (.amp "α" haIdx) (.w W)) = g p) :
    Ket.toVec l3Defs fl c (v "dim") (haFam W) = ∑ p ∈ hIdx v, g p := by
  have h1 (z : Nat) := bind_values c v hv "z" z
  have h2 (z x : Nat) := bind_values _ _ (h1 z) "x" x
  unfold haFam
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
    (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [hIdx, Finset.sum_product]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
    (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h1 z "w3")))]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h2 z x "W3b"))
      (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using! h2 z x "w3"))))]
  refine Finset.sum_congr rfl (fun r hr ↦ ?_)
  exact hbody (z, x, r) (by simp_all [hIdx])

theorem ha_amp (fl : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Nat × Nat × Nat) :
    SExpr.evalF l3Defs fl (hmCtx c p) (.amp "α" haIdx) = c.lookupAmp "α" (hEnc v p) := by
  have hw := hm_values c v hv p
  have vv (s : String) := valN_var l3Defs fl _ s _ (hw s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl (hmCtx c p) n
  have hi : SExpr.evalF l3Defs fl (hmCtx c p) haIdx = ((hmVals v p "z" + 2 ^ hmVals v p "dim" *
      (hmVals v p "x" + 2 ^ hmVals v p "w3" * hmVals v p "r") : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv "z") (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "dim")) (evalF_add_nat _ _ _ _ _ _ _ (vv "x")
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w3")) (vv "r"))))
  rw [evalF_amp, hi, toN_natCast]
  simp [hEnc, hmVals, Symbolic.Env.update, hmCtx, lookupAmp_withVar]

/-- The half's band wires at any context reading `w`. -/
theorem ha_bands (fl : Nat) (cc : Ctx) (w : String → Nat) (hw : ∀ s, cc.lookupVar s = (w s : ℂ))
    (hj : 2 ≤ w "W3a" - 1 - w "u2") :
    (Band.range .q (.lit 0) (.var "dim")).wires l3Defs fl cc = strideWires 0 1 (w "dim") ∧
    (Band.range .q (.lit 0) (.var "cb")).wires l3Defs fl cc = strideWires 0 1 (w "cb") ∧
    (Band.range .q halfEndE (.var "dim")).wires l3Defs fl cc =
      strideWires (hEnd w) 1 (w "dim" - hEnd w) ∧
    dlogWinBand.wires l3Defs fl cc = strideWires (dlogLo w) 3 (w "w3") ∧
    resBand.wires l3Defs fl cc = strideWires (w "resBase" + 1) 3 (w "W3b" * w "w3") ∧
    addrBand.wires l3Defs fl cc = strideWires (w "addrBase") 1 (2 * w "w3") ∧
    HoareLoop3StepWriters.productBand.wires l3Defs fl cc = strideWires (w "ppBase") 1 (2 ^ (2 * w "w3")) ∧
    rail0Band.wires l3Defs fl cc = strideWires (w "helpBase") 3 (w "ell" + 1) ∧
    rail1Band.wires l3Defs fl cc = strideWires (w "helpBase" + 1) 3 (w "ell" + 1) ∧
    carryBand.wires l3Defs fl cc = strideWires (w "helpBase" + 2) 3 (w "ell" + 1) ∧
    flagBand.wires l3Defs fl cc = [flag w] ∧
    halfBand.wires l3Defs fl cc = strideWires (w "cb") 1 (hEnd w - w "cb") ∧
    slotBand.wires l3Defs fl cc = [slotA w] := by
  have vv (s : String) := valN_var l3Defs fl cc s (w s) (hw s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl cc n
  have hjv : SExpr.evalF l3Defs fl cc jS = ((w "W3a" - 1 - w "u2" : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 1) (by omega)) (vv "u2")
      (by omega)
  have hhe : SExpr.evalF l3Defs fl cc halfEndE = ((hEnd w : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (widthE_l3 fl cc w hw))
  have hp2 := valN_pow l3Defs fl cc _ _ 2 (2 * w "w3") (lit 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  have strided (lo hi : SExpr) (a n : Nat) (hlo : SExpr.evalF l3Defs fl cc lo = (a : ℂ))
      (hhi : SExpr.evalF l3Defs fl cc hi = ((a + 3 * n : Nat) : ℂ)) :
      (Band.strided .q lo hi (.lit 3)).wires l3Defs fl cc = strideWires a 3 n := by
    rw [wires_strided_q _ _ _ _ _ _ a (a + 3 * n) 3 hlo hhi (lit 3) (by decide),
      show a + 3 * n - a + 3 - 1 = 3 * n + 3 - 1 by omega, stride_cells _ _ (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using! wires_range_q l3Defs fl cc _ _ 0 (w "dim") (lit 0) (vv "dim")
  · simpa using! wires_range_q l3Defs fl cc _ _ 0 (w "cb") (lit 0) (vv "cb")
  · exact wires_range_q l3Defs fl cc _ _ _ _ hhe (vv "dim")
  · apply strided _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_mul_nat _ _ _ _ _ _ _ hjv (vv "w3")))) (lit 1))
    have e : w "dlogBase" + 3 * ((w "W3a" - 1 - w "u2") * w "w3") + 1 + 3 * w "w3" =
        w "dlogBase" + 3 * ((w "W3a" - w "u2") * w "w3") + 1 := by
      rw [show w "W3a" - w "u2" = (w "W3a" - 1 - w "u2") + 1 by omega]; ring
    rw [e]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
        (vv "W3a") (vv "u2") (by omega)) (vv "w3")))) (lit 1)
  · exact strided _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase") (lit 1))
      (by
        rw [show w "resBase" + 1 + 3 * (w "W3b" * w "w3") =
          w "resBase" + 3 * (w "W3b" * w "w3") + 1 by ring]
        exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase")
          (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (vv "w3"))))
          (lit 1))
  · simpa using! wires_range_q l3Defs fl cc _ _ _ (w "addrBase" + 2 * w "w3") (vv "addrBase")
      (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")))
  · simpa using! wires_range_q l3Defs fl cc _ _ _ (w "ppBase" + 2 ^ (2 * w "w3")) (vv "ppBase")
      (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2)
  · exact strided _ _ _ _ (vv "helpBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1))))
  · apply strided _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase") (lit 1))
    rw [show w "helpBase" + 1 + 3 * (w "ell" + 1) = w "helpBase" + 3 * (w "ell" + 1) + 1 by ring]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 1)
  · apply strided _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase") (lit 2))
    rw [show w "helpBase" + 2 + 3 * (w "ell" + 1) = w "helpBase" + 3 * (w "ell" + 1) + 2 by ring]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2)
  · exact wires_one_q _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2))
  · exact wires_range_q l3Defs fl cc _ _ _ _ (vv "cb") hhe
  · exact wires_one_q _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "recBase") (evalF_mul_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) (by omega)) (vv "W3b")))

section vals
variable (v : String → Nat) (p : Nat × Nat × Nat)
theorem hmv_z : hmVals v p "z" = p.1 := by simp [hmVals, Symbolic.Env.update]
theorem hmv_x : hmVals v p "x" = p.2.1 := by simp [hmVals, Symbolic.Env.update]
theorem hmv_r : hmVals v p "r" = p.2.2 := by simp [hmVals, Symbolic.Env.update]
theorem hLab_hm : hLab (hmVals v p) = hLab v := by
  funext z x r a; simp [hLab, hmVals, Symbolic.Env.update, slotA, hEnd, dlogLo, flag, bandWidth]
theorem hInLab_hm : hInLab (hmVals v p) = hInLab v := by
  funext z x r; simp [hInLab, hmVals, Symbolic.Env.update, slotA, hEnd, dlogLo, flag, bandWidth]
theorem hmv_ne (s : String) (h1 : s ≠ "z") (h2 : s ≠ "x") (h3 : s ≠ "r") :
    hmVals v p s = v s := by simp [hmVals, Symbolic.Env.update, h1, h2, h3]
end vals

theorem ha_in_basis (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLay v) (p : Nat × Nat × Nat) :
    basisOf l3Defs fl (hmCtx c p) haInW (fun _ ↦ false) = hInLab v p.1 p.2.1 p.2.2 := by
  have hw := hm_values c v hv p
  have hj : 2 ≤ hmVals v p "W3a" - 1 - hmVals v p "u2" := by
    rw [hmv_ne v p "W3a" (by decide) (by decide) (by decide),
      hmv_ne v p "u2" (by decide) (by decide) (by decide)]; exact h.j2
  obtain ⟨b0, -, -, bd, br, ba, bp, b0r, b1r, b2r, bf, bh, bs⟩ :=
    ha_bands fl (hmCtx c p) (hmVals v p) hw hj
  have ez := valN_var l3Defs fl (hmCtx c p) "z" _ (hw "z")
  have ex := valN_var l3Defs fl (hmCtx c p) "x" _ (hw "x")
  have er := valN_var l3Defs fl (hmCtx c p) "r" _ (hw "r")
  rw [← hInLab_hm v p, ← hmv_z v p, ← hmv_x v p, ← hmv_r v p]
  simp only [haInW, basisOf, evalF_var_any, hw, toN_natCast, b0, bd, br, ba, bp, b0r, b1r, b2r,
    bf, bh, bs, hInLab, clearBand]

theorem ha_out_basis (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLay v) (p : Nat × Nat × Nat) (o : Nat)
    (ho : SExpr.evalF l3Defs fl (hmCtx c p) accE = (o : ℂ)) :
    basisOf l3Defs fl (hmCtx c p) haOutW (fun _ ↦ false) = hLab v p.1 p.2.1 p.2.2 o := by
  have hw := hm_values c v hv p
  have hj : 2 ≤ hmVals v p "W3a" - 1 - hmVals v p "u2" := by
    rw [hmv_ne v p "W3a" (by decide) (by decide) (by decide),
      hmv_ne v p "u2" (by decide) (by decide) (by decide)]; exact h.j2
  obtain ⟨-, bl, bhi, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs⟩ :=
    ha_bands fl (hmCtx c p) (hmVals v p) hw hj
  have ez := valN_var l3Defs fl (hmCtx c p) "z" _ (hw "z")
  have hhe : SExpr.evalF l3Defs fl (hmCtx c p) halfEndE = ((hEnd (hmVals v p) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "cb")) (evalF_mul_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (hw "W3b")) (widthE_l3 fl _ _ hw))
  have hz := valN_shr l3Defs fl (hmCtx c p) (.var "z") halfEndE _ _ ez hhe
  rw [← hLab_hm v p, ← hmv_z v p, ← hmv_x v p, ← hmv_r v p]
  simp only [haOutW, basisOf, evalF_var_any, hw, toN_natCast, bl, bhi, bd, br, ba, bp, b0r, b1r,
    b2r, bf, bs, ho, valN_toN hz, Nat.shiftRight_eq_div_pow, hLab, clearBand]

/-! ### The half's row -/

/-- The half row's evaluation fuel. -/
def haFuel (F : Nat) (v : String → Nat) : Nat := HoareUnloop3StepCells.rowFuel (F + 2 * v "W3b" + 7) v

/-- The evaluation fuel of the second half's row and of the round row, which runs both halves. -/
def roundFuel (F : Nat) (v : String → Nat) : Nat := HoareUnloop3StepCells.rowFuel (F + 2 * v "W3b" + 9) v

theorem ha_in_vector (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLay v) :
    Ket.toVec l3Defs fl c (v "dim") haInKet = ∑ p ∈ hIdx v, c.lookupAmp "α" (hEnc v p) •
      f_to_vec (v "dim") (hLab v p.1 p.2.1 p.2.2 0) := by
  apply ha_vector fl c v hv
  intro p _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, ha_amp fl c v hv p,
    ha_in_basis fl c v hv h p, hInLab_eq v h]

theorem ha_acc_value (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (h : HLay v)
    (p : Nat × Nat × Nat) :
    SExpr.evalF l3Defs (haFuel F v) (hmCtx c p) accE =
      (accN v (arrAt aenv "Tanf") p.2.1 p.2.2 (v "W3b") : ℂ) := by
  have hh := h.all
  have hw := hm_values c v hv p
  have vv (fl : Nat) (s : String) (hs : s ≠ "z" ∧ s ≠ "x" ∧ s ≠ "r") :
      SExpr.evalF l3Defs fl (hmCtx c p) (.var s) = (v s : ℂ) :=
    valN_var _ _ _ _ _ ((hw s).trans (by rw [hmv_ne v p s hs.1 hs.2.1 hs.2.2]))
  have hf : haFuel F v = (F + 6) + 2 * v "W3b" + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
      (2 ^ (2 * v "w3")) + 4 := by unfold haFuel HoareUnloop3StepCells.rowFuel; omega
  rw [hf]
  apply u3Acc_value v (arrAt aenv "Tanf") p.2.1 p.2.2 (F + 6) (by omega) (v "W3b") le_rfl
    (hmCtx c p) _ (fun j ↦ ht j)
  set fl := (F + 6) + 2 * v "W3b" + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
    (2 ^ (2 * v "w3")) + 3
  have hj : SExpr.evalF l3Defs fl (hmCtx c p) jS = ((v "W3a" - 1 - v "u2" : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv fl "W3a" (by decide)) (evalF_lit_any _ _ _ 1)
      (by omega)) (vv fl "u2" (by decide)) (by omega)
  have htA : SExpr.evalF l3Defs fl (hmCtx c p) tAE = ((tA v : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv fl "tOff" (by decide)) (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ hj
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv fl "W3b" (by decide)))))
      (pow2E_value l3Defs fl _ (v "w3") (vv fl "w3" (by decide))))
  simp only [accE, List.map_cons, List.map_nil, vv fl "W3b" (by decide), vv fl "w3" (by decide),
    vv fl "ell" (by decide), vv fl "modulus" (by decide), htA, evalF_lit_any]
  rw [valN_var _ _ _ _ _ ((hw "x").trans (by rw [hmv_x])),
    valN_var _ _ _ _ _ ((hw "r").trans (by rw [hmv_r]))]

theorem ha_out_vector (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (h : HLay v) :
    Ket.toVec l3Defs (haFuel F v) c (v "dim") haOutKet = ∑ p ∈ hIdx v,
      c.lookupAmp "α" (hEnc v p) • f_to_vec (v "dim")
        (hLab v p.1 p.2.1 p.2.2 (accN v (arrAt aenv "Tanf") p.2.1 p.2.2 (v "W3b"))) := by
  apply ha_vector _ c v hv
  intro p _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, ha_amp _ c v hv p,
    ha_out_basis _ c v hv h p _ (ha_acc_value F c v aenv hv ht h p)]

/-- A wire of a half family is a wire of one member's writer. -/
theorem ha_wires_mem (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (W : Writer) (q : Nat) :
    q ∈ Ket.wires l3Defs fl c (haFam W) ↔
      ∃ p ∈ hIdx v, q ∈ Writer.wires l3Defs fl (hmCtx c p) W := by
  have h1 (z : Nat) := bind_values c v hv "z" z
  have h2 (z x : Nat) := bind_values _ _ (h1 z) "x" x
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
  have hcast (n : Nat) : (do let j ← List.range n; pure (j : ℂ) : List ℂ) =
      (List.range n).map (fun j : Nat ↦ (j : ℂ)) := List.flatMap_pure_eq_map _ _
  simp only [haFam, Ket.wires, hcast, List.flatMap_map, e0, e1, e2, toN_natCast,
    List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, x, hx, r, hr, hq⟩
    exact ⟨(z, x, r), by simp [hIdx, hz, hx, hr], hq⟩
  · rintro ⟨⟨z, x, r⟩, hp, hq⟩
    simp only [hIdx, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨z, hp.1, x, hp.2.1, r, hp.2.2, hq⟩

theorem ha_in_rest (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLay v) :
    restWires (v "dim") (Ket.wires l3Defs fl c haInKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [haInKet, ha_wires_mem fl c v hv]
  refine ⟨(0, 0, 0), by simp [hIdx], ?_⟩
  have hw := hm_values c v hv (0, 0, 0)
  have hj : 2 ≤ hmVals v (0, 0, 0) "W3a" - 1 - hmVals v (0, 0, 0) "u2" := by
    rw [hmv_ne v _ "W3a" (by decide) (by decide) (by decide),
      hmv_ne v _ "u2" (by decide) (by decide) (by decide)]; exact h.j2
  obtain ⟨b0, -⟩ := ha_bands fl _ _ hw hj
  simp only [haInW, Writer.wires, List.mem_append]
  iterate 10 left
  rw [b0, FormalRV.QParamSpec.BasisRail.mem_stride1, hmv_ne v _ "dim" (by decide) (by decide) (by decide)]
  omega

theorem ha_out_rest (fl : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : HLay v) :
    restWires (v "dim") (Ket.wires l3Defs fl c haOutKet) =
      recs (v "cb") (v "W3b" * bandWidth v) := by
  have hh := h.all
  apply HoareUnloop3StepCells.restWires_eq_recs _ _ _ _ (by unfold hEnd at hh; omega)
  intro q hq
  rw [haOutKet, ha_wires_mem fl c v hv]
  have bands (p : Nat × Nat × Nat) := by
    have hw := hm_values c v hv p
    have hj : 2 ≤ hmVals v p "W3a" - 1 - hmVals v p "u2" := by
      rw [hmv_ne v _ "W3a" (by decide) (by decide) (by decide),
        hmv_ne v _ "u2" (by decide) (by decide) (by decide)]; exact h.j2
    exact ha_bands fl _ _ hw hj
  have hvv (p : Nat × Nat × Nat) (s : String) (h1 : s ≠ "z") (h2 : s ≠ "x") (h3 : s ≠ "r") :=
    hmv_ne v p s h1 h2 h3
  have ehE (p : Nat × Nat × Nat) : hEnd (hmVals v p) = hEnd v := by
    simp [hEnd, hmVals, Symbolic.Env.update, bandWidth]
  have edl (p : Nat × Nat × Nat) : dlogLo (hmVals v p) = dlogLo v := by
    simp [dlogLo, hmVals, Symbolic.Env.update]
  have esl (p : Nat × Nat × Nat) : slotA (hmVals v p) = slotA v := by
    simp [slotA, hmVals, Symbolic.Env.update]
  have efl (p : Nat × Nat × Nat) : flag (hmVals v p) = flag v := by
    simp [flag, hmVals, Symbolic.Env.update]
  simp only [haOutW, Writer.wires, List.mem_append]
  constructor
  · intro hn
    by_contra hc
    apply hn
    refine ⟨(0, 0, 0), by simp [hIdx], ?_⟩
    obtain ⟨-, bl, bhi, -⟩ := bands (0, 0, 0)
    by_cases hq' : q < v "cb"
    · iterate 10 left
      rw [bl, FormalRV.QParamSpec.BasisRail.mem_stride1, hvv _ "cb" (by decide) (by decide) (by decide)]
      omega
    · iterate 9 left
      right
      rw [bhi, FormalRV.QParamSpec.BasisRail.mem_stride1, ehE, hvv _ "dim" (by decide) (by decide)
        (by decide)]
      unfold hEnd at *
      omega
  · rintro ⟨hlo, hhi⟩ ⟨p, _, hmem⟩
    obtain ⟨-, bl, bhi, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs⟩ := bands p
    rw [bl, bhi, bd, br, ba, bp, b0r, b1r, b2r, bf, bs, ehE, edl, esl, efl] at hmem
    simp only [FormalRV.QParamSpec.BasisRail.mem_stride1, mem_strideWires,
      List.mem_singleton, hvv p "cb" (by decide) (by decide) (by decide),
      hvv p "dim" (by decide) (by decide) (by decide),
      hvv p "w3" (by decide) (by decide) (by decide),
      hvv p "resBase" (by decide) (by decide) (by decide),
      hvv p "W3b" (by decide) (by decide) (by decide),
      hvv p "addrBase" (by decide) (by decide) (by decide),
      hvv p "ppBase" (by decide) (by decide) (by decide),
      hvv p "helpBase" (by decide) (by decide) (by decide),
      hvv p "ell" (by decide) (by decide) (by decide)] at hmem
    unfold hEnd at *
    rcases hmem with ((((((((((h1 | h1) | ⟨i, hi, h1⟩) | ⟨i, hi, h1⟩) | h1) | h1) |
      ⟨i, hi, h1⟩) | ⟨i, hi, h1⟩) | ⟨i, hi, h1⟩) | h1) | h1) <;> omega

/-- The row at one amplitude table, at the lowered half. -/
theorem ha_blockAt (F : Nat) (cc : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (v s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : SProp'.holds l3Defs (haFuel F v) cc draftHA.requires) :
    BlockAt draftHA l3Defs (haFuel F v) cc (v "dim")
      (HoareUnloop3HalfLowering.command v false aenv tb) := by
  obtain ⟨hW, hf⟩ := half_facts (F + 2 * v "W3b" + 7) cc v _ tb hv ht hb hr
  have h := hlay_of_facts v _ tb hW hf
  intro ρ hρ
  rw [ha_assumes] at hρ
  rw [ha_ensures]
  change satisfiesKetStab l3Defs _ cc _ haInKet ρ at hρ
  change satisfiesKetStab l3Defs _ cc _ haOutKet
    (c_eval (HoareUnloop3HalfLowering.command v false aenv tb) ρ)
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (ha_in_rest _ cc v hv h),
    ha_in_vector _ cc v hv h, ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [ha_out_rest _ cc v hv h, ha_out_vector F cc v aenv hv ht h, ← superOf_eq_ket, hρ,
    command_trips]
  exact tripsA cc v aenv tb hv ht hb h hf (hIdx v) (fun p ↦ cc.lookupAmp "α" (hEnc v p)) id
    (fun p hp ↦ by
      simp only [hIdx, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨hp.2.1, hp.2.2⟩) (v "W3b") le_rfl

/-- The coherent `gUnloop3HalfA` row over its parsed binder. -/
theorem ha_block (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) :
    Block draftHA l3Defs (haFuel F v) c (v "dim")
      (HoareUnloop3HalfLowering.command v false aenv tb) := by
  unfold Block
  rw [ha_binders]
  intro g hr
  exact ha_blockAt F _ v aenv tb hv ht hb hr

/-- The coherent `gUnloop3HalfA` source row at the lowered half, from the proved
parsed `gUnloop3Step` row at every trip; no premise. -/
theorem ha_source_row (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) :
    SourceRow draftHA l3Defs (haFuel F v) c (v "dim")
      (HoareUnloop3HalfLowering.command v false aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ ha_given).mpr (ha_block F c v aenv tb hv ht hb)

#verify_clean u3Acc_value
#verify_clean ha_bands
#verify_clean ha_in_basis
#verify_clean ha_out_basis
#verify_clean ha_acc_value
#verify_clean ha_out_rest
#verify_clean ha_blockAt
#verify_clean ha_block
#verify_clean ha_source_row

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
