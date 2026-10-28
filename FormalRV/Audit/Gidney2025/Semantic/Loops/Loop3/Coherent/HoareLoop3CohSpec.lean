import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohTools
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr

/-!
# Approved coherent gLoop3 block bound from the source

This module binds the approved coherent `gLoop3` block from the source: its binders, `requires`, `assumes`,
`ensures` and `given` fields, pinned by `rfl` to named writers and expressions (`binders_shape`,
`assumes_shape`, `ensures_shape`, `given_shape`); its define table `l3Defs`, which agrees with `gDefs` on
every define the block reaches; and the density of a two-index spectator family (`fam2_vector`,
`fam2_density`). `draft_eq` identifies the parsed block with the production row
`HoareLoop3RecordGuard.loopRow`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open ResourceProof (gDefs)

qparmspec_def draft from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gLoop3"

qparmspec_defs l3Defs from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"

/-- The parsed block is the production `gLoop3` row. -/
theorem draft_eq : draft = HoareLoop3RecordGuard.loopRow := rfl

/-! ### The production defines the block reaches -/

def gNames : List String :=
  ["pyLoop3", "lookupVal", "l3Outer", "lookup3cVal", "anfFold", "bit", "l3Round", "powMod",
    "gpAt", "pAt", "bitXor", "isSubmask", "lookup3aVal"]

theorem agree : DefAgreeOn gDefs l3Defs gNames := by
  intro nm hn
  simp only [gNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem closed : DefClosedOn gDefs gNames := by
  intro nm hn d hd x hx
  simp only [gNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold gDefs at hd
    simp at hd
    subst d
    simp_all [SExpr.appsOf, gNames] <;> tauto

theorem evalF_l3 (F : Nat) (e : SExpr) (he : CallsWithin gNames e) (c : Ctx) :
    SExpr.evalF l3Defs F c e = SExpr.evalF gDefs F c e :=
  (evalF_defEnv_congr gDefs l3Defs gNames agree closed F e he c).symm

theorem holds_l3 (F : Nat) (p : SProp') (hp : ∀ n ∈ SProp'.appsOf p, n ∈ gNames) (c : Ctx) :
    SProp'.holds l3Defs F c p ↔ SProp'.holds gDefs F c p :=
  (holds_defEnv_congr gDefs l3Defs gNames agree closed F p hp c).symm

/-! ### Named expressions and writers -/

def w2E : SExpr := (SExpr.lit 2).mul (.var "w3")
def sw2E : SExpr := (SExpr.lit 2).pow w2E
def stepE : SExpr := (sw2E.sub w2E).add ((SExpr.lit 3).mul (.var "ell"))
def roundE : SExpr := (((SExpr.var "W3b").mul stepE).add (.var "ell")).add (.lit 1)
def firstE : SExpr := (sw2E.sub w2E).sub (.lit 1)
def spanE : SExpr :=
  ((firstE.add (((SExpr.var "W3a").sub (.lit 2)).mul roundE)).add (.var "ell")).add (.lit 1)
def endE : SExpr := (SExpr.var "cb").add spanE
def savedE : SExpr := ((SExpr.var "W3a").sub (.lit 2)).mul (.var "W3b")
def NE : SExpr := ((SExpr.var "W3a").sub (.lit 2)).mul
  (((SExpr.var "W3b").add (.var "ell")).add (.lit 1))
def resEndE : SExpr :=
  (SExpr.var "resBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))
def pyE : SExpr := .app "pyLoop3" [.var "w3", .var "W3a", .var "W3b", .var "i", .var "dlog"]
def recPosE : SExpr := .app "l3RecPos"
  [.var "t", .var "w3", .var "W3a", .var "W3b", .var "ell", .var "recBase", .var "cb"]
def mzBaseE : SExpr :=
  ((((SExpr.var "cb").add sw2E).sub w2E).sub (.lit 1)).add
    (((SExpr.var "W3a").sub (.lit 2)).mul roundE)
def phaseE : SExpr := .app "l3Phase"
  [.var "rec", .var "w3", .var "W3a", .var "W3b", .var "ell", .var "i", .var "dlog"]
def idxE : SExpr := (SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul (.var "dlog"))
def coefE : SExpr :=
  ((SExpr.amp "α" idxE).mul ((SExpr.lit 1).neg.pow phaseE)).div ((SExpr.lit 2).pow NE).sqrt

def zeroR (lo hi : SExpr) : Writer := .ketConst false (.range .q lo hi)
def dlogB : Band := .strided .q ((SExpr.var "dlogBase").add (.lit 1))
  (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul ((SExpr.var "W3a").mul (.var "w3")))).add
    (.lit 1))
  (.lit 3)
def lane0B : Band := .strided .q (.var "resBase") resEndE (.lit 3)
def lane1B : Band :=
  .strided .q ((SExpr.var "resBase").add (.lit 1)) (resEndE.add (.lit 1)) (.lit 3)
def lane2B : Band :=
  .strided .q ((SExpr.var "resBase").add (.lit 2)) (resEndE.add (.lit 2)) (.lit 3)
def recB : Band := .mapped .q "t" NE recPosE

def inW : Writer :=
  (((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))).tensor
    (.ketE (.var "dlog") dlogB)).tensor
    (zeroR (.var "resBase") (.var "helpBase"))).tensor
    (zeroR (.var "helpBase") (.var "addrBase"))).tensor
    (zeroR (.var "addrBase") ((SExpr.var "addrBase").add w2E))).tensor
    (zeroR (.var "ppBase") ((SExpr.var "ppBase").add sw2E))).tensor
    (zeroR (.var "cb") endE)).tensor
    (zeroR (.var "recBase") ((SExpr.var "recBase").add savedE))

def outW : Writer :=
  (((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor
    (.ketE ((SExpr.var "z").shr endE) (.range .q endE (.var "dim")))).tensor
    (.ketE (.var "dlog") dlogB)).tensor
    (.ketConst false lane0B)).tensor
    (.ketE pyE lane1B)).tensor
    (.ketConst false lane2B)).tensor
    (zeroR resEndE (.var "helpBase"))).tensor
    (zeroR (.var "helpBase") (.var "addrBase"))).tensor
    (zeroR (.var "addrBase") ((SExpr.var "addrBase").add w2E))).tensor
    (zeroR (.var "ppBase") ((SExpr.var "ppBase").add sw2E))).tensor
    (.ketE (.var "rec") recB)).tensor
    (zeroR mzBaseE ((mzBaseE.add (.var "ell")).add (.lit 1)))

def fam2 (coef : SExpr) (w : Writer) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (.sum "dlog" ((SExpr.lit 2).pow ((SExpr.var "W3a").mul (.var "w3"))) (.smul coef (.w w)))

/-! ### The parsed fields -/

theorem binders_shape : draft.binders =
    [("i", some (.var "P")), ("rec", some ((SExpr.lit 2).pow NE)), ("α", none)] := rfl

theorem assumes_shape : draft.assumes = some { ket := fam2 (.amp "α" idxE) inW } := rfl

theorem ensures_shape : draft.ensures = some { ket := fam2 coefE outW } := rfl

theorem given_shape : draft.given =
    some (.mapped .c "t" NE (recPosE.sub (.var "top")), .var "rec") := rfl

theorem inW_basis : isBasisWriter inW = true := rfl

theorem outW_basis : isBasisWriter outW = true := rfl

theorem requires_calls : ∀ n ∈ SProp'.appsOf HoareLoop3RecordGuard.loopRow.requires,
    n ∈ gNames := by
  intro n hn
  simp [HoareLoop3RecordGuard.loopRow, SProp'.appsOf, SExpr.appsOf, gNames] at hn ⊢
  tauto

/-! ### The two-index family -/

abbrev Idx := Nat × Nat

def S0 (v : String → Nat) : Finset Idx :=
  (Finset.range (2 ^ v "dim")) ×ˢ (Finset.range (2 ^ (v "W3a" * v "w3")))

def ctx2 (c : Ctx) (p : Idx) : Ctx := (c.withVar "z" (p.1 : ℂ)).withVar "dlog" (p.2 : ℂ)

theorem fam2_vector (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef : SExpr)
    (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec defs F c (v "dim") (fam2 coef w) =
      ∑ p ∈ S0 v, SExpr.evalF defs F (ctx2 c p) coef •
        f_to_vec (v "dim") (basisOf defs F (ctx2 c p) w (fun _ ↦ false)) := by
  rw [fam2, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [S0, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have ha : (c.withVar "z" (z : ℂ)).lookupVar "W3a" = (v "W3a" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "W3a"
  have hw3 : (c.withVar "z" (z : ℂ)).lookupVar "w3" = (v "w3" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "w3"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "W3a" * v "w3") (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha) (valN_var _ _ _ _ _ hw3)))]
  apply Finset.sum_congr rfl
  intro d _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  rfl

theorem fam2_density (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef : SExpr)
    (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState defs F c (v "dim") { ket := fam2 coef w } =
      superOf (v "dim") (S0 v) (fun p ↦ SExpr.evalF defs F (ctx2 c p) coef)
        (fun p ↦ basisOf defs F (ctx2 c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [fam2_vector defs F c v hv coef w hw]
  exact (superOf_eq_ket _ _ _ _).symm

/-- A wire named by every member of the family is named by the family. -/
theorem fam2_mem (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef : SExpr) (w : Writer) (q : Nat) (P : Prop)
    (hw : ∀ p ∈ S0 v, q ∈ Writer.wires defs F (ctx2 c p) w ↔ P) :
    q ∈ Ket.wires defs F c (fam2 coef w) ↔ P := by
  unfold fam2
  apply HoareLoop3A2Footprint.sum_mem_const defs F c "z" _ _ (2 ^ v "dim") q P
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))
    (Nat.two_pow_pos _)
  intro z hz
  have ha : (c.withVar "z" (z : ℂ)).lookupVar "W3a" = (v "W3a" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "W3a"
  have hw3 : (c.withVar "z" (z : ℂ)).lookupVar "w3" = (v "w3" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "w3"
  apply HoareLoop3A2Footprint.sum_mem_const defs F _ "dlog" _ _ (2 ^ (v "W3a" * v "w3")) q P
    (valN_pow _ _ _ _ _ 2 (v "W3a" * v "w3") (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha) (valN_var _ _ _ _ _ hw3)))
    (Nat.two_pow_pos _)
  intro d hd
  exact hw (z, d) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz, Finset.mem_range.mpr hd⟩)

/-! ### The row's binder context -/

def rowCtx (cs : Ctx) (i rec : Nat) (g : Nat → ℂ) : Ctx :=
  { (cs.withVar "i" (i : ℂ)).withVar "rec" (rec : ℂ) with amps := ("α", g) :: cs.amps }

def rowVals (vs : String → Nat) (i rec : Nat) : String → Nat
  | "i" => i
  | "rec" => rec
  | s => vs s

theorem rowCtx_values (cs : Ctx) (vs : String → Nat) (hv : ∀ s, cs.lookupVar s = (vs s : ℂ))
    (i rec : Nat) (g : Nat → ℂ) :
    ∀ s, (rowCtx cs i rec g).lookupVar s = (rowVals vs i rec s : ℂ) := by
  intro s
  by_cases hi : s = "i"
  · subst s; simp [rowCtx, rowVals, Ctx.withVar, Ctx.lookupVar]
  by_cases hr : s = "rec"
  · subst s; simp [rowCtx, rowVals, Ctx.withVar, Ctx.lookupVar]
  simpa [rowCtx, rowVals, Ctx.withVar, Ctx.lookupVar, hi, hr, Ne.symm hi, Ne.symm hr] using hv s

theorem ctx2_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (p : Idx) (s : String) (hz : s ≠ "z") (hd : s ≠ "dlog") :
    (ctx2 c p).lookupVar s = (v s : ℂ) := by
  simpa [ctx2, Ctx.withVar, Ctx.lookupVar, Ne.symm hz, Ne.symm hd] using hv s

#verify_clean draft_eq
#verify_clean agree
#verify_clean closed
#verify_clean evalF_l3
#verify_clean holds_l3
#verify_clean binders_shape
#verify_clean assumes_shape
#verify_clean ensures_shape
#verify_clean given_shape
#verify_clean inW_basis
#verify_clean outW_basis
#verify_clean requires_calls
#verify_clean fam2_vector
#verify_clean fam2_density
#verify_clean fam2_mem
#verify_clean rowCtx_values
#verify_clean ctx2_values

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
