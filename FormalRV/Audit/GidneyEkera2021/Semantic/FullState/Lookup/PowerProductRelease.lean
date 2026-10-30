import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.PowerProduct
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh

/-!
# Measuring full-state row of the `powerProductRelease` leaf

This module parses the `powerProductRelease` gadget of `GE2021.prog` and proves its measuring row. Each
release cell measures a power-product wire in the `X` basis and corrects the phase with a `CZ`; the tail
undoes the seed `CX`s and the `X`, and with the records forgotten the band is cleared on every admitted
word pair (`ppr_margAction`). The row is `ppr_block`, with the parsed call `ppr_parsedCall` and the
marginal action `ppr_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The `powerProductRelease` leaf under its measuring full-state row

Each release cell measures a power-product wire in the `X` basis and corrects the phase with a
`CZ`; the tail undoes the seed `CX`s and the `X`. Forgetting the records, the band is clear and
every other wire keeps its value. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets ppUpto relAct_off)
open FormalRV.Audit.Gidney2025.LookupPP (relAct FixesOn_relAct)
open FormalRV.Audit.Gidney2025.PPRelease (wsum relW relBandWidth ppReleaseCom lamCZ)
open FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh (release_pair)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open GEWordContract
open Matrix

qparmspec_def newPPR from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "powerProductRelease"

theorem geGadgets_same :
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets =
      FormalRV.Audit.GidneyEkera2021.ResourceProof.geGadgets := rfl

/-- the parsed `powerProductRelease` call -/
theorem ppr_lower (dim k ab pp cb G : Nat) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (G + 10) env
      (Circ.call "powerProductRelease" [GExpr.lit k, GExpr.lit ab, GExpr.lit pp, GExpr.lit cb]
        MapExpr.idM)).toBaseCom aenv dim venv 0 = some (ppReleaseCom dim k ab pp cb lamCZ) := by
  rw [geGadgets_same]
  exact FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh.parsed_call_lower dim k ab pp cb G aenv
    env venv

/-- the record count -/
abbrev pprM (k : Nat) : Nat := 2 ^ k - k - 1

/-- the input: the band holds the power products of the address, the records are clear -/
def pprPreN (ab pp k cb z : Nat) : Nat :=
  setRegN (setRegN z pp (2 ^ k) (ppWordN k (getRegN z ab k))) cb (pprM k) 0

/-- the band cleared -/
def pprQ (pp k z : Nat) : Nat := setRegN z pp (2 ^ k) 0

/-- the release on every admitted word pair, its records forgotten -/
theorem ppr_margAction {dim k ab pp cb : Nat} (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + pprM k ≤ dim) :
    MargAction (ppReleaseCom dim k ab pp cb lamCZ) (pprPreN ab pp k cb)
      (restWires dim (gapWires dim cb (cb + pprM k)))
      (fun z ↦ setRegN (pprQ pp k z) cb (cb + pprM k - cb) 0) := by
  have hm : wsum (relW k) k = pprM k := relBandWidth k
  have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  have hpre_addr : ∀ z j, j < k → (pprPreN ab pp k cb z).testBit (ab + j) =
      (getRegN z ab k).testBit j := by
    intro z j hj
    unfold pprPreN
    rw [testBit_setRegN, if_neg (by omega), testBit_setRegN, if_neg (by omega),
      testBit_getRegN, decide_eq_true hj, Bool.true_and]
  have hpre_pp : ∀ z S, S < 2 ^ k → (pprPreN ab pp k cb z).testBit (pp + S) =
      ppUpto (getRegN z ab k) S k := by
    intro z S hS
    unfold pprPreN
    rw [testBit_setRegN, if_neg (by omega), testBit_setRegN, if_pos ⟨by omega, by omega⟩,
      show pp + S - pp = S by omega, testBit_ppWordN k _ S hS]
  have hpre_rec : ∀ z j, j < wsum (relW k) k → (pprPreN ab pp k cb z).testBit (cb + j) = false := by
    intro z j hj
    rw [hm] at hj
    unfold pprPreN
    rw [testBit_setRegN, if_pos ⟨by omega, by omega⟩, Nat.zero_testBit]
  have hbits : ∀ z q, q < dim → relAct k ab pp (Nat.testBit (pprPreN ab pp k cb z)) q =
      (setRegN (pprQ pp k z) cb (cb + pprM k - cb) 0).testBit q := by
    intro z q _
    by_cases hin : pp ≤ q ∧ q < pp + 2 ^ k
    · rw [show q = pp + (q - pp) by omega,
        FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_clears_pp_at_every_k k ab pp
          (getRegN z ab k) (q - pp) hsep _ (by omega) (fun S hS ↦ hpre_pp z S hS)
          (fun j hj ↦ hpre_addr z j hj)]
      unfold pprQ
      rw [testBit_setRegN, if_neg (by omega), testBit_setRegN, if_pos ⟨by omega, by omega⟩,
        Nat.zero_testBit]
    · rw [relAct_off k ab pp hsep _ q (fun ⟨S, hS, he⟩ ↦ hin ⟨by omega, by omega⟩)]
      unfold pprPreN pprQ
      by_cases hr : cb ≤ q ∧ q < cb + pprM k
      · rw [testBit_setRegN, if_pos hr, testBit_setRegN, if_pos ⟨hr.1, by omega⟩]
      · rw [testBit_setRegN, if_neg hr, testBit_setRegN, if_neg hin, testBit_setRegN,
          if_neg (by omega), testBit_setRegN, if_neg hin]
  intro z z' _ _
  have hmix := FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix dim
    ((List.range (wsum (relW k) k)).map (fun j ↦ cb + j))
    (restWires dim (gapWires dim cb (cb + pprM k))) (fun w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hj
      rw [hm] at this
      exact (mem_gapRest (by omega) _).mpr ⟨by omega, by omega⟩)
    (outerOf dim (relAct k ab pp (Nat.testBit (pprPreN ab pp k cb z)))
      (relAct k ab pp (Nat.testBit (pprPreN ab pp k cb z'))))
  rw [List.length_map, List.length_range] at hmix
  rw [word_outer, release_pair dim k ab pp cb hsep hcb (by rw [hm]; exact hcbd) _ _
      (getRegN z ab k) (getRegN z' ab k) (hpre_addr z) (hpre_addr z') (hpre_pp z) (hpre_pp z')
      (hpre_rec z) (hpre_rec z'), hmix]
  congr 1
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [f_to_vec_congr dim _ _ (hbits z),
    f_to_vec_congr dim _ _ (hbits z')]

/-! ### The row -/

def pprHI : SExpr :=
  (SExpr.var "cb").add ((((SExpr.lit 2).pow (.var "k")).sub (.var "k")).sub (.lit 1))

def pprPreE : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "ppBase", (SExpr.lit 2).pow (.var "k"),
      .app "ppWord" [.var "k", .app "getReg" [.var "z", .var "addrBase", .var "k"]]],
    .var "cb", (((SExpr.lit 2).pow (.var "k")).sub (.var "k")).sub (.lit 1), .lit 0]

def pprQE : SExpr := .app "setReg" [.var "z", .var "ppBase", (SExpr.lit 2).pow (.var "k"), .lit 0]

theorem ppr_binders : newPPR.binders = [("α", none)] := rfl
theorem ppr_assumes : newPPR.assumes = some { ket := fullKet pprPreE } := rfl
theorem ppr_ensures : newPPR.ensures = some { ket := gapKet (.var "cb") pprHI pprQE } := rfl

abbrev pprBinds (dim k ab pp cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("k", k), ("addrBase", ab), ("ppBase", pp), ("cb", cb)]

theorem pprM_value (F : Nat) (cc : Ctx) {k : Nat} (hk : cc.lookupVar "k" = (k : ℂ)) :
    SExpr.evalF newDefs F cc ((((SExpr.lit 2).pow (.var "k")).sub (.var "k")).sub (.lit 1)) =
      (pprM k : ℂ) :=
  valN_sub _ _ _ _ _ (2 ^ k - k) 1
    (valN_sub _ _ _ _ _ (2 ^ k) k (valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hk)) (valN_var _ _ _ _ _ hk) (Nat.lt_two_pow_self).le)
    (evalF_lit_any _ _ _ _) (by have := (Nat.lt_two_pow_self (n := k)); omega)

theorem pprPreE_value (F : Nat) (cc : Ctx) {k ab pp cb z : Nat}
    (hk : cc.lookupVar "k" = (k : ℂ)) (ha : cc.lookupVar "addrBase" = (ab : ℂ))
    (hp : cc.lookupVar "ppBase" = (pp : ℂ)) (hc : cc.lookupVar "cb" = (cb : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 5) cc pprPreE = (pprPreN ab pp k cb z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 4) cc _ _ _ _ _ cb (pprM k) 0
    (ppPostE_value F cc hk ha hp hz) (valN_var _ _ _ _ _ hc) (pprM_value _ cc hk)
    (evalF_lit_any _ _ _ _)

theorem pprQE_value (F : Nat) (cc : Ctx) {k pp z : Nat}
    (hk : cc.lookupVar "k" = (k : ℂ)) (hp : cc.lookupVar "ppBase" = (pp : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 5) cc pprQE = (pprQ pp k z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 4) cc _ _ _ _ z pp (2 ^ k) 0
    (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ hp)
    (valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hk)) (evalF_lit_any _ _ _ _)

theorem pprHI_value (F : Nat) (cc : Ctx) {k cb : Nat} (hk : cc.lookupVar "k" = (k : ℂ))
    (hc : cc.lookupVar "cb" = (cb : ℂ)) :
    SExpr.evalF newDefs F cc pprHI = ((cb + pprM k : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc) (pprM_value F cc hk)

structure PPRGeom (dim k ab pp cb : Nat) : Prop where
  hsep : ab + k ≤ pp
  hdim : pp + 2 ^ k ≤ dim
  hcb : pp + 2 ^ k ≤ cb
  hcbd : cb + pprM k ≤ dim

theorem ppr_geom (F : Nat) (c : Ctx) {dim k ab pp cb : Nat}
    (hc : Binds c (pprBinds dim k ab pp cb))
    (hr : SProp'.holds newDefs F c newPPR.requires) : PPRGeom dim k ab pp cb := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have vk := valN_var newDefs F c _ _ (hc.get "k" k)
  have vp := valN_var newDefs F c _ _ (hc.get "ppBase" pp)
  have vpw := evalF_add_nat _ _ _ _ _ _ _ vp (valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) vk)
  exact ⟨le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (hc.get "addrBase" ab)) vk) vp h1,
    le_of_holds _ _ _ _ _ _ _ vpw (valN_var _ _ _ _ _ (hc.get "dim" dim)) h2,
    le_of_holds _ _ _ _ _ _ _ vpw (valN_var _ _ _ _ _ (hc.get "cb" cb)) h3,
    le_of_holds _ _ _ _ _ _ _ (pprHI_value F c (hc.get "k" k) (hc.get "cb" cb))
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) h4⟩

theorem ppr_req (F : Nat) (c : Ctx) {dim k ab pp cb : Nat}
    (hc : Binds c (pprBinds dim k ab pp cb)) (G : PPRGeom dim k ab pp cb) :
    SProp'.holds newDefs F c newPPR.requires := by
  have vk := valN_var newDefs F c _ _ (hc.get "k" k)
  have vp := valN_var newDefs F c _ _ (hc.get "ppBase" pp)
  have vpw := evalF_add_nat _ _ _ _ _ _ _ vp (valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) vk)
  exact ⟨holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (hc.get "addrBase" ab)) vk) vp G.hsep,
    holds_le _ _ _ _ _ _ _ vpw (valN_var _ _ _ _ _ (hc.get "dim" dim)) G.hdim,
    holds_le _ _ _ _ _ _ _ vpw (valN_var _ _ _ _ _ (hc.get "cb" cb)) G.hcb,
    holds_le _ _ _ _ _ _ _ (pprHI_value F c (hc.get "k" k) (hc.get "cb" cb))
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) G.hcbd⟩

theorem ppr_block (F dim k ab pp cb : Nat) (c : Ctx) (hc : Binds c (pprBinds dim k ab pp cb)) :
    Block newPPR newDefs (F + 5) c dim (ppReleaseCom dim k ab pp cb lamCZ) := by
  have hx := fun g z ↦ hc.word (by simp) g z
  by_cases hG : PPRGeom dim k ab pp cb
  · exact block_of_margAction newPPR newDefs (F + 5) dim c _ pprPreE (.var "cb") pprHI pprQE
      (pprPreN ab pp k cb) (pprQ pp k) cb (cb + pprM k) ppr_binders ppr_assumes ppr_ensures
      (hc.get "dim" dim) (by omega) hG.hcbd
      (fun g _ z ↦ pprPreE_value F _ ((hx g z).get "k" k) ((hx g z).get "addrBase" ab)
        ((hx g z).get "ppBase" pp) ((hx g z).get "cb" cb) (wordVar c g z))
      (fun g _ z ↦ pprQE_value F _ ((hx g z).get "k" k) ((hx g z).get "ppBase" pp)
        (wordVar c g z))
      (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
      (fun g _ z ↦ pprHI_value _ _ ((hx g z).get "k" k) ((hx g z).get "cb" cb))
      (fun _ _ ↦ ppr_margAction hG.hsep hG.hcb hG.hcbd)
  · exact block_of_not_req newPPR newDefs (F + 5) dim c _ ppr_binders
      (fun g hr ↦ hG (ppr_geom (F + 5) _ (hc.amp g) hr))

/-- **`powerProductRelease`, the parsed call and its row.** -/
theorem ppr_parsedCall (F G dim k ab pp cb : Nat) (c : Ctx)
    (hc : Binds c (pprBinds dim k ab pp cb)) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 10) env
        (Circ.call "powerProductRelease" [GExpr.lit k, GExpr.lit ab, GExpr.lit pp, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newPPR newDefs (F + 5) c dim C :=
  ⟨_, ppr_lower dim k ab pp cb G aenv env venv, ppr_block F dim k ab pp cb c hc⟩

/-- the `powerProductRelease` row's marginal action, read from the row alone -/
theorem ppr_rowAction (F dim k ab pp cb : Nat) (c : Ctx) (hc : Binds c (pprBinds dim k ab pp cb))
    (G : PPRGeom dim k ab pp cb) (C : BaseCom dim) (hrow : Block newPPR newDefs (F + 5) c dim C) :
    MargAction C (pprPreN ab pp k cb) (restWires dim (gapWires dim cb (cb + pprM k)))
      (fun z ↦ setRegN (pprQ pp k z) cb (cb + pprM k - cb) 0) := by
  have hx := fun g z ↦ hc.word (by simp) g z
  exact margAction_of_gapBlock newPPR newDefs (F + 5) dim c C pprPreE (.var "cb") pprHI pprQE
    (pprPreN ab pp k cb) (pprQ pp k) cb (cb + pprM k) ppr_binders ppr_assumes ppr_ensures
    (hc.get "dim" dim) (by omega) G.hcbd
    (fun g _ z ↦ pprPreE_value F _ ((hx g z).get "k" k) ((hx g z).get "addrBase" ab)
      ((hx g z).get "ppBase" pp) ((hx g z).get "cb" cb) (wordVar c g z))
    (fun g _ z ↦ pprQE_value F _ ((hx g z).get "k" k) ((hx g z).get "ppBase" pp)
      (wordVar c g z))
    (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
    (fun g _ z ↦ pprHI_value _ _ ((hx g z).get "k" k) ((hx g z).get "cb" cb))
    (fun g ↦ ppr_req (F + 5) _ (hc.amp g) G) hrow

#verify_clean ppr_parsedCall
#verify_clean ppr_rowAction

end GEFullStatePilot
