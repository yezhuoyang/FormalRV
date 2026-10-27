import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.MaskedPhase

/-!
# Full-state row of the `powerProduct` leaf

This module parses the `powerProduct` gadget of `GE2021.prog` and proves its full-state row. The leaf
writes into its clear power-product band the word `ppWordN` whose bit `S` is `ppSpec(k, a, S)` for the
address `a`, and every wire off the band keeps its value (`action_off`, `pp_pairAction`). The row is
`pp_block`, with the parsed call `pp_parsedCall` and the row's action `pp_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The `powerProduct` leaf under its full-state row

The leaf writes, into its clear power-product band, the word whose bit `S` is `ppSpec(k, a, S)`
for the address `a`; every other wire keeps its value. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geDefs ppProd ppUpto ppProd_eq
  ppSpecBody ge_ppSpec_lookup ge_ppSpec_value ppInnerAct ppOuterAct ppFold ppPrefixAct)
open FormalRV.Audit.GidneyEkera2021.SharedRelocChains (ge_bit_lookup)
open FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh (command action whole_pair
  action_bands parsed_call_lower)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open GEWordContract
open Matrix

qparmspec_def newPP from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "powerProduct"

/-! ### The command leaves every wire off its band alone -/

theorem foldl_off {α : Type} (l : List α) (F : α → BasisFn → BasisFn) (q : Nat)
    (hF : ∀ x ∈ l, ∀ g, F x g q = g q) : ∀ g : BasisFn, l.foldl (fun h x ↦ F x h) g q = g q := by
  induction l with
  | nil => intro g; rfl
  | cons x t ih =>
    intro g
    simp only [List.foldl_cons]
    rw [ih (fun y hy ↦ hF y (List.mem_cons_of_mem _ hy)), hF x List.mem_cons_self]

theorem ppOuter_off (ab pp k t : Nat) (ht : 1 + t < k) (g : BasisFn) (q : Nat)
    (hq : q < pp ∨ pp + 2 ^ k ≤ q) : ppOuterAct ab pp t g q = g q := by
  have h1 : 2 ^ (1 + t) + 2 ^ (1 + t) ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 + t + 1 ≤ k by omega)
    rw [pow_succ] at this; omega
  unfold ppOuterAct
  rw [foldl_off (List.range (2 ^ (1 + t) - 1)) (fun s h ↦ ppInnerAct ab pp (1 + t) s h) q
    (fun s hs h ↦ by
      have := List.mem_range.mp hs
      unfold ppInnerAct
      exact update_neq _ _ _ _ (show q ≠ pp + (1 + s) + 2 ^ (1 + t) by omega)),
    update_neq _ _ _ _ (show q ≠ pp + 2 ^ (1 + t) by
      have := Nat.one_le_two_pow (n := 1 + t); omega)]

/-- `powerProduct`'s classical action moves no wire outside its band -/
theorem action_off (ab pp k : Nat) (hk : 0 < k) (f : BasisFn) (q : Nat)
    (hq : q < pp ∨ pp + 2 ^ k ≤ q) : action ab pp k f q = f q := by
  have h2 : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ k by omega); simpa using this
  show ppFold ab pp (k - 1) (ppPrefixAct ab pp f) q = f q
  unfold ppFold
  rw [foldl_off (List.range (k - 1)) (fun t h ↦ ppOuterAct ab pp t h) q
    (fun t ht h ↦ ppOuter_off ab pp k t (by have := List.mem_range.mp ht; omega) h q hq)]
  unfold ppPrefixAct
  rw [update_neq _ _ _ _ (show q ≠ pp + 1 by omega), update_neq _ _ _ _ (show q ≠ pp by omega)]

/-! ### The band word -/

/-- the power-product word of address `a` -/
def ppWordN (k a : Nat) : Nat := maskN (2 ^ k) 0 1 (fun S ↦ ppProd a S k)

theorem ppProd_lt (a S k : Nat) : ppProd a S k < 2 := by
  rw [ppProd_eq]; split <;> decide

theorem testBit_ppWordN (k a S : Nat) (hS : S < 2 ^ k) :
    (ppWordN k a).testBit S = ppUpto a S k := by
  unfold ppWordN
  have h := testBit_maskN_at (2 ^ k) 0 1 (fun S ↦ ppProd a S k) (by decide)
    (fun S ↦ ppProd_lt a S k) S hS
  rw [Nat.zero_add, Nat.one_mul] at h
  rw [h]
  show decide (ppProd a S k = 1) = _
  rw [ppProd_eq]
  cases ppUpto a S k <;> decide

theorem ppWordN_lt (k a : Nat) : ppWordN k a < 2 ^ (2 ^ k) := by
  have h := maskN_lt (2 ^ k) 0 1 (fun S ↦ ppProd a S k) (by decide) (fun S ↦ ppProd_lt a S k)
  simpa using h

/-- the input: the band cleared -/
def ppPreN (pp k z : Nat) : Nat := setRegN z pp (2 ^ k) 0

/-- the output: the band holding the power products of the address -/
def ppPostN (ab pp k z : Nat) : Nat := setRegN z pp (2 ^ k) (ppWordN k (getRegN z ab k))

/-- the command's action on the full machine word -/
theorem pp_pairAction {dim ab pp k : Nat} (hk : 0 < k) (hsep : ab + k ≤ pp)
    (hdim : pp + 2 ^ k ≤ dim) :
    PairAction (command dim ab pp k) (ppPreN pp k) (fun z ↦ word dim (ppPostN ab pp k z)) := by
  have hbits : ∀ z : Nat, ∀ q, q < dim →
      action ab pp k (Nat.testBit (ppPreN pp k z)) q = (ppPostN ab pp k z).testBit q := by
    intro z q _
    by_cases hin : pp ≤ q ∧ q < pp + 2 ^ k
    · obtain ⟨hb, _⟩ := action_bands ab pp k (getRegN z ab k) hk hsep
        (Nat.testBit (ppPreN pp k z))
        (fun s hs ↦ by
          unfold ppPreN
          rw [testBit_setRegN, if_pos ⟨by omega, by omega⟩, Nat.zero_testBit])
        (fun j hj ↦ by
          unfold ppPreN
          rw [testBit_setRegN, if_neg (show ¬(pp ≤ ab + j ∧ ab + j < pp + 2 ^ k) by omega),
            testBit_getRegN, decide_eq_true hj, Bool.true_and])
      have h := hb (q - pp) (by omega)
      rw [show pp + (q - pp) = q by omega] at h
      rw [h]
      unfold ppPostN
      rw [testBit_setRegN, if_pos hin, testBit_ppWordN k _ (q - pp) (by omega)]
    · rw [action_off ab pp k hk _ q (by omega)]
      unfold ppPreN ppPostN
      rw [testBit_setRegN, if_neg hin, testBit_setRegN, if_neg hin]
  intro z z' _ _
  rw [word_outer, whole_pair dim ab pp k hk hsep hdim]
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _ (hbits z),
    FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _ (hbits z')]

/-! ### The define values -/

def ppNames : List String := ["ppSpec", "bit"]

theorem pp_agree : DefAgreeOn geDefs newDefs ppNames := by
  intro nm hnm
  simp only [ppNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl <;> rfl

theorem pp_closed : DefClosedOn geDefs ppNames := by
  intro nm hnm d hd x hx
  simp only [ppNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl
  · rw [ge_ppSpec_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, ppSpecBody, ppNames]
  · rw [ge_bit_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, ppNames]

theorem pp_transfer (F : Nat) (cc : Ctx) (e : SExpr)
    (he : ∀ nm ∈ FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf e, nm ∈ ppNames) :
    SExpr.evalF newDefs F cc e = SExpr.evalF geDefs F cc e :=
  (evalF_defEnv_congr geDefs newDefs ppNames pp_agree pp_closed F e he cc).symm

def ppWordBody : SExpr :=
  .sum "S" ((SExpr.lit 2).pow (.var "k"))
    ((SExpr.app "ppSpec" [.var "k", .var "a", .var "S"]).mul ((SExpr.lit 2).pow (.var "S")))

theorem new_ppWord_lookup : newDefs.find? (fun p => p.1 == "ppWord") =
    some ("ppWord", { params := ["k", "a"], body := ppWordBody }) := rfl

theorem ppWord_value (F : Nat) (c : Ctx) (Ke Ae : SExpr) (k a : Nat)
    (hK : SExpr.evalF newDefs (F + 2) c Ke = (k : ℂ))
    (hA : SExpr.evalF newDefs (F + 2) c Ae = (a : ℂ)) :
    SExpr.evalF newDefs (F + 3) c (.app "ppWord" [Ke, Ae]) = (ppWordN k a : ℂ) := by
  rw [evalF_app_any newDefs (F + 2) c "ppWord" "ppWord" _ _ new_ppWord_lookup]
  simp only [List.map_cons, List.map_nil, hK, hA, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("k", (k : ℂ)) :: ("a", (a : ℂ)) :: c.vars }
  refine (evalF_sum_nat newDefs (F + 2) c' "S" _ _ (2 ^ k)
    (fun S ↦ ppProd a S k * 2 ^ S)
    (by rw [valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)];
        exact toN_cast _)
    (fun S _ ↦ ?_)).trans ?_
  · have hS : (c'.withVar "S" (S : ℂ)).lookupVar "S" = (S : ℂ) := lk_top _ _ _
    have hk : (c'.withVar "S" (S : ℂ)).lookupVar "k" = (k : ℂ) := lk_ne _ (by decide) rfl
    have ha : (c'.withVar "S" (S : ℂ)).lookupVar "a" = (a : ℂ) := lk_ne _ (by decide) rfl
    have happ : SExpr.evalF newDefs (F + 2) (c'.withVar "S" (S : ℂ))
        (.app "ppSpec" [.var "k", .var "a", .var "S"]) = ((ppProd a S k : Nat) : ℂ) := by
      rw [pp_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
        ppNames])]
      exact ge_ppSpec_value F _ k a S (valN_var _ _ _ _ _ hk) (valN_var _ _ _ _ _ ha)
        (valN_var _ _ _ _ _ hS)
    exact valN_mul _ _ _ _ _ _ _ happ
      (valN_pow _ _ _ _ _ 2 S (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hS))
  · unfold ppWordN maskN
    congr 2
    apply List.map_congr_left
    intro S _
    simp

/-! ### The row -/

def ppPreE : SExpr := .app "setReg" [.var "z", .var "ppBase", (SExpr.lit 2).pow (.var "k"), .lit 0]

def ppPostE : SExpr :=
  .app "setReg" [.var "z", .var "ppBase", (SExpr.lit 2).pow (.var "k"),
    .app "ppWord" [.var "k", .app "getReg" [.var "z", .var "addrBase", .var "k"]]]

theorem pp_binders : newPP.binders = [("α", none)] := rfl
theorem pp_assumes : newPP.assumes = some { ket := fullKet ppPreE } := rfl
theorem pp_ensures : newPP.ensures = some { ket := fullKet ppPostE } := rfl

abbrev ppBinds (dim k ab pp : Nat) : List (String × Nat) :=
  [("dim", dim), ("k", k), ("addrBase", ab), ("ppBase", pp)]

theorem ppPreE_value (F : Nat) (cc : Ctx) {k pp z : Nat}
    (hk : cc.lookupVar "k" = (k : ℂ)) (hp : cc.lookupVar "ppBase" = (pp : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc ppPreE = (ppPreN pp k z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 3) cc _ _ _ _ z pp (2 ^ k) 0
    (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ hp)
    (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hk)) (valN_lit _ _ _ _)

theorem ppPostE_value (F : Nat) (cc : Ctx) {k ab pp z : Nat}
    (hk : cc.lookupVar "k" = (k : ℂ)) (ha : cc.lookupVar "addrBase" = (ab : ℂ))
    (hp : cc.lookupVar "ppBase" = (pp : ℂ)) (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc ppPostE = (ppPostN ab pp k z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 3) cc _ _ _ _ z pp (2 ^ k) _
    (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ hp)
    (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hk))
    (ppWord_value F cc _ _ k (getRegN z ab k) (valN_var _ _ _ _ _ hk)
      (getReg_value newDefs new_getReg_lookup (F + 1) cc _ _ _ z ab k (valN_var _ _ _ _ _ hz)
        (valN_var _ _ _ _ _ ha) (valN_var _ _ _ _ _ hk)))

structure PPGeom (dim k ab pp : Nat) : Prop where
  hk : 0 < k
  hsep : ab + k ≤ pp
  hdim : pp + 2 ^ k ≤ dim

theorem pp_geom (F : Nat) (c : Ctx) {dim k ab pp : Nat} (hc : Binds c (ppBinds dim k ab pp))
    (hr : SProp'.holds newDefs F c newPP.requires) : PPGeom dim k ab pp := by
  obtain ⟨h1, h2, h3⟩ := hr
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "k" k)) h1,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "addrBase" ab))
      (valN_var _ _ _ _ _ (hc.get "k" k))) (valN_var _ _ _ _ _ (hc.get "ppBase" pp)) h2,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppBase" pp))
      (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "k" k))))
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) h3⟩

theorem pp_req (F : Nat) (c : Ctx) {dim k ab pp : Nat} (hc : Binds c (ppBinds dim k ab pp))
    (G : PPGeom dim k ab pp) : SProp'.holds newDefs F c newPP.requires :=
  ⟨holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "k" k)) G.hk,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "addrBase" ab))
      (valN_var _ _ _ _ _ (hc.get "k" k))) (valN_var _ _ _ _ _ (hc.get "ppBase" pp)) G.hsep,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppBase" pp))
      (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "k" k))))
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) G.hdim⟩

theorem pp_block (F dim k ab pp : Nat) (c : Ctx) (hc : Binds c (ppBinds dim k ab pp)) :
    Block newPP newDefs (F + 4) c dim (command dim ab pp k) :=
  block_of_pairActionR newPP newDefs (F + 4) dim c _ ppPreE _ (ppPreN pp k)
    (fun z ↦ word dim (ppPostN ab pp k z)) pp_binders pp_assumes pp_ensures (hc.get "dim" dim)
    (fun g _ z ↦ ppPreE_value F _ ((hc.word (by simp) g z).get "k" k)
      ((hc.word (by simp) g z).get "ppBase" pp) (wordVar c g z))
    (fun g _ ↦ fullKet_out1 newDefs (F + 4) dim c ppPostE _ (hc.get "dim" dim) g (fun z ↦
      ppPostE_value F _ ((hc.word (by simp) g z).get "k" k)
        ((hc.word (by simp) g z).get "addrBase" ab) ((hc.word (by simp) g z).get "ppBase" pp)
        (wordVar c g z)))
    (fun g _ ↦ fullKet_wires newDefs (F + 4) dim _ ppPostE (hc.get "dim" dim))
    (fun g hr ↦ by
      have G := pp_geom (F + 4) _ (hc.amp g) hr
      exact pp_pairAction G.hk G.hsep G.hdim)

/-- **`powerProduct`, the parsed call and its row.** -/
theorem pp_parsedCall (F G dim k ab pp : Nat) (c : Ctx) (hc : Binds c (ppBinds dim k ab pp))
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 7) env
        (Circ.call "powerProduct" [GExpr.lit k, GExpr.lit ab, GExpr.lit pp] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ Block newPP newDefs (F + 4) c dim C :=
  ⟨_, parsed_call_lower dim k ab pp G aenv env venv, pp_block F dim k ab pp c hc⟩

/-- the `powerProduct` row's action, read from the row alone -/
theorem pp_rowAction (F dim k ab pp : Nat) (c : Ctx) (hc : Binds c (ppBinds dim k ab pp))
    (G : PPGeom dim k ab pp) (C : BaseCom dim) (hrow : Block newPP newDefs (F + 4) c dim C) :
    PairAction C (ppPreN pp k) (fun z ↦ word dim (ppPostN ab pp k z)) :=
  pairAction_of_blockR newPP newDefs (F + 4) dim c C ppPreE _ (ppPreN pp k) _ pp_binders
    pp_assumes pp_ensures (hc.get "dim" dim)
    (fun g _ z ↦ ppPreE_value F _ ((hc.word (by simp) g z).get "k" k)
      ((hc.word (by simp) g z).get "ppBase" pp) (wordVar c g z))
    (fun g _ ↦ fullKet_out1 newDefs (F + 4) dim c ppPostE _ (hc.get "dim" dim) g (fun z ↦
      ppPostE_value F _ ((hc.word (by simp) g z).get "k" k)
        ((hc.word (by simp) g z).get "addrBase" ab) ((hc.word (by simp) g z).get "ppBase" pp)
        (wordVar c g z)))
    (fun g _ ↦ fullKet_wires newDefs (F + 4) dim _ ppPostE (hc.get "dim" dim))
    (fun g ↦ pp_req (F + 4) _ (hc.amp g) G) hrow

#verify_clean pp_parsedCall
#verify_clean pp_rowAction

end GEFullStatePilot
