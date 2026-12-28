import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Uma

/-!
# Full-state row of `relocUmaChainRev` from the `cuccaroUMA` contract

This module parses the `relocUmaChainRev` gadget of `GE2021.prog` and proves its row using only
`uma_parsedCall` for each trip's command. The row starts where the `relocMajChain` row ends and ends
at the sum word `addQ`; the UMA ripple (`umaInv`, `umaInv_final`, `uchain_bits`) is about the spec
map and the arithmetic carry. The parent's loop is lowered to opaque calls in `uchain_parsedCall`.
-/

set_option autoImplicit false

/-! ## `relocUmaChainRev` from the `cuccaroUMA` contract only

The reverse chain's row starts where `relocMajChain`'s row ends (`majChainWord`) and ends at the
sum word `addWord`. Each trip's command comes from `uma_parsedCall` alone; the ripple below is
about the spec map `umaSpec` and the arithmetic carry `carryB`. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.SharedArithLeaves (MCtx)
open FormalRV.Audit.GidneyEkera2021.SharedArithLeaves (MGeom mReq)
open FormalRV.Audit.GidneyEkera2021.SharedRelocChains (umaSpec umaA ctxOf3 ctxOf3_ctx
  umaCell_geom)
open FormalRV.Audit.SharedGadgets.RelocMajRow (Layout)
open FormalRV.Audit.SharedGadgets.RelocWords (middleN carryB adder_carry_eq_carryB)
open FormalRV.QParamSpec.BasisCarryTree (testBit_add_eq_carry_xor carryAtB_eq_adder_carry)
open FormalRV.Core.Boolean (majority)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

qparmspec_def newUmaChain from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "relocUmaChainRev"

def addQ : SExpr := .app "addWord" [.var "n", .var "accBase", .var "addBase", chainP]

theorem uchain_binders : newUmaChain.binders = [("α", none)] := rfl
theorem uchain_assumes : newUmaChain.assumes = some { ket := fullKet chainQ } := rfl
theorem uchain_ensures : newUmaChain.ensures = some { ket := fullKet addQ } := rfl
theorem uchain_requires : newUmaChain.requires = newChain.requires := rfl

/-! ### The sum word -/

theorem new_add_lookup : newDefs.find? (fun p => p.1 == "addWord") =
    some ("addWord", { params := ["n", "accBase", "addBase", "z"], body := addBody }) := rfl

theorem addQ_value (F : Nat) (c : Ctx) {dim n accBase addBase : Nat}
    (h : ChainCtx c dim n accBase addBase) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 8) c addQ =
      (addN n accBase addBase (setRegN z (addBase + n) 1 0) : ℂ) := by
  rw [addQ, evalF_app_any newDefs (F + 7) c "addWord" "addWord" _ _ new_add_lookup]
  apply addBody_value newDefs new_setReg_lookup new_getReg_lookup
  · simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.n]
  · simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.acc]
  · simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.add]
  · simp [Ctx.lookupVar, chainP_value (F + 6) c h z hz]

theorem chainN_lt {dim n accBase addBase w : Nat} (L : Layout dim n accBase addBase)
    (hw : w < 2 ^ dim) : chainN n accBase addBase w < 2 ^ dim := by
  have := L.sep; have := L.fits
  unfold chainN
  exact setRegN_lt (setRegN_lt (setRegN_lt hw (by omega)) (by omega)) (by omega)

/-! ### The UMA ripple on the spec map alone

After `k` reverse trips (positions `n-1 … n-k` done) `umaInv … k f` holds the sum bits and the
restored addend above `n-k`, the carry `carry(n-k)` just below, the MAJ encoding further down,
and `f` off the three bands. -/

theorem sum_bit (x y i : Nat) :
    (x + y).testBit i = xor (xor (carryB i x y) (x.testBit i)) (y.testBit i) := by
  rw [testBit_add_eq_carry_xor, carryAtB_eq_adder_carry, adder_carry_eq_carryB]

theorem uma_bool (c xb yb : Bool) :
    xor (majority c xb yb) (xor c yb && xor xb yb) = yb ∧
    xor (xor c yb) (xor (majority c xb yb) (xor c yb && xor xb yb)) = c ∧
    xor (xor xb yb) (xor (xor c yb) (xor (majority c xb yb) (xor c yb && xor xb yb))) =
      xor (xor c xb) yb := by
  cases c <;> cases xb <;> cases yb <;> decide

theorem umaA_last {n addBase k : Nat} (h : n - 1 - k = 0) : umaA n addBase k = addBase + n := by
  unfold umaA; exact ite_eq_left h

theorem umaA_mid {n addBase k : Nat} (h : ¬n - 1 - k = 0) :
    umaA n addBase k = addBase + (n - 1 - k - 1) := by
  unfold umaA; exact ite_eq_right h

def umaInv (n accBase addBase x y k : Nat) (f : BasisFn) : BasisFn := fun q ↦
  if q = addBase + n then (if k = n then false else y.testBit 0)
  else if accBase ≤ q ∧ q < accBase + n then
    (if n - k ≤ q - accBase then (x + y).testBit (q - accBase)
     else xor (x.testBit (q - accBase)) (y.testBit (q - accBase)))
  else if addBase ≤ q ∧ q < addBase + n then
    (if n - k ≤ q - addBase then y.testBit (q - addBase)
     else if q - addBase + 1 = n - k then carryB (n - k) x y
     else xor (carryB (q - addBase + 1) x y) (y.testBit (q - addBase + 1)))
  else f q

theorem umaInv_step {n accBase addBase x y k : Nat} (f : BasisFn) (hsep : accBase + n ≤ addBase)
    (hk : k < n) :
    umaSpec (umaA n addBase k) (accBase + (n - 1 - k)) (addBase + (n - 1 - k))
        (umaInv n accBase addBase x y k f) =
      umaInv n accBase addBase x y (k + 1) f := by
  have hA : umaInv n accBase addBase x y k f (umaA n addBase k) =
      xor (carryB (n - 1 - k) x y) (y.testBit (n - 1 - k)) := by
    by_cases h0 : n - 1 - k = 0
    · rw [umaA_last h0]
      unfold umaInv
      rw [ite_eq_left rfl, ite_eq_right (show ¬(k = n) by omega), h0, carryB_zero]
      cases y.testBit 0 <;> rfl
    · rw [umaA_mid h0]
      unfold umaInv
      rw [ite_eq_right (show ¬(addBase + (n - 1 - k - 1) = addBase + n) by omega),
        ite_eq_right (show ¬(accBase ≤ addBase + (n - 1 - k - 1) ∧
          addBase + (n - 1 - k - 1) < accBase + n) by omega),
        ite_eq_left (show addBase ≤ addBase + (n - 1 - k - 1) ∧
          addBase + (n - 1 - k - 1) < addBase + n by omega),
        ite_eq_right (show ¬(n - k ≤ addBase + (n - 1 - k - 1) - addBase) by omega),
        ite_eq_right (show ¬(addBase + (n - 1 - k - 1) - addBase + 1 = n - k) by omega),
        show addBase + (n - 1 - k - 1) - addBase + 1 = n - 1 - k by omega]
  have hB : umaInv n accBase addBase x y k f (accBase + (n - 1 - k)) =
      xor (x.testBit (n - 1 - k)) (y.testBit (n - 1 - k)) := by
    unfold umaInv
    rw [ite_eq_right (show ¬(accBase + (n - 1 - k) = addBase + n) by omega),
      ite_eq_left (show accBase ≤ accBase + (n - 1 - k) ∧ accBase + (n - 1 - k) <
      accBase + n by omega),
      ite_eq_right (show ¬(n - k ≤ accBase + (n - 1 - k) - accBase) by omega),
        Nat.add_sub_cancel_left]
  have hC : umaInv n accBase addBase x y k f (addBase + (n - 1 - k)) = carryB (n - k) x y := by
    unfold umaInv
    rw [ite_eq_right (show ¬(addBase + (n - 1 - k) = addBase + n) by omega),
      ite_eq_right (show ¬(accBase ≤ addBase + (n - 1 - k) ∧ addBase + (n - 1 - k) < accBase + n)
        by omega),
      ite_eq_left (show addBase ≤ addBase + (n - 1 - k) ∧ addBase + (n - 1 - k) < addBase + n
        by omega),
      ite_eq_right (show ¬(n - k ≤ addBase + (n - 1 - k) - addBase) by omega),
      ite_eq_left (show addBase + (n - 1 - k) - addBase + 1 = n - k by omega)]
  have hmaj : carryB (n - k) x y =
      majority (carryB (n - 1 - k) x y) (x.testBit (n - 1 - k)) (y.testBit (n - 1 - k)) := by
    rw [majority_carry]; congr 1; omega
  funext q
  unfold umaSpec
  rw [hA, hB, hC, hmaj]
  by_cases qc : q = addBase + (n - 1 - k)
  · subst qc
    rw [FormalRV.Core.update_eq, (uma_bool _ _ _).1]
    unfold umaInv
    rw [ite_eq_right (show ¬(addBase + (n - 1 - k) = addBase + n) by omega),
      ite_eq_right (show ¬(accBase ≤ addBase + (n - 1 - k) ∧ addBase + (n - 1 - k) < accBase + n)
        by omega),
      ite_eq_left (show addBase ≤ addBase + (n - 1 - k) ∧ addBase + (n - 1 - k) < addBase + n
        by omega),
      ite_eq_left (show n - (k + 1) ≤ addBase + (n - 1 - k) - addBase by omega),
      Nat.add_sub_cancel_left]
  rw [FormalRV.Core.update_neq _ _ _ _ qc]
  by_cases qb : q = accBase + (n - 1 - k)
  · subst qb
    rw [FormalRV.Core.update_eq, (uma_bool _ _ _).2.2, ← sum_bit]
    unfold umaInv
    rw [ite_eq_right (show ¬(accBase + (n - 1 - k) = addBase + n) by omega),
      ite_eq_left (show accBase ≤ accBase + (n - 1 - k) ∧ accBase + (n - 1 - k) <
      accBase + n by omega),
      ite_eq_left (show n - (k + 1) ≤ accBase + (n - 1 - k) - accBase by omega),
      Nat.add_sub_cancel_left]
  rw [FormalRV.Core.update_neq _ _ _ _ qb]
  by_cases qa : q = umaA n addBase k
  · subst qa
    rw [FormalRV.Core.update_eq, (uma_bool _ _ _).2.1]
    by_cases h0 : n - 1 - k = 0
    · rw [umaA_last h0, h0, carryB_zero]
      unfold umaInv
      rw [ite_eq_left rfl, ite_eq_left (show k + 1 = n by omega)]
    · rw [umaA_mid h0]
      unfold umaInv
      rw [ite_eq_right (show ¬(addBase + (n - 1 - k - 1) = addBase + n) by omega),
        ite_eq_right (show ¬(accBase ≤ addBase + (n - 1 - k - 1) ∧
          addBase + (n - 1 - k - 1) < accBase + n) by omega),
        ite_eq_left (show addBase ≤ addBase + (n - 1 - k - 1) ∧
          addBase + (n - 1 - k - 1) < addBase + n by omega),
        ite_eq_right (show ¬(n - (k + 1) ≤ addBase + (n - 1 - k - 1) - addBase) by omega),
        ite_eq_left (show addBase + (n - 1 - k - 1) - addBase + 1 = n - (k + 1) by omega)]
      congr 1; omega
  rw [FormalRV.Core.update_neq _ _ _ _ qa]
  have qa' : q ≠ (if n - 1 - k = 0 then addBase + n else addBase + (n - 1 - k - 1)) := qa
  unfold umaInv
  split_ifs at qa' ⊢ <;> first | rfl | (exfalso; omega)

theorem umaInv_fold {n accBase addBase x y : Nat} (f : BasisFn) (hsep : accBase + n ≤ addBase)
    (m : Nat) (hm : m ≤ n) :
    (List.range m).foldl (fun g k ↦
        umaSpec (umaA n addBase k) (accBase + (n - 1 - k)) (addBase + (n - 1 - k)) g)
        (umaInv n accBase addBase x y 0 f) = umaInv n accBase addBase x y m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      umaInv_step f hsep (by omega)]

/-- before any trip the invariant is the MAJ chain's word -/
theorem umaInv_zero {n accBase addBase : Nat} (hsep : accBase + n ≤ addBase) (hpos : 0 < n)
    (w : Nat) :
    umaInv n accBase addBase (getRegN w accBase n) (getRegN w addBase n) 0
        (Nat.testBit (chainN n accBase addBase w)) =
      Nat.testBit (chainN n accBase addBase w) := by
  have hy : getRegN w addBase n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  funext q
  unfold umaInv
  conv_rhs => rw [chainN_bit hsep w q]
  by_cases h1 : q = addBase + n
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (show ¬(0 = n) by omega)]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : accBase ≤ q ∧ q < accBase + n
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (show ¬(n - 0 ≤ q - accBase) by omega)]
    exact (Nat.testBit_xor _ _ _).symm
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : addBase ≤ q ∧ q < addBase + n
  · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_right (show ¬(n - 0 ≤ q - addBase) by omega),
      middleN, testBit_bitWord _ n _ (show q - addBase < n by omega)]
    by_cases h4 : q - addBase + 1 = n - 0
    · have e : q - addBase + 1 = n := by omega
      rw [ite_eq_left h4]
      simp only [e, Nat.sub_zero, Nat.testBit_lt_two_pow hy, Bool.xor_false]
    · rw [ite_eq_right h4]
  · rw [ite_eq_right h3, ite_eq_right h3, chainN_bit hsep w q, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h3]

/-- after all `n` trips the invariant is the sum word -/
theorem umaInv_final {n accBase addBase : Nat} (hsep : accBase + n ≤ addBase) (w q : Nat)
    (hc : w.testBit (addBase + n) = false) :
    umaInv n accBase addBase (getRegN w accBase n) (getRegN w addBase n) n
        (Nat.testBit (chainN n accBase addBase w)) q =
      (addN n accBase addBase w).testBit q := by
  unfold umaInv addN
  rw [testBit_setRegN]
  by_cases h1 : q = addBase + n
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (show ¬(accBase ≤ addBase + n ∧ addBase + n < accBase + n) by omega), hc]
  rw [ite_eq_right h1]
  by_cases h2 : accBase ≤ q ∧ q < accBase + n
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left (show n - n ≤ q - accBase by omega)]
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : addBase ≤ q ∧ q < addBase + n
  · rw [ite_eq_left h3, ite_eq_left (show n - n ≤ q - addBase by omega), testBit_getRegN,
      decide_eq_true (show q - addBase < n by omega), Bool.true_and,
      show addBase + (q - addBase) = q by omega]
  · rw [ite_eq_right h3, chainN_bit hsep w q, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem umaN_bits {dim : Nat} (w a b cin : Nat) (G : MGeom dim a b cin) :
    Nat.testBit (umaN w a b cin) = umaSpec a b cin (Nat.testBit w) :=
  funext fun q ↦ (uma_bits w a b cin G.ab G.ac G.bc q).symm

/-- the reverse trip-`k` cell's word map -/
def umaStep (n accBase addBase k w : Nat) : Nat :=
  umaN w (umaA n addBase k) (accBase + (n - 1 - k)) (addBase + (n - 1 - k))

theorem ufold_bits {dim n accBase addBase : Nat} (L : Layout dim n accBase addBase) (m : Nat)
    (hm : m ≤ n) (w : Nat) :
    Nat.testBit (foldWord (umaStep n accBase addBase) m w) =
      (List.range m).foldl (fun g k ↦
        umaSpec (umaA n addBase k) (accBase + (n - 1 - k)) (addBase + (n - 1 - k)) g)
        (Nat.testBit w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldWord_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← ih (by omega), umaStep, umaN_bits _ _ _ _ (umaCell_geom L m (by omega))]

theorem uchain_bits {dim n accBase addBase : Nat} (L : Layout dim n accBase addBase) (w : Nat)
    (hc : w.testBit (addBase + n) = false) :
    foldWord (umaStep n accBase addBase) n (chainN n accBase addBase w) =
      addN n accBase addBase w := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [ufold_bits L n le_rfl, ← umaInv_zero L.sep L.positive w, umaInv_fold _ L.sep n le_rfl,
    umaInv_final L.sep w q hc]

theorem umaN_lt {dim a b cin w : Nat} (G : MGeom dim a b cin) (hw : w < 2 ^ dim) :
    umaN w a b cin < 2 ^ dim := by
  apply lt_of_bits
  intro q hq
  rw [← uma_bits w a b cin G.ab G.ac G.bc q, umaSpec]
  have := G.ha; have := G.hb; have := G.hc
  rw [FormalRV.Core.update_neq _ _ _ _ (by omega),
    FormalRV.Core.update_neq _ _ _ _ (by omega),
    FormalRV.Core.update_neq _ _ _ _ (by omega)]
  exact Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) hq))

/-! ### The parent's own loop, lowered to opaque calls -/

theorem uma_cell_elab (F n accBase addBase k : Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt geGadgets aenv (F + 5) (("k", 0 + k) :: env)
      (Circ.ite (GPred.isZero
          (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k")))
        (Circ.call "cuccaroUMA"
          [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)
        (Circ.call "cuccaroUMA"
          [GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 2))
             (GExpr.var "k"),
           GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit accBase) (GExpr.lit n)) (GExpr.lit 1))
             (GExpr.var "k"),
           GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 1))
             (GExpr.var "k")] MapExpr.idM)) =
      elabAt geGadgets aenv (F + 4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroUMA" [GExpr.lit (umaA n addBase k), GExpr.lit (accBase + (n - 1 - k)),
          GExpr.lit (addBase + (n - 1 - k))] MapExpr.idM) := by
  rw [FormalRV.QParam.elab_ite]
  by_cases hk : n - 1 - k = 0
  · rw [ite_eq_left (by simp [GPred.eval, nexpr_eval]; omega)]
    exact call3_args "cuccaroUMA" ⟨_, rfl⟩ rfl (F + 3) aenv _ _ _ _ _
      (by rw [umaA_last hk]; simp [nexpr_eval]; omega)
  · rw [ite_eq_right (by simp [GPred.eval, nexpr_eval]; omega)]
    exact call3_args "cuccaroUMA" ⟨_, rfl⟩ rfl (F + 3) aenv _ _ _ _ _
      (by rw [umaA_mid hk]; simp [nexpr_eval]; omega)

/-- the parent's `requires` at any context binding the same parameters -/
theorem chain_requires_of (F : Nat) (c : Ctx) {dim n accBase addBase : Nat}
    (h : ChainCtx c dim n accBase addBase) (L : Layout dim n accBase addBase) :
    SProp'.holds newDefs F c newChain.requires := by
  rw [chain_requires]
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.n) L.positive,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.acc)
      (valN_var _ _ _ _ _ h.n)) (valN_var _ _ _ _ _ h.add) L.sep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ h.add) (valN_var _ _ _ _ _ h.n)) (evalF_lit_any _ _ _ _))
      (valN_var _ _ _ _ _ h.dim) L.fits⟩

/-- **`relocUmaChainRev` from the UMA row.** -/
theorem uchain_parsedCall (F dim n accBase addBase : Nat) (c : Ctx)
    (hc : ChainCtx c dim n accBase addBase) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newUmaChain newDefs (F + 8) c dim C := by
  have hcall := fun k ↦ uma_parsedCall F F dim (umaA n addBase k) (accBase + (n - 1 - k))
    (addBase + (n - 1 - k))
    (ctxOf3 c dim (umaA n addBase k) (accBase + (n - 1 - k)) (addBase + (n - 1 - k)))
    (ctxOf3_ctx _ _ _ _ _) aenv (("k", 0 + k) :: env) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range n).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM) =
        unrollAsc (fun k ↦ elabAt geGadgets aenv (F + 5) (("k", 0 + k) :: env)
          (Circ.ite (GPred.isZero
              (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k")))
            (Circ.call "cuccaroUMA"
              [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase,
               GExpr.lit addBase] MapExpr.idM)
            (Circ.call "cuccaroUMA"
              [GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 2))
                 (GExpr.var "k"),
               GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit accBase) (GExpr.lit n)) (GExpr.lit 1))
                 (GExpr.var "k"),
               GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 1))
                 (GExpr.var "k")] MapExpr.idM))) (n - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
    intro k
    rw [uma_cell_elab]
    exact hlow k
  · apply block_of_pairAction newUmaChain newDefs (F + 8) dim c _ chainQ addQ
      (fun z ↦ chainN n accBase addBase (setRegN z (addBase + n) 1 0))
      (fun z ↦ addN n accBase addBase (setRegN z (addBase + n) 1 0))
      uchain_binders uchain_assumes uchain_ensures hc.dim
    · intro g z
      exact chainQ_value F _ (hc.word g z) z (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
    · intro g z
      exact addQ_value F _ (hc.word g z) z (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
    · intro g hreq
      rw [uchain_requires] at hreq
      have L := chain_layout _ _ (hc.amp g) hreq
      have cells : ∀ k, k < n → PairAction (Cm k) id
          (fun z ↦ word dim (umaStep n accBase addBase k z)) := by
        intro k hk
        have G := umaCell_geom L k hk
        have hk3 := ctxOf3_ctx c dim (umaA n addBase k) (accBase + (n - 1 - k))
          (addBase + (n - 1 - k))
        refine pairAction_of_block newUma newDefs (F + 6) dim _ (Cm k) (.var "z") umaE id
          (fun z ↦ umaN z (umaA n addBase k) (accBase + (n - 1 - k)) (addBase + (n - 1 - k)))
          uma_binders uma_assumes uma_ensures hk3.dim ?_ ?_ ?_ (hrow k)
        · intro g' z
          exact valN_var _ _ _ _ _ (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
        · intro g' z
          have h := mctx_word _ hk3 g' z
          exact umaE_value F _ z _ _ _ (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
            h.a h.b h.cin
        · intro g'
          have h := hk3.amps g'
          rw [uma_requires]
          exact ⟨holds_ne _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.a) (valN_var _ _ _ _ _ h.b) G.ab,
            holds_ne _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.a) (valN_var _ _ _ _ _ h.cin) G.ac,
            holds_ne _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.b) (valN_var _ _ _ _ _ h.cin) G.bc,
            holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.a) (valN_var _ _ _ _ _ h.dim) G.ha,
            holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.b) (valN_var _ _ _ _ _ h.dim) G.hb,
            holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.cin) (valN_var _ _ _ _ _ h.dim) G.hc⟩
      have hloop := PairAction.range Cm (umaStep n accBase addBase) n cells
        (fun k z hk hz ↦ umaN_lt (umaCell_geom L k hk) hz)
      have hpre := hloop.pre (fun z ↦ chainN n accBase addBase (setRegN z (addBase + n) 1 0))
        (fun z hz ↦ chainN_lt L (setRegN_lt hz (by have := L.fits; omega)))
      have hcz : ∀ z, (setRegN z (addBase + n) 1 0).testBit (addBase + n) = false := by
        intro z; rw [testBit_setRegN, ite_eq_left (by omega)]; simp
      intro z z' hz hz'
      rw [hpre z z' hz hz']
      simp only [uchain_bits L _ (hcz z), uchain_bits L _ (hcz z')]

#verify_clean uchain_bits
#verify_clean uchain_parsedCall

end FormalRV.Audit.GidneyEkera2021.FullState
