import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaTreeWordsGC
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaLocality
import FormalRV.QParamSpec.Hoare.Cells

/-!
# One propagate level of the QCLA tree: the `qclaPLevel` row's facts

This module serves the parsed `qclaPLevel` row, one propagate level `s ≥ 1` of the carry-lookahead tree: the
`qx` band goes from `pTreeWord(s-1, n, p)` to `pTreeWord(s, n, p)` when `b = 0` and back when `b = 1` (the
level is an involution). It defines the define table `de`, the bands `pBand` and `xBand`, the `Layout` and
context `RowCtx`, the cells `pxCells` and window `pxWin`; it proves the level gate's locality
(`pLevelGate_local`), the writers' values (`xWord_value`) and one level on a basis state whose `qx` band
holds the tree word below it (`level_value`, `level_action`). The `Block` row on the lowered gate and its
converse (§5, §6) are not proved in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.CainXu2026.QclaPLevelRow

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (pBase pBase_step pBase_mono pBlock_lt_n pLevelGate
  pLevel_one_value pLevel_up_value pLevelGate_off pLevelGate_involutive pLevelGate_wellTyped
  qclaPLevel_lower_one qclaPLevel_lower_up qcCallPLevel cxGadgets pLevelGate_gIn pBlock_lt
  pBase_zero)
open FormalRV.Audit.CainXu2026.QclaTreeWords

/-! ## §0 The binding and the parse pins -/

/-- the canonical gadget/define environment, one name for every qcla row module -/
abbrev de : DefEnv := FormalRV.Audit.CainXu2026.SemanticProof.cxDefs

def pBand : Band :=
  .strided .q (.var "qb") ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "n"))) (.var "st")
def xBand : Band := .range .q (.var "qx") ((SExpr.var "qx").add (.var "n"))
def xWord (hi lo : SExpr) : SExpr := SExpr.iteCmp CmpOp.eq (.var "b") (.lit 1) hi lo
/-! ## §1 The layout the parsed guard states -/

structure Layout (dim n st qb qx s : Nat) : Prop where
  level : 1 ≤ s
  positive : 0 < n
  stride : 0 < st
  bx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w
  bBound : qb + st * n ≤ dim
  xBound : qx + n ≤ dim

structure RowCtx (c : Ctx) (dim n st qb qx s : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  st : c.lookupVar "st" = (st : ℂ)
  qb : c.lookupVar "qb" = (qb : ℂ)
  qx : c.lookupVar "qx" = (qx : ℂ)
  s : c.lookupVar "s" = (s : ℂ)

theorem RowCtx.bind {c : Ctx} {dim n st qb qx s : Nat} (h : RowCtx c dim n st qb qx s)
    (name : String) (hn : name ∉ ["dim", "n", "st", "qb", "qx", "s"]) (z : ℂ) :
    RowCtx (c.withVar name z) dim n st qb qx s := by
  have hne : ∀ x ∈ ["dim", "n", "st", "qb", "qx", "s"], name ≠ x :=
    fun x hx he => hn (he ▸ hx)
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (hne "dim" (by simp))]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "n" (by simp))]; exact h.n,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "st" (by simp))]; exact h.st,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qb" (by simp))]; exact h.qb,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qx" (by simp))]; exact h.qx,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "s" (by simp))]; exact h.s⟩

/-! ## §2 The cells the two writers state -/

def pxCells (n qb st qx pv xw : Nat) : List (Nat × Bool) :=
  (List.range n).map (fun i => (qb + st * i, Nat.testBit pv i))
    ++ (List.range n).map (fun w => (qx + 1 * w, Nat.testBit xw w))

/-- the window both writers name -/
def pxWin (n qb st qx : Nat) (q : Nat) : Prop :=
  (∃ i, i < n ∧ q = qb + st * i) ∨ (∃ w, w < n ∧ q = qx + w)

theorem pLevelGate_local (n qb st qx m : Nat) :
    WindowLocal (pxWin n qb st qx) (Gate.applyNat (pLevelGate n qb st qx m)) :=
  WindowLocal.ofGIn _ _ (pLevelGate_gIn (pxWin n qb st qx) n qb st qx m
    (fun i hi => Or.inl ⟨i, hi, rfl⟩) (fun w hw => Or.inr ⟨w, hw, rfl⟩))

/-! ## §3 The writers evaluate to those cells -/

/-- the word the parsed `if b = 1 then hi else lo` selects -/
def sel (b hi lo : Nat) : Nat := if b = 1 then hi else lo

theorem xWord_value (F : Nat) (cc : Ctx) (b hi lo : Nat) (Hi Lo : SExpr)
    (hb : cc.lookupVar "b" = (b : ℂ))
    (hhi : SExpr.evalF de F cc Hi = (hi : ℂ)) (hlo : SExpr.evalF de F cc Lo = (lo : ℂ)) :
    SExpr.evalF de F cc (xWord Hi Lo) = (sel b hi lo : ℂ) := by
  unfold xWord sel
  exact valN_iteCmp_eq de F cc _ _ _ _ b 1 _ (valN_var _ _ _ _ _ hb) (valN_lit _ _ _ _)
    (fun h => by rw [if_pos h]; exact hhi) (fun h => by rw [if_neg h]; exact hlo)

theorem px_wires_P (Fc : Nat) (cc : Ctx) (qb st n : Nat) (hst : 0 < st)
    (hqb : cc.lookupVar "qb" = (qb : ℂ)) (hs : cc.lookupVar "st" = (st : ℂ))
    (hn : cc.lookupVar "n" = (n : ℂ)) :
    Band.wires de Fc cc pBand = strideWires qb st n := by
  show Band.wires de Fc cc
    (.strided .q (.var "qb") ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "n")))
      (.var "st")) = _
  rw [wires_strided_q de Fc cc _ _ _ qb (qb + st * n) st (valN_var _ _ _ _ _ hqb)
        (valN_add _ _ _ _ _ qb (st * n) (valN_var _ _ _ _ _ hqb)
          (valN_mul _ _ _ _ _ st n (valN_var _ _ _ _ _ hs) (valN_var _ _ _ _ _ hn)))
        (valN_var _ _ _ _ _ hs) hst,
    show qb + st * n - qb + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]

theorem px_wires_X (Fc : Nat) (cc : Ctx) (qx n : Nat)
    (hqx : cc.lookupVar "qx" = (qx : ℂ)) (hn : cc.lookupVar "n" = (n : ℂ)) :
    Band.wires de Fc cc xBand = strideWires qx 1 n := by
  show Band.wires de Fc cc (.range .q (.var "qx") ((SExpr.var "qx").add (.var "n"))) = _
  rw [wires_range_q de Fc cc _ _ qx (qx + n) (valN_var _ _ _ _ _ hqx)
        (valN_add _ _ _ _ _ qx n (valN_var _ _ _ _ _ hqx) (valN_var _ _ _ _ _ hn)),
    show qx + n - qx = n from by omega]

/-! ## §4 One level, on a basis state whose `qx` band holds the tree word below it -/

theorem pTreeBitB_succ (n pv m w : Nat) :
    pTreeBitB n pv (m + 1) w
      = if pBase n m + 1 ≤ w ∧ w + 1 ≤ pBase n m + n / 2 ^ (m + 1) then
          pSpan pv (2 ^ (m + 1) * (w - pBase n m)) (2 ^ (m + 1))
        else pTreeBitB n pv m w := rfl

theorem pTreeBitB_zero (n pv w : Nat) : pTreeBitB n pv 0 w = false := rfl

/-- levels `≤ m` do not write inside block `m+1` -/
theorem pTreeBitB_fresh (n pv m k : Nat) (_hk : k < n / 2 ^ (m + 1) - 1) :
    pTreeBitB n pv m (pBase n m + 1 + k) = false :=
  pTreeBitB_outside n pv m _ (fun t ht => by
    have := block_below n t m ht
    omega)

theorem level_value (n qb st qx pv m : Nat) (hst : 0 < st) (f : BasisFn)
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit pv i)
    (hx : ∀ w, w < n → f (qx + w) = pTreeBitB n pv m w)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) :
    (∀ i, i < n → Gate.applyNat (pLevelGate n qb st qx m) f (qb + st * i) = Nat.testBit pv i)
    ∧ ∀ w, w < n →
      Gate.applyNat (pLevelGate n qb st qx m) f (qx + w) = pTreeBitB n pv (m + 1) w := by
  refine ⟨fun i hi => ?_, fun w hw => ?_⟩
  · have hoff := pLevelGate_off n qb st qx m f (qb + st * i) (fun k hk => by
      have hlt : pBase n m + (1 + k) < n := pBlock_lt_n n m (1 + k) (by omega)
      intro h
      exact hqbx i hi (pBase n m + (1 + k)) hlt (by omega))
    rw [hoff]
    exact hbits i hi
  · rw [pTreeBitB_succ]
    by_cases hin : pBase n m + 1 ≤ w ∧ w + 1 ≤ pBase n m + n / 2 ^ (m + 1)
    · rw [if_pos hin]
      have hk : w - pBase n m - 1 < n / 2 ^ (m + 1) - 1 := by omega
      rw [show qx + w = qx + pBase n m + 1 + 1 * (w - pBase n m - 1) from by omega]
      cases m with
      | zero =>
          have hn2 : n / 2 ^ 1 = n / 2 := by norm_num
          rw [show pLevelGate n qb st qx 0
              = ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
                  (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1) from rfl]
          simp only [pBase_zero, Nat.add_zero, Nat.sub_zero, Nat.zero_add, hn2] at hk hin ⊢
          rw [pLevel_one_value n qb st qx pv hst f hbits
              (fun j hj => by
                rw [show qx + 1 + j = qx + (1 + j) from by omega, hx (1 + j) (by omega)]
                exact pTreeBitB_zero n pv _)
              (fun i hi j hj => by
                rw [show qx + 1 + j = qx + (1 + j) from by omega]
                exact hqbx i hi (1 + j) (by omega))
              (w - 1) hk (by omega),
            show 1 + (w - 1) = w from by omega]
      | succ T =>
          have hhalf : n / 2 ^ (T + 2) = n / 2 ^ (T + 1) / 2 := by
            rw [show T + 2 = (T + 1) + 1 from by omega, pow_succ, Nat.div_div_eq_div_mul]
          have hk' : w - pBase n (T + 1) - 1 < n / 2 ^ (T + 2) - 1 := hk
          have hup := pLevel_up_value n qx pv T f
            (fun r hr1 hr2 => by
              rw [show qx + pBase n T + r = qx + (pBase n T + r) from by omega,
                hx _ (pBlock_lt_n n T r hr2)]
              exact pTreeBitB_block n pv (T + 1) T r (Nat.lt_succ_self T) hr1 hr2)
            (fun j hj => by
              rw [show qx + pBase n (T + 1) + 1 + j = qx + (pBase n (T + 1) + 1 + j) from by
                  omega,
                hx _ (by
                  have := pBlock_lt_n n (T + 1) (1 + j)
                    (by rw [show T + 1 + 1 = T + 2 from rfl]; omega)
                  omega)]
              exact pTreeBitB_fresh n pv (T + 1) j hj)
            (fun i hi j hj => by
              have h1 : pBase n T + i < pBase n (T + 1) + 1 :=
                pBlock_lt n T (T + 1) i (Nat.lt_succ_self T) hi
              omega)
            (w - pBase n (T + 1) - 1) hk' (by omega)
          rw [show pLevelGate n qb st qx (T + 1)
              = ccxLevel (qx + pBase n T + 2) 2 (qx + pBase n T + 3) 2
                  (qx + pBase n (T + 1) + 1) 1 (n / 2 ^ (T + 2) - 1) from rfl,
            hup, show 1 + (w - pBase n (T + 1) - 1) = w - pBase n (T + 1) from by omega]
    · rw [if_neg hin, pLevelGate_off n qb st qx m f _ (fun k hk => by omega)]
      exact hx w hw

theorem sel_one (hi lo : Nat) : sel 1 hi lo = hi := if_pos rfl
theorem sel_ne {b : Nat} (hb : b ≠ 1) (hi lo : Nat) : sel b hi lo = lo := if_neg hb

/-- the level's action on ANY basis state of the row's `assumes` shape: forward for `b = 0`
by the value lemma, backward for `b = 1` by the involution. -/
theorem level_action (n qb st qx s pv b : Nat) (hst : 0 < st) (hs1 : 1 ≤ s)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) (f : BasisFn)
    (hfb : ∀ i, i < n → f (qb + st * i) = Nat.testBit pv i)
    (hfx : ∀ w, w < n →
      f (qx + w) = Nat.testBit (sel b (pTreeWordN s n pv) (pTreeWordN (s - 1) n pv)) w) :
    (∀ i, i < n →
      Gate.applyNat (pLevelGate n qb st qx (s - 1)) f (qb + st * i) = Nat.testBit pv i)
    ∧ ∀ w, w < n → Gate.applyNat (pLevelGate n qb st qx (s - 1)) f (qx + w)
        = Nat.testBit (sel b (pTreeWordN (s - 1) n pv) (pTreeWordN s n pv)) w := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfx ⊢
  by_cases hb : b = 1
  · subst hb
    rw [sel_one] at hfx
    simp only [sel_one]
    let f₀ : BasisFn := fun q =>
      if qx ≤ q ∧ q < qx + n then pTreeBitB n pv m (q - qx) else f q
    have hf₀b : ∀ i, i < n → f₀ (qb + st * i) = Nat.testBit pv i := by
      intro i hi
      show (if qx ≤ qb + st * i ∧ qb + st * i < qx + n then _ else f (qb + st * i)) = _
      rw [if_neg, hfb i hi]
      rintro ⟨h1, h2⟩
      exact hbx i hi (qb + st * i - qx) (by omega) (by omega)
    have hf₀x : ∀ w, w < n → f₀ (qx + w) = pTreeBitB n pv m w := by
      intro w hw
      show (if qx ≤ qx + w ∧ qx + w < qx + n then pTreeBitB n pv m (qx + w - qx) else _) = _
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    obtain ⟨hgb, hgx⟩ := level_value n qb st qx pv m hst f₀ hf₀b hf₀x hbx
    have hgf₀ : Gate.applyNat (pLevelGate n qb st qx m) f₀ = f := by
      funext q
      by_cases hq : pxWin n qb st qx q
      · rcases hq with ⟨i, hi, rfl⟩ | ⟨w, hw, rfl⟩
        · rw [hgb i hi, hfb i hi]
        · rw [hgx w hw, hfx w hw, pTreeWordN, testBit_bitWord _ n w hw]
      · rw [(pLevelGate_local n qb st qx m).2 f₀ q hq]
        show (if qx ≤ q ∧ q < qx + n then _ else f q) = f q
        rw [if_neg (fun hc => hq (Or.inr ⟨q - qx, by omega, by omega⟩))]
    rw [← hgf₀, pLevelGate_involutive n qb st qx hst hbx m f₀]
    exact ⟨hf₀b, fun w hw => by rw [hf₀x w hw, pTreeWordN, testBit_bitWord _ n w hw]⟩
  · rw [sel_ne hb] at hfx
    simp only [sel_ne hb]
    have hx : ∀ w, w < n → f (qx + w) = pTreeBitB n pv m w := fun w hw => by
      rw [hfx w hw, pTreeWordN, testBit_bitWord _ n w hw]
    obtain ⟨h1, h2⟩ := level_value n qb st qx pv m hst f hfb hx hbx
    refine ⟨h1, fun w hw => ?_⟩
    rw [h2 w hw, pTreeWordN, testBit_bitWord _ n w hw]

/-! ## §5 The row: `Block` on the lowered level gate, then bound to the parsed call -/

/-! ## §6 The converse: a caller that knows the layout discharges the parsed `requires` -/

end FormalRV.Audit.CainXu2026.QclaPLevelRow
