import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.SubRunway

/-!
# Full-state row of `geShiftUp` from its `accYSwapG` rows

This module parses the `geShiftUp` gadget of `GE2021.prog` (`rwShift`) and proves its row from its
`accYSwapG` rows only. Descending single-qubit swaps move a band up by `s` into a clear gap above
it, and the gap ends up below the band (`shiftStep`, `shift_word`, `sh_action`). The results are
`sh_parsedCall` and `sh_rowAction`.
-/

set_option autoImplicit false

/-! ## `geShiftUp` from its `accYSwapG` rows only

Descending single-qubit swaps move a band up by `s` into a clear gap above it; the gap ends up
below the band. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
qparmspec_def rwShift from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geShiftUp"

/-! ### Words -/

theorem testBit_swap1 {a b : Nat} (hab : a ≠ b) (z q : Nat) :
    (swapRegSN z a 1 b 1 1).testBit q =
      if q = a then z.testBit b else if q = b then z.testBit a else z.testBit q := by
  have hA : ∀ i, i < 1 → b + 1 * i ≠ a + 1 * 0 := fun i hi ↦ by omega
  unfold swapRegSN
  by_cases hqa : q = a
  · subst hqa
    have h1 := xorRegSN_off (z := xorRegSN z q 1 1 (Nat.xor (getRegSN z q 1 1)
      (getRegSN z b 1 1))) (base := b) (stride := 1) (n := 1)
      (v := Nat.xor (getRegSN z q 1 1) (getRegSN z b 1 1)) (q := q) one_pos
      (fun i hi ↦ by omega)
    have h2 := xorRegSN_at (z := z) (base := q) (stride := 1) (n := 1)
      (v := Nat.xor (getRegSN z q 1 1) (getRegSN z b 1 1)) (i := 0) one_pos one_pos
    simp only [Nat.mul_zero, Nat.add_zero] at h2
    rw [h1, h2, testBit_natXor, testBit_getRegSN, testBit_getRegSN]
    simp only [ite_eq_left, decide_eq_true (show 0 < 1 by omega), Bool.true_and, Nat.mul_zero,
      Nat.add_zero]
    cases z.testBit q <;> cases z.testBit b <;> rfl
  by_cases hqb : q = b
  · subst hqb
    have h1 := xorRegSN_at (z := xorRegSN z a 1 1 (Nat.xor (getRegSN z a 1 1)
      (getRegSN z q 1 1))) (base := q) (stride := 1) (n := 1)
      (v := Nat.xor (getRegSN z a 1 1) (getRegSN z q 1 1)) (i := 0) one_pos one_pos
    have h2 := xorRegSN_off (z := z) (base := a) (stride := 1) (n := 1)
      (v := Nat.xor (getRegSN z a 1 1) (getRegSN z q 1 1)) (q := q) one_pos
      (fun i hi ↦ by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h1
    rw [h1, h2, testBit_natXor, testBit_getRegSN, testBit_getRegSN, ite_eq_right hqa]
    simp only [decide_eq_true (show 0 < 1 by omega), Bool.true_and, Nat.mul_zero, Nat.add_zero]
    cases z.testBit a <;> cases z.testBit q <;> rfl
  · rw [xorRegSN_off one_pos (fun i hi ↦ by omega), xorRegSN_off one_pos (fun i hi ↦ by omega),
      ite_eq_right hqa, ite_eq_right hqb]

theorem swapRegSN_lt_one {dim a b w : Nat} (ha : a < dim) (hb : b < dim) (hw : w < 2 ^ dim) :
    swapRegSN w a 1 b 1 1 < 2 ^ dim := by
  unfold swapRegSN
  exact xorRegSN_lt one_pos (xorRegSN_lt one_pos hw (fun i hi ↦ by omega)) (fun i hi ↦ by omega)

/-- trip `j` swaps the `j`-th wire from the top of the band with its image `s` above -/
def shiftStep (base n s j w : Nat) : Nat :=
  swapRegSN w (base + n - 1 - j) 1 (base + n - 1 - j + s) 1 1

/-- the word after `t` trips, bit by bit -/
def shiftBit (z base n s t q : Nat) : Bool :=
  if q < base + n - t then z.testBit q
  else if q < base + n - t + s then false
  else if q < base + n + s then z.testBit (q - s)
  else z.testBit q

theorem shift_trips {base n s : Nat} (hs : 0 < s) (z : Nat) :
    ∀ t, t ≤ n → ∀ q, (foldWord (shiftStep base n s) t (setRegN z (base + n) s 0)).testBit q =
      shiftBit z base n s t q := by
  intro t
  induction t with
  | zero =>
    intro _ q
    simp only [foldWord, List.range_zero, List.foldl_nil, shiftBit, Nat.sub_zero]
    rw [testBit_setRegN]
    by_cases h1 : q < base + n
    · rw [ite_eq_right (by omega), ite_eq_left h1]
    · by_cases h2 : q < base + n + s
      · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]; simp
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
  | succ t ih =>
    intro ht q
    rw [foldWord_succ, shiftStep, testBit_swap1 (by omega)]
    have ih' := ih (by omega)
    unfold shiftBit at ih' ⊢
    by_cases hqa : q = base + n - 1 - t
    · rw [ite_eq_left hqa, ih', ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right hqa]
      by_cases hqb : q = base + n - 1 - t + s
      · rw [ite_eq_left hqb, ih', ite_eq_left (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1; omega
      · rw [ite_eq_right hqb, ih']
        by_cases h1 : q < base + n - (t + 1)
        · rw [ite_eq_left (by omega), ite_eq_left h1]
        · rw [ite_eq_right h1]
          by_cases h2 : q < base + n - (t + 1) + s
          · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right h2]
            by_cases h3 : q < base + n + s
            · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega)]
            · rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- the loop's word: the band moved up by `s`, the gap below it -/
theorem shift_word {base n s : Nat} (hs : 0 < s) (z : Nat) :
    foldWord (shiftStep base n s) n (setRegN z (base + n) s 0) =
      setRegN (setRegN z (base + n) s 0) base (n + s) (2 ^ s * getRegN z base n) := by
  apply Nat.eq_of_testBit_eq; intro q
  rw [shift_trips hs z n le_rfl q, shiftBit, testBit_setRegN, testBit_setRegN]
  by_cases h1 : q < base
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]
    by_cases h2 : q < base + s
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.testBit_two_pow_mul]
      simp only [show ¬ (s ≤ q - base) by omega, decide_false, Bool.false_and]
    · rw [ite_eq_right (by omega)]
      by_cases h3 : q < base + n + s
      · rw [ite_eq_left h3, ite_eq_left (by omega), Nat.testBit_two_pow_mul, testBit_getRegN]
        simp only [decide_eq_true (show s ≤ q - base by omega),
          decide_eq_true (show q - base - s < n by omega), Bool.true_and]
        congr 1; omega
      · rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### The row -/

def shP : SExpr := .app "setReg" [.var "z", (SExpr.var "base").add (.var "n"), .var "s", .lit 0]

def shQ : SExpr :=
  .app "setReg" [shP, .var "base", (SExpr.var "n").add (.var "s"),
    ((SExpr.lit 2).pow (.var "s")).mul (.app "getReg" [.var "z", .var "base", .var "n"])]

theorem sh_binders : rwShift.binders = [("α", none)] := rfl
theorem sh_assumes : rwShift.assumes = some { ket := fullKet shP } := rfl
theorem sh_ensures : rwShift.ensures = some { ket := fullKet shQ } := rfl

abbrev shBinds (dim n s base : Nat) : List (String × Nat) :=
  [("dim", dim), ("n", n), ("s", s), ("base", base)]

def shOutN (n s base z : Nat) : Nat :=
  setRegN (setRegN z (base + n) s 0) base (n + s) (2 ^ s * getRegN z base n)

theorem shP_value (F : Nat) (cc : Ctx) {z n s base : Nat} (hz : cc.lookupVar "z" = (z : ℂ))
    (hn : cc.lookupVar "n" = (n : ℂ)) (hs : cc.lookupVar "s" = (s : ℂ))
    (hb : cc.lookupVar "base" = (base : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc shP = (setRegN z (base + n) s 0 : ℂ) :=
  setReg_value newDefs new_setReg_lookup F cc _ _ _ _ z (base + n) s 0 (valN_var _ _ _ _ _ hz)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hn))
    (valN_var _ _ _ _ _ hs) (evalF_lit_any _ _ _ _)

theorem shQ_value (F : Nat) (cc : Ctx) {z n s base : Nat} (hz : cc.lookupVar "z" = (z : ℂ))
    (hn : cc.lookupVar "n" = (n : ℂ)) (hs : cc.lookupVar "s" = (s : ℂ))
    (hb : cc.lookupVar "base" = (base : ℂ)) :
    SExpr.evalF newDefs (F + 2) cc shQ = (shOutN n s base z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 1) cc _ _ _ _ _ base (n + s) _
    (shP_value F cc hz hn hs hb) (valN_var _ _ _ _ _ hb)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ hs))
    (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 s (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hs))
      (getReg_value newDefs new_getReg_lookup F cc _ _ _ z base n (valN_var _ _ _ _ _ hz)
        (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hn)))

structure ShGeom (dim n s base : Nat) : Prop where
  hs : 0 < s
  hfit : base + n + s ≤ dim

theorem sh_geom (F : Nat) (c : Ctx) {dim n s base : Nat} (hc : Binds c (shBinds dim n s base))
    (hr : SProp'.holds newDefs F c rwShift.requires) : ShGeom dim n s base := by
  obtain ⟨h1, h2⟩ := hr
  have v := fun (x : String) (y : Nat) (h : c.lookupVar x = (y : ℂ)) ↦ valN_var newDefs F c x y h
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "s" s)) h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (v _ _ (hc.get "base" base)) (v _ _ (hc.get "n" n))) (v _ _ (hc.get "s" s)))
      (v _ _ (hc.get "dim" dim)) h2⟩

theorem sh_req (F : Nat) (c : Ctx) {dim n s base : Nat} (hc : Binds c (shBinds dim n s base))
    (G : ShGeom dim n s base) : SProp'.holds newDefs F c rwShift.requires := by
  have v := fun (x : String) (y : Nat) (h : c.lookupVar x = (y : ℂ)) ↦ valN_var newDefs F c x y h
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "s" s)) G.hs,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (v _ _ (hc.get "base" base)) (v _ _ (hc.get "n" n))) (v _ _ (hc.get "s" s)))
      (v _ _ (hc.get "dim" dim)) G.hfit⟩

/-- the swap loop acts as the shift -/
theorem sh_action {dim n s base : Nat} (G : ShGeom dim n s base) (Cm : Nat → BaseCom dim)
    (hcells : ∀ j, j < n → PairAction (Cm j) id (fun z ↦ word dim (shiftStep base n s j z))) :
    PairAction ((List.range n).foldl (fun a j ↦ Com.useq a (Cm j)) Com.cskip)
      (fun z ↦ setRegN z (base + n) s 0) (fun z ↦ word dim (shOutN n s base z)) := by
  have hfit := G.hfit
  have h := (PairAction.range Cm (shiftStep base n s) n hcells (fun j z hj hz ↦ by
    unfold shiftStep
    exact swapRegSN_lt_one (by omega) (by omega) hz)).pre (fun z ↦ setRegN z (base + n) s 0)
    (fun z hz ↦ setRegN_lt hz (by omega))
  exact h.congr (fun z _ ↦ by rw [shift_word G.hs z]; rfl)

/-- **`geShiftUp` from its `accYSwapG` rows.** -/
theorem sh_parsedCall (F dim n s base : Nat) (c : Ctx) (hc : Binds c (shBinds dim n s base))
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 8) env
        (Circ.call "geShiftUp" [GExpr.lit n, GExpr.lit s, GExpr.lit base] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ Block rwShift newDefs (F + 3) c dim C := by
  have hb : ∀ j, Binds (bindCtx c (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase" dim 1 1
      (base + n - 1 - j) 1 (base + n - 1 - j + s)))
      (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase" dim 1 1 (base + n - 1 - j) 1
        (base + n - 1 - j + s)) := fun j ↦ by simp [Binds, bindCtx, Ctx.lookupVar]
  have hcall := fun j ↦ (sw_parsedCall F dim 1 (base + n - 1 - j) 1 (base + n - 1 - j + s) 1 _ (hb
      j) aenv
      (("j", j) :: env) venv)
  choose Cm hlow hrow using hcall
  refine ⟨(List.range n).foldl (fun a j ↦ Com.useq a (Cm j)) Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 8) env
        (Circ.call "geShiftUp" [GExpr.lit n, GExpr.lit s, GExpr.lit base] MapExpr.idM) =
        unrollAsc (fun j ↦ elabAt geGadgets aenv (F + 6) (("j", 0 + j) :: env)
          (Circ.call "accYSwapG" [GExpr.lit 1, GExpr.lit (base + n - 1 - (0 + j)), GExpr.lit 1,
            GExpr.lit (base + n - 1 - (0 + j) + s), GExpr.lit 1] MapExpr.idM)) (n - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
    intro j
    simp only [Nat.zero_add]
    exact hlow j
  · apply block_of_pairActionR rwShift newDefs (F + 3) dim c _ shP _
      (fun z ↦ setRegN z (base + n) s 0) (fun z ↦ word dim (shOutN n s base z))
      sh_binders sh_assumes sh_ensures (hc.get "dim" dim)
      (fun g _ z ↦ by
        have h := hc.word (by simp) g z
        exact shP_value (F + 2) _ (wordVar c g z) (h.get "n" n) (h.get "s" s) (h.get "base" base))
      (fun g _ ↦ fullKet_out1 newDefs (F + 3) dim c shQ _ (hc.get "dim" dim) g (fun z ↦ by
          have h := hc.word (by simp) g z
          exact shQ_value (F + 1) _ (wordVar c g z) (h.get "n" n) (h.get "s" s)
            (h.get "base" base)))
      (fun g _ ↦ fullKet_wires newDefs (F + 3) dim _ shQ (hc.get "dim" dim))
    intro g hreq
    have G := sh_geom _ _ (hc.amp g) hreq
    have hfit := G.hfit; have hs := G.hs
    refine sh_action G Cm (fun j hj ↦ ?_)
    exact sw_rowAction F dim 1 (base + n - 1 - j) 1 (base + n - 1 - j + s) 1 _ (hb j)
      ⟨one_pos, one_pos, fun i hi ↦ ⟨by omega, by omega⟩, fun i i' hi hi' ↦ by omega⟩ (Cm j)
      (hrow j)

/-- the `geShiftUp` row's action, read from the row alone -/
theorem sh_rowAction (F dim n s base : Nat) (c : Ctx) (hc : Binds c (shBinds dim n s base))
    (G : ShGeom dim n s base) (C : BaseCom dim) (hrow : Block rwShift newDefs (F + 3) c dim C) :
    PairAction C (fun z ↦ setRegN z (base + n) s 0) (fun z ↦ word dim (shOutN n s base z)) :=
  pairAction_of_blockR rwShift newDefs (F + 3) dim c C shP _ _ _ sh_binders sh_assumes sh_ensures
    (hc.get "dim" dim)
    (fun g _ z ↦ by
      have h := hc.word (by simp) g z
      exact shP_value (F + 2) _ (wordVar c g z) (h.get "n" n) (h.get "s" s) (h.get "base" base))
    (fun g _ ↦ fullKet_out1 newDefs (F + 3) dim c shQ _ (hc.get "dim" dim) g (fun z ↦ by
        have h := hc.word (by simp) g z
        exact shQ_value (F + 1) _ (wordVar c g z) (h.get "n" n) (h.get "s" s) (h.get "base" base)))
    (fun g _ ↦ fullKet_wires newDefs (F + 3) dim _ shQ (hc.get "dim" dim))
    (fun g ↦ sh_req _ _ (hc.amp g) G) hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.shift_word
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.sh_parsedCall
