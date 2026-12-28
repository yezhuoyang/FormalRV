import FormalRV.Audit.CainXu2026.Semantic.FullState.Qcla.Leaves

/-!
# Cain–Xu QCLA rounds rows from the level rows

This module proves the six rounds rows of Cain–Xu's carry-lookahead adder from the level rows alone.
For the P rounds it evaluates the strided reader `getRegS` and `pRoundsWord` under the table,
consumes the P-level row (`pLevel_use`), folds the levels (`pRounds_fold`, `pRoundsInv_fold`) and
proves `pRounds_parsedCall` and `pRoundsInv_parsedCall`. For the G and C rounds it works on the
frame `Zn` (the P tree in `qx` and a word in `qz`), folds the levels (`gRounds_fold`,
`gRoundsInv_fold`, `cRounds_fold`, `cRoundsInv_fold`), consumes the G- and C-level rows
(`gLevel_use`, `cLevel_use`) and proves `gRounds_parsedCall`, `gRoundsInv_parsedCall`,
`cRounds_parsedCall` and `cRoundsInv_parsedCall`. `Carry` builds on it.
-/

set_option autoImplicit false

/-! ## The P rounds and their inverse, from the P-level row alone

    qclaPRounds     for 1 ≤ s < lg:      qclaPLevel(n, qb, st, qx, s)
    qclaPRoundsInv  for lg > s ≥ 0:  if s ≠ 0: qclaPLevel(n, qb, st, qx, s)

Each trip's command is known only through the parsed `qclaPLevel` row: its word
`pLevelWord(…, s, z)`.  The arithmetic below reads those words on tree-shaped inputs through
`pLevelWN_tree`, a fact about the level word itself. -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets qcCallPLevel)
open FormalRV.Audit.CainXu2026.QclaPLevelRow (pxWin sel)
open FormalRV.Audit.CainXu2026.QclaTreeWords (pTreeWordN pTreeWordN_zero PTreeDefs pTreeWord_value)
open FormalRV.Audit.CainXu2026.QclaPRoundsRow (pRoundsWordBody)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

qparmspec_def sPRounds from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaPRounds"
qparmspec_def sPRoundsInv from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaPRoundsInv"

/-! ### The strided register reader `getRegS` -/

theorem new_getRegS_lookup : cxNewDefs.find? (fun p => p.1 == "getRegS")
    = some ("getRegS", { params := ["z", "base", "stride", "n"], body := getRegSBody }) := rfl

theorem new_bitW_lookup : cxNewDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e", "k"], body := bitBodyW }) := rfl

theorem new_setReg_lookup : cxNewDefs.find? (fun p => p.1 == "setReg")
    = some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }) := rfl

theorem new_getReg_lookup : cxNewDefs.find? (fun p => p.1 == "getReg")
    = some ("getReg", { params := ["z", "base", "n"], body := getRegBody }) := rfl

/-- the shared `getRegS` value, under the proposed table -/
theorem cxGetRegS_value (F : Nat) (c : Ctx) (Ze Be Se Ne : SExpr) (z base stride n : Nat)
    (hZ : SExpr.evalF cxNewDefs (F + 1) c Ze = (z : ℂ))
    (hB : SExpr.evalF cxNewDefs (F + 1) c Be = (base : ℂ))
    (hS : SExpr.evalF cxNewDefs (F + 1) c Se = (stride : ℂ))
    (hN : SExpr.evalF cxNewDefs (F + 1) c Ne = (n : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2) c (.app "getRegS" [Ze, Be, Se, Ne])
      = (getRegSN z base stride n : ℂ) :=
  getRegS_value cxNewDefs new_bitW_lookup new_getRegS_lookup F c Ze Be Se Ne z base stride n
    hZ hB hS hN

/-! ### `pRoundsWord` under the proposed table -/

theorem new_tree_defs : PTreeDefs cxNewDefs := ⟨rfl, rfl, rfl, rfl⟩

theorem new_pRoundsWord_lookup : cxNewDefs.find? (fun p => p.1 == "pRoundsWord")
    = some ("pRoundsWord", { params := ["lg", "n", "p"], body := pRoundsWordBody }) := rfl

theorem pRoundsWord_val (F : Nat) (c : Ctx) (LGe Ne Pe : SExpr) (lg n pv : Nat)
    (hLG : SExpr.evalF cxNewDefs (F + n + lg + 2) c LGe = (lg : ℂ))
    (hN : SExpr.evalF cxNewDefs (F + n + lg + 2) c Ne = (n : ℂ))
    (hP : SExpr.evalF cxNewDefs (F + n + lg + 2) c Pe = (pv : ℂ)) :
    SExpr.evalF cxNewDefs (F + n + lg + 3) c (.app "pRoundsWord" [LGe, Ne, Pe])
      = (pTreeWordN (lg - 1) n pv : ℂ) := by
  rw [evalF_app_any cxNewDefs (F + n + lg + 2) c "pRoundsWord" "pRoundsWord" _ _
    new_pRoundsWord_lookup]
  simp only [List.map_cons, List.map_nil, hLG, hN, hP, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("lg", (lg : ℂ)) :: ("n", (n : ℂ)) :: ("p", (pv : ℂ)) ::
    c.vars }
  refine valN_iteCmp_eq cxNewDefs _ c' _ _ _ _ lg 0 _ (valN_var _ _ _ _ _ rfl)
    (evalF_lit_any _ _ _ _) (fun h ↦ ?_) (fun h ↦ ?_)
  · subst h
    rw [evalF_lit_any, Nat.zero_sub, pTreeWordN_zero]
  · have h1 : 1 ≤ lg := Nat.pos_of_ne_zero h
    have := pTreeWord_value cxNewDefs new_tree_defs (lg - 1) n pv (F + 1) c'
      (SExpr.sub (.var "lg") (.lit 1)) (.var "n") (.var "p")
      (valN_sub _ _ _ _ _ lg 1 (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) h1)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    rwa [show F + 1 + n + (lg - 1 + 2) = F + n + lg + 2 from by omega] at this

/-! ### Stating a callee's `requires` -/

theorem holds_disj (de : DefEnv) (fuel : Nat) (c : Ctx) (N M A B : SExpr) (n m : Nat)
    (a b : Nat → Nat)
    (hN : SExpr.evalF de fuel c N = (n : ℂ))
    (hM : ∀ i : Nat, SExpr.evalF de fuel (c.withVar "i" (i : ℂ)) M = (m : ℂ))
    (hA : ∀ i j : Nat,
      SExpr.evalF de fuel ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)) A = (a i : ℂ))
    (hB : ∀ i j : Nat,
      SExpr.evalF de fuel ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)) B = (b j : ℂ))
    (h : ∀ i, i < n → ∀ j, j < m → a i ≠ b j) :
    SProp'.holds de fuel c (.allLt "i" N (.allLt "j" M (.cmp .ne A B))) := by
  show ∀ k : ℕ, k < toN (SExpr.evalF de fuel c N) →
      ∀ k' : ℕ, k' < toN (SExpr.evalF de fuel (c.withVar "i" (k : ℂ)) M) →
        SProp'.holds de fuel ((c.withVar "i" (k : ℂ)).withVar "j" (k' : ℂ)) (.cmp .ne A B)
  intro i hi j hj
  rw [hN, toN_natCast] at hi
  rw [hM i, toN_natCast] at hj
  exact holds_ne _ _ _ _ _ _ _ (hA i j) (hB i j) (h i hi j hj)

/-- `qb + st*i ≠ qx + j` over `i, j < n`, in either direction -/
theorem bx_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (n qb st qx : Nat)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (h : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j) :
    SProp'.holds de fuel c (.allLt "i" (.var "n") (.allLt "j" (.var "n")
      (.cmp .ne ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "i")))
        ((SExpr.var "qx").add (.var "j"))))) :=
  holds_disj _ _ c _ _ _ _ n n (fun i ↦ qb + st * i) (fun j ↦ qx + j) (valN_var _ _ _ _ _ hn)
    (fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
    (fun i j ↦ aff_value _ _ _ _ _ _ qb st i (lk_ne _ (by decide) (lk_ne _ (by decide) hqb))
      (lk_ne _ (by decide) (lk_ne _ (by decide) hst))
      (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)))
    (fun i j ↦ evalF_add_nat _ _ _ _ _ qx j
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) (lk_ne _ (by decide) hqx)))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) h

theorem bx_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (n qb st qx : Nat)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (h : SProp'.holds de fuel c (.allLt "i" (.var "n") (.allLt "j" (.var "n")
      (.cmp .ne ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "i")))
        ((SExpr.var "qx").add (.var "j")))))) :
    ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j :=
  disj_of_holds _ _ c _ _ _ _ n n (fun i ↦ qb + st * i) (fun j ↦ qx + j) (valN_var _ _ _ _ _ hn)
    (fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
    (fun i j ↦ aff_value _ _ _ _ _ _ qb st i (lk_ne _ (by decide) (lk_ne _ (by decide) hqb))
      (lk_ne _ (by decide) (lk_ne _ (by decide) hst))
      (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)))
    (fun i j ↦ evalF_add_nat _ _ _ _ _ qx j
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) (lk_ne _ (by decide) hqx)))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) h

/-! ### Consuming the P-level row -/

/-- **The only use of A P-level call.**  Its parsed row, under the caller's facts, is the pair
action of its word. -/
theorem pLevel_use {F dim n qb st qx s : Nat} {cc : Ctx} {C : BaseCom dim} (h1 : 1 ≤ s)
    (hd : cc.lookupVar "dim" = (dim : ℂ)) (hn : cc.lookupVar "n" = (n : ℂ))
    (hqb : cc.lookupVar "qb" = (qb : ℂ)) (hst : cc.lookupVar "st" = (st : ℂ))
    (hqx : cc.lookupVar "qx" = (qx : ℂ)) (hs : cc.lookupVar "s" = (s : ℂ))
    (hn0 : 0 < n) (hst0 : 0 < st) (hbx : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j)
    (hfb : qb + st * n ≤ dim) (hfx : qx + n ≤ dim)
    (hrow : Block sPLevel cxNewDefs (F + 3) cc dim C) :
    PairAction C id (fun z ↦ word dim (pLevelWN n qb st qx (s - 1) z)) := by
  refine pairAction_of_block sPLevel cxNewDefs (F + 3) dim cc C (.var "z") pLevelE id _
    rfl rfl rfl hd (fun _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)) (fun a z ↦ ?_)
    (fun a ↦ ?_) hrow
  · have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqx := lk_amp a hqx
    have hs := lk_amp a hs
    exact pLevelWord_value F _ _ _ _ _ _ _ n qb st qx s z h1
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqx))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hs))
        (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  · have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqx := lk_amp a hqx
    have hs := lk_amp a hs
    exact ⟨holds_le _ _ _ _ _ 1 s (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hs) h1,
      holds_lt _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) hn0,
      holds_lt _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) hst0,
      bx_holds _ _ _ n qb st qx hn hqb hst hqx hbx,
      holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn) (valN_var _ _ _ _ _ hd) hfb,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ hqx)
        (valN_var _ _ _ _ _ hn)) (valN_var _ _ _ _ _ hd) hfx⟩

/-! ### The tree arithmetic, on the level words -/

/-- one P level word, on a word whose `qx` band holds a tree, moves that band one level -/
theorem pLevel_tree_step (n qb st qx s b z : Nat) (hst : 0 < st) (hs1 : 1 ≤ s)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v) :
    pLevelWN n qb st qx (s - 1)
        (setRegN z qx n (sel b (pTreeWordN s n (getRegSN z qb st n))
          (pTreeWordN (s - 1) n (getRegSN z qb st n))))
      = setRegN z qx n (sel b (pTreeWordN (s - 1) n (getRegSN z qb st n))
          (pTreeWordN s n (getRegSN z qb st n))) := by
  set pv := getRegSN z qb st n
  have hoff : ∀ i, i < n → ¬ (qx ≤ qb + st * i ∧ qb + st * i < qx + n) := by
    intro i hi ⟨h1, h2⟩
    exact hbx i hi (qb + st * i - qx) (by omega) (by omega)
  obtain ⟨hb, hx, hw⟩ := pLevelWN_tree n qb st qx s pv b
    (setRegN z qx n (sel b (pTreeWordN s n pv) (pTreeWordN (s - 1) n pv))) hst hs1 hbx
    (fun i hi ↦ by
      rw [testBit_setRegN, ite_eq_right (hoff i hi), testBit_getRegSN, decide_eq_true hi,
        Bool.true_and])
    (fun v hv ↦ by rw [testBit_setRegN, ite_eq_left (by omega), Nat.add_sub_cancel_left])
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : qx ≤ q ∧ q < qx + n
  · obtain ⟨v, hv, rfl⟩ : ∃ v, v < n ∧ q = qx + v := ⟨q - qx, by omega, by omega⟩
    rw [hx v hv, testBit_setRegN, ite_eq_left hq, Nat.add_sub_cancel_left]
  · rw [testBit_setRegN, ite_eq_right hq]
    by_cases hw' : pxWin n qb st qx q
    · rcases hw' with ⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩
      · rw [hb i hi, testBit_getRegSN, decide_eq_true hi, Bool.true_and]
      · exact absurd ⟨by omega, by omega⟩ hq
    · rw [hw q hw', testBit_setRegN, ite_eq_right hq]

theorem sel_zero (hi lo : Nat) : sel 0 hi lo = lo := ite_eq_right (by decide)
/-- `m` ascending levels build tree `m` on the zeroed `qx` band -/
theorem pRounds_fold (n qb st qx z : Nat) (hst : 0 < st)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v) :
    ∀ m, foldWord (fun k w ↦ pLevelWN n qb st qx k w) m (setRegN z qx n 0)
      = setRegN z qx n (pTreeWordN m n (getRegSN z qb st n)) := by
  intro m
  induction m with
  | zero => rw [pTreeWordN_zero]; rfl
  | succ m ih =>
    rw [foldWord_succ, ih]
    have h := pLevel_tree_step n qb st qx (m + 1) 0 z hst (by omega) hbx
    simp only [sel_zero, Nat.add_sub_cancel] at h
    exact h

/-- the inverse's trip `k`: nothing at `k = 0`, else level `k` -/
def pInvStep (n qb st qx : Nat) : Nat → Nat → Nat
  | 0, w => w
  | t + 1, w => pLevelWN n qb st qx t w

/-- `m` descending trips take tree `m − 1` back to the zeroed `qx` band -/
theorem pRoundsInv_fold (n qb st qx z : Nat) (hst : 0 < st)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v) :
    ∀ m, (List.range m).reverse.foldl (fun w k ↦ pInvStep n qb st qx k w)
        (setRegN z qx n (pTreeWordN (m - 1) n (getRegSN z qb st n)))
      = setRegN z qx n 0 := by
  intro m
  induction m with
  | zero => rw [pTreeWordN_zero]; rfl
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    cases m with
    | zero => exact ih
    | succ t =>
      have h := pLevel_tree_step n qb st qx (t + 1) 1 z hst (by omega) hbx
      simp only [QclaPLevelRow.sel_one, Nat.add_sub_cancel] at h
      simp only [Nat.add_sub_cancel] at ih ⊢
      show List.foldl _ (pLevelWN n qb st qx t
        (setRegN z qx n (pTreeWordN (t + 1) n (getRegSN z qb st n)))) _ = _
      rw [h]
      exact ih

#verify_clean cxGetRegS_value
#verify_clean pRoundsWord_val
#verify_clean pLevel_use
#verify_clean pRounds_fold
#verify_clean pRoundsInv_fold

end FormalRV.Audit.CainXu2026.CxFullLeaves

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets qcCallPLevel)
open FormalRV.Audit.CainXu2026.QclaTreeWords (pTreeWordN)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

/-! ### The rows' words -/

def zeroXE : SExpr := .app "setReg" [V "z", V "qx", V "n", L 0]
def treeXE : SExpr := .app "setReg" [V "z", V "qx", V "n",
  .app "pRoundsWord" [V "lg", V "n", .app "getRegS" [V "z", V "qb", V "st", V "n"]]]

/-- the rows' parameter lookups, carried to the word binder -/
structure RoundsLk (c : Ctx) (dim n lg qb st qx : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  lg : c.lookupVar "lg" = (lg : ℂ)
  qb : c.lookupVar "qb" = (qb : ℂ)
  st : c.lookupVar "st" = (st : ℂ)
  qx : c.lookupVar "qx" = (qx : ℂ)

theorem RoundsLk.word {c : Ctx} {dim n lg qb st qx : Nat} (h : RoundsLk c dim n lg qb st qx)
    (a : Nat → ℂ) (z : Nat) : RoundsLk ((ampCtx c a).withVar "z" (z : ℂ)) dim n lg qb st qx :=
  ⟨lk_ne _ (by decide) (lk_amp a h.dim), lk_ne _ (by decide) (lk_amp a h.n),
    lk_ne _ (by decide) (lk_amp a h.lg), lk_ne _ (by decide) (lk_amp a h.qb),
    lk_ne _ (by decide) (lk_amp a h.st), lk_ne _ (by decide) (lk_amp a h.qx)⟩

theorem RoundsLk.amp {c : Ctx} {dim n lg qb st qx : Nat} (h : RoundsLk c dim n lg qb st qx)
    (a : Nat → ℂ) : RoundsLk (ampCtx c a) dim n lg qb st qx :=
  ⟨lk_amp a h.dim, lk_amp a h.n, lk_amp a h.lg, lk_amp a h.qb, lk_amp a h.st, lk_amp a h.qx⟩

theorem zeroXE_value (F : Nat) {c : Ctx} {dim n lg qb st qx : Nat}
    (h : RoundsLk c dim n lg qb st qx) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 1) c zeroXE = (setRegN z qx n 0 : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup F c _ _ _ _ z qx n 0 (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ h.qx) (valN_var _ _ _ _ _ h.n) (evalF_lit_any _ _ _ _)

theorem treeXE_value (F : Nat) {c : Ctx} {dim n lg qb st qx : Nat}
    (h : RoundsLk c dim n lg qb st qx) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + n + lg + 4) c treeXE
      = (setRegN z qx n (pTreeWordN (lg - 1) n (getRegSN z qb st n)) : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup (F + n + lg + 3) c _ _ _ _ z qx n _
    (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ h.qx) (valN_var _ _ _ _ _ h.n)
    (pRoundsWord_val F c _ _ _ lg n _ (valN_var _ _ _ _ _ h.lg) (valN_var _ _ _ _ _ h.n)
      (cxGetRegS_value (F + n + lg) c _ _ _ _ z qb st n (valN_var _ _ _ _ _ hz)
        (valN_var _ _ _ _ _ h.qb) (valN_var _ _ _ _ _ h.st) (valN_var _ _ _ _ _ h.n)))

/-- the P rows' `requires`, read as Lean facts -/
theorem pRoundsReq {F : Nat} {c : Ctx} {dim n lg qb st qx : Nat}
    (h : RoundsLk c dim n lg qb st qx)
    (hr : SProp'.holds cxNewDefs F c sPRounds.requires) :
    0 < n ∧ 0 < st ∧ (∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j)
      ∧ qb + st * n ≤ dim ∧ qx + n ≤ dim := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  exact ⟨lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.n) h1,
    lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.st) h2,
    bx_of_holds _ _ _ n qb st qx h.n h.qb h.st h.qx h3,
    le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n h.qb h.st h.n)
      (valN_var _ _ _ _ _ h.dim) h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ h.qx)
      (valN_var _ _ _ _ _ h.n)) (valN_var _ _ _ _ _ h.dim) h5⟩

theorem sPRoundsInv_requires : sPRoundsInv.requires = sPRounds.requires := rfl

/-! ### The calls -/

def callPRounds (n lg qb st qx : Nat) : Circ := Circ.call "qclaPRounds"
  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
  (MapExpr.gen (GExpr.var "#i"))

def callPRoundsInv (n lg qb st qx : Nat) : Circ := Circ.call "qclaPRoundsInv"
  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
  (MapExpr.gen (GExpr.var "#i"))

/-- the level callee's parameter context at trip `s` -/
def levelCtx (c : Ctx) (dim n qb st qx s : Nat) : Ctx :=
  bindCtx c [("dim", dim), ("n", n), ("qb", qb), ("st", st), ("qx", qx), ("s", s)]

/-- **`qclaPRounds` from the P-level row.**  Each trip's command is known only as the lowering
of its `qclaPLevel` call that meets the parsed `qclaPLevel` row. -/
theorem pRounds_parsedCall (F G dim n lg qb st qx : Nat) (c : Ctx)
    (h : RoundsLk c dim n lg qb st qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 6) env (callPRounds n lg qb st qx)).toBaseCom [] dim venv 0
        = some C
      ∧ Block sPRounds cxNewDefs (F + n + lg + 4) c dim C := by
  have hcall := fun k ↦ pLevel_parsedCall F G dim n qb st qx (1 + k)
    (levelCtx c dim n qb st qx (1 + k)) (by omega)
    (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
    (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
    (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
    (("s", 1 + k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env)
    venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range (lg - 1)).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip, ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 6) env (callPRounds n lg qb st qx)
        = unrollAsc (fun k ↦ elabAt cxGadgets [] (G + 4)
            (("s", 1 + k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx)
              :: env) (qcCallPLevel n qb st qx (1 + k))) (lg - 1) := rfl
    rw [hel]
    exact toBaseCom_unrollAsc [] dim venv 0 _ Cm hlow (lg - 1)
  · apply block_of_pairAction sPRounds cxNewDefs (F + n + lg + 4) dim c _ zeroXE treeXE
      (fun z ↦ setRegN z qx n 0)
      (fun z ↦ setRegN z qx n (pTreeWordN (lg - 1) n (getRegSN z qb st n)))
      rfl rfl rfl h.dim
    · intro a z
      exact zeroXE_value (F + n + lg + 3) (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a z
      exact treeXE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      obtain ⟨hn0, hst0, hbx, hfb, hfx⟩ := pRoundsReq (h.amp a) hreq
      have hbf := stride_fit hst0 hfb
      have cells : ∀ k, k < lg - 1 →
          PairAction (Cm k) id (fun z ↦ word dim (pLevelWN n qb st qx k z)) := by
        intro k _
        have hu := pLevel_use (F := F) (s := 1 + k) (by omega)
          (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
          (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
          (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
          hn0 hst0 hbx hfb hfx (hrow k)
        rwa [show 1 + k - 1 = k from by omega] at hu
      have hloop := PairAction.range Cm (fun k w ↦ pLevelWN n qb st qx k w) (lg - 1) cells
        (fun k z _ hz ↦ pLevelWN_lt n qb st qx k z hst0 hbx hbf (fun v hv ↦ by omega) hz)
      have hpre := hloop.pre (fun z ↦ setRegN z qx n 0) (fun z hz ↦ setRegN_lt hz hfx)
      intro z z' hz hz'
      rw [hpre z z' hz hz']
      simp only [pRounds_fold n qb st qx _ hst0 hbx]

/-- the inverse's trip `k` circuit -/
def pInvCell (G n lg qb st qx : Nat) (env : VarEnv) (k : Nat) : Circ :=
  if GPred.eval (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx)
      :: env) [] (GPred.nonzero (GExpr.var "s"))
  then elabAt cxGadgets [] (G + 4)
    (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env)
    (qcCallPLevel n qb st qx k)
  else Circ.skip

/-- **`qclaPRoundsInv` from the P-level row.** -/
theorem pRoundsInv_parsedCall (F G dim n lg qb st qx : Nat) (c : Ctx)
    (h : RoundsLk c dim n lg qb st qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 7) env (callPRoundsInv n lg qb st qx)).toBaseCom [] dim venv 0
        = some C
      ∧ Block sPRoundsInv cxNewDefs (F + n + lg + 4) c dim C := by
  have hcell : ∀ k, ∃ C : BaseCom dim,
      (pInvCell G n lg qb st qx env k).toBaseCom [] dim venv 0 = some C
      ∧ (k = 0 → C = Com.cskip)
      ∧ (1 ≤ k → Block sPLevel cxNewDefs (F + 3) (levelCtx c dim n qb st qx k) dim C) := by
    intro k
    cases k with
    | zero => exact ⟨Com.cskip, rfl, fun _ ↦ rfl, fun h ↦ absurd h (by omega)⟩
    | succ t =>
      obtain ⟨C, hl, hb⟩ := pLevel_parsedCall F G dim n qb st qx (t + 1)
        (levelCtx c dim n qb st qx (t + 1)) (by omega)
        (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
        (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
        (by simp [levelCtx, bindCtx, Ctx.lookupVar]) (by simp [levelCtx, bindCtx, Ctx.lookupVar])
        (("s", t + 1) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env)
        venv
      exact ⟨C, hl, fun h ↦ absurd h (by omega), fun _ ↦ hb⟩
  choose Cm hlow hzero hrow using hcell
  refine ⟨((List.range lg).reverse).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip, ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 7) env (callPRoundsInv n lg qb st qx)
        = unrollDown (pInvCell G n lg qb st qx env) lg := rfl
    rw [hel]
    exact toBaseCom_unrollDown [] venv 0 _ Cm hlow lg
  · apply block_of_pairAction sPRoundsInv cxNewDefs (F + n + lg + 4) dim c _ treeXE zeroXE
      (fun z ↦ setRegN z qx n (pTreeWordN (lg - 1) n (getRegSN z qb st n)))
      (fun z ↦ setRegN z qx n 0) rfl rfl rfl h.dim
    · intro a z
      exact treeXE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a z
      exact zeroXE_value (F + n + lg + 3) (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      rw [sPRoundsInv_requires] at hreq
      obtain ⟨hn0, hst0, hbx, hfb, hfx⟩ := pRoundsReq (h.amp a) hreq
      have hbf := stride_fit hst0 hfb
      have cells : ∀ k ∈ (List.range lg).reverse,
          PairAction (Cm k) id (fun z ↦ word dim (pInvStep n qb st qx k z)) := by
        intro k _
        cases k with
        | zero => rw [hzero 0 rfl]; exact PairAction.skip dim
        | succ t =>
          have hu := pLevel_use (F := F) (s := t + 1) (by omega)
            (by simp [levelCtx, bindCtx, Ctx.lookupVar])
            (by simp [levelCtx, bindCtx, Ctx.lookupVar])
            (by simp [levelCtx, bindCtx, Ctx.lookupVar])
            (by simp [levelCtx, bindCtx, Ctx.lookupVar])
            (by simp [levelCtx, bindCtx, Ctx.lookupVar])
            (by simp [levelCtx, bindCtx, Ctx.lookupVar])
            hn0 hst0 hbx hfb hfx (hrow (t + 1) (by omega))
          exact hu
      have hsteps : ∀ k ∈ (List.range lg).reverse, ∀ z, z < 2 ^ dim →
          pInvStep n qb st qx k z < 2 ^ dim := by
        intro k _ z hz
        cases k with
        | zero => exact hz
        | succ t => exact pLevelWN_lt n qb st qx t z hst0 hbx hbf (fun v hv ↦ by omega) hz
      have hloop := PairAction.foldList Cm (pInvStep n qb st qx) ((List.range lg).reverse)
        Com.cskip id (PairAction.skip dim) (fun z hz ↦ hz) cells hsteps
      have hpre := hloop.pre (fun z ↦ setRegN z qx n (pTreeWordN (lg - 1) n (getRegSN z qb st n)))
        (fun z hz ↦ setRegN_lt hz hfx)
      intro z z' hz hz'
      rw [hpre z z' hz hz']
      simp only [id, pRoundsInv_fold n qb st qx _ hst0 hbx]

#verify_clean pRounds_parsedCall
#verify_clean pRoundsInv_parsedCall

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## The G and C rounds' arithmetic, on the level words

Every G/C rounds row reads its word on the same frame: the P tree `lg − 1` in `qx`, the
propagate `P = getRegS(z, qb, st, n)` in `qb`, and a tree word `T` in the `qz` band:

    Zn z T = setReg(setReg(z, qx, n, pRoundsWord(lg, n, P)), qz, n + 1, T)

A level word that keeps `qb`/`qx`, writes `T'` into `qz` and keeps every wire off its window
carries `Zn z T` to `Zn z T'` (`zframe_eq`).  `gLevelWN_tree`/`cLevelWN_tree` supply exactly those
four facts. -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.CainXu2026.QclaPLevelRow (sel)
open FormalRV.Audit.CainXu2026.QclaGLevelRow (pzxWin gTreeBitB_wire0 gTreeBitB_init)
open FormalRV.Audit.CainXu2026.QclaTreeWords (pTreeWordN gTreeWordN cTreeWordN gTreeBitB)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords

section Frame

variable (n lg qb st qz qx : Nat)

/-- the P tree in `qx` -/
def Xn (z : Nat) : Nat := setRegN z qx n (pTreeWordN (lg - 1) n (getRegSN z qb st n))

/-- the P tree in `qx` and the word `T` in the `qz` band -/
def Zn (z T : Nat) : Nat := setRegN (Xn n lg qb st qx z) qz (n + 1) T

end Frame

/-- the three bands of `Zn z T` -/
theorem zframe_bits (n lg qb st qz qx z T : Nat)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j) :
    (∀ i, i < n → (Zn n lg qb st qz qx z T).testBit (qb + st * i)
        = (getRegSN z qb st n).testBit i)
    ∧ (∀ j, j ≤ n → (Zn n lg qb st qz qx z T).testBit (qz + j) = T.testBit j)
    ∧ (∀ v, v < n → (Zn n lg qb st qz qx z T).testBit (qx + v)
        = (pTreeWordN (lg - 1) n (getRegSN z qb st n)).testBit v) := by
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Zn, Xn, testBit_setRegN, ite_eq_right (fun h ↦ hbz i hi (qb + st * i - qz) (by omega)
      (by omega)), testBit_setRegN, ite_eq_right (fun h ↦ hbx i hi (qb + st * i - qx) (by omega)
      (by omega)), testBit_getRegSN, decide_eq_true hi, Bool.true_and]
  · rw [Zn, testBit_setRegN, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [Zn, Xn, testBit_setRegN,
      ite_eq_right (fun h ↦ hxz v hv (qx + v - qz) (by omega) (by omega)),
      testBit_setRegN, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- a word map that keeps `qb`/`qx`, writes `T'` into `qz`, and keeps every wire off its
window, carries `Zn z T` to `Zn z T'` -/
theorem zframe_eq (n lg qb st qz qx z T T' w : Nat)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j)
    (hb : ∀ i, i < n → w.testBit (qb + st * i) = (getRegSN z qb st n).testBit i)
    (hz : ∀ j, j ≤ n → w.testBit (qz + j) = T'.testBit j)
    (hx : ∀ v, v < n → w.testBit (qx + v)
      = (pTreeWordN (lg - 1) n (getRegSN z qb st n)).testBit v)
    (hw : ∀ q, ¬ pzxWin n qb st qz qx q → w.testBit q = (Zn n lg qb st qz qx z T).testBit q) :
    w = Zn n lg qb st qz qx z T' := by
  obtain ⟨rb, _, rx⟩ := zframe_bits n lg qb st qz qx z T' hbz hbx hxz
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : pzxWin n qb st qz qx q
  · rcases hq with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [hb i hi, rb i hi]
    · rw [hz j hj, Zn, testBit_setRegN, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [hx v hv, rx v hv]
  · rw [hw q hq, Zn, Zn, testBit_setRegN, testBit_setRegN,
      ite_eq_right (fun h ↦ hq (Or.inr (Or.inl ⟨q - qz, by omega, by omega⟩))),
      ite_eq_right (fun h ↦ hq (Or.inr (Or.inl ⟨q - qz, by omega, by omega⟩)))]

/-- the frame the G rows start from: the carry-in wire cleared, the generate read in place -/
theorem gIn_eq (n lg qb st qz qx z : Nat)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j) :
    setRegN (Xn n lg qb st qx z) qz 1 0
      = Zn n lg qb st qz qx z (gTreeWordN 0 n (getRegSN z qb st n) (getRegN z (qz + 1) n)) := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Zn, testBit_setRegN, testBit_setRegN]
  by_cases h0 : q = qz
  · subst h0
    rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_self, gTreeWordN,
      testBit_bitWord _ _ _ (by omega), gTreeBitB_wire0]
    simp
  · by_cases hin : qz ≤ q ∧ q < qz + (n + 1)
    · rw [ite_eq_right (by omega), ite_eq_left hin, gTreeWordN, testBit_bitWord _ _ _ (by omega),
        gTreeBitB_init _ _ _ (by omega), testBit_getRegN, decide_eq_true (by omega),
        Bool.true_and, Xn, testBit_setRegN,
        ite_eq_right (fun h ↦ hxz (q - qx) (by omega) (q - qz) (by omega) (by omega))]
      congr 1
      omega
    · rw [ite_eq_right (by omega), ite_eq_right hin]

/-! ### One G or C level on the frame -/

theorem gLevel_frame_step (n lg qb st qz qx s b z : Nat) (hst : 0 < st) (hs1 : 1 ≤ s)
    (hsl : s ≤ lg)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j) (pv gv : Nat)
    (hpv : pv = getRegSN z qb st n) :
    gLevelWN n qb st qz qx (s - 1)
        (Zn n lg qb st qz qx z (sel b (gTreeWordN s n pv gv) (gTreeWordN (s - 1) n pv gv)))
      = Zn n lg qb st qz qx z (sel b (gTreeWordN (s - 1) n pv gv) (gTreeWordN s n pv gv)) := by
  subst hpv
  obtain ⟨ib, iz, ix⟩ := zframe_bits n lg qb st qz qx z
    (sel b (gTreeWordN s n (getRegSN z qb st n) gv) (gTreeWordN (s - 1) n (getRegSN z qb st n) gv))
    hbz hbx hxz
  obtain ⟨ob, oz, ox, ow⟩ := gLevelWN_tree n qb st qz qx s (getRegSN z qb st n) gv (lg - 1) b
    _ hst hs1 (by omega) hbz hxz ib iz ix
  exact zframe_eq n lg qb st qz qx z _ _ _ hbz hbx hxz ob oz ox ow

theorem cLevel_frame_step (n lg qb st qz qx s b z : Nat) (hst : 0 < st) (hsl : s < lg)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j) (pv gv : Nat)
    (hpv : pv = getRegSN z qb st n) :
    cLevelWN n qb st qz qx s
        (Zn n lg qb st qz qx z (sel b (cTreeWordN s n pv gv) (cTreeWordN (s + 1) n pv gv)))
      = Zn n lg qb st qz qx z (sel b (cTreeWordN (s + 1) n pv gv) (cTreeWordN s n pv gv)) := by
  subst hpv
  obtain ⟨ib, iz, ix⟩ := zframe_bits n lg qb st qz qx z
    (sel b (cTreeWordN s n (getRegSN z qb st n) gv) (cTreeWordN (s + 1) n (getRegSN z qb st n) gv))
    hbz hbx hxz
  obtain ⟨ob, oz, ox, ow⟩ := cLevelWN_tree n qb st qz qx s (getRegSN z qb st n) gv (lg - 1) b
    _ hst (by omega) hbz hxz ib iz ix
  exact zframe_eq n lg qb st qz qx z _ _ _ hbz hbx hxz ob oz ox ow

/-! ### The four folds -/

section Folds

variable (n lg qb st qz qx z : Nat) (hst : 0 < st)
  (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
  (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v)
  (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j)

include hst hbz hbx hxz

/-- `m` ascending G levels build generate tree `m` -/
theorem gRounds_fold (gv : Nat) : ∀ m, m ≤ lg →
    foldWord (fun k w ↦ gLevelWN n qb st qz qx k w) m
        (Zn n lg qb st qz qx z (gTreeWordN 0 n (getRegSN z qb st n) gv))
      = Zn n lg qb st qz qx z (gTreeWordN m n (getRegSN z qb st n) gv) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [foldWord_succ, ih (by omega)]
    have h := gLevel_frame_step n lg qb st qz qx (m + 1) 0 z hst (by omega) hm hbz hbx hxz
      _ gv rfl
    simp only [sel_zero, Nat.add_sub_cancel] at h
    exact h

/-- the G inverse's trip `k`: nothing at `k = 0`, else G level `k` -/
def gInvStep : Nat → Nat → Nat
  | 0, w => w
  | t + 1, w => gLevelWN n qb st qz qx t w

/-- `m` descending trips take generate tree `m − 1` back to tree `0` -/
theorem gRoundsInv_fold (gv : Nat) : ∀ m, m ≤ lg + 1 →
    (List.range m).reverse.foldl (fun w k ↦ gInvStep n qb st qz qx k w)
        (Zn n lg qb st qz qx z (gTreeWordN (m - 1) n (getRegSN z qb st n) gv))
      = Zn n lg qb st qz qx z (gTreeWordN 0 n (getRegSN z qb st n) gv) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    cases m with
    | zero => exact ih (by omega)
    | succ t =>
      have h := gLevel_frame_step n lg qb st qz qx (t + 1) 1 z hst (by omega) (by omega)
        hbz hbx hxz _ gv rfl
      simp only [QclaPLevelRow.sel_one, Nat.add_sub_cancel] at h
      have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      show List.foldl _ (gLevelWN n qb st qz qx t
        (Zn n lg qb st qz qx z (gTreeWordN (t + 1) n (getRegSN z qb st n) gv))) _ = _
      rw [h]
      exact ih'

/-- `m` descending C levels take carry tree `m` down to tree `0` -/
theorem cRounds_fold (gv : Nat) : ∀ m, m ≤ lg →
    (List.range m).reverse.foldl (fun w k ↦ cLevelWN n qb st qz qx k w)
        (Zn n lg qb st qz qx z (cTreeWordN m n (getRegSN z qb st n) gv))
      = Zn n lg qb st qz qx z (cTreeWordN 0 n (getRegSN z qb st n) gv) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have h := cLevel_frame_step n lg qb st qz qx m 0 z hst (by omega) hbz hbx hxz _ gv rfl
    simp only [sel_zero] at h
    rw [h]
    exact ih (by omega)

/-- `m` ascending C levels build carry tree `m` back up from tree `0` -/
theorem cRoundsInv_fold (gv : Nat) : ∀ m, m ≤ lg →
    foldWord (fun k w ↦ cLevelWN n qb st qz qx k w) m
        (Zn n lg qb st qz qx z (cTreeWordN 0 n (getRegSN z qb st n) gv))
      = Zn n lg qb st qz qx z (cTreeWordN m n (getRegSN z qb st n) gv) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [foldWord_succ, ih (by omega)]
    have h := cLevel_frame_step n lg qb st qz qx m 1 z hst (by omega) hbz hbx hxz _ gv rfl
    simp only [QclaPLevelRow.sel_one] at h
    exact h

end Folds

#verify_clean gIn_eq
#verify_clean gRounds_fold
#verify_clean gRoundsInv_fold
#verify_clean cRounds_fold
#verify_clean cRoundsInv_fold

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## The G and C rounds and their inverses, from the G- and C-level rows alone -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets qcCallGLevel qcCallCLevel)
open FormalRV.Audit.CainXu2026.QclaTreeWords (pTreeWordN gTreeWordN cTreeWordN GCTreeDefs
  gTreeWord_value cTreeWord_value)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

qparmspec_def sGRounds from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaGRounds"
qparmspec_def sGRoundsInv from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaGRoundsInv"
qparmspec_def sCRounds from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCRounds"
qparmspec_def sCRoundsInv from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCRoundsInv"

theorem new_gc_defs : GCTreeDefs cxNewDefs := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The three band-pair clauses, stated -/

theorem tree_holds (F : Nat) (c : Ctx) (n qb st qz qx : Nat)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqz : c.lookupVar "qz" = (qz : ℂ))
    (hqx : c.lookupVar "qx" = (qx : ℂ))
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    SProp'.holds cxNewDefs F c (.allLt "i" (V "n") (.allLt "j" ((V "n").add (L 1))
      (.cmp .ne ((V "qb").add ((V "st").mul (V "i"))) ((V "qz").add (V "j")))))
    ∧ SProp'.holds cxNewDefs F c (.allLt "i" (V "n") (.allLt "j" (V "n")
      (.cmp .ne ((V "qb").add ((V "st").mul (V "i"))) ((V "qx").add (V "j")))))
    ∧ SProp'.holds cxNewDefs F c (.allLt "i" ((V "n").add (L 1)) (.allLt "j" (V "n")
      (.cmp .ne ((V "qz").add (V "i")) ((V "qx").add (V "j"))))) := by
  have lkij : ∀ (s : String) (v : Nat) (i j : Nat), "i" ≠ s → "j" ≠ s →
      c.lookupVar s = (v : ℂ) →
      ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar s = (v : ℂ) :=
    fun s v i j hi hj h ↦ lk_ne _ hj (lk_ne _ hi h)
  have li : ∀ i j : Nat, ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar "i" = (i : ℂ) :=
    fun i j ↦ lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
  have pj : ∀ (s : String) (v : Nat), "i" ≠ s → "j" ≠ s → c.lookupVar s = (v : ℂ) →
      ∀ i j : Nat, SExpr.evalF cxNewDefs F ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
        ((V s).add (V "j")) = ((v + j : Nat) : ℂ) :=
    fun s v hsi hsj h i j ↦ evalF_add_nat _ _ _ _ _ v j
      (valN_var _ _ _ _ _ (lkij s v i j hsi hsj h))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  have bi : ∀ i j : Nat, SExpr.evalF cxNewDefs F ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
      ((V "qb").add ((V "st").mul (V "i"))) = ((qb + st * i : Nat) : ℂ) :=
    fun i j ↦ aff_value _ _ _ _ _ _ qb st i (lkij "qb" qb i j (by decide) (by decide) hqb)
      (lkij "st" st i j (by decide) (by decide) hst) (li i j)
  have hN : SExpr.evalF cxNewDefs F c (V "n") = (n : ℂ) := valN_var _ _ _ _ _ hn
  have hMi : ∀ i : Nat, SExpr.evalF cxNewDefs F (c.withVar "i" (i : ℂ)) (V "n") = (n : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)
  refine ⟨holds_disj _ _ c _ _ _ _ n (n + 1) (fun i ↦ qb + st * i) (fun j ↦ qz + j) hN
      (fun _ ↦ evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
        (evalF_lit_any _ _ _ _)) bi (pj "qz" qz (by decide) (by decide) hqz)
      (fun i hi j hj ↦ hbz i hi j (by omega)),
    bx_holds _ _ c n qb st qx hn hqb hst hqx hbx,
    holds_disj _ _ c _ _ _ _ (n + 1) n (fun i ↦ qz + i) (fun j ↦ qx + j)
      (evalF_add_nat _ _ _ _ _ n 1 hN (evalF_lit_any _ _ _ _)) hMi
      (fun i j ↦ evalF_add_nat _ _ _ _ _ qz i
        (valN_var _ _ _ _ _ (lkij "qz" qz i j (by decide) (by decide) hqz))
        (valN_var _ _ _ _ _ (li i j)))
      (pj "qx" qx (by decide) (by decide) hqx)
      (fun i hi j hj he ↦ hxz j hj i (by omega) he.symm)⟩

/-! ### Consuming the G- and C-level rows -/

/-- a tree level's parameter lookups -/
structure LevelLk (c : Ctx) (dim n qb st qz qx s : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  qb : c.lookupVar "qb" = (qb : ℂ)
  st : c.lookupVar "st" = (st : ℂ)
  qz : c.lookupVar "qz" = (qz : ℂ)
  qx : c.lookupVar "qx" = (qx : ℂ)
  s : c.lookupVar "s" = (s : ℂ)

theorem LevelLk.amp {c : Ctx} {dim n qb st qz qx s : Nat} (h : LevelLk c dim n qb st qz qx s)
    (a : Nat → ℂ) : LevelLk (ampCtx c a) dim n qb st qz qx s :=
  ⟨lk_amp a h.dim, lk_amp a h.n, lk_amp a h.qb, lk_amp a h.st, lk_amp a h.qz, lk_amp a h.qx,
    lk_amp a h.s⟩

theorem LevelLk.word {c : Ctx} {dim n qb st qz qx s : Nat} (h : LevelLk c dim n qb st qz qx s)
    (a : Nat → ℂ) (z : Nat) : LevelLk ((ampCtx c a).withVar "z" (z : ℂ)) dim n qb st qz qx s :=
  ⟨lk_ne _ (by decide) (lk_amp a h.dim), lk_ne _ (by decide) (lk_amp a h.n),
    lk_ne _ (by decide) (lk_amp a h.qb), lk_ne _ (by decide) (lk_amp a h.st),
    lk_ne _ (by decide) (lk_amp a h.qz), lk_ne _ (by decide) (lk_amp a h.qx),
    lk_ne _ (by decide) (lk_amp a h.s)⟩

/-- the facts a tree level's `requires` states -/
structure TreeFacts (dim n qb st qz qx : Nat) : Prop where
  n0 : 0 < n
  st0 : 0 < st
  bz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j
  bx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w
  xz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j
  fb : qb + st * n ≤ dim
  fz : qz + n + 1 ≤ dim
  fx : qx + n ≤ dim

theorem TreeFacts.stateHolds {F : Nat} {c : Ctx} {dim n qb st qz qx : Nat}
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqz : c.lookupVar "qz" = (qz : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (T : TreeFacts dim n qb st qz qx) :
    SProp'.holds cxNewDefs F c ((SProp'.cmp CmpOp.lt (L 0) (V "n")).and
      ((SProp'.cmp CmpOp.lt (L 0) (V "st")).and
      ((SProp'.allLt "i" (V "n") (.allLt "j" ((V "n").add (L 1))
        (.cmp .ne ((V "qb").add ((V "st").mul (V "i"))) ((V "qz").add (V "j"))))).and
      ((SProp'.allLt "i" (V "n") (.allLt "j" (V "n")
        (.cmp .ne ((V "qb").add ((V "st").mul (V "i"))) ((V "qx").add (V "j"))))).and
      ((SProp'.allLt "i" ((V "n").add (L 1)) (.allLt "j" (V "n")
        (.cmp .ne ((V "qz").add (V "i")) ((V "qx").add (V "j"))))).and
      ((SProp'.cmp CmpOp.le ((V "qb").add ((V "st").mul (V "n"))) (V "dim")).and
      ((SProp'.cmp CmpOp.le (((V "qz").add (V "n")).add (L 1)) (V "dim")).and
        (SProp'.cmp CmpOp.le ((V "qx").add (V "n")) (V "dim"))))))))) := by
  obtain ⟨d1, d2, d3⟩ := tree_holds F c n qb st qz qx hn hqb hst hqz hqx T.bz T.bx T.xz
  exact ⟨holds_lt _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) T.n0,
    holds_lt _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) T.st0, d1, d2, d3,
    holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
      (valN_var _ _ _ _ _ hd) T.fb,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ (qz + n) 1
      (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
      (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hd) T.fz,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ hqx)
      (valN_var _ _ _ _ _ hn)) (valN_var _ _ _ _ _ hd) T.fx⟩

theorem TreeFacts.ofHolds {F : Nat} {c : Ctx} {dim n qb st qz qx : Nat}
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqz : c.lookupVar "qz" = (qz : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (hr : SProp'.holds cxNewDefs F c ((SProp'.cmp CmpOp.lt (L 0) (V "n")).and
      ((SProp'.cmp CmpOp.lt (L 0) (V "st")).and
      ((SProp'.allLt "i" (V "n") (.allLt "j" ((V "n").add (L 1))
        (.cmp .ne ((V "qb").add ((V "st").mul (V "i"))) ((V "qz").add (V "j"))))).and
      ((SProp'.allLt "i" (V "n") (.allLt "j" (V "n")
        (.cmp .ne ((V "qb").add ((V "st").mul (V "i"))) ((V "qx").add (V "j"))))).and
      ((SProp'.allLt "i" ((V "n").add (L 1)) (.allLt "j" (V "n")
        (.cmp .ne ((V "qz").add (V "i")) ((V "qx").add (V "j"))))).and
      ((SProp'.cmp CmpOp.le ((V "qb").add ((V "st").mul (V "n"))) (V "dim")).and
      ((SProp'.cmp CmpOp.le (((V "qz").add (V "n")).add (L 1)) (V "dim")).and
        (SProp'.cmp CmpOp.le ((V "qx").add (V "n")) (V "dim")))))))))) :
    TreeFacts dim n qb st qz qx := by
  obtain ⟨h1, h2, d1, d2, d3, b1, b2, b3⟩ := hr
  obtain ⟨hbz, hbx, hxz⟩ := tree_disj F c n qb st qz qx hn hqb hst hqz hqx d1 d2 d3
  exact ⟨lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h1,
    lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) h2, hbz, hbx, hxz,
    le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
      (valN_var _ _ _ _ _ hd) b1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ (qz + n) 1
      (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
      (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hd) b2,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ hqx)
      (valN_var _ _ _ _ _ hn)) (valN_var _ _ _ _ _ hd) b3⟩

theorem TreeFacts.bounds {dim n qb st qz qx : Nat} (T : TreeFacts dim n qb st qz qx) :
    (∀ i, i < n → qb + st * i < dim) ∧ (∀ j, j ≤ n → qz + j < dim)
      ∧ (∀ w, w < n → qx + w < dim) :=
  ⟨stride_fit T.st0 T.fb, fun j hj ↦ by have := T.fz; omega,
    fun w hw ↦ by have := T.fx; omega⟩

/-- **The only use of A G-level call.** -/
theorem gLevel_use {F dim n qb st qz qx s : Nat} {cc : Ctx} {C : BaseCom dim} (h1 : 1 ≤ s)
    (h : LevelLk cc dim n qb st qz qx s) (T : TreeFacts dim n qb st qz qx)
    (hrow : Block sGLevel cxNewDefs (F + 3) cc dim C) :
    PairAction C id (fun z ↦ word dim (gLevelWN n qb st qz qx (s - 1) z)) := by
  refine pairAction_of_block sGLevel cxNewDefs (F + 3) dim cc C (.var "z") gLevelE id _
    rfl rfl rfl h.dim (fun _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ ?_) (fun a ↦ ?_) hrow
  · have hw := h.word a z
    exact gLevelWord_value F _ _ _ _ _ _ _ _ n qb st qz qx s z h1
      (valN_var _ _ _ _ _ hw.n) (valN_var _ _ _ _ _ hw.qb) (valN_var _ _ _ _ _ hw.st)
      (valN_var _ _ _ _ _ hw.qz) (valN_var _ _ _ _ _ hw.qx) (valN_var _ _ _ _ _ hw.s)
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  · have ha := h.amp a
    exact ⟨holds_le _ _ _ _ _ 1 s (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ ha.s) h1,
      T.stateHolds ha.dim ha.n ha.qb ha.st ha.qz ha.qx⟩

/-- **The only use of A C-level call.** -/
theorem cLevel_use {F dim n qb st qz qx s : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : LevelLk cc dim n qb st qz qx s) (T : TreeFacts dim n qb st qz qx)
    (hrow : Block sCLevel cxNewDefs (F + 3) cc dim C) :
    PairAction C id (fun z ↦ word dim (cLevelWN n qb st qz qx s z)) := by
  refine pairAction_of_block sCLevel cxNewDefs (F + 3) dim cc C (.var "z") cLevelE id _
    rfl rfl rfl h.dim (fun _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ ?_) (fun a ↦ ?_) hrow
  · have hw := h.word a z
    exact cLevelWord_value F _ _ _ _ _ _ _ _ n qb st qz qx s z
      (valN_var _ _ _ _ _ hw.n) (valN_var _ _ _ _ _ hw.qb) (valN_var _ _ _ _ _ hw.st)
      (valN_var _ _ _ _ _ hw.qz) (valN_var _ _ _ _ _ hw.qx) (valN_var _ _ _ _ _ hw.s)
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  · have ha := h.amp a
    exact T.stateHolds ha.dim ha.n ha.qb ha.st ha.qz ha.qx

#verify_clean gLevel_use
#verify_clean cLevel_use

end FormalRV.Audit.CainXu2026.CxFullLeaves

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets qcCallGLevel qcCallCLevel)
open FormalRV.Audit.CainXu2026.QclaTreeWords (pTreeWordN gTreeWordN cTreeWordN
  gTreeWord_value cTreeWord_value)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

theorem fuel_cast {de : DefEnv} {a b : Nat} {c : Ctx} {e : SExpr} {v : ℂ}
    (h : SExpr.evalF de a c e = v) (hab : a = b) : SExpr.evalF de b c e = v := hab ▸ h

/-! ### The frame's words -/

def PgE : SExpr := .app "getRegS" [V "z", V "qb", V "st", V "n"]
def GgE : SExpr := .app "getReg" [V "z", (V "qz").add (L 1), V "n"]
def gInE : SExpr := .app "setReg" [treeXE, V "qz", L 1, L 0]
def gOutE : SExpr := .app "setReg" [treeXE, V "qz", (V "n").add (L 1),
  .app "gTreeWord" [V "lg", V "n", PgE, GgE]]
def cTreeE (S : SExpr) : SExpr := .app "setReg" [treeXE, V "qz", (V "n").add (L 1),
  .app "cTreeWord" [S, V "n", PgE, GgE]]

/-- the G/C rounds rows' parameter lookups -/
structure TreeRLk (c : Ctx) (dim n lg qb st qz qx : Nat) : Prop where
  r : RoundsLk c dim n lg qb st qx
  qz : c.lookupVar "qz" = (qz : ℂ)

theorem TreeRLk.word {c : Ctx} {dim n lg qb st qz qx : Nat} (h : TreeRLk c dim n lg qb st qz qx)
    (a : Nat → ℂ) (z : Nat) : TreeRLk ((ampCtx c a).withVar "z" (z : ℂ)) dim n lg qb st qz qx :=
  ⟨h.r.word a z, lk_ne _ (by decide) (lk_amp a h.qz)⟩

theorem TreeRLk.amp {c : Ctx} {dim n lg qb st qz qx : Nat} (h : TreeRLk c dim n lg qb st qz qx)
    (a : Nat → ℂ) : TreeRLk (ampCtx c a) dim n lg qb st qz qx :=
  ⟨h.r.amp a, lk_amp a h.qz⟩

section Values

variable (F : Nat) {c : Ctx} {dim n lg qb st qz qx : Nat} (h : TreeRLk c dim n lg qb st qz qx)
  (z : Nat) (hz : c.lookupVar "z" = (z : ℂ))

include h hz

theorem frameX_value : SExpr.evalF cxNewDefs (F + 2 * n + lg + 5) c treeXE
    = (Xn n lg qb st qx z : ℂ) :=
  fuel_cast (treeXE_value (F + n + 1) h.r z hz) (by omega)

theorem pg_value : SExpr.evalF cxNewDefs (F + 2 * n + lg + 4) c PgE
    = (getRegSN z qb st n : ℂ) :=
  fuel_cast (cxGetRegS_value (F + 2 * n + lg + 2) c _ _ _ _ z qb st n (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ h.r.qb) (valN_var _ _ _ _ _ h.r.st) (valN_var _ _ _ _ _ h.r.n)) rfl

theorem gg_value : SExpr.evalF cxNewDefs (F + 2 * n + lg + 4) c GgE
    = (getRegN z (qz + 1) n : ℂ) :=
  getReg_value cxNewDefs new_getReg_lookup (F + 2 * n + lg + 3) c _ _ _ z (qz + 1) n
    (valN_var _ _ _ _ _ hz) (evalF_add_nat _ _ _ _ _ qz 1 (valN_var _ _ _ _ _ h.qz)
    (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ h.r.n)

theorem gInE_value : SExpr.evalF cxNewDefs (F + 2 * n + lg + 6) c gInE
    = (setRegN (Xn n lg qb st qx z) qz 1 0 : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup (F + 2 * n + lg + 5) c _ _ _ _ _ qz 1 0
    (frameX_value F h z hz) (valN_var _ _ _ _ _ h.qz) (evalF_lit_any _ _ _ _)
    (evalF_lit_any _ _ _ _)

theorem gOutE_value : SExpr.evalF cxNewDefs (F + 2 * n + lg + 6) c gOutE
    = (Zn n lg qb st qz qx z (gTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n)) : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup (F + 2 * n + lg + 5) c _ _ _ _ _ qz (n + 1) _
    (frameX_value F h z hz) (valN_var _ _ _ _ _ h.qz)
    (evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ h.r.n) (evalF_lit_any _ _ _ _))
    (fuel_cast (gTreeWord_value cxNewDefs new_gc_defs lg n _ _ (F + n + 1) c _ _ _ _
      (valN_var _ _ _ _ _ h.r.lg) (valN_var _ _ _ _ _ h.r.n)
      (fuel_cast (pg_value F h z hz) (by omega)) (fuel_cast (gg_value F h z hz) (by omega)))
      (by omega))

theorem cTreeE_value (S : SExpr) (s : Nat)
    (hS : SExpr.evalF cxNewDefs (F + 2 * n + lg + 4) c S = (s : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2 * n + lg + 6) c (cTreeE S)
    = (Zn n lg qb st qz qx z (cTreeWordN s n (getRegSN z qb st n) (getRegN z (qz + 1) n)) : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup (F + 2 * n + lg + 5) c _ _ _ _ _ qz (n + 1) _
    (frameX_value F h z hz) (valN_var _ _ _ _ _ h.qz)
    (evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ h.r.n) (evalF_lit_any _ _ _ _))
    (fuel_cast (cTreeWord_value cxNewDefs new_gc_defs s n _ _ (F + lg) c _ _ _ _
      (fuel_cast hS (by omega)) (fuel_cast (valN_var _ _ _ _ _ h.r.n) rfl)
      (fuel_cast (pg_value F h z hz) (by omega)) (fuel_cast (gg_value F h z hz) (by omega)))
      (by omega))

end Values

/-- the tree rows' `requires` facts -/
theorem treeReq {fu : Nat} {c : Ctx} {dim n lg qb st qz qx : Nat}
    (h : TreeRLk c dim n lg qb st qz qx) (b : SpecBlock)
    (hb : b.requires = sCLevel.requires) (hr : SProp'.holds cxNewDefs fu c b.requires) :
    TreeFacts dim n qb st qz qx := by
  rw [hb] at hr
  exact TreeFacts.ofHolds h.r.dim h.r.n h.r.qb h.r.st h.qz h.r.qx hr

theorem frame_lt {dim n lg qb st qz qx z : Nat} (T : TreeFacts dim n qb st qz qx)
    (hz : z < 2 ^ dim) (v : Nat) : Zn n lg qb st qz qx z v < 2 ^ dim :=
  setRegN_lt (setRegN_lt hz T.fx) (by have := T.fz; omega)

/-- the tree level callee's parameter context at trip `s` -/
def treeLevelCtx (c : Ctx) (dim n qb st qz qx s : Nat) : Ctx :=
  bindCtx c [("dim", dim), ("n", n), ("qb", qb), ("st", st), ("qz", qz), ("qx", qx), ("s", s)]

theorem treeLevelCtx_lk (c : Ctx) (dim n qb st qz qx s : Nat) :
    LevelLk (treeLevelCtx c dim n qb st qz qx s) dim n qb st qz qx s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [treeLevelCtx, bindCtx, Ctx.lookupVar]

def callGC (nm : String) (n lg qb st qz qx : Nat) : Circ := Circ.call nm
  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
  (MapExpr.gen (GExpr.var "#i"))

def gcEnv (n lg qb st qz qx : Nat) (env : VarEnv) (s : Nat) : VarEnv :=
  ("s", s) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz) :: ("qx", qx) :: env

/-! ### `qclaGRounds` -/

theorem gRounds_parsedCall (F G dim n lg qb st qz qx : Nat) (c : Ctx)
    (h : TreeRLk c dim n lg qb st qz qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 6) env (callGC "qclaGRounds" n lg qb st qz qx)).toBaseCom
        [] dim venv 0 = some C
      ∧ Block sGRounds cxNewDefs (F + 2 * n + lg + 6) c dim C := by
  have hcall := fun k ↦ gLevel_parsedCall F G dim n qb st qz qx (1 + k)
    (treeLevelCtx c dim n qb st qz qx (1 + k)) (by omega)
    (treeLevelCtx_lk c dim n qb st qz qx (1 + k)).dim (treeLevelCtx_lk c dim n qb st qz qx _).n
    (treeLevelCtx_lk c dim n qb st qz qx _).qb (treeLevelCtx_lk c dim n qb st qz qx _).st
    (treeLevelCtx_lk c dim n qb st qz qx _).qz (treeLevelCtx_lk c dim n qb st qz qx _).qx
    (treeLevelCtx_lk c dim n qb st qz qx _).s (gcEnv n lg qb st qz qx env (1 + k)) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range lg).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip, ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 6) env (callGC "qclaGRounds" n lg qb st qz qx)
        = unrollAsc (fun k ↦ elabAt cxGadgets [] (G + 4) (gcEnv n lg qb st qz qx env (1 + k))
            (qcCallGLevel n qb st qz qx (1 + k))) (lg + 1 - 1) := rfl
    rw [hel, show lg + 1 - 1 = lg from by omega]
    exact toBaseCom_unrollAsc [] dim venv 0 _ Cm hlow lg
  · apply block_of_pairAction sGRounds cxNewDefs (F + 2 * n + lg + 6) dim c _ gInE gOutE
      (fun z ↦ setRegN (Xn n lg qb st qx z) qz 1 0)
      (fun z ↦ Zn n lg qb st qz qx z (gTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
      rfl rfl rfl h.r.dim
    · intro a z; exact gInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a z; exact gOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      have T := treeReq (h.amp a) sGRounds rfl hreq
      obtain ⟨hbf, hzf, hxf⟩ := T.bounds
      have cells : ∀ k, k < lg →
          PairAction (Cm k) id (fun z ↦ word dim (gLevelWN n qb st qz qx k z)) := by
        intro k _
        have hu := gLevel_use (F := F) (by omega) (treeLevelCtx_lk c dim n qb st qz qx (1 + k))
          T (hrow k)
        rwa [show 1 + k - 1 = k from by omega] at hu
      have hloop := PairAction.range Cm (fun k w ↦ gLevelWN n qb st qz qx k w) lg cells
        (fun k z _ hz ↦ gLevelWN_lt n qb st qz qx k z T.st0 T.bz T.xz hbf hzf hxf hz)
      have hpre := hloop.pre (fun z ↦ setRegN (Xn n lg qb st qx z) qz 1 0)
        (fun z hz ↦ setRegN_lt (setRegN_lt hz T.fx) (by have := T.fz; omega))
      have e : ∀ z, foldWord (fun k w ↦ gLevelWN n qb st qz qx k w) lg
          (setRegN (Xn n lg qb st qx z) qz 1 0)
          = Zn n lg qb st qz qx z (gTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n)) :=
        fun z ↦ by
          rw [gIn_eq n lg qb st qz qx z T.xz,
            gRounds_fold n lg qb st qz qx z T.st0 T.bz T.bx T.xz _ lg le_rfl]
      intro z z' hz hz'
      rw [hpre z z' hz hz']
      simp only [e]

/-! ### `qclaGRoundsInv` -/

def gInvCell (G n lg qb st qz qx : Nat) (env : VarEnv) (k : Nat) : Circ :=
  if GPred.eval (gcEnv n lg qb st qz qx env k) [] (GPred.nonzero (GExpr.var "s"))
  then elabAt cxGadgets [] (G + 4) (gcEnv n lg qb st qz qx env k) (qcCallGLevel n qb st qz qx k)
  else Circ.skip

theorem gRoundsInv_parsedCall (F G dim n lg qb st qz qx : Nat) (c : Ctx)
    (h : TreeRLk c dim n lg qb st qz qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 7) env (callGC "qclaGRoundsInv" n lg qb st qz qx)).toBaseCom
        [] dim venv 0 = some C
      ∧ Block sGRoundsInv cxNewDefs (F + 2 * n + lg + 6) c dim C := by
  have hcell : ∀ k, ∃ C : BaseCom dim,
      (gInvCell G n lg qb st qz qx env k).toBaseCom [] dim venv 0 = some C
      ∧ (k = 0 → C = Com.cskip)
      ∧ (1 ≤ k → Block sGLevel cxNewDefs (F + 3) (treeLevelCtx c dim n qb st qz qx k) dim C) := by
    intro k
    cases k with
    | zero => exact ⟨Com.cskip, rfl, fun _ ↦ rfl, fun h ↦ absurd h (by omega)⟩
    | succ t =>
      have L := treeLevelCtx_lk c dim n qb st qz qx (t + 1)
      obtain ⟨C, hl, hb⟩ := gLevel_parsedCall F G dim n qb st qz qx (t + 1)
        (treeLevelCtx c dim n qb st qz qx (t + 1)) (by omega) L.dim L.n L.qb L.st L.qz L.qx L.s
        (gcEnv n lg qb st qz qx env (t + 1)) venv
      exact ⟨C, hl, fun h ↦ absurd h (by omega), fun _ ↦ hb⟩
  choose Cm hlow hzero hrow using hcell
  refine ⟨((List.range (lg + 1)).reverse).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip,
    ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 7) env (callGC "qclaGRoundsInv" n lg qb st qz qx)
        = unrollDown (gInvCell G n lg qb st qz qx env) (lg + 1) := rfl
    rw [hel]
    exact toBaseCom_unrollDown [] venv 0 _ Cm hlow (lg + 1)
  · apply block_of_pairAction sGRoundsInv cxNewDefs (F + 2 * n + lg + 6) dim c _ gOutE gInE
      (fun z ↦ Zn n lg qb st qz qx z (gTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
      (fun z ↦ setRegN (Xn n lg qb st qx z) qz 1 0) rfl rfl rfl h.r.dim
    · intro a z; exact gOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a z; exact gInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      have T := treeReq (h.amp a) sGRoundsInv rfl hreq
      obtain ⟨hbf, hzf, hxf⟩ := T.bounds
      have cells : ∀ k ∈ (List.range (lg + 1)).reverse,
          PairAction (Cm k) id (fun z ↦ word dim (gInvStep n qb st qz qx k z)) := by
        intro k _
        cases k with
        | zero => rw [hzero 0 rfl]; exact PairAction.skip dim
        | succ t =>
          have hu := gLevel_use (F := F) (s := t + 1) (by omega)
            (treeLevelCtx_lk c dim n qb st qz qx (t + 1)) T (hrow (t + 1) (by omega))
          rw [Nat.add_sub_cancel] at hu
          show PairAction (Cm (t + 1)) id (fun z ↦ word dim (gLevelWN n qb st qz qx t z))
          exact hu
      have hsteps : ∀ k ∈ (List.range (lg + 1)).reverse, ∀ z, z < 2 ^ dim →
          gInvStep n qb st qz qx k z < 2 ^ dim := by
        intro k _ z hz
        cases k with
        | zero => exact hz
        | succ t => exact gLevelWN_lt n qb st qz qx t z T.st0 T.bz T.xz hbf hzf hxf hz
      have hloop := PairAction.foldList Cm (gInvStep n qb st qz qx) ((List.range (lg + 1)).reverse)
        Com.cskip id (PairAction.skip dim) (fun z hz ↦ hz) cells hsteps
      have hpre := hloop.pre
        (fun z ↦ Zn n lg qb st qz qx z
          (gTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
        (fun z hz ↦ frame_lt T hz _)
      have e : ∀ z, (List.range (lg + 1)).reverse.foldl (fun w k ↦ gInvStep n qb st qz qx k w)
          (id (Zn n lg qb st qz qx z
            (gTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n))))
          = setRegN (Xn n lg qb st qx z) qz 1 0 := fun z ↦ by
        have := gRoundsInv_fold n lg qb st qz qx z T.st0 T.bz T.bx T.xz
          (getRegN z (qz + 1) n) (lg + 1) le_rfl
        simp only [Nat.add_sub_cancel] at this
        rw [id, this, gIn_eq n lg qb st qz qx z T.xz]
      intro z z' hz hz'
      rw [hpre z z' hz hz']
      simp only [e]

/-! ### `qclaCRounds` -/

theorem cRounds_parsedCall (F G dim n lg qb st qz qx : Nat) (c : Ctx)
    (h : TreeRLk c dim n lg qb st qz qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 6) env (callGC "qclaCRounds" n lg qb st qz qx)).toBaseCom
        [] dim venv 0 = some C
      ∧ Block sCRounds cxNewDefs (F + 2 * n + lg + 6) c dim C := by
  have hcall := fun k ↦ cLevel_parsedCall F G dim n qb st qz qx k
    (treeLevelCtx c dim n qb st qz qx k)
    (treeLevelCtx_lk c dim n qb st qz qx k).dim (treeLevelCtx_lk c dim n qb st qz qx _).n
    (treeLevelCtx_lk c dim n qb st qz qx _).qb (treeLevelCtx_lk c dim n qb st qz qx _).st
    (treeLevelCtx_lk c dim n qb st qz qx _).qz (treeLevelCtx_lk c dim n qb st qz qx _).qx
    (treeLevelCtx_lk c dim n qb st qz qx _).s (gcEnv n lg qb st qz qx env k) venv
  choose Cm hlow hrow using hcall
  refine ⟨((List.range lg).reverse).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip, ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 6) env (callGC "qclaCRounds" n lg qb st qz qx)
        = unrollDown (fun k ↦ elabAt cxGadgets [] (G + 4) (gcEnv n lg qb st qz qx env k)
            (qcCallCLevel n qb st qz qx k)) lg := rfl
    rw [hel]
    exact toBaseCom_unrollDown [] venv 0 _ Cm hlow lg
  · apply block_of_pairAction sCRounds cxNewDefs (F + 2 * n + lg + 6) dim c _ (cTreeE (V "lg"))
      (cTreeE (L 0))
      (fun z ↦ Zn n lg qb st qz qx z (cTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
      (fun z ↦ Zn n lg qb st qz qx z (cTreeWordN 0 n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
      rfl rfl rfl h.r.dim
    · intro a z
      exact cTreeE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _) _ lg
        (valN_var _ _ _ _ _ (h.word a z).r.lg)
    · intro a z
      exact cTreeE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _) _ 0 (evalF_lit_any _ _ _ _)
    · intro a hreq
      have T := treeReq (h.amp a) sCRounds rfl hreq
      obtain ⟨hbf, hzf, hxf⟩ := T.bounds
      have cells : ∀ k ∈ (List.range lg).reverse,
          PairAction (Cm k) id (fun z ↦ word dim (cLevelWN n qb st qz qx k z)) :=
        fun k _ ↦ cLevel_use (F := F) (treeLevelCtx_lk c dim n qb st qz qx k) T (hrow k)
      have hloop := PairAction.foldList Cm (fun k w ↦ cLevelWN n qb st qz qx k w)
        ((List.range lg).reverse) Com.cskip id (PairAction.skip dim) (fun z hz ↦ hz) cells
        (fun k _ z hz ↦ cLevelWN_lt n qb st qz qx k z T.st0 T.bz T.xz hbf hzf hxf hz)
      have hpre := hloop.pre
        (fun z ↦ Zn n lg qb st qz qx z
          (cTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
        (fun z hz ↦ frame_lt T hz _)
      intro z z' hz hz'
      rw [hpre z z' hz hz']
      simp only [id, cRounds_fold n lg qb st qz qx _ T.st0 T.bz T.bx T.xz _ lg le_rfl]

/-! ### `qclaCRoundsInv` -/

theorem cRoundsInv_parsedCall (F G dim n lg qb st qz qx : Nat) (c : Ctx)
    (h : TreeRLk c dim n lg qb st qz qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 6) env (callGC "qclaCRoundsInv" n lg qb st qz qx)).toBaseCom
        [] dim venv 0 = some C
      ∧ Block sCRoundsInv cxNewDefs (F + 2 * n + lg + 6) c dim C := by
  have hcall := fun k ↦ cLevel_parsedCall F G dim n qb st qz qx (0 + k)
    (treeLevelCtx c dim n qb st qz qx (0 + k))
    (treeLevelCtx_lk c dim n qb st qz qx (0 + k)).dim (treeLevelCtx_lk c dim n qb st qz qx _).n
    (treeLevelCtx_lk c dim n qb st qz qx _).qb (treeLevelCtx_lk c dim n qb st qz qx _).st
    (treeLevelCtx_lk c dim n qb st qz qx _).qz (treeLevelCtx_lk c dim n qb st qz qx _).qx
    (treeLevelCtx_lk c dim n qb st qz qx _).s (gcEnv n lg qb st qz qx env (0 + k)) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range lg).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip, ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 6) env (callGC "qclaCRoundsInv" n lg qb st qz qx)
        = unrollAsc (fun k ↦ elabAt cxGadgets [] (G + 4) (gcEnv n lg qb st qz qx env (0 + k))
            (qcCallCLevel n qb st qz qx (0 + k))) (lg - 0) := rfl
    rw [hel, Nat.sub_zero]
    exact toBaseCom_unrollAsc [] dim venv 0 _ Cm hlow lg
  · apply block_of_pairAction sCRoundsInv cxNewDefs (F + 2 * n + lg + 6) dim c _ (cTreeE (L 0))
      (cTreeE (V "lg"))
      (fun z ↦ Zn n lg qb st qz qx z (cTreeWordN 0 n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
      (fun z ↦ Zn n lg qb st qz qx z (cTreeWordN lg n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
      rfl rfl rfl h.r.dim
    · intro a z
      exact cTreeE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _) _ 0 (evalF_lit_any _ _ _ _)
    · intro a z
      exact cTreeE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _) _ lg
        (valN_var _ _ _ _ _ (h.word a z).r.lg)
    · intro a hreq
      have T := treeReq (h.amp a) sCRoundsInv rfl hreq
      obtain ⟨hbf, hzf, hxf⟩ := T.bounds
      have cells : ∀ k, k < lg →
          PairAction (Cm k) id (fun z ↦ word dim (cLevelWN n qb st qz qx k z)) := by
        intro k _
        have hu := cLevel_use (F := F) (treeLevelCtx_lk c dim n qb st qz qx (0 + k)) T (hrow k)
        rwa [Nat.zero_add] at hu
      have hloop := PairAction.range Cm (fun k w ↦ cLevelWN n qb st qz qx k w) lg cells
        (fun k z _ hz ↦ cLevelWN_lt n qb st qz qx k z T.st0 T.bz T.xz hbf hzf hxf hz)
      have hpre := hloop.pre
        (fun z ↦ Zn n lg qb st qz qx z
          (cTreeWordN 0 n (getRegSN z qb st n) (getRegN z (qz + 1) n)))
        (fun z hz ↦ frame_lt T hz _)
      intro z z' hz hz'
      rw [hpre z z' hz hz']
      simp only [cRoundsInv_fold n lg qb st qz qx _ T.st0 T.bz T.bx T.xz _ lg le_rfl]

#verify_clean gRounds_parsedCall
#verify_clean gRoundsInv_parsedCall
#verify_clean cRounds_parsedCall
#verify_clean cRoundsInv_parsedCall

end FormalRV.Audit.CainXu2026.CxFullLeaves
