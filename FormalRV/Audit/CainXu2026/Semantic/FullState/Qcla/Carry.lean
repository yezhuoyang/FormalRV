import FormalRV.Audit.CainXu2026.Semantic.FullState.Qcla.Rounds
import FormalRV.Arithmetic.Corpus.CorpusArithCuccaroRail

/-!
# Cain–Xu QCLA carry rows and `qclaComputeInv`, from their callees' rows

This module composes the Cain–Xu carry-lookahead rows. It reads the rounds rows' actions
(`pRounds_rowAction`, `gRounds_rowAction`, `cRounds_rowAction` and their inverses) and proves
`qclaCarry` and `qclaCarryInv` from their four rounds rows each (`carry_parsedCall`,
`carryInv_parsedCall`), with the carry word transferred from the canonical table (`cWordPG_val`) and
the joins between rows (`join_P_in`, `join_P_out`, ...). It gives the band leaves called inside a
gadget and their actions (`initP_parsedCallG`, `initP_rowAction`, ...) and proves
`computeInv_parsedCall`, `qclaComputeInv` from its three callees' rows. It ends with band shapes
(`Shape`, `Shape.eq`, `Shape.initG`, `Shape.initP`, ...), which read a machine word band by band.
`InPlace` builds on it.
-/

set_option autoImplicit false

/-! ## Composing rows: reparameterisation, chaining, and the rounds rows' actions -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.CainXu2026.QclaTreeWords (pTreeWordN gTreeWordN cTreeWordN)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

/-! ### The rounds rows' actions — their only use -/

theorem pRoundsReq_holds {fu : Nat} {c : Ctx} {dim n lg qb st qx : Nat}
    (h : RoundsLk c dim n lg qb st qx) (hn0 : 0 < n) (hst0 : 0 < st)
    (hbx : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j) (hfb : qb + st * n ≤ dim)
    (hfx : qx + n ≤ dim) : SProp'.holds cxNewDefs fu c sPRounds.requires :=
  ⟨holds_lt _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.n) hn0,
    holds_lt _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.st) hst0,
    bx_holds _ _ _ n qb st qx h.n h.qb h.st h.qx hbx,
    holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n h.qb h.st h.n)
      (valN_var _ _ _ _ _ h.dim) hfb,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ h.qx)
      (valN_var _ _ _ _ _ h.n)) (valN_var _ _ _ _ _ h.dim) hfx⟩

theorem pRounds_rowAction {F dim n lg qb st qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : RoundsLk cc dim n lg qb st qx) (hn0 : 0 < n) (hst0 : 0 < st)
    (hbx : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j) (hfb : qb + st * n ≤ dim)
    (hfx : qx + n ≤ dim) (hrow : Block sPRounds cxNewDefs (F + n + lg + 4) cc dim C) :
    PairAction C (fun z ↦ setRegN z qx n 0)
      (fun z ↦ word dim (setRegN z qx n (pTreeWordN (lg - 1) n (getRegSN z qb st n)))) :=
  pairAction_of_block sPRounds cxNewDefs _ dim cc C zeroXE treeXE _ _ rfl rfl rfl h.dim
    (fun a z ↦ zeroXE_value (F + n + lg + 3) (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ treeXE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a ↦ pRoundsReq_holds (h.amp a) hn0 hst0 hbx hfb hfx) hrow

theorem pRoundsInv_rowAction {F dim n lg qb st qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : RoundsLk cc dim n lg qb st qx) (hn0 : 0 < n) (hst0 : 0 < st)
    (hbx : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j) (hfb : qb + st * n ≤ dim)
    (hfx : qx + n ≤ dim) (hrow : Block sPRoundsInv cxNewDefs (F + n + lg + 4) cc dim C) :
    PairAction C (fun z ↦ setRegN z qx n (pTreeWordN (lg - 1) n (getRegSN z qb st n)))
      (fun z ↦ word dim (setRegN z qx n 0)) :=
  pairAction_of_block sPRoundsInv cxNewDefs _ dim cc C treeXE zeroXE _ _ rfl rfl rfl h.dim
    (fun a z ↦ treeXE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ zeroXE_value (F + n + lg + 3) (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a ↦ pRoundsReq_holds (h.amp a) hn0 hst0 hbx hfb hfx) hrow

theorem treeReq_holds {fu : Nat} {c : Ctx} {dim n lg qb st qz qx : Nat}
    (h : TreeRLk c dim n lg qb st qz qx) (T : TreeFacts dim n qb st qz qx) :
    SProp'.holds cxNewDefs fu c sCLevel.requires :=
  T.stateHolds h.r.dim h.r.n h.r.qb h.r.st h.qz h.r.qx

/-- the G/C frame's generate and propagate, read from the original word -/
abbrev Pz (n qb st z : Nat) : Nat := getRegSN z qb st n
abbrev Gz (n qz z : Nat) : Nat := getRegN z (qz + 1) n

theorem gRounds_rowAction {F dim n lg qb st qz qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : TreeRLk cc dim n lg qb st qz qx) (T : TreeFacts dim n qb st qz qx)
    (hrow : Block sGRounds cxNewDefs (F + 2 * n + lg + 6) cc dim C) :
    PairAction C (fun z ↦ setRegN (Xn n lg qb st qx z) qz 1 0)
      (fun z ↦ word dim (Zn n lg qb st qz qx z (gTreeWordN lg n (Pz n qb st z) (Gz n qz z)))) :=
  pairAction_of_block sGRounds cxNewDefs _ dim cc C gInE gOutE _ _ rfl rfl rfl h.r.dim
    (fun a z ↦ gInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ gOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a ↦ treeReq_holds (h.amp a) T) hrow

theorem gRoundsInv_rowAction {F dim n lg qb st qz qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : TreeRLk cc dim n lg qb st qz qx) (T : TreeFacts dim n qb st qz qx)
    (hrow : Block sGRoundsInv cxNewDefs (F + 2 * n + lg + 6) cc dim C) :
    PairAction C (fun z ↦ Zn n lg qb st qz qx z (gTreeWordN lg n (Pz n qb st z) (Gz n qz z)))
      (fun z ↦ word dim (setRegN (Xn n lg qb st qx z) qz 1 0)) :=
  pairAction_of_block sGRoundsInv cxNewDefs _ dim cc C gOutE gInE _ _ rfl rfl rfl h.r.dim
    (fun a z ↦ gOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ gInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a ↦ treeReq_holds (h.amp a) T) hrow

theorem cRounds_rowAction {F dim n lg qb st qz qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : TreeRLk cc dim n lg qb st qz qx) (T : TreeFacts dim n qb st qz qx)
    (hrow : Block sCRounds cxNewDefs (F + 2 * n + lg + 6) cc dim C) :
    PairAction C (fun z ↦ Zn n lg qb st qz qx z (cTreeWordN lg n (Pz n qb st z) (Gz n qz z)))
      (fun z ↦ word dim (Zn n lg qb st qz qx z (cTreeWordN 0 n (Pz n qb st z) (Gz n qz z)))) :=
  pairAction_of_block sCRounds cxNewDefs _ dim cc C (cTreeE (V "lg")) (cTreeE (L 0)) _ _
    rfl rfl rfl h.r.dim
    (fun a z ↦ cTreeE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _) _ lg
      (valN_var _ _ _ _ _ (h.word a z).r.lg))
    (fun a z ↦ cTreeE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _) _ 0
      (evalF_lit_any _ _ _ _))
    (fun a ↦ treeReq_holds (h.amp a) T) hrow

theorem cRoundsInv_rowAction {F dim n lg qb st qz qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : TreeRLk cc dim n lg qb st qz qx) (T : TreeFacts dim n qb st qz qx)
    (hrow : Block sCRoundsInv cxNewDefs (F + 2 * n + lg + 6) cc dim C) :
    PairAction C (fun z ↦ Zn n lg qb st qz qx z (cTreeWordN 0 n (Pz n qb st z) (Gz n qz z)))
      (fun z ↦ word dim (Zn n lg qb st qz qx z (cTreeWordN lg n (Pz n qb st z) (Gz n qz z)))) :=
  pairAction_of_block sCRoundsInv cxNewDefs _ dim cc C (cTreeE (L 0)) (cTreeE (V "lg")) _ _
    rfl rfl rfl h.r.dim
    (fun a z ↦ cTreeE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _) _ 0
      (evalF_lit_any _ _ _ _))
    (fun a z ↦ cTreeE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _) _ lg
      (valN_var _ _ _ _ _ (h.word a z).r.lg))
    (fun a ↦ treeReq_holds (h.amp a) T) hrow

#verify_clean pRounds_rowAction
#verify_clean gRoundsInv_rowAction
#verify_clean cRoundsInv_rowAction

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## `qclaCarry` and `qclaCarryInv`, from the four rounds rows each

    qclaCarry     = qclaPRounds ; qclaGRounds    ; qclaCRounds    ; qclaPRoundsInv
    qclaCarryInv  = qclaPRounds ; qclaCRoundsInv ; qclaGRoundsInv ; qclaPRoundsInv

Each call is known only through its parsed row (`*_rowAction`).  The joins are register algebra
on the rows' words, plus two tree identities: the last generate tree is the first carry tree
(`cTreeWordN_top`, needs `n < 2·2^lg`), and carry tree `0` is the carry word
(`cTreeWordN_bottom`). -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxDefs cxGadgets cx_cWordPG_lookup
  cx_cFromPG_lookup cx_bit_lookup cx_cWordPG_value cFromPGBody)
open FormalRV.Audit.CainXu2026.QclaTreeWords (pTreeWordN gTreeWordN cTreeWordN)
open FormalRV.Audit.CainXu2026.QclaCarryRows (cTreeWordN_top cTreeWordN_bottom)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

qparmspec_def sCarry from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCarry"
qparmspec_def sCarryInv from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCarryInv"

/-! ### The carry word, by transfer from the canonical table -/

def cwNames : List String := ["cWordPG", "cFromPG", "bit"]

theorem cw_agree : DefAgreeOn cxDefs cxNewDefs cwNames := by
  intro nm hnm
  simp only [cwNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl <;> rfl

theorem cw_closed : DefClosedOn cxDefs cwNames := by
  intro nm hnm d hd x hx
  simp only [cwNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl
  · rw [cx_cWordPG_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf, cwNames]
  · rw [cx_cFromPG_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf, cFromPGBody, cwNames]
  · rw [cx_bit_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf, cwNames]

theorem cWordPG_val (F : Nat) (c : Ctx) (Ne Pe Ge : SExpr) (n pv gv : Nat)
    (hN : SExpr.evalF cxNewDefs (F + (n + 1)) c Ne = (n : ℂ))
    (hP : SExpr.evalF cxNewDefs (F + (n + 1)) c Pe = (pv : ℂ))
    (hG : SExpr.evalF cxNewDefs (F + (n + 1)) c Ge = (gv : ℂ)) :
    SExpr.evalF cxNewDefs (F + (n + 2)) c (.app "cWordPG" [Ne, Pe, Ge])
      = (bitWord (cPG pv gv) (n + 1) : ℂ) := by
  have hargs : [Ne, Pe, Ge].map (fun a ↦ SExpr.evalF cxNewDefs (F + (n + 1)) c a) =
      [SExpr.lit n, SExpr.lit pv, SExpr.lit gv].map
        (fun a ↦ SExpr.evalF cxNewDefs (F + (n + 1)) c a) := by
    simp only [List.map_cons, List.map_nil, hN, hP, hG, evalF_lit_any]
  rw [show F + (n + 2) = (F + (n + 1)) + 1 from by omega,
    FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr cxNewDefs (F + (n + 1)) c _ _ _ hargs,
    ← evalF_defEnv_congr cxDefs cxNewDefs cwNames cw_agree cw_closed _ _
      (by intro nm hnm
          simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf] at hnm
          simp [cwNames, hnm]) c,
    show (F + (n + 1)) + 1 = F + (n + 2) from by omega]
  exact cx_cWordPG_value pv gv n F c _ _ _ (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
    (evalF_lit_any _ _ _ _)

/-! ### Register facts the joins use -/

/-- two bands with no common wire are separated -/
theorem sep_of_pointwise {n qz qx : Nat} (hn : 0 < n)
    (hxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) : qx + n ≤ qz ∨ qz + (n + 1) ≤ qx := by
  by_contra h
  push Not at h
  by_cases hle : qx ≤ qz
  · exact hxz (qz - qx) (by omega) 0 (by omega) (by omega)
  · exact hxz 0 hn (qx - qz) (by omega) (by omega)

/-- a write off the strided band leaves the strided reader alone -/
theorem getRegSN_setRegN_off {z b k v qb st n : Nat}
    (h : ∀ i, i < n → qb + st * i < b ∨ b + k ≤ qb + st * i) :
    getRegSN (setRegN z b k v) qb st n = getRegSN z qb st n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegSN, testBit_getRegSN]
  by_cases hi : i < n
  · rw [testBit_setRegN, ite_eq_right (by have := h i hi; omega)]
  · simp [hi]

theorem qb_off_qz {n qb st qz k : Nat} (hk : k ≤ n + 1)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j) :
    ∀ i, i < n → qb + st * i < qz ∨ qz + k ≤ qb + st * i := by
  intro i hi
  by_contra hc
  push Not at hc
  exact hbz i hi (qb + st * i - qz) (by omega) (by omega)

/-! ### The carry rows' words -/

def kXE : SExpr := .app "setReg" [V "z", V "qx", V "n", L 0]
def kInE : SExpr := .app "setReg" [kXE, V "qz", L 1, L 0]
def kOutE : SExpr := .app "setReg" [kXE, V "qz", (V "n").add (L 1),
  .app "cWordPG" [V "n", PgE, GgE]]

abbrev KIn (n qz qx z : Nat) : Nat := setRegN (setRegN z qx n 0) qz 1 0
abbrev KOut (n qb st qz qx z : Nat) : Nat :=
  setRegN (setRegN z qx n 0) qz (n + 1) (bitWord (cPG (Pz n qb st z) (Gz n qz z)) (n + 1))

theorem kInE_value (F : Nat) {c : Ctx} {dim n lg qb st qz qx : Nat}
    (h : TreeRLk c dim n lg qb st qz qx) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + n + 4) c kInE = (KIn n qz qx z : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup (F + n + 3) c _ _ _ _ _ qz 1 0
    (zeroXE_value (F + n + 2) h.r z hz) (valN_var _ _ _ _ _ h.qz) (evalF_lit_any _ _ _ _)
    (evalF_lit_any _ _ _ _)

theorem kOutE_value (F : Nat) {c : Ctx} {dim n lg qb st qz qx : Nat}
    (h : TreeRLk c dim n lg qb st qz qx) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + n + 4) c kOutE = (KOut n qb st qz qx z : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup (F + n + 3) c _ _ _ _ _ qz (n + 1) _
    (zeroXE_value (F + n + 2) h.r z hz) (valN_var _ _ _ _ _ h.qz)
    (evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ h.r.n) (evalF_lit_any _ _ _ _))
    (fuel_cast (cWordPG_val (F + 1) c _ _ _ n _ _
      (fuel_cast (valN_var _ _ _ _ _ h.r.n) rfl)
      (fuel_cast (cxGetRegS_value (F + n) c _ _ _ _ z qb st n (valN_var _ _ _ _ _ hz)
        (valN_var _ _ _ _ _ h.r.qb) (valN_var _ _ _ _ _ h.r.st) (valN_var _ _ _ _ _ h.r.n))
        (by omega))
      (fuel_cast (getReg_value cxNewDefs new_getReg_lookup (F + n + 1) c _ _ _ z (qz + 1) n
        (valN_var _ _ _ _ _ hz)
        (evalF_add_nat _ _ _ _ _ qz 1 (valN_var _ _ _ _ _ h.qz) (evalF_lit_any _ _ _ _))
        (valN_var _ _ _ _ _ h.r.n)) (by omega))) (by omega))

/-- the carry rows' `requires` facts -/
theorem carryReq {fu : Nat} {c : Ctx} {dim n lg qb st qz qx : Nat}
    (h : TreeRLk c dim n lg qb st qz qx) (b : SpecBlock) (hb : b.requires = sCarry.requires)
    (hr : SProp'.holds cxNewDefs fu c b.requires) :
    TreeFacts dim n qb st qz qx ∧ n < 2 * 2 ^ lg := by
  rw [hb] at hr
  obtain ⟨h1, h2, h3, rest⟩ := hr
  refine ⟨TreeFacts.ofHolds h.r.dim h.r.n h.r.qb h.r.st h.qz h.r.qx ⟨h1, h2, rest⟩, ?_⟩
  exact lt_of_holds _ _ _ _ _ n (2 * 2 ^ lg) (valN_var _ _ _ _ _ h.r.n)
    (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_pow _ _ _ _ _ 2 lg (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.r.lg))) h3

/-! ### The joins -/

section Joins

variable {dim n lg qb st qz qx : Nat} (T : TreeFacts dim n qb st qz qx)
include T

theorem sep_qzx : qz + 1 ≤ qx ∨ qx + n ≤ qz := by
  rcases sep_of_pointwise T.n0 T.xz with h | h <;> omega

theorem sep_qzx' : qz + (n + 1) ≤ qx ∨ qx + n ≤ qz := by
  rcases sep_of_pointwise T.n0 T.xz with h | h <;> omega

theorem P_setRegN_qz (z k v : Nat) (hk : k ≤ n + 1) :
    Pz n qb st (setRegN z qz k v) = Pz n qb st z :=
  getRegSN_setRegN_off (qb_off_qz hk T.bz)

/-- the P rounds' tree on the word with the carry-in cleared -/
theorem join_P_in (z : Nat) :
    setRegN (setRegN z qz 1 0) qx n 0 = KIn n qz qx z :=
  setRegN_comm (sep_qzx T)

theorem join_P_out (z : Nat) :
    setRegN (setRegN z qz 1 0) qx n (pTreeWordN (lg - 1) n (getRegSN (setRegN z qz 1 0) qb st n))
      = setRegN (Xn n lg qb st qx z) qz 1 0 := by
  rw [show getRegSN (setRegN z qz 1 0) qb st n = getRegSN z qb st n from
    P_setRegN_qz T z 1 0 (by omega)]
  exact setRegN_comm (sep_qzx T)

/-- the P inverse's tree on the word holding carry word `v` -/
theorem join_Pinv_in (z v : Nat) :
    setRegN (setRegN z qz (n + 1) v) qx n
        (pTreeWordN (lg - 1) n (getRegSN (setRegN z qz (n + 1) v) qb st n))
      = Zn n lg qb st qz qx z v := by
  rw [show getRegSN (setRegN z qz (n + 1) v) qb st n = getRegSN z qb st n from
    P_setRegN_qz T z (n + 1) v le_rfl]
  exact setRegN_comm (sep_qzx' T)

theorem join_Pinv_out (z v : Nat) :
    setRegN (setRegN z qz (n + 1) v) qx n 0 = setRegN (setRegN z qx n 0) qz (n + 1) v :=
  setRegN_comm (sep_qzx' T)

theorem join_P1_in (z : Nat) :
    setRegN (setRegN z qz 1 0) qx n (pTreeWordN (lg - 1) n (getRegSN (setRegN z qz 1 0) qb st n))
      = setRegN (Xn n lg qb st qx z) qz 1 0 := join_P_out T z

end Joins

/-! ### `qclaCarry` -/

/-- **`qclaCarry` from its four rounds rows.** -/
theorem carry_parsedCall (F G dim n lg qb st qz qx : Nat) (c : Ctx)
    (h : TreeRLk c dim n lg qb st qz qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 11) env (callGC "qclaCarry" n lg qb st qz qx)).toBaseCom
        [] dim venv 0 = some C
      ∧ Block sCarry cxNewDefs (F + n + 4) c dim C := by
  obtain ⟨C1, l1, b1⟩ := pRounds_parsedCall F (G + 3) dim n lg qb st qx c h.r env venv
  obtain ⟨C2, l2, b2⟩ := gRounds_parsedCall F (G + 2) dim n lg qb st qz qx c h env venv
  obtain ⟨C3, l3, b3⟩ := cRounds_parsedCall F (G + 1) dim n lg qb st qz qx c h env venv
  obtain ⟨C4, l4, b4⟩ := pRoundsInv_parsedCall F G dim n lg qb st qx c h.r env venv
  refine ⟨Com.useq C1 (Com.useq C2 (Com.useq C3 C4)), ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 11) env (callGC "qclaCarry" n lg qb st qz qx)
        = Circ.seq (elabAt cxGadgets [] (G + 9) env (callPRounds n lg qb st qx))
            (Circ.seq (elabAt cxGadgets [] (G + 8) env (callGC "qclaGRounds" n lg qb st qz qx))
              (Circ.seq (elabAt cxGadgets [] (G + 7) env (callGC "qclaCRounds" n lg qb st qz qx))
                (elabAt cxGadgets [] (G + 7) env (callPRoundsInv n lg qb st qx)))) := rfl
    rw [hel]
    exact toBaseCom_seq [] venv 0 _ _ _ _ l1 (toBaseCom_seq [] venv 0 _ _ _ _ l2
      (toBaseCom_seq [] venv 0 _ _ _ _ l3 l4))
  · apply block_of_pairAction sCarry cxNewDefs (F + n + 4) dim c _ kInE kOutE
      (KIn n qz qx) (KOut n qb st qz qx) rfl rfl rfl h.r.dim
    · intro a z; exact kInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a z; exact kOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      obtain ⟨T, hlg⟩ := carryReq (h.amp a) sCarry rfl hreq
      have a1 := PairAction.congr (PairAction.congr_inp (PairAction.precomp
        (pRounds_rowAction h.r T.n0 T.st0 T.bx T.fb T.fx b1) (fun z ↦ setRegN z qz 1 0)
        (fun z hz ↦ setRegN_lt hz (by have := T.fz; omega))) (fun z _ ↦ join_P_in T z))
        (fun z _ ↦ by rw [join_P_out T z])
      have a2 := gRounds_rowAction h T b2
      have a3 := PairAction.congr_inp (cRounds_rowAction h T b3)
        (fun z _ ↦ by rw [cTreeWordN_top n lg _ _ hlg])
      have a4 := PairAction.congr (PairAction.congr_inp (PairAction.precomp
        (pRoundsInv_rowAction h.r T.n0 T.st0 T.bx T.fb T.fx b4)
        (fun z ↦ setRegN z qz (n + 1) (cTreeWordN 0 n (Pz n qb st z) (Gz n qz z)))
        (fun z hz ↦ setRegN_lt hz T.fz))
        (fun z _ ↦ join_Pinv_in T z _))
        (fun z _ ↦ by rw [join_Pinv_out T z, cTreeWordN_bottom])
      exact PairAction.then a1 (PairAction.then a2 (PairAction.then a3 a4))

/-- **`qclaCarryInv` from its four rounds rows.** -/
theorem carryInv_parsedCall (F G dim n lg qb st qz qx : Nat) (c : Ctx)
    (h : TreeRLk c dim n lg qb st qz qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 11) env (callGC "qclaCarryInv" n lg qb st qz qx)).toBaseCom
        [] dim venv 0 = some C
      ∧ Block sCarryInv cxNewDefs (F + n + 4) c dim C := by
  obtain ⟨C1, l1, b1⟩ := pRounds_parsedCall F (G + 3) dim n lg qb st qx c h.r env venv
  obtain ⟨C2, l2, b2⟩ := cRoundsInv_parsedCall F (G + 2) dim n lg qb st qz qx c h env venv
  obtain ⟨C3, l3, b3⟩ := gRoundsInv_parsedCall F G dim n lg qb st qz qx c h env venv
  obtain ⟨C4, l4, b4⟩ := pRoundsInv_parsedCall F G dim n lg qb st qx c h.r env venv
  refine ⟨Com.useq C1 (Com.useq C2 (Com.useq C3 C4)), ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 11) env (callGC "qclaCarryInv" n lg qb st qz qx)
        = Circ.seq (elabAt cxGadgets [] (G + 9) env (callPRounds n lg qb st qx))
            (Circ.seq (elabAt cxGadgets [] (G + 8) env
                (callGC "qclaCRoundsInv" n lg qb st qz qx))
              (Circ.seq (elabAt cxGadgets [] (G + 7) env
                  (callGC "qclaGRoundsInv" n lg qb st qz qx))
                (elabAt cxGadgets [] (G + 7) env (callPRoundsInv n lg qb st qx)))) := rfl
    rw [hel]
    exact toBaseCom_seq [] venv 0 _ _ _ _ l1 (toBaseCom_seq [] venv 0 _ _ _ _ l2
      (toBaseCom_seq [] venv 0 _ _ _ _ l3 l4))
  · apply block_of_pairAction sCarryInv cxNewDefs (F + n + 4) dim c _ kOutE kInE
      (KOut n qb st qz qx) (KIn n qz qx) rfl rfl rfl h.r.dim
    · intro a z; exact kOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a z; exact kInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      obtain ⟨T, hlg⟩ := carryReq (h.amp a) sCarryInv rfl hreq
      have a1 := PairAction.congr (PairAction.congr_inp (PairAction.precomp
        (pRounds_rowAction h.r T.n0 T.st0 T.bx T.fb T.fx b1)
        (fun z ↦ setRegN z qz (n + 1) (cTreeWordN 0 n (Pz n qb st z) (Gz n qz z)))
        (fun z hz ↦ setRegN_lt hz T.fz))
        (fun z _ ↦ by rw [join_Pinv_out T z, cTreeWordN_bottom]))
        (fun z _ ↦ by rw [join_Pinv_in T z _])
      have a2 := PairAction.congr (cRoundsInv_rowAction h T b2)
        (fun z _ ↦ by rw [cTreeWordN_top n lg _ _ hlg])
      have a3 := gRoundsInv_rowAction h T b3
      have a4 := PairAction.congr (PairAction.congr_inp (PairAction.precomp
        (pRoundsInv_rowAction h.r T.n0 T.st0 T.bx T.fb T.fx b4) (fun z ↦ setRegN z qz 1 0)
        (fun z hz ↦ setRegN_lt hz (by have := T.fz; omega))) (fun z _ ↦ join_P1_in T z))
        (fun z _ ↦ by rw [join_P_in T z])
      exact PairAction.then a1 (PairAction.then a2 (PairAction.then a3 a4))

#verify_clean cWordPG_val
#verify_clean carry_parsedCall
#verify_clean carryInv_parsedCall

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## Tools for `qclaComputeInv`: the band leaves inside a gadget, the carry rows' action,
and the ripple carry word -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxDefs cxGadgets cx_carryWord_lookup
  cx_carryAt_lookup cx_maj3_lookup cx_bit_lookup cx_carryWord_value maj3Body
  qclaInitP_lower_gate qclaInitG_lower_gate qclaNotB_lower_gate)
open FormalRV.Arithmetic.Corpus (val_var carryAtBody)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

/-! ### The loop words, bit by bit (word algebra, no gate) -/

theorem cxWN_at {m w ca cs ta ts k : Nat} (hts : 0 < ts) (hk : k < m) :
    (cxWN m w ca cs ta ts).testBit (ta + ts * k)
      = xor (w.testBit (ta + ts * k)) (w.testBit (ca + cs * k)) := by
  rw [cxWN, testBit_natXor, testBit_maskN_at m ta ts _ hts (fun j ↦ bitN_lt_two _ _) k hk,
    bitN_eq_one]

theorem cxWN_off {m w ca cs ta ts q : Nat} (hts : 0 < ts) (hq : ∀ k, k < m → q ≠ ta + ts * k) :
    (cxWN m w ca cs ta ts).testBit q = w.testBit q := by
  rw [cxWN, testBit_natXor, testBit_maskN_off m ta ts _ hts (fun j ↦ bitN_lt_two _ _) q hq,
    Bool.xor_false]

theorem ccxWN_at {m w ca cs da ds ta ts k : Nat} (hts : 0 < ts) (hk : k < m) :
    (ccxWN m w ca cs da ds ta ts).testBit (ta + ts * k)
      = xor (w.testBit (ta + ts * k)) (w.testBit (ca + cs * k) && w.testBit (da + ds * k)) := by
  rw [ccxWN, testBit_natXor, testBit_maskN_at m ta ts _ hts (fun j ↦ bitN_mul_lt _ _ _) k hk,
    bitN_mul_eq_one]

theorem ccxWN_off {m w ca cs da ds ta ts q : Nat} (hts : 0 < ts)
    (hq : ∀ k, k < m → q ≠ ta + ts * k) :
    (ccxWN m w ca cs da ds ta ts).testBit q = w.testBit q := by
  rw [ccxWN, testBit_natXor, testBit_maskN_off m ta ts _ hts (fun j ↦ bitN_mul_lt _ _ _) q hq,
    Bool.xor_false]

theorem cxWN_lt {dim m w ca cs ta ts : Nat} (hts : 0 < ts) (hw : w < 2 ^ dim)
    (hfit : ∀ k, k < m → ta + ts * k < dim) : cxWN m w ca cs ta ts < 2 ^ dim :=
  lt_of_bits fun q hq ↦ by
    rw [cxWN_off hts (fun k hk he ↦ by have := hfit k hk; omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hq))

/-! ### The band leaves, called with `@ id()` inside a gadget -/

def callInitP (m qa qb st : Nat) : Circ := Circ.call "qclaInitP"
  [GExpr.lit m, GExpr.lit qa, GExpr.lit qb, GExpr.lit st] (MapExpr.gen (GExpr.var "#i"))
def callInitG (n qa qb st qz : Nat) : Circ := Circ.call "qclaInitG"
  [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
  (MapExpr.gen (GExpr.var "#i"))
def callNotB (m qb st : Nat) : Circ := Circ.call "qclaNotB"
  [GExpr.lit m, GExpr.lit qb, GExpr.lit st] (MapExpr.gen (GExpr.var "#i"))

/-- the band leaves' parameter context -/
def bandCtx (c : Ctx) (xs : List (String × Nat)) : Ctx := bindCtx c xs

theorem initP_parsedCallG (F G dim m qa qb st : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (m : ℂ))
    (hqa : c.lookupVar "qa" = (qa : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 3) env (callInitP m qa qb st)).toBaseCom [] dim venv 0 = some C
      ∧ Block sInitP cxNewDefs (F + 2) c dim C :=
  ⟨_, qclaInitP_lower_gate dim m qa qb st G env venv,
    initP_block F dim m qa qb st c hd hn hqa hqb hst⟩

theorem initG_parsedCallG (F G dim n qa qb st qz : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqa : c.lookupVar "qa" = (qa : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqz : c.lookupVar "qz" = (qz : ℂ))
    (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 3) env (callInitG n qa qb st qz)).toBaseCom [] dim venv 0
        = some C
      ∧ Block sInitG cxNewDefs (F + 2) c dim C :=
  ⟨_, qclaInitG_lower_gate dim n qa qb st qz G env venv,
    initG_block F dim n qa qb st qz c hd hn hqa hqb hst hqz⟩

theorem notB_parsedCallG (F G dim m qb st : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (m : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 3) env (callNotB m qb st)).toBaseCom [] dim venv 0 = some C
      ∧ Block sNotB cxNewDefs (F + 2) c dim C :=
  ⟨_, qclaNotB_lower_gate dim m qb st G env venv, notB_block F dim m qb st c hd hn hqb hst⟩

/-! ### The band leaves' actions — their only use -/

theorem initP_rowAction {F dim m qa qb st : Nat} {cc : Ctx} {C : BaseCom dim}
    (hd : cc.lookupVar "dim" = (dim : ℂ)) (hn : cc.lookupVar "n" = (m : ℂ))
    (hqa : cc.lookupVar "qa" = (qa : ℂ)) (hqb : cc.lookupVar "qb" = (qb : ℂ))
    (hst : cc.lookupVar "st" = (st : ℂ)) (hm0 : 0 < m) (hst0 : 0 < st)
    (hab : ∀ i, i < m → ∀ j, j < m → qa + st * i ≠ qb + st * j)
    (hfa : qa + st * m ≤ dim) (hfb : qb + st * m ≤ dim)
    (hrow : Block sInitP cxNewDefs (F + 2) cc dim C) :
    PairAction C id (fun z ↦ word dim (cxWN m z qa st qb st)) := by
  refine pairAction_of_block sInitP cxNewDefs (F + 2) dim cc C (.var "z") initPE id _
    rfl rfl rfl hd (fun _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)) (fun a z ↦ ?_)
    (fun a ↦ ?_) hrow
  · have hn := lk_amp a hn
    have hqa := lk_amp a hqa
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    exact cxWord_value F _ _ _ _ _ _ _ m z qa st qb st
      (val_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqa)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
  · have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqa := lk_amp a hqa
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    exact ⟨holds_lt _ _ _ _ _ 0 m (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) hm0,
      holds_lt _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) hst0,
      holds_disj _ _ _ _ _ _ _ m m (fun i ↦ qa + st * i) (fun j ↦ qb + st * j)
        (valN_var _ _ _ _ _ hn) (fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
        (fun i j ↦ aff_value _ _ _ _ _ _ qa st i (lk_ne _ (by decide) (lk_ne _ (by decide) hqa))
          (lk_ne _ (by decide) (lk_ne _ (by decide) hst))
          (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)))
        (fun i j ↦ aff_value _ _ _ _ _ _ qb st j (lk_ne _ (by decide) (lk_ne _ (by decide) hqb))
          (lk_ne _ (by decide) (lk_ne _ (by decide) hst)) (lookupVar_withVar_shadows _ _ _)) hab,
      holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qa st m hqa hst hn) (valN_var _ _ _ _ _ hd) hfa,
      holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st m hqb hst hn) (valN_var _ _ _ _ _ hd) hfb⟩

theorem initG_rowAction {F dim n qa qb st qz : Nat} {cc : Ctx} {C : BaseCom dim}
    (hd : cc.lookupVar "dim" = (dim : ℂ)) (hn : cc.lookupVar "n" = (n : ℂ))
    (hqa : cc.lookupVar "qa" = (qa : ℂ)) (hqb : cc.lookupVar "qb" = (qb : ℂ))
    (hst : cc.lookupVar "st" = (st : ℂ)) (hqz : cc.lookupVar "qz" = (qz : ℂ))
    (hn0 : 0 < n) (hst0 : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + j + 1)
    (hbz : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j + 1)
    (hfa : qa + st * n ≤ dim) (hfb : qb + st * n ≤ dim) (hfz : qz + n + 1 ≤ dim)
    (hrow : Block sInitG cxNewDefs (F + 2) cc dim C) :
    PairAction C id (fun z ↦ word dim (ccxWN n z qa st qb st (qz + 1) 1)) := by
  refine pairAction_of_block sInitG cxNewDefs (F + 2) dim cc C (.var "z") initGE id _
    rfl rfl rfl hd (fun _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)) (fun a z ↦ ?_)
    (fun a ↦ ?_) hrow
  · have hn := lk_amp a hn
    have hqa := lk_amp a hqa
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    exact ccxWord_value F _ _ _ _ _ _ _ _ _ n z qa st qb st (qz + 1) 1
      (val_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqa)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
      (evalF_add_nat _ _ _ _ _ qz 1 (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqz))
        (evalF_lit_any _ _ _ _))
      (evalF_lit_any _ _ _ _)
  · have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqa := lk_amp a hqa
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    have lkij : ∀ (s : String) (v : Nat) (i j : Nat), "i" ≠ s → "j" ≠ s →
        (ampCtx cc a).lookupVar s = (v : ℂ) →
        (((ampCtx cc a).withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar s = (v : ℂ) :=
      fun s v i j hi hj h ↦ lk_ne _ hj (lk_ne _ hi h)
    have ai : ∀ (s : String) (v : Nat), "i" ≠ s → "j" ≠ s →
        (ampCtx cc a).lookupVar s = (v : ℂ) → ∀ i j : Nat, SExpr.evalF cxNewDefs (F + 2)
          (((ampCtx cc a).withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
          ((SExpr.var s).add ((SExpr.var "st").mul (.var "i"))) = ((v + st * i : Nat) : ℂ) :=
      fun s v hsi hsj h i j ↦ aff_value _ _ _ _ _ _ v st i (lkij s v i j hsi hsj h)
        (lkij "st" st i j (by decide) (by decide) hst)
        (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))
    have zj : ∀ i j : Nat, SExpr.evalF cxNewDefs (F + 2)
        (((ampCtx cc a).withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
        (((SExpr.var "qz").add (.var "j")).add (.lit 1)) = ((qz + j + 1 : Nat) : ℂ) :=
      fun i j ↦ evalF_add_nat _ _ _ _ _ (qz + j) 1
        (evalF_add_nat _ _ _ _ _ qz j
        (valN_var _ _ _ _ _ (lkij "qz" qz i j (by decide) (by decide) hqz))
          (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) (evalF_lit_any _ _ _ _)
    have hN := valN_var cxNewDefs (F + 2) (ampCtx cc a) "n" n hn
    have hM : ∀ i : Nat, SExpr.evalF cxNewDefs (F + 2) ((ampCtx cc a).withVar "i" (i : ℂ))
        (.var "n") = (n : ℂ) := fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)
    exact ⟨holds_lt _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) hN hn0,
      holds_lt _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) hst0,
      holds_disj _ _ _ _ _ _ _ n n (fun i ↦ qa + st * i) (fun j ↦ qb + st * j) hN hM
        (ai "qa" qa (by decide) (by decide) hqa)
        (fun i j ↦ aff_value _ _ _ _ _ _ qb st j (lkij "qb" qb i j (by decide) (by decide) hqb)
          (lkij "st" st i j (by decide) (by decide) hst) (lookupVar_withVar_shadows _ _ _)) hab,
      holds_disj _ _ _ _ _ _ _ n n (fun i ↦ qa + st * i) (fun j ↦ qz + j + 1) hN hM
        (ai "qa" qa (by decide) (by decide) hqa) zj haz,
      holds_disj _ _ _ _ _ _ _ n n (fun i ↦ qb + st * i) (fun j ↦ qz + j + 1) hN hM
        (ai "qb" qb (by decide) (by decide) hqb) zj hbz,
      holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qa st n hqa hst hn) (valN_var _ _ _ _ _ hd) hfa,
      holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn) (valN_var _ _ _ _ _ hd) hfb,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ (qz + n) 1
        (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
        (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hd) hfz⟩

/-! ### The carry rows' actions -/

theorem carryReq_holds {fu : Nat} {c : Ctx} {dim n lg qb st qz qx : Nat}
    (h : TreeRLk c dim n lg qb st qz qx) (T : TreeFacts dim n qb st qz qx)
    (hlg : n < 2 * 2 ^ lg) : SProp'.holds cxNewDefs fu c sCarry.requires := by
  obtain ⟨h1, h2, rest⟩ := T.stateHolds (F := fu) h.r.dim h.r.n h.r.qb h.r.st h.qz h.r.qx
  exact ⟨h1, h2, holds_lt _ _ _ _ _ n (2 * 2 ^ lg) (valN_var _ _ _ _ _ h.r.n)
    (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_pow _ _ _ _ _ 2 lg (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.r.lg))) hlg, rest⟩

theorem carryInv_rowAction {F dim n lg qb st qz qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : TreeRLk cc dim n lg qb st qz qx) (T : TreeFacts dim n qb st qz qx)
    (hlg : n < 2 * 2 ^ lg) (hrow : Block sCarryInv cxNewDefs (F + n + 4) cc dim C) :
    PairAction C (KOut n qb st qz qx) (fun z ↦ word dim (KIn n qz qx z)) :=
  pairAction_of_block sCarryInv cxNewDefs _ dim cc C kOutE kInE _ _ rfl rfl rfl h.r.dim
    (fun a z ↦ kOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ kInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a ↦ carryReq_holds (h.amp a) T hlg) hrow

theorem carry_rowAction {F dim n lg qb st qz qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : TreeRLk cc dim n lg qb st qz qx) (T : TreeFacts dim n qb st qz qx)
    (hlg : n < 2 * 2 ^ lg) (hrow : Block sCarry cxNewDefs (F + n + 4) cc dim C) :
    PairAction C (KIn n qz qx) (fun z ↦ word dim (KOut n qb st qz qx z)) :=
  pairAction_of_block sCarry cxNewDefs _ dim cc C kInE kOutE _ _ rfl rfl rfl h.r.dim
    (fun a z ↦ kInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ kOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a ↦ carryReq_holds (h.amp a) T hlg) hrow

/-! ### The ripple carry word, by transfer from the canonical table -/

def rwNames : List String := ["carryWord", "carryAt", "maj3", "bit"]

theorem rw_agree : DefAgreeOn cxDefs cxNewDefs rwNames := by
  intro nm hnm
  simp only [rwNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl <;> rfl

theorem rw_closed : DefClosedOn cxDefs rwNames := by
  intro nm hnm d hd x hx
  simp only [rwNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl
  · rw [cx_carryWord_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf, rwNames]
  · rw [cx_carryAt_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf, carryAtBody, rwNames]
  · rw [cx_maj3_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf, maj3Body, rwNames]
  · rw [cx_bit_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf, rwNames]

theorem carryWord_val (F : Nat) (c : Ctx) (Ne Ue Ve : SExpr) (n uv vv : Nat)
    (hN : SExpr.evalF cxNewDefs (F + (2 * n + 1)) c Ne = (n : ℂ))
    (hU : SExpr.evalF cxNewDefs (F + (2 * n + 1)) c Ue = (uv : ℂ))
    (hV : SExpr.evalF cxNewDefs (F + (2 * n + 1)) c Ve = (vv : ℂ)) :
    SExpr.evalF cxNewDefs (F + (2 * n + 2)) c (.app "carryWord" [Ne, Ue, Ve])
      = (bitWord (carryAtB uv vv) (n + 1) : ℂ) := by
  have hargs : [Ne, Ue, Ve].map (fun a ↦ SExpr.evalF cxNewDefs (F + (2 * n + 1)) c a) =
      [SExpr.lit n, SExpr.lit uv, SExpr.lit vv].map
        (fun a ↦ SExpr.evalF cxNewDefs (F + (2 * n + 1)) c a) := by
    simp only [List.map_cons, List.map_nil, hN, hU, hV, evalF_lit_any]
  rw [show F + (2 * n + 2) = (F + (2 * n + 1)) + 1 from by omega,
    FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr cxNewDefs (F + (2 * n + 1)) c _ _ _
      hargs,
    ← evalF_defEnv_congr cxDefs cxNewDefs rwNames rw_agree rw_closed _ _
      (by intro nm hnm
          simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf] at hnm
          simp [rwNames, hnm]) c,
    show (F + (2 * n + 1)) + 1 = F + (2 * n + 2) from by omega]
  exact cx_carryWord_value uv vv n F c _ _ _ (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
    (evalF_lit_any _ _ _ _)

#verify_clean cxWN_at
#verify_clean initP_rowAction
#verify_clean initG_rowAction
#verify_clean carryInv_rowAction
#verify_clean carryWord_val

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## `qclaComputeInv`, from the `qclaCarryInv`, `qclaInitP` and `qclaInitG` rows

    qclaComputeInv = qclaCarryInv(n, …) ; qclaInitP(n − 1, qa + st, qb + st, st) ; qclaInitG(n, …)

With `u = getRegS(z, qa, st, n)` and `v = getRegS(z, qb, st, n)` the row reads

    xorRegS(z, qb, …, u − u%2), qx = 0, qz = carryWord(n, u, v)   ↦   z, qx = 0, qz = 0

The carry-inverse row is read at the word whose `qb` band holds `p = (u − u%2) ⊕ v` and whose
generate band holds `u ∧ v`; its carry word is `carryWord(n, u, v)` by `bitWord_cPG_cmp`. -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets cmpP cmpG bitWord_cPG_cmp
  testBit_clear_low testBit_clear_low_zero)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

qparmspec_def sComputeInv from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaComputeInv"

/-! ### Strided/contiguous band clauses, both directions -/

theorem sc_iff (de : DefEnv) (fuel : Nat) (c : Ctx) (s t : String) (hsi : "i" ≠ s)
    (hsj : "j" ≠ s) (hti : "i" ≠ t) (htj : "j" ≠ t) (n m S T st : Nat) (Me : SExpr)
    (hn : c.lookupVar "n" = (n : ℂ)) (hS : c.lookupVar s = (S : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hT : c.lookupVar t = (T : ℂ))
    (hM : ∀ i : Nat, SExpr.evalF de fuel (c.withVar "i" (i : ℂ)) Me = (m : ℂ)) :
    SProp'.holds de fuel c (.allLt "i" (V "n") (.allLt "j" Me
      (.cmp .ne ((V s).add ((V "st").mul (V "i"))) ((V t).add (V "j")))))
      ↔ ∀ i, i < n → ∀ j, j < m → S + st * i ≠ T + j := by
  have hA : ∀ i j : Nat, SExpr.evalF de fuel ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
      ((V s).add ((V "st").mul (V "i"))) = ((S + st * i : Nat) : ℂ) :=
    fun i j ↦ aff_value _ _ _ _ _ _ S st i (lk_ne _ hsj (lk_ne _ hsi hS))
      (lk_ne _ (by decide) (lk_ne _ (by decide) hst))
      (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))
  have hB : ∀ i j : Nat, SExpr.evalF de fuel ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
      ((V t).add (V "j")) = ((T + j : Nat) : ℂ) :=
    fun i j ↦ evalF_add_nat _ _ _ _ _ T j (valN_var _ _ _ _ _ (lk_ne _ htj (lk_ne _ hti hT)))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  exact ⟨disj_of_holds _ _ c _ _ _ _ n m (fun i ↦ S + st * i) (fun j ↦ T + j)
      (valN_var _ _ _ _ _ hn) hM hA hB,
    holds_disj _ _ c _ _ _ _ n m (fun i ↦ S + st * i) (fun j ↦ T + j)
      (valN_var _ _ _ _ _ hn) hM hA hB⟩

theorem ss_iff (de : DefEnv) (fuel : Nat) (c : Ctx) (n S T st : Nat)
    (hn : c.lookupVar "n" = (n : ℂ)) (hS : c.lookupVar "qa" = (S : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hT : c.lookupVar "qb" = (T : ℂ)) :
    SProp'.holds de fuel c (.allLt "i" (V "n") (.allLt "j" (V "n")
      (.cmp .ne ((V "qa").add ((V "st").mul (V "i"))) ((V "qb").add ((V "st").mul (V "j"))))))
      ↔ ∀ i, i < n → ∀ j, j < n → S + st * i ≠ T + st * j := by
  have hM : ∀ i : Nat, SExpr.evalF de fuel (c.withVar "i" (i : ℂ)) (V "n") = (n : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)
  have hA : ∀ i j : Nat, SExpr.evalF de fuel ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
      ((V "qa").add ((V "st").mul (V "i"))) = ((S + st * i : Nat) : ℂ) :=
    fun i j ↦ aff_value _ _ _ _ _ _ S st i (lk_ne _ (by decide) (lk_ne _ (by decide) hS))
      (lk_ne _ (by decide) (lk_ne _ (by decide) hst))
      (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))
  have hB : ∀ i j : Nat, SExpr.evalF de fuel ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
      ((V "qb").add ((V "st").mul (V "j"))) = ((T + st * j : Nat) : ℂ) :=
    fun i j ↦ aff_value _ _ _ _ _ _ T st j (lk_ne _ (by decide) (lk_ne _ (by decide) hT))
      (lk_ne _ (by decide) (lk_ne _ (by decide) hst)) (lookupVar_withVar_shadows _ _ _)
  exact ⟨disj_of_holds _ _ c _ _ _ _ n n (fun i ↦ S + st * i) (fun j ↦ T + st * j)
      (valN_var _ _ _ _ _ hn) hM hA hB,
    holds_disj _ _ c _ _ _ _ n n (fun i ↦ S + st * i) (fun j ↦ T + st * j)
      (valN_var _ _ _ _ _ hn) hM hA hB⟩

/-! ### The row's facts -/

structure CmpFacts (dim n lg qa qb st qz qx : Nat) : Prop where
  n1 : 1 < n
  lg : n < 2 * 2 ^ lg
  ab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j
  az : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j
  ax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w
  fa : qa + st * n ≤ dim
  T : TreeFacts dim n qb st qz qx

/-- the `qclaComputeInv` row's parameter lookups -/
structure CILk (c : Ctx) (dim n lg qa qb st qz qx : Nat) : Prop where
  t : TreeRLk c dim n lg qb st qz qx
  qa : c.lookupVar "qa" = (qa : ℂ)

theorem CILk.word {c : Ctx} {dim n lg qa qb st qz qx : Nat} (h : CILk c dim n lg qa qb st qz qx)
    (a : Nat → ℂ) (z : Nat) : CILk ((ampCtx c a).withVar "z" (z : ℂ)) dim n lg qa qb st qz qx :=
  ⟨h.t.word a z, lk_ne _ (by decide) (lk_amp a h.qa)⟩

theorem CILk.amp {c : Ctx} {dim n lg qa qb st qz qx : Nat} (h : CILk c dim n lg qa qb st qz qx)
    (a : Nat → ℂ) : CILk (ampCtx c a) dim n lg qa qb st qz qx :=
  ⟨h.t.amp a, lk_amp a h.qa⟩

theorem ciReq {fu : Nat} {c : Ctx} {dim n lg qa qb st qz qx : Nat}
    (h : CILk c dim n lg qa qb st qz qx) (hr : SProp'.holds cxNewDefs fu c sComputeInv.requires) :
    CmpFacts dim n lg qa qb st qz qx := by
  have hr' := hr
  obtain ⟨h1, h2, h3, dab, daz, dbz, dax, dbx, dzx, fa, fb, fz, fx⟩ := hr'
  have hn := h.t.r.n
  have hst := h.t.r.st
  have hN1 : ∀ i : Nat, SExpr.evalF cxNewDefs fu (c.withVar "i" (i : ℂ)) ((V "n").add (L 1))
      = ((n + 1 : Nat) : ℂ) :=
    fun _ ↦ evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (evalF_lit_any _ _ _ _)
  have hN : ∀ i : Nat, SExpr.evalF cxNewDefs fu (c.withVar "i" (i : ℂ)) (V "n") = (n : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)
  have ab := (ss_iff _ _ c n qa qb st hn h.qa hst h.t.r.qb).mp dab
  have az := (sc_iff _ _ c "qa" "qz" (by decide) (by decide) (by decide) (by decide) n (n + 1) qa qz
    st _ hn h.qa hst h.t.qz hN1).mp daz
  have ax := (sc_iff _ _ c "qa" "qx" (by decide) (by decide) (by decide) (by decide) n n qa qx
    st _ hn h.qa hst h.t.r.qx hN).mp dax
  obtain ⟨hbz, hbx, hxz⟩ := tree_disj fu c n qb st qz qx hn h.t.r.qb hst h.t.qz h.t.r.qx dbz dbx dzx
  have hn1 : 1 < n := lt_of_holds _ _ _ _ _ 1 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h1
  have hst0 : 0 < st := lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hst) h2
  refine ⟨hn1, lt_of_holds _ _ _ _ _ n (2 * 2 ^ lg) (valN_var _ _ _ _ _ hn)
    (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_pow _ _ _ _ _ 2 lg (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.t.r.lg))) h3,
    ab, fun i hi j hj ↦ az i hi j (by omega), ax,
    le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qa st n h.qa hst hn)
      (valN_var _ _ _ _ _ h.t.r.dim) fa,
    ⟨by omega, hst0, hbz, hbx, hxz,
      le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n h.t.r.qb hst hn)
        (valN_var _ _ _ _ _ h.t.r.dim) fb,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ (qz + n) 1
        (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ h.t.qz) (valN_var _ _ _ _ _ hn))
        (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ h.t.r.dim) fz,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ h.t.r.qx)
        (valN_var _ _ _ _ _ hn)) (valN_var _ _ _ _ _ h.t.r.dim) fx⟩⟩

/-! ### The words along the row -/

section Words

variable (n qa qb st qz qx : Nat)

def ciU (z : Nat) : Nat := getRegSN z qa st n
def ciV (z : Nat) : Nat := getRegSN z qb st n
def ciX (z : Nat) : Nat := xorRegSN z qb st n (ciU n qa st z - ciU n qa st z % 2)
def ciIn (z : Nat) : Nat :=
  setRegN (setRegN (ciX n qa qb st z) qx n 0) qz (n + 1)
    (bitWord (carryAtB (ciU n qa st z) (ciV n qb st z)) (n + 1))
def ciZp (z : Nat) : Nat :=
  setRegN (ciX n qa qb st z) (qz + 1) n (ciU n qa st z &&& ciV n qb st z)
def ciM1 (z : Nat) : Nat := KIn n qz qx (ciZp n qa qb st qz z)
def ciM2 (z : Nat) : Nat := cxWN (n - 1) (ciM1 n qa qb st qz qx z) (qa + st) st (qb + st) st
def ciM3 (z : Nat) : Nat := ccxWN n (ciM2 n qa qb st qz qx z) qa st qb st (qz + 1) 1
def ciOut (z : Nat) : Nat := setRegN (setRegN z qx n 0) qz (n + 1) 0

end Words

section Joins

variable {dim n lg qa qb st qz qx : Nat} (K : CmpFacts dim n lg qa qb st qz qx)
include K

theorem ci_P (z : Nat) : getRegSN (ciZp n qa qb st qz z) qb st n
    = cmpP n (ciU n qa st z) (ciV n qb st z) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegSN]
  by_cases hi : i < n
  · rw [decide_eq_true hi, Bool.true_and, ciZp, testBit_setRegN,
      ite_eq_right (fun h ↦ K.T.bz i hi (qb + st * i - qz) (by omega) (by omega)), ciX,
      xorRegSN_at K.T.st0 hi, cmpP,
      FormalRV.QParamSpec.BasisRail.testBit_xorNN _ _ n i hi, ciV, testBit_getRegSN,
      decide_eq_true hi, Bool.true_and, Bool.xor_comm]
  · rw [decide_eq_false hi, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (FormalRV.QParamSpec.BasisRail.xorNN_lt n _ _)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem ci_G (z : Nat) :
    getRegN (ciZp n qa qb st qz z) (qz + 1) n = cmpG (ciU n qa st z) (ciV n qb st z) := by
  rw [ciZp, getRegN_setRegN_same]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, cmpG]
  by_cases hi : i < n
  · rw [decide_eq_true hi, Bool.true_and]
  · rw [decide_eq_false hi, Bool.false_and, Nat.testBit_and,
      Nat.testBit_lt_two_pow (x := ciU n qa st z) (i := i) (lt_of_lt_of_le (getRegSN_lt z qa st n)
        (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i))), Bool.false_and]

/-- the carry-inverse row's input, at the generate/propagate word, is this row's input -/
theorem ci_join_in (z : Nat) :
    KOut n qb st qz qx (ciZp n qa qb st qz z) = ciIn n qa qb st qz qx z := by
  show setRegN (setRegN (ciZp n qa qb st qz z) qx n 0) qz (n + 1)
      (bitWord (cPG (getRegSN (ciZp n qa qb st qz z) qb st n)
        (getRegN (ciZp n qa qb st qz z) (qz + 1) n)) (n + 1)) = _
  rw [ci_P K, ci_G K, bitWord_cPG_cmp n (ciU n qa st z) (ciV n qb st z) (getRegSN_lt _ _ _ _)
    (getRegSN_lt _ _ _ _), ciIn]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [ciZp, testBit_setRegN]
  split_ifs <;> first | rfl | omega

/-! #### The three steps, band by band -/

theorem m1_z0 (z : Nat) : (ciM1 n qa qb st qz qx z).testBit qz = false := by
  rw [ciM1, KIn, testBit_setRegN, ite_eq_left (by omega)]
  simp

theorem m1_zk (z k : Nat) (hk : k < n) :
    (ciM1 n qa qb st qz qx z).testBit (qz + 1 + k)
      = (ciU n qa st z &&& ciV n qb st z).testBit k := by
  rw [ciM1, KIn, testBit_setRegN, ite_eq_right (by omega), testBit_setRegN,
    ite_eq_right (fun h ↦ K.T.xz (qz + 1 + k - qx) (by omega) (k + 1) (by omega) (by omega)), ciZp,
    testBit_setRegN, ite_eq_left (by omega), show qz + 1 + k - (qz + 1) = k from by omega]

theorem m1_x (z w : Nat) (hw : w < n) : (ciM1 n qa qb st qz qx z).testBit (qx + w) = false := by
  rw [ciM1, KIn, testBit_setRegN,
    ite_eq_right (fun h ↦ K.T.xz w hw 0 (by omega) (by omega)), testBit_setRegN,
    ite_eq_left (by omega)]
  simp

theorem m1_b (z i : Nat) (hi : i < n) :
    (ciM1 n qa qb st qz qx z).testBit (qb + st * i)
      = xor (z.testBit (qb + st * i)) ((ciU n qa st z - ciU n qa st z % 2).testBit i) := by
  rw [ciM1, KIn, testBit_setRegN,
    ite_eq_right (fun h ↦ K.T.bz i hi 0 (by omega) (by omega)), testBit_setRegN,
    ite_eq_right (fun h ↦ K.T.bx i hi (qb + st * i - qx) (by omega) (by omega)), ciZp,
      testBit_setRegN,
    ite_eq_right (fun h ↦ K.T.bz i hi (qb + st * i - qz) (by omega) (by omega)), ciX,
    xorRegSN_at K.T.st0 hi]

theorem m1_off (z q : Nat) (hz : ¬ (qz ≤ q ∧ q < qz + n + 1)) (hx : ¬ (qx ≤ q ∧ q < qx + n))
    (hb : ∀ i, i < n → q ≠ qb + st * i) : (ciM1 n qa qb st qz qx z).testBit q = z.testBit q := by
  rw [ciM1, KIn, testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right hx, ciZp,
    testBit_setRegN, ite_eq_right (by omega), ciX, xorRegSN_off K.T.st0 hb]

theorem m1_a (z i : Nat) (hi : i < n) :
    (ciM1 n qa qb st qz qx z).testBit (qa + st * i) = (ciU n qa st z).testBit i := by
  rw [m1_off K z _ (fun h ↦ K.az i hi (qa + st * i - qz) (by omega) (by omega))
      (fun h ↦ K.ax i hi (qa + st * i - qx) (by omega) (by omega))
      (fun j hj he ↦ K.ab i hi j hj he),
    ciU, testBit_getRegSN, decide_eq_true hi, Bool.true_and]

/-- the InitP targets are the `qb` band above index `0` -/
theorem m2_nb (z q : Nat) (hq : ∀ i, i < n → q ≠ qb + st * i) :
    (ciM2 n qa qb st qz qx z).testBit q = (ciM1 n qa qb st qz qx z).testBit q := by
  rw [ciM2]
  exact cxWN_off K.T.st0 (fun j hj he ↦ hq (j + 1) (by omega) (by rw [he]; ring))

theorem m2_b (z i : Nat) (hi : i < n) :
    (ciM2 n qa qb st qz qx z).testBit (qb + st * i) = z.testBit (qb + st * i) := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    rw [ciM2, cxWN_off K.T.st0 (fun j hj he ↦ by
        have : st * 0 = st + st * j := by omega
        nlinarith [K.T.st0]),
      m1_b K z 0 hi, testBit_clear_low_zero, Bool.xor_false]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hq : qb + st * (j + 1) = qb + st + st * j := by ring
    have hqa : qa + st * (j + 1) = qa + st + st * j := by ring
    rw [ciM2, hq, cxWN_at K.T.st0 (by omega), ← hq, ← hqa, m1_b K z _ hi, m1_a K z _ hi,
      testBit_clear_low _ _ (by omega)]
    cases z.testBit (qb + st * (j + 1)) <;> cases (ciU n qa st z).testBit (j + 1) <;> rfl

theorem m3_nz (z q : Nat) (hq : ∀ k, k < n → q ≠ qz + 1 + 1 * k) :
    (ciM3 n qa qb st qz qx z).testBit q = (ciM2 n qa qb st qz qx z).testBit q := by
  rw [ciM3]
  exact ccxWN_off Nat.one_pos hq

theorem m3_zk (z k : Nat) (hk : k < n) :
    (ciM3 n qa qb st qz qx z).testBit (qz + 1 + 1 * k) = false := by
  have hnb : ∀ i, i < n → qz + 1 + 1 * k ≠ qb + st * i :=
    fun i hi he ↦ K.T.bz i hi (k + 1) (by omega) (by omega)
  have hna : ∀ i, i < n → qa + st * k ≠ qb + st * i := fun i hi he ↦ K.ab k hk i hi he
  rw [ciM3, ccxWN_at Nat.one_pos hk, m2_nb K z _ hnb, show qz + 1 + 1 * k = qz + 1 + k by ring,
    m1_zk K z k hk, m2_nb K z _ hna, m1_a K z k hk, m2_b K z k hk, Nat.testBit_and]
  rw [show z.testBit (qb + st * k) = (ciV n qb st z).testBit k by
    rw [ciV, testBit_getRegSN, decide_eq_true hk, Bool.true_and]]
  cases (ciU n qa st z).testBit k <;> cases (ciV n qb st z).testBit k <;> rfl

/-- after the three rows the carry band and the tree band are clear and `qb` is `v` again -/
theorem ci_join_out (z : Nat) : ciM3 n qa qb st qz qx z = ciOut n qz qx z := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [ciOut, testBit_setRegN, testBit_setRegN]
  by_cases hz : qz ≤ q ∧ q < qz + (n + 1)
  · rw [ite_eq_left hz]
    by_cases h0 : q = qz
    · subst h0
      rw [m3_nz K z _ (fun k _ he ↦ by omega), m2_nb K z _
        (fun i hi he ↦ K.T.bz i hi 0 (by omega) (by omega)), m1_z0 K z]
      simp
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ q = qz + 1 + 1 * k := ⟨q - qz - 1, by omega, by omega⟩
      rw [m3_zk K z k hk]
      simp
  · rw [ite_eq_right hz]
    rw [m3_nz K z _ (fun k hk he ↦ hz ⟨by omega, by omega⟩)]
    by_cases hx : qx ≤ q ∧ q < qx + n
    · rw [ite_eq_left hx]
      obtain ⟨w, hw, rfl⟩ : ∃ w, w < n ∧ q = qx + w := ⟨q - qx, by omega, by omega⟩
      rw [m2_nb K z _ (fun i hi he ↦ K.T.bx i hi w hw he.symm), m1_x K z w hw]
      simp
    · rw [ite_eq_right hx]
      by_cases hb : ∃ i, i < n ∧ q = qb + st * i
      · obtain ⟨i, hi, rfl⟩ := hb
        exact m2_b K z i hi
      · simp only [not_exists, not_and] at hb
        rw [m2_nb K z _ hb, m1_off K z _ (by omega) hx hb]

end Joins

/-! ### The row -/

def callCI (n lg qa qb st qz qx : Nat) : Circ := Circ.call "qclaComputeInv"
  [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
    GExpr.lit qx] (MapExpr.gen (GExpr.var "#i"))

def UaE : SExpr := .app "getRegS" [V "z", V "qa", V "st", V "n"]
def ciInE : SExpr := .app "setReg" [.app "setReg" [.app "xorRegS" [V "z", V "qb", V "st", V "n",
    UaE.sub (UaE.mod (L 2))], V "qx", V "n", L 0], V "qz", (V "n").add (L 1),
  .app "carryWord" [V "n", UaE, PgE]]
def ciOutE : SExpr := .app "setReg" [zeroXE, V "qz", (V "n").add (L 1), L 0]

theorem new_xorRegS_lookup : cxNewDefs.find? (fun p => p.1 == "xorRegS")
    = some ("xorRegS", { params := ["z", "base", "stride", "n", "v"], body := xorRegSBody }) := rfl

theorem ciInE_value (F : Nat) {c : Ctx} {dim n lg qa qb st qz qx : Nat}
    (h : CILk c dim n lg qa qb st qz qx) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2 * n + 5) c ciInE = (ciIn n qa qb st qz qx z : ℂ) := by
  have hu : ∀ G, SExpr.evalF cxNewDefs (G + 2) c UaE = (ciU n qa st z : ℂ) := fun G ↦
    cxGetRegS_value G c _ _ _ _ z qa st n (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ h.qa)
      (valN_var _ _ _ _ _ h.t.r.st) (valN_var _ _ _ _ _ h.t.r.n)
  have hv : ∀ G, SExpr.evalF cxNewDefs (G + 2) c PgE = (ciV n qb st z : ℂ) := fun G ↦
    cxGetRegS_value G c _ _ _ _ z qb st n (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ h.t.r.qb)
      (valN_var _ _ _ _ _ h.t.r.st) (valN_var _ _ _ _ _ h.t.r.n)
  have hx : SExpr.evalF cxNewDefs (F + 2 * n + 3) c (.app "xorRegS" [V "z", V "qb", V "st", V "n",
      UaE.sub (UaE.mod (L 2))]) = (ciX n qa qb st z : ℂ) :=
    xorRegS_value cxNewDefs new_bitW_lookup new_xorRegS_lookup (F + 2 * n + 1) c _ _ _ _ _
      z qb st n _ (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ h.t.r.qb)
      (valN_var _ _ _ _ _ h.t.r.st) (valN_var _ _ _ _ _ h.t.r.n)
      (valN_sub _ _ _ _ _ _ _ (hu (F + 2 * n)) (valN_mod _ _ _ _ _ _ 2 (hu (F + 2 * n))
        (evalF_lit_any _ _ _ _) (by decide)) (Nat.mod_le _ _))
  exact setReg_value cxNewDefs new_setReg_lookup (F + 2 * n + 4) c _ _ _ _ _ qz (n + 1) _
    (setReg_value cxNewDefs new_setReg_lookup (F + 2 * n + 3) c _ _ _ _ _ qx n 0 hx
      (valN_var _ _ _ _ _ h.t.r.qx) (valN_var _ _ _ _ _ h.t.r.n) (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ h.t.qz)
    (evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ h.t.r.n) (evalF_lit_any _ _ _ _))
    (fuel_cast (carryWord_val (F + 2) c _ _ _ n _ _
      (fuel_cast (valN_var _ _ _ _ _ h.t.r.n) rfl)
      (fuel_cast (hu (F + 2 * n + 1)) (by omega)) (fuel_cast (hv (F + 2 * n + 1)) (by omega)))
      (by omega))

theorem ciOutE_value (F : Nat) {c : Ctx} {dim n lg qa qb st qz qx : Nat}
    (h : CILk c dim n lg qa qb st qz qx) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2 * n + 5) c ciOutE = (ciOut n qz qx z : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup (F + 2 * n + 4) c _ _ _ _ _ qz (n + 1) 0
    (zeroXE_value (F + 2 * n + 3) h.t.r z hz) (valN_var _ _ _ _ _ h.t.qz)
    (evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ h.t.r.n) (evalF_lit_any _ _ _ _))
      (evalF_lit_any _ _ _ _)

theorem ciZp_lt {dim n lg qa qb st qz qx z : Nat} (K : CmpFacts dim n lg qa qb st qz qx)
    (hz : z < 2 ^ dim) : ciZp n qa qb st qz z < 2 ^ dim :=
  setRegN_lt (xorRegSN_lt K.T.st0 hz (stride_fit K.T.st0 K.T.fb)) (by have := K.T.fz; omega)

/-- **`qclaComputeInv` from its three callees' rows.** -/
theorem computeInv_parsedCall (F G dim n lg qa qb st qz qx : Nat) (c : Ctx)
    (h : CILk c dim n lg qa qb st qz qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 14) env (callCI n lg qa qb st qz qx)).toBaseCom [] dim venv 0
        = some C
      ∧ Block sComputeInv cxNewDefs (F + 2 * n + 5) c dim C := by
  have lkP : ∀ (s : String) (v : Nat), (s, v) ∈ [("dim", dim), ("n", n - 1), ("qa", qa + st),
      ("qb", qb + st), ("st", st)] → (bandCtx c [("dim", dim), ("n", n - 1), ("qa", qa + st),
        ("qb", qb + st), ("st", st)]).lookupVar s = (v : ℂ) := by
    intro s v hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [bandCtx, bindCtx, Ctx.lookupVar]
  obtain ⟨C1, l1, b1⟩ := carryInv_parsedCall F (G + 1) dim n lg qb st qz qx c h.t env venv
  obtain ⟨C2, l2, b2⟩ := initP_parsedCallG F (G + 8) dim (n - 1) (qa + st) (qb + st) st
    (bandCtx c [("dim", dim), ("n", n - 1), ("qa", qa + st), ("qb", qb + st), ("st", st)])
    (lkP _ _ (by simp)) (lkP _ _ (by simp)) (lkP _ _ (by simp)) (lkP _ _ (by simp))
    (lkP _ _ (by simp)) env venv
  obtain ⟨C3, l3, b3⟩ := initG_parsedCallG F (G + 8) dim n qa qb st qz c h.t.r.dim h.t.r.n h.qa
    h.t.r.qb h.t.r.st h.t.qz env venv
  refine ⟨Com.useq C1 (Com.useq C2 C3), ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 14) env (callCI n lg qa qb st qz qx)
        = Circ.seq (elabAt cxGadgets [] (G + 12) env (callGC "qclaCarryInv" n lg qb st qz qx))
            (Circ.seq (elabAt cxGadgets [] (G + 11) env (callInitP (n - 1) (qa + st) (qb + st) st))
              (elabAt cxGadgets [] (G + 11) env (callInitG n qa qb st qz))) := rfl
    rw [hel]
    exact toBaseCom_seq [] venv 0 _ _ _ _ l1 (toBaseCom_seq [] venv 0 _ _ _ _ l2 l3)
  · apply block_of_pairAction sComputeInv cxNewDefs (F + 2 * n + 5) dim c _ ciInE ciOutE
      (ciIn n qa qb st qz qx) (ciOut n qz qx) rfl rfl rfl h.t.r.dim
    · intro a z; exact ciInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a z; exact ciOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      have K := ciReq (h.amp a) hreq
      have T := K.T
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := K.n1; omega⟩
      have hm1 : n - 1 = m := by omega
      have a1 := PairAction.congr_inp (PairAction.precomp (carryInv_rowAction h.t T K.lg b1)
        (ciZp n qa qb st qz) (fun z hz ↦ ciZp_lt K hz))
        (fun z _ ↦ ci_join_in K z)
      have hM1 : ∀ z, z < 2 ^ dim → ciM1 n qa qb st qz qx z < 2 ^ dim := fun z hz ↦
        setRegN_lt (setRegN_lt (ciZp_lt K hz) T.fx) (by have := T.fz; omega)
      have hsn : st + st * (n - 1) = st * n := by
        rw [hm, Nat.add_sub_cancel, mul_add, mul_one, add_comm]
      have hab' : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qa + st + st * i ≠ qb + st + st * j :=
        fun i hi j hj he ↦ K.ab (i + 1) (by omega) (j + 1) (by omega) (by
          rw [mul_add, mul_one, mul_add, mul_one]; omega)
      have a2 := PairAction.precomp (initP_rowAction (F := F) (dim := dim) (m := n - 1)
          (qa := qa + st) (qb := qb + st)
          (st := st) (lkP _ _ (by simp)) (lkP _ _ (by simp)) (lkP _ _ (by simp))
          (lkP _ _ (by simp)) (lkP _ _ (by simp)) (by have := K.n1; omega) T.st0 hab'
          (by have := K.fa; omega) (by have := T.fb; omega) b2) (ciM1 n qa qb st qz qx) hM1
      have hM2 : ∀ z, z < 2 ^ dim → ciM2 n qa qb st qz qx z < 2 ^ dim := fun z hz ↦
        cxWN_lt T.st0 (hM1 z hz) (fun k hk ↦ by
          have := stride_fit T.st0 T.fb (k + 1) (by omega)
          have e : qb + st + st * k = qb + st * (k + 1) := by ring
          omega)
      have a3 := PairAction.congr (PairAction.precomp (initG_rowAction (F := F) h.t.r.dim h.t.r.n
          h.qa h.t.r.qb h.t.r.st h.t.qz T.n0 T.st0 K.ab
          (fun i hi j hj he ↦ K.az i hi (j + 1) (by omega) (by omega))
          (fun i hi j hj he ↦ T.bz i hi (j + 1) (by omega) (by omega)) K.fa T.fb T.fz b3)
          (ciM2 n qa qb st qz qx) hM2)
        (fun z _ ↦ by
          show word dim (ciM3 n qa qb st qz qx z) = _
          rw [ci_join_out K z])
      exact PairAction.then a1 (PairAction.then a2 a3)

#verify_clean ci_join_in
#verify_clean ci_join_out
#verify_clean computeInv_parsedCall

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## Band shapes: reading a machine word band by band

A strided in-place adder works on four bands of the machine word — `qa`, `qb` (stride `st`,
`n` wires), `qz` (`n + 1` wires) and `qx` (`n` wires) — and leaves every other wire as the input
word `z0` had it.  `Shape z0 w fa fb fz fx` records exactly that of `w`; two words with the same
shape are equal (`Shape.eq`).  Each callee row's word moves a shape in a way stated once below, so
a parent composing those rows only tracks four bit functions. -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.CainXu2026.LevelWords

section Shapes

variable {n qa qb st qz qx : Nat}

/-- `q` lies in none of the four bands -/
def OffAll (n qa qb st qz qx q : Nat) : Prop :=
  (∀ i, i < n → q ≠ qa + st * i) ∧ (∀ i, i < n → q ≠ qb + st * i)
    ∧ (∀ j, j ≤ n → q ≠ qz + j) ∧ (∀ v, v < n → q ≠ qx + v)

structure Shape (n qa qb st qz qx : Nat) (z0 w : Nat) (fa fb fz fx : Nat → Bool) : Prop where
  a : ∀ i, i < n → w.testBit (qa + st * i) = fa i
  b : ∀ i, i < n → w.testBit (qb + st * i) = fb i
  z : ∀ j, j ≤ n → w.testBit (qz + j) = fz j
  x : ∀ v, v < n → w.testBit (qx + v) = fx v
  o : ∀ q, OffAll n qa qb st qz qx q → w.testBit q = z0.testBit q

/-- two words of one shape are equal -/
theorem Shape.eq {z0 w w' : Nat} {fa fb fz fx fa' fb' fz' fx' : Nat → Bool}
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx)
    (h' : Shape n qa qb st qz qx z0 w' fa' fb' fz' fx')
    (ea : ∀ i, i < n → fa i = fa' i) (eb : ∀ i, i < n → fb i = fb' i)
    (ez : ∀ j, j ≤ n → fz j = fz' j) (ex : ∀ v, v < n → fx v = fx' v) : w = w' := by
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases ha : ∃ i, i < n ∧ q = qa + st * i
  · obtain ⟨i, hi, rfl⟩ := ha; rw [h.a i hi, h'.a i hi, ea i hi]
  by_cases hb : ∃ i, i < n ∧ q = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := hb; rw [h.b i hi, h'.b i hi, eb i hi]
  by_cases hz : ∃ j, j ≤ n ∧ q = qz + j
  · obtain ⟨j, hj, rfl⟩ := hz; rw [h.z j hj, h'.z j hj, ez j hj]
  by_cases hx : ∃ v, v < n ∧ q = qx + v
  · obtain ⟨v, hv, rfl⟩ := hx; rw [h.x v hv, h'.x v hv, ex v hv]
  simp only [not_exists, not_and] at ha hb hz hx
  have hoff : OffAll n qa qb st qz qx q := ⟨ha, hb, hz, hx⟩
  rw [h.o q hoff, h'.o q hoff]

/-- every word has the shape it reads -/
theorem Shape.self (w : Nat) :
    Shape n qa qb st qz qx w w (fun i ↦ w.testBit (qa + st * i)) (fun i ↦ w.testBit (qb + st * i))
      (fun j ↦ w.testBit (qz + j)) (fun v ↦ w.testBit (qx + v)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end Shapes

/-! ### How each word operation moves a shape -/

section Moves

variable {dim n lg qa qb st qz qx : Nat} (K : CmpFacts dim n lg qa qb st qz qx)
include K

theorem ne_stride {st : Nat} (hst : 0 < st) {b i j : Nat} (h : i ≠ j) : b + st * i ≠ b + st * j :=
  fun he ↦ h (Nat.eq_of_mul_eq_mul_left hst (by omega))

/-- a write into `[qz, qz + k)` -/
theorem Shape.setQZ {z0 w k V : Nat} {fa fb fz fx : Nat → Bool} (hk : k ≤ n + 1)
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx) :
    Shape n qa qb st qz qx z0 (setRegN w qz k V) fa fb
      (fun j ↦ if j < k then V.testBit j else fz j) fx := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
  · rw [testBit_setRegN, ite_eq_right (fun hc ↦ K.az i hi (qa + st * i - qz) (by omega) (by omega)),
      h.a i hi]
  · rw [testBit_setRegN, ite_eq_right
      (fun hc ↦ K.T.bz i hi (qb + st * i - qz) (by omega) (by omega)),
      h.b i hi]
  · rw [testBit_setRegN, Nat.add_sub_cancel_left]
    by_cases hjk : j < k
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hjk]
    · rw [ite_eq_right (by omega), ite_eq_right hjk, h.z j hj]
  · rw [testBit_setRegN, ite_eq_right (fun hc ↦ K.T.xz v hv (qx + v - qz) (by omega) (by omega)),
      h.x v hv]
  · rw [testBit_setRegN, ite_eq_right (fun hc ↦ hq.2.2.1 (q - qz) (by omega) (by omega)), h.o q hq]

/-- a write into `[qx, qx + k)` -/
theorem Shape.setQX {z0 w k V : Nat} {fa fb fz fx : Nat → Bool} (hk : k ≤ n)
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx) :
    Shape n qa qb st qz qx z0 (setRegN w qx k V) fa fb fz
      (fun v ↦ if v < k then V.testBit v else fx v) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
  · rw [testBit_setRegN, ite_eq_right (fun hc ↦ K.ax i hi (qa + st * i - qx) (by omega) (by omega)),
      h.a i hi]
  · rw [testBit_setRegN, ite_eq_right
      (fun hc ↦ K.T.bx i hi (qb + st * i - qx) (by omega) (by omega)),
      h.b i hi]
  · rw [testBit_setRegN, ite_eq_right (fun hc ↦ K.T.xz (qz + j - qx) (by omega) j hj (by omega)),
      h.z j hj]
  · rw [testBit_setRegN, Nat.add_sub_cancel_left]
    by_cases hvk : v < k
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hvk]
    · rw [ite_eq_right (by omega), ite_eq_right hvk, h.x v hv]
  · rw [testBit_setRegN, ite_eq_right (fun hc ↦ hq.2.2.2 (q - qx) (by omega) (by omega)), h.o q hq]

/-- `qclaInitG(m, qa, qb, st, qz)`'s word: generate bits into `qz + 1 …` -/
theorem Shape.initG {z0 w m : Nat} {fa fb fz fx : Nat → Bool} (hm : m ≤ n)
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx) :
    Shape n qa qb st qz qx z0 (ccxWN m w qa st qb st (qz + 1) 1) fa fb
      (fun j ↦ if 1 ≤ j ∧ j ≤ m then xor (fz j) (fa (j - 1) && fb (j - 1)) else fz j) fx := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
  · rw [ccxWN_off Nat.one_pos (fun k hk he ↦ K.az i hi (k + 1) (by omega) (by omega)), h.a i hi]
  · rw [ccxWN_off Nat.one_pos (fun k hk he ↦ K.T.bz i hi (k + 1) (by omega) (by omega)),
      h.b i hi]
  · by_cases hin : 1 ≤ j ∧ j ≤ m
    · rw [ite_eq_left hin, show qz + j = qz + 1 + 1 * (j - 1) by omega,
        ccxWN_at Nat.one_pos (by omega), ← show qz + j = qz + 1 + 1 * (j - 1) by omega,
        h.z j hj, h.a (j - 1) (by omega), h.b (j - 1) (by omega)]
    · rw [ite_eq_right hin, ccxWN_off Nat.one_pos (fun k hk he ↦ hin ⟨by omega, by omega⟩),
        h.z j hj]
  · rw [ccxWN_off Nat.one_pos (fun k hk he ↦ K.T.xz v hv (k + 1) (by omega) (by omega)),
      h.x v hv]
  · rw [ccxWN_off Nat.one_pos (fun k hk he ↦ hq.2.2.1 (k + 1) (by omega) (by omega)), h.o q hq]

/-- `qclaInitP(m, qa + st*o, qb + st*o, st)`'s word: `qb[i] ⊕= qa[i]` for `o ≤ i < o + m` -/
theorem Shape.initP {z0 w m o : Nat} {fa fb fz fx : Nat → Bool} (hm : o + m ≤ n)
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx) :
    Shape n qa qb st qz qx z0 (cxWN m w (qa + st * o) st (qb + st * o) st) fa
      (fun i ↦ if o ≤ i ∧ i < o + m then xor (fb i) (fa i) else fb i) fz fx := by
  have hst := K.T.st0
  have tgt : ∀ k, qb + st * o + st * k = qb + st * (o + k) := fun k ↦ by ring
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
  · rw [cxWN_off hst (fun k hk he ↦ K.ab i hi (o + k) (by omega) (by rw [he, tgt])), h.a i hi]
  · by_cases hin : o ≤ i ∧ i < o + m
    · have e : qb + st * i = qb + st * o + st * (i - o) := by
        rw [tgt, show o + (i - o) = i by omega]
      have e' : qa + st * o + st * (i - o) = qa + st * i := by
        rw [add_assoc, ← mul_add, show o + (i - o) = i by omega]
      rw [ite_eq_left hin, e, cxWN_at hst (by omega), ← e, e', h.b i hi, h.a i hi]
    · rw [ite_eq_right hin, cxWN_off hst (fun k hk he ↦ ne_stride K hst (show i ≠ o + k by omega)
        (by rw [he, tgt])), h.b i hi]
  · rw [cxWN_off hst (fun k hk he ↦ K.T.bz (o + k) (by omega) j hj (by rw [← tgt, ← he])),
      h.z j hj]
  · rw [cxWN_off hst (fun k hk he ↦ K.T.bx (o + k) (by omega) v hv (by rw [← tgt, ← he])),
      h.x v hv]
  · rw [cxWN_off hst (fun k hk he ↦ hq.2.1 (o + k) (by omega) (by rw [he, tgt])), h.o q hq]

/-- `qclaSumIn(m, qb + st, st, qz + 1)`'s word: `qb[i] ⊕= qz[i]` for `1 ≤ i ≤ m` -/
theorem Shape.sumIn {z0 w m : Nat} {fa fb fz fx : Nat → Bool} (hm : m + 1 ≤ n)
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx) :
    Shape n qa qb st qz qx z0 (cxWN m w (qz + 1) 1 (qb + st) st) fa
      (fun i ↦ if 1 ≤ i ∧ i ≤ m then xor (fb i) (fz i) else fb i) fz fx := by
  have hst := K.T.st0
  have tgt : ∀ k, qb + st + st * k = qb + st * (1 + k) := fun k ↦ by ring
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
  · rw [cxWN_off hst (fun k hk he ↦ K.ab i hi (1 + k) (by omega) (by rw [he, tgt])), h.a i hi]
  · by_cases hin : 1 ≤ i ∧ i ≤ m
    · have e : qb + st * i = qb + st + st * (i - 1) := by rw [tgt, show 1 + (i - 1) = i by omega]
      rw [ite_eq_left hin, e, cxWN_at hst (by omega), ← e,
        show qz + 1 + 1 * (i - 1) = qz + i by omega, h.b i hi, h.z i (by omega)]
    · rw [ite_eq_right hin, cxWN_off hst (fun k hk he ↦ ne_stride K hst (show i ≠ 1 + k by omega)
        (by rw [he, tgt])), h.b i hi]
  · rw [cxWN_off hst (fun k hk he ↦ K.T.bz (1 + k) (by omega) j hj (by rw [← tgt, ← he])),
      h.z j hj]
  · rw [cxWN_off hst (fun k hk he ↦ K.T.bx (1 + k) (by omega) v hv (by rw [← tgt, ← he])),
      h.x v hv]
  · rw [cxWN_off hst (fun k hk he ↦ hq.2.1 (1 + k) (by omega) (by rw [he, tgt])), h.o q hq]

/-- `qclaNotB(m, qb, st)`'s word: `qb[i] := ¬ qb[i]` for `i < m` -/
theorem Shape.notB {z0 w m : Nat} {fa fb fz fx : Nat → Bool} (hm : m ≤ n)
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx) :
    Shape n qa qb st qz qx z0 (xWN m w qb st) fa (fun i ↦ if i < m then !fb i else fb i) fz fx := by
  have hst := K.T.st0
  have hb : ∀ k, (fun _ : Nat ↦ 1) k < 2 := fun _ ↦ Nat.one_lt_two
  have off : ∀ q, (∀ k, k < m → q ≠ qb + st * k) → (xWN m w qb st).testBit q = w.testBit q :=
    fun q hq ↦ by
      rw [xWN, testBit_natXor, testBit_maskN_off m qb st _ hst hb q hq, Bool.xor_false]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
  · rw [off _ (fun k hk he ↦ K.ab i hi k (by omega) he), h.a i hi]
  · by_cases hin : i < m
    · rw [ite_eq_left hin, xWN, testBit_natXor, testBit_maskN_at m qb st _ hst hb i hin, h.b i hi]
      simp
    · rw [ite_eq_right hin, off _ (fun k hk he ↦ ne_stride K hst (show i ≠ k by omega) he),
        h.b i hi]
  · rw [off _ (fun k hk he ↦ K.T.bz k (by omega) j hj he.symm), h.z j hj]
  · rw [off _ (fun k hk he ↦ K.T.bx k (by omega) v hv he.symm), h.x v hv]
  · rw [off _ (fun k hk he ↦ hq.2.1 k (by omega) he), h.o q hq]

/-- a strided xor into `qb[i]`, `i < m` -/
theorem Shape.xorB {z0 w m V : Nat} {fa fb fz fx : Nat → Bool} (hm : m ≤ n)
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx) :
    Shape n qa qb st qz qx z0 (xorRegSN w qb st m V) fa
      (fun i ↦ if i < m then xor (fb i) (V.testBit i) else fb i) fz fx := by
  have hst := K.T.st0
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
  · rw [xorRegSN_off hst (fun k hk he ↦ K.ab i hi k (by omega) he), h.a i hi]
  · by_cases hin : i < m
    · rw [ite_eq_left hin, xorRegSN_at hst hin, h.b i hi]
    · rw [ite_eq_right hin, xorRegSN_off hst
        (fun k hk he ↦ ne_stride K hst (show i ≠ k by omega) he), h.b i hi]
  · rw [xorRegSN_off hst (fun k hk he ↦ K.T.bz k (by omega) j hj he.symm), h.z j hj]
  · rw [xorRegSN_off hst (fun k hk he ↦ K.T.bx k (by omega) v hv he.symm), h.x v hv]
  · rw [xorRegSN_off hst (fun k hk he ↦ hq.2.1 k (by omega) he), h.o q hq]

end Moves

#verify_clean Shape.eq
#verify_clean Shape.initP
#verify_clean Shape.sumIn
#verify_clean Shape.notB

end FormalRV.Audit.CainXu2026.CxFullLeaves
