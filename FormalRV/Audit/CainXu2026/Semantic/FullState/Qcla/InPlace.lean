import FormalRV.Audit.CainXu2026.Semantic.FullState.Qcla.Carry

/-!
# Cain–Xu `qclaInPlace` and `qclaPieceAddC` from their callees' rows

This module proves the full-state row of `qclaInPlace` from its eight callees' rows. It reads the
remaining callees' row actions (`sumIn_rowAction`, `notB_rowAction`, `computeInv_rowAction`),
defines the stage words (`ipU`, `ipV`, `ipS`, `ipW1` … `ipW8`, `ipOut`) with their bitwise readings
and joins (`ip_join3`, `ip_join7`, `ip_join_out`: after the eight rows `qb` holds `(u + v) % 2^n`
and both ancilla bands are clear), and proves `inPlace_parsedCall`. From that row it proves
`qclaPieceAddC` (`piece_in`, `piece_out`, `piece_parsedCall`). `Runway` builds on it.
-/

set_option autoImplicit false

/-! ## Row actions for `qclaInPlace`'s remaining callees -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets qclaSumIn_lower_gate)
open FormalRV.Arithmetic.Corpus (val_var)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

def callSumIn (m qb st qz : Nat) : Circ := Circ.call "qclaSumIn"
  [GExpr.lit m, GExpr.lit qb, GExpr.lit st, GExpr.lit qz] (MapExpr.gen (GExpr.var "#i"))

theorem sumIn_parsedCallG (F G dim m qb st qz : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (m : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqz : c.lookupVar "qz" = (qz : ℂ)) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 3) env (callSumIn m qb st qz)).toBaseCom [] dim venv 0 = some C
      ∧ Block sSumIn cxNewDefs (F + 2) c dim C :=
  ⟨_, qclaSumIn_lower_gate dim m qb st qz G env venv,
    sumIn_block F dim m qb st qz c hd hn hqb hst hqz⟩

theorem sumIn_rowAction {F dim m qb st qz : Nat} {cc : Ctx} {C : BaseCom dim}
    (hd : cc.lookupVar "dim" = (dim : ℂ)) (hn : cc.lookupVar "n" = (m : ℂ))
    (hqb : cc.lookupVar "qb" = (qb : ℂ)) (hst : cc.lookupVar "st" = (st : ℂ))
    (hqz : cc.lookupVar "qz" = (qz : ℂ)) (hm0 : 0 < m) (hst0 : 0 < st)
    (hbz : ∀ i, i < m → ∀ j, j < m → qb + st * i ≠ qz + j)
    (hfb : qb + st * m ≤ dim) (hfz : qz + m ≤ dim)
    (hrow : Block sSumIn cxNewDefs (F + 2) cc dim C) :
    PairAction C id (fun z ↦ word dim (cxWN m z qz 1 qb st)) := by
  refine pairAction_of_block sSumIn cxNewDefs (F + 2) dim cc C (.var "z") sumInE id _
    rfl rfl rfl hd (fun _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)) (fun a z ↦ ?_)
    (fun a ↦ ?_) hrow
  · have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    exact cxWord_value F _ _ _ _ _ _ _ m z qz 1 qb st
      (val_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqz)) (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
  · have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    exact ⟨holds_lt _ _ _ _ _ 0 m (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) hm0,
      holds_lt _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) hst0,
      (sc_iff _ _ _ "qb" "qz" (by decide) (by decide) (by decide) (by decide) m m qb qz st _
        hn hqb hst hqz (fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))).mpr hbz,
      holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st m hqb hst hn) (valN_var _ _ _ _ _ hd) hfb,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ qz m (valN_var _ _ _ _ _ hqz)
        (valN_var _ _ _ _ _ hn)) (valN_var _ _ _ _ _ hd) hfz⟩

theorem notB_rowAction {F dim m qb st : Nat} {cc : Ctx} {C : BaseCom dim}
    (hd : cc.lookupVar "dim" = (dim : ℂ)) (hn : cc.lookupVar "n" = (m : ℂ))
    (hqb : cc.lookupVar "qb" = (qb : ℂ)) (hst : cc.lookupVar "st" = (st : ℂ))
    (hm0 : 0 < m) (hst0 : 0 < st) (hfb : qb + st * m ≤ dim)
    (hrow : Block sNotB cxNewDefs (F + 2) cc dim C) :
    PairAction C id (fun z ↦ word dim (xWN m z qb st)) := by
  refine pairAction_of_block sNotB cxNewDefs (F + 2) dim cc C (.var "z") notBE id _
    rfl rfl rfl hd (fun _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)) (fun a z ↦ ?_)
    (fun a ↦ ?_) hrow
  · have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    exact xWord_value F _ _ _ _ _ m z qb st
      (val_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
  · have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    exact ⟨holds_lt _ _ _ _ _ 0 m (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) hm0,
      holds_lt _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) hst0,
      holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st m hqb hst hn) (valN_var _ _ _ _ _ hd) hfb⟩

/-- the `qclaComputeInv` row's `requires`, stated from its facts -/
theorem ciReq_holds {fu : Nat} {c : Ctx} {dim n lg qa qb st qz qx : Nat}
    (h : CILk c dim n lg qa qb st qz qx) (K : CmpFacts dim n lg qa qb st qz qx) :
    SProp'.holds cxNewDefs fu c sComputeInv.requires := by
  have hn := h.t.r.n
  have hst := h.t.r.st
  have hN1 : ∀ i : Nat, SExpr.evalF cxNewDefs fu (c.withVar "i" (i : ℂ)) ((V "n").add (L 1))
      = ((n + 1 : Nat) : ℂ) :=
    fun _ ↦ evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (evalF_lit_any _ _ _ _)
  have hN : ∀ i : Nat, SExpr.evalF cxNewDefs fu (c.withVar "i" (i : ℂ)) (V "n") = (n : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)
  obtain ⟨d1, d2, d3⟩ := tree_holds fu c n qb st qz qx hn h.t.r.qb hst h.t.qz h.t.r.qx
    K.T.bz K.T.bx K.T.xz
  exact ⟨holds_lt _ _ _ _ _ 1 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) K.n1,
    holds_lt _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) K.T.st0,
    holds_lt _ _ _ _ _ n (2 * 2 ^ lg) (valN_var _ _ _ _ _ hn)
      (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (valN_pow _ _ _ _ _ 2 lg (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.t.r.lg))) K.lg,
    (ss_iff _ _ c n qa qb st hn h.qa hst h.t.r.qb).mpr K.ab,
    (sc_iff _ _ c "qa" "qz" (by decide) (by decide) (by decide) (by decide) n (n + 1) qa qz
      st _ hn h.qa hst h.t.qz hN1).mpr (fun i hi j hj ↦ K.az i hi j (by omega)),
    d1,
    (sc_iff _ _ c "qa" "qx" (by decide) (by decide) (by decide) (by decide) n n qa qx
      st _ hn h.qa hst h.t.r.qx hN).mpr K.ax,
    d2, d3,
    holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qa st n h.qa hst hn)
      (valN_var _ _ _ _ _ h.t.r.dim) K.fa,
    holds_le _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n h.t.r.qb hst hn)
      (valN_var _ _ _ _ _ h.t.r.dim) K.T.fb,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ (qz + n) 1
      (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ h.t.qz) (valN_var _ _ _ _ _ hn))
      (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ h.t.r.dim) K.T.fz,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ h.t.r.qx)
      (valN_var _ _ _ _ _ hn)) (valN_var _ _ _ _ _ h.t.r.dim) K.T.fx⟩

theorem computeInv_rowAction {F dim n lg qa qb st qz qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : CILk cc dim n lg qa qb st qz qx) (K : CmpFacts dim n lg qa qb st qz qx)
    (hrow : Block sComputeInv cxNewDefs (F + 2 * n + 5) cc dim C) :
    PairAction C (ciIn n qa qb st qz qx) (fun z ↦ word dim (ciOut n qz qx z)) :=
  pairAction_of_block sComputeInv cxNewDefs _ dim cc C ciInE ciOutE _ _ rfl rfl rfl h.t.r.dim
    (fun a z ↦ ciInE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a z ↦ ciOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (fun a ↦ ciReq_holds (h.amp a) K) hrow

#verify_clean sumIn_rowAction
#verify_clean notB_rowAction
#verify_clean computeInv_rowAction

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## `qclaInPlace`, from its eight callees' rows

    qclaInitG(n−1) ; qclaInitP(n) ; qclaCarry(n−1) ; qclaSumIn(n−1) ; qclaNotB(n−1) ;
    qclaInitP(n−2, qa+st, qb+st) ; qclaComputeInv(n−1) ; qclaNotB(n−1)

on the zeroed-ancilla word, ending with `qb := (u + v) % 2^n`.  Every stage's word is tracked by
its band shape; the carry and compute-inverse rows are joined by `Shape.eq`, with the ripple
carry (`cPG_eq_carryAtB_below`) and the complemented sum (`carryAtB_congr_of_compl_sum`). -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets lgIn lgIn_bounds ipW testBit_ipW
  testBit_clear_low testBit_clear_low_zero)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

qparmspec_def sInPlace from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaInPlace"

theorem Shape.congrF {n qa qb st qz qx z0 w : Nat} {fa fb fz fx fa' fb' fz' fx' : Nat → Bool}
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx)
    (ea : ∀ i, i < n → fa i = fa' i) (eb : ∀ i, i < n → fb i = fb' i)
    (ez : ∀ j, j ≤ n → fz j = fz' j) (ex : ∀ v, v < n → fx v = fx' v) :
    Shape n qa qb st qz qx z0 w fa' fb' fz' fx' :=
  ⟨fun i hi ↦ (h.a i hi).trans (ea i hi), fun i hi ↦ (h.b i hi).trans (eb i hi),
    fun j hj ↦ (h.z j hj).trans (ez j hj), fun v hv ↦ (h.x v hv).trans (ex v hv), h.o⟩

/-- a strided write into `qb[i]`, `i < m` -/
theorem Shape.setB {dim n lg qa qb st qz qx : Nat} (K : CmpFacts dim n lg qa qb st qz qx)
    {z0 w m V : Nat} {fa fb fz fx : Nat → Bool} (hm : m ≤ n)
    (h : Shape n qa qb st qz qx z0 w fa fb fz fx) :
    Shape n qa qb st qz qx z0 (setRegSN w qb st m V) fa
      (fun i ↦ if i < m then V.testBit i else fb i) fz fx := by
  refine Shape.congrF (Shape.xorB K (V := Nat.xor (getRegSN w qb st m) V) hm h)
    (fun _ _ ↦ rfl) (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  by_cases him : i < m
  · rw [ite_eq_left him, ite_eq_left him, testBit_natXor, testBit_getRegSN, decide_eq_true him,
      Bool.true_and, ← h.b i hi]
    cases w.testBit (qb + st * i) <;> cases V.testBit i <;> rfl
  · rw [ite_eq_right him, ite_eq_right him]

/-! ### The stage words -/

section Stages

variable (n lg qa qb st qz qx : Nat)

def ipU (z : Nat) : Nat := getRegSN z qa st n
def ipV (z : Nat) : Nat := getRegSN z qb st n
def ipS (z : Nat) : Nat := (ipU n qa st z + ipV n qb st z) % 2 ^ n
def ipW1 (z : Nat) : Nat := ccxWN (n - 1) (ciOut n qz qx z) qa st qb st (qz + 1) 1
def ipW2 (z : Nat) : Nat := cxWN n (ipW1 n qa qb st qz qx z) qa st qb st
def ipW3 (z : Nat) : Nat := KOut (n - 1) qb st qz qx (ipW2 n qa qb st qz qx z)
def ipW4 (z : Nat) : Nat := cxWN (n - 1) (ipW3 n qa qb st qz qx z) (qz + 1) 1 (qb + st) st
def ipW5 (z : Nat) : Nat := xWN (n - 1) (ipW4 n qa qb st qz qx z) qb st
def ipW6 (z : Nat) : Nat := cxWN (n - 2) (ipW5 n qa qb st qz qx z) (qa + st) st (qb + st) st
def ipY7 (z : Nat) : Nat :=
  setRegSN (ipW6 n qa qb st qz qx z) qb st (n - 1) (ipW n (ipS n qa qb st z))
def ipW7 (z : Nat) : Nat := ciOut (n - 1) qz qx (ipY7 n qa qb st qz qx z)
def ipW8 (z : Nat) : Nat := xWN (n - 1) (ipW7 n qa qb st qz qx z) qb st
def ipOut (z : Nat) : Nat := setRegSN (ciOut n qz qx z) qb st n (ipS n qa qb st z)

end Stages

section Joins

variable {dim n lg qa qb st qz qx : Nat} (K : CmpFacts dim n lg qa qb st qz qx) (h2 : 2 < n)
include K h2

/-- the input's band bits -/
abbrev bA (qa st z : Nat) (i : Nat) : Bool := z.testBit (qa + st * i)
abbrev bB (qb st z : Nat) (i : Nat) : Bool := z.testBit (qb + st * i)

theorem ipU_bit (z i : Nat) (hi : i < n) : (ipU n qa st z).testBit i = bA qa st z i := by
  rw [ipU, testBit_getRegSN, decide_eq_true hi, Bool.true_and]

theorem ipV_bit (z i : Nat) (hi : i < n) : (ipV n qb st z).testBit i = bB qb st z i := by
  rw [ipV, testBit_getRegSN, decide_eq_true hi, Bool.true_and]

/-- the carry into bit `j` of `u + v` -/
abbrev cc (n qa qb st z : Nat) (j : Nat) : Bool := carryAtB (ipU n qa st z) (ipV n qb st z) j

theorem ipS_bit (z i : Nat) (hi : i < n) :
    (ipS n qa qb st z).testBit i = xor (xor (cc n qa qb st z i) (bA qa st z i)) (bB qb st z i) := by
  rw [ipS, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, testBit_add_eq_carry_xor,
    ipU_bit K h2 z i hi, ipV_bit K h2 z i hi]

theorem ipS0 (z : Nat) :
    Shape n qa qb st qz qx z (ciOut n qz qx z) (bA qa st z) (bB qb st z) (fun _ ↦ false)
      (fun _ ↦ false) := by
  refine Shape.congrF (Shape.setQZ K (k := n + 1) (V := 0) le_rfl
    (Shape.setQX K (k := n) (V := 0) le_rfl (Shape.self z))) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun j hj ↦ ?_) (fun v hv ↦ ?_)
  · rw [ite_eq_left (by omega)]; simp
  · rw [ite_eq_left hv]; simp

theorem ipS1 (z : Nat) :
    Shape n qa qb st qz qx z (ipW1 n qa qb st qz qx z) (bA qa st z) (bB qb st z)
      (fun j ↦ decide (1 ≤ j ∧ j ≤ n - 1) && (bA qa st z (j - 1) && bB qb st z (j - 1)))
      (fun _ ↦ false) := by
  refine Shape.congrF (Shape.initG K (m := n - 1) (by omega) (ipS0 K h2 z)) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  by_cases hin : 1 ≤ j ∧ j ≤ n - 1
  · rw [ite_eq_left hin, decide_eq_true hin]; simp
  · rw [ite_eq_right hin, decide_eq_false hin]; simp

theorem ipS2 (z : Nat) :
    Shape n qa qb st qz qx z (ipW2 n qa qb st qz qx z) (bA qa st z)
      (fun i ↦ xor (bB qb st z i) (bA qa st z i))
      (fun j ↦ decide (1 ≤ j ∧ j ≤ n - 1) && (bA qa st z (j - 1) && bB qb st z (j - 1)))
      (fun _ ↦ false) := by
  have h := Shape.initP K (m := n) (o := 0) (by omega) (ipS1 K h2 z)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact Shape.congrF h (fun _ _ ↦ rfl) (fun i hi ↦ by rw [ite_eq_left ⟨by omega, by omega⟩])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem ipS3 (z : Nat) :
    Shape n qa qb st qz qx z (ipW3 n qa qb st qz qx z) (bA qa st z)
      (fun i ↦ xor (bB qb st z i) (bA qa st z i)) (fun j ↦ decide (j < n) && cc n qa qb st z j)
      (fun _ ↦ false) := by
  have h2s := ipS2 K h2 z
  refine Shape.congrF (Shape.setQZ K (k := n - 1 + 1) (by omega)
    (Shape.setQX K (k := n - 1) (V := 0) (by omega) h2s)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun j hj ↦ ?_) (fun v hv ↦ by simp)
  by_cases hjn : j < n
  · rw [ite_eq_left (by omega), testBit_bitWord _ _ _ (by omega), decide_eq_true hjn, Bool.true_and]
    refine cPG_eq_carryAtB_below _ _ _ _ (n - 1) (fun i hi ↦ ?_) (fun i h1 hi ↦ ?_) j (by omega)
    · rw [Gz, testBit_getRegN, decide_eq_true hi, Bool.true_and,
        show qz + 1 + i = qz + (i + 1) by omega, h2s.z (i + 1) (by omega),
        decide_eq_true ⟨by omega, by omega⟩, Bool.true_and, Nat.add_sub_cancel,
        ipU_bit K h2 z i (by omega), ipV_bit K h2 z i (by omega)]
    · rw [Pz, testBit_getRegSN, decide_eq_true hi, Bool.true_and, h2s.b i (by omega),
        ipU_bit K h2 z i (by omega), ipV_bit K h2 z i (by omega), Bool.xor_comm]
  · rw [ite_eq_right (by omega), decide_eq_false hjn, Bool.false_and]
    simp only [Bool.and_eq_false_iff]
    left; exact decide_eq_false (by omega)

theorem ipS4 (z : Nat) :
    Shape n qa qb st qz qx z (ipW4 n qa qb st qz qx z) (bA qa st z)
      (fun i ↦ (ipS n qa qb st z).testBit i) (fun j ↦ decide (j < n) && cc n qa qb st z j)
      (fun _ ↦ false) := by
  refine Shape.congrF (Shape.sumIn K (m := n - 1) (by omega) (ipS3 K h2 z)) (fun _ _ ↦ rfl)
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [ipS_bit K h2 z i hi]
  by_cases hin : 1 ≤ i ∧ i ≤ n - 1
  · rw [ite_eq_left hin, decide_eq_true hi, Bool.true_and]
    cases bA qa st z i <;> cases bB qb st z i <;> cases cc n qa qb st z i <;> rfl
  · rw [ite_eq_right hin, show i = 0 by omega]
    simp [cc, Bool.xor_comm]

theorem ipS5 (z : Nat) :
    Shape n qa qb st qz qx z (ipW5 n qa qb st qz qx z) (bA qa st z)
      (fun i ↦ if i < n - 1 then !(ipS n qa qb st z).testBit i else (ipS n qa qb st z).testBit i)
      (fun j ↦ decide (j < n) && cc n qa qb st z j) (fun _ ↦ false) :=
  Shape.congrF (Shape.notB K (m := n - 1) (by omega) (ipS4 K h2 z)) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem ipS6 (z : Nat) :
    Shape n qa qb st qz qx z (ipW6 n qa qb st qz qx z) (bA qa st z)
      (fun i ↦ if i < n - 1 then xor (!(ipS n qa qb st z).testBit i)
        (decide (1 ≤ i) && bA qa st z i) else (ipS n qa qb st z).testBit i)
      (fun j ↦ decide (j < n) && cc n qa qb st z j) (fun _ ↦ false) := by
  have h := Shape.initP K (m := n - 2) (o := 1) (by omega) (ipS5 K h2 z)
  simp only [Nat.mul_one] at h
  refine Shape.congrF h (fun _ _ ↦ rfl) (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  by_cases hin : 1 ≤ i ∧ i < 1 + (n - 2)
  · rw [ite_eq_left hin, ite_eq_left (by omega), ite_eq_left (by omega), decide_eq_true hin.1,
      Bool.true_and]
  · by_cases hi1 : i < n - 1
    · rw [ite_eq_right hin, ite_eq_left hi1, ite_eq_left hi1, decide_eq_false (by omega),
        Bool.false_and, Bool.xor_false]
    · rw [ite_eq_right hin, ite_eq_right hi1, ite_eq_right hi1]

/-- the compute-inverse row, read at `qb := ¬s` (low `n−1` bits), is stage 6 -/
theorem ip_join7 (z : Nat) :
    ciIn (n - 1) qa qb st qz qx (ipY7 n qa qb st qz qx z) = ipW6 n qa qb st qz qx z := by
  have K' : CmpFacts dim n lg qa qb st qz qx := K
  have h6 := ipS6 K h2 z
  have hy := Shape.setB K (m := n - 1) (V := ipW n (ipS n qa qb st z)) (by omega) h6
  have hW : ∀ i, i < n - 1 → (ipW n (ipS n qa qb st z)).testBit i = !(ipS n qa qb st z).testBit i :=
    fun i hi ↦ by rw [testBit_ipW, decide_eq_true hi, Bool.xor_true]
  -- the compute-inverse row's operands at `y7`
  have hu' : ∀ i, i < n - 1 →
      (ciU (n - 1) qa st (ipY7 n qa qb st qz qx z)).testBit i = (ipU n qa st z).testBit i :=
    fun i hi ↦ by
      rw [ciU, testBit_getRegSN, decide_eq_true hi, Bool.true_and, ipY7, hy.a i (by omega),
        ipU_bit K h2 z i (by omega)]
  have hv' : ∀ i, i < n - 1 → (ciV (n - 1) qb st (ipY7 n qa qb st qz qx z)).testBit i
      = (ipW n (ipS n qa qb st z)).testBit i :=
    fun i hi ↦ by
      rw [ciV, testBit_getRegSN, decide_eq_true hi, Bool.true_and, ipY7, hy.b i (by omega),
        ite_eq_left hi]
  have hcarry : ∀ j, j ≤ n - 1 → carryAtB (ciU (n - 1) qa st (ipY7 n qa qb st qz qx z))
      (ciV (n - 1) qb st (ipY7 n qa qb st qz qx z)) j = cc n qa qb st z j := by
    intro j hj
    rw [carryAtB_congr_below _ _ _ _ (n - 1) hu' hv' j hj]
    refine carryAtB_congr_of_compl_sum _ _ _ (n - 1) (fun i hi ↦ ?_) j hj
    rw [hW i hi, ipS_bit K h2 z i (by omega), ipU_bit K h2 z i (by omega),
      ipV_bit K h2 z i (by omega)]
  have hx := Shape.xorB K (m := n - 1)
    (V := ciU (n - 1) qa st (ipY7 n qa qb st qz qx z)
      - ciU (n - 1) qa st (ipY7 n qa qb st qz qx z) % 2) (by omega) hy
  have hin := Shape.setQZ K (k := n - 1 + 1)
    (V := bitWord (carryAtB (ciU (n - 1) qa st (ipY7 n qa qb st qz qx z))
      (ciV (n - 1) qb st (ipY7 n qa qb st qz qx z))) (n - 1 + 1)) (by omega)
    (Shape.setQX K (k := n - 1) (V := 0) (by omega) hx)
  refine Shape.eq hin h6 (fun _ _ ↦ rfl) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun v hv ↦ ?_)
  · by_cases hi1 : i < n - 1
    · rw [ite_eq_left hi1, ite_eq_left hi1, ite_eq_left hi1, hW i hi1]
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [testBit_clear_low_zero, Bool.xor_false, decide_eq_false (by omega), Bool.false_and,
          Bool.xor_false]
      · rw [testBit_clear_low _ _ hpos, hu' i hi1, ipU_bit K h2 z i (by omega),
          decide_eq_true (show 1 ≤ i by omega), Bool.true_and]
    · rw [ite_eq_right hi1, ite_eq_right hi1]
  · by_cases hjn : j < n
    · rw [ite_eq_left (by omega), testBit_bitWord _ _ _ (by omega), hcarry j (by omega),
        decide_eq_true hjn, Bool.true_and]
    · rw [ite_eq_right (by omega)]
  · by_cases hv1 : v < n - 1
    · rw [ite_eq_left hv1]; simp
    · rw [ite_eq_right hv1]

theorem ipS8 (z : Nat) :
    Shape n qa qb st qz qx z (ipW8 n qa qb st qz qx z) (bA qa st z)
      (fun i ↦ (ipS n qa qb st z).testBit i) (fun _ ↦ false) (fun _ ↦ false) := by
  have hy := Shape.setB K (m := n - 1) (V := ipW n (ipS n qa qb st z)) (by omega) (ipS6 K h2 z)
  have h7 := Shape.setQZ K (k := n - 1 + 1) (V := 0) (by omega) (Shape.setQX K (k := n - 1)
    (V := 0) (by omega) hy)
  refine Shape.congrF (Shape.notB K (m := n - 1) (by omega) h7) (fun _ _ ↦ rfl) (fun i hi ↦ ?_)
    (fun j hj ↦ ?_) (fun v hv ↦ ?_)
  · by_cases hi1 : i < n - 1
    · rw [ite_eq_left hi1, ite_eq_left hi1, testBit_ipW, decide_eq_true hi1, Bool.xor_true,
        Bool.not_not]
    · rw [ite_eq_right hi1, ite_eq_right hi1, ite_eq_right hi1]
  · by_cases hjn : j < n - 1 + 1
    · rw [ite_eq_left hjn]; simp
    · rw [ite_eq_right hjn, show j = n by omega]
      simp
  · by_cases hv1 : v < n - 1
    · rw [ite_eq_left hv1]; simp
    · rw [ite_eq_right hv1]

/-- after the eight rows, `qb` holds `(u + v) % 2^n` and both ancilla bands are clear -/
theorem ip_join_out (z : Nat) : ipW8 n qa qb st qz qx z = ipOut n qa qb st qz qx z := by
  have ho := Shape.setB K (m := n) (V := ipS n qa qb st z) le_rfl (ipS0 K h2 z)
  exact Shape.eq (ipS8 K h2 z) ho (fun _ _ ↦ rfl) (fun i hi ↦ by rw [ite_eq_left hi])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- the carry row reads stage 2 as its own clean input -/
theorem ip_join3 (z : Nat) :
    KIn (n - 1) qz qx (ipW2 n qa qb st qz qx z) = ipW2 n qa qb st qz qx z := by
  have h2s := ipS2 K h2 z
  have h := Shape.setQZ K (k := 1) (V := 0) (by omega) (Shape.setQX K (k := n - 1) (V := 0)
    (by omega) h2s)
  refine Shape.eq h h2s (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun j hj ↦ ?_) (fun v hv ↦ ?_)
  · by_cases hj0 : j < 1
    · rw [ite_eq_left hj0, show j = 0 by omega]; simp
    · rw [ite_eq_right hj0]
  · by_cases hv1 : v < n - 1
    · rw [ite_eq_left hv1]; simp
    · rw [ite_eq_right hv1]

end Joins

#verify_clean ipS3
#verify_clean ip_join7
#verify_clean ip_join_out
#verify_clean ip_join3

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## The `qclaInPlace` row -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets lgIn lgIn_bounds ipW)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

/-- a shaped word stays inside the machine -/
theorem Shape.lt {dim n lg qa qb st qz qx : Nat} (K : CmpFacts dim n lg qa qb st qz qx)
    {z0 w : Nat} {fa fb fz fx : Nat → Bool} (h : Shape n qa qb st qz qx z0 w fa fb fz fx)
    (hz : z0 < 2 ^ dim) : w < 2 ^ dim := by
  have hfa := stride_fit K.T.st0 K.fa
  have hfb := stride_fit K.T.st0 K.T.fb
  apply lt_of_bits
  intro q hq
  have hoff : OffAll n qa qb st qz qx q :=
    ⟨fun i hi he ↦ by have := hfa i hi; omega, fun i hi he ↦ by have := hfb i hi; omega,
      fun j hj he ↦ by have := K.T.fz; omega, fun v hv he ↦ by have := K.T.fx; omega⟩
  rw [h.o q hoff]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hq))

/-! ### Facts -/

theorem ipReq {fu : Nat} {c : Ctx} {dim n lg qa qb st qz qx : Nat}
    (h : CILk c dim n lg qa qb st qz qx) (hr : SProp'.holds cxNewDefs fu c sInPlace.requires) :
    CmpFacts dim n lg qa qb st qz qx ∧ 2 < n ∧ 2 ^ lg ≤ n := by
  have hr' := hr
  obtain ⟨h1, h2, hlo, h3, rest⟩ := hr'
  have hn := h.t.r.n
  have h2n : 2 < n := lt_of_holds _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h1
  refine ⟨ciReq h ⟨holds_lt _ _ _ _ _ 1 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn)
    (by omega), h2, h3, rest⟩, h2n, ?_⟩
  exact le_of_holds _ _ _ _ _ (2 ^ lg) n (valN_pow _ _ _ _ _ 2 lg (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ h.t.r.lg)) (valN_var _ _ _ _ _ hn) hlo

/-- the facts on the low `m` wires of each band -/
theorem CmpFacts.shrink {dim n lg qa qb st qz qx : Nat} (K : CmpFacts dim n lg qa qb st qz qx)
    (m lg' : Nat) (hm : 1 < m) (hmn : m ≤ n) (hlg : m < 2 * 2 ^ lg') :
    CmpFacts dim m lg' qa qb st qz qx := by
  have hle : st * m ≤ st * n := Nat.mul_le_mul_left st hmn
  exact ⟨hm, hlg, fun i hi j hj ↦ K.ab i (by omega) j (by omega),
    fun i hi j hj ↦ K.az i (by omega) j (by omega),
    fun i hi j hj ↦ K.ax i (by omega) j (by omega), by have := K.fa; omega,
    ⟨by omega, K.T.st0, fun i hi j hj ↦ K.T.bz i (by omega) j (by omega),
      fun i hi j hj ↦ K.T.bx i (by omega) j (by omega),
      fun i hi j hj ↦ K.T.xz i (by omega) j (by omega), by have := K.T.fb; omega,
      by have := K.T.fz; omega, by have := K.T.fx; omega⟩⟩

/-! ### The words at the row -/

def ipOutE : SExpr := .app "setRegS" [ciOutE, V "qb", V "st", V "n",
  (UaE.add PgE).mod ((L 2).pow (V "n"))]

theorem new_setRegS_lookup : cxNewDefs.find? (fun p => p.1 == "setRegS")
    = some ("setRegS", { params := ["z", "base", "stride", "n", "v"], body := setRegSBody }) := rfl

theorem ipOutE_value (F : Nat) {c : Ctx} {dim n lg qa qb st qz qx : Nat}
    (h : CILk c dim n lg qa qb st qz qx) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2 * n + 9) c ipOutE = (ipOut n qa qb st qz qx z : ℂ) := by
  have hu : SExpr.evalF cxNewDefs (F + 2 * n + 8) c UaE = (ipU n qa st z : ℂ) :=
    cxGetRegS_value (F + 2 * n + 6) c _ _ _ _ z qa st n (valN_var _ _ _ _ _ hz)
      (valN_var _ _ _ _ _ h.qa) (valN_var _ _ _ _ _ h.t.r.st) (valN_var _ _ _ _ _ h.t.r.n)
  have hv : SExpr.evalF cxNewDefs (F + 2 * n + 8) c PgE = (ipV n qb st z : ℂ) :=
    cxGetRegS_value (F + 2 * n + 6) c _ _ _ _ z qb st n (valN_var _ _ _ _ _ hz)
      (valN_var _ _ _ _ _ h.t.r.qb) (valN_var _ _ _ _ _ h.t.r.st) (valN_var _ _ _ _ _ h.t.r.n)
  exact fuel_cast (setRegS_value cxNewDefs new_bitW_lookup new_xorRegS_lookup new_getRegS_lookup
    new_setRegS_lookup (F + 2 * n + 5) c _ _ _ _ _ _ qb st n _
    (fuel_cast (ciOutE_value (F + 3) h z hz) (by omega))
    (valN_var _ _ _ _ _ h.t.r.qb) (valN_var _ _ _ _ _ h.t.r.st) (valN_var _ _ _ _ _ h.t.r.n)
    (fuel_cast (valN_mod _ _ _ _ _ _ (2 ^ n) (evalF_add_nat _ _ _ _ _ _ _ hu hv)
      (valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.t.r.n))
      (Nat.two_pow_pos n)) rfl)) (by omega)

/-! ### The row -/

def callIP (n lg qa qb st qz qx : Nat) : Circ := Circ.call "qclaInPlace"
  [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
    GExpr.lit qx] (MapExpr.gen (GExpr.var "#i"))

/-- **`qclaInPlace` from its eight callees' rows.** -/
theorem inPlace_parsedCall (F G dim n lg qa qb st qz qx : Nat) (c : Ctx)
    (h : CILk c dim n lg qa qb st qz qx) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 22) env (callIP n lg qa qb st qz qx)).toBaseCom [] dim venv 0
        = some C
      ∧ Block sInPlace cxNewDefs (F + 2 * n + 9) c dim C := by
  set L := lgIn n lg with hL
  -- the callees' parameter contexts
  set cG := bandCtx c [("dim", dim), ("n", n - 1), ("qa", qa), ("qb", qb), ("st", st), ("qz", qz)]
  set cK := bandCtx c [("dim", dim), ("n", n - 1), ("lg", L), ("qb", qb), ("st", st), ("qz", qz),
    ("qx", qx)]
  set cS := bandCtx c [("dim", dim), ("n", n - 1), ("qb", qb + st), ("st", st), ("qz", qz + 1)]
  set cN := bandCtx c [("dim", dim), ("n", n - 1), ("qb", qb), ("st", st)]
  set cP := bandCtx c [("dim", dim), ("n", n - 2), ("qa", qa + st), ("qb", qb + st), ("st", st)]
  set cC := bandCtx c [("dim", dim), ("n", n - 1), ("lg", L), ("qa", qa), ("qb", qb), ("st", st),
    ("qz", qz), ("qx", qx)]
  have hK : TreeRLk cK dim (n - 1) L qb st qz qx := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [cK, bandCtx, bindCtx, Ctx.lookupVar]
  have hC : CILk cC dim (n - 1) L qa qb st qz qx := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;> simp [cC, bandCtx, bindCtx, Ctx.lookupVar]
  obtain ⟨C1, l1, b1⟩ := initG_parsedCallG F (G + 17) dim (n - 1) qa qb st qz cG
    (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar])
    (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar])
    (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar])
    env venv
  obtain ⟨C2, l2, b2⟩ := initP_parsedCallG F (G + 16) dim n qa qb st c h.t.r.dim h.t.r.n h.qa
    h.t.r.qb h.t.r.st env venv
  obtain ⟨C3, l3, b3⟩ := carry_parsedCall F (G + 7) dim (n - 1) L qb st qz qx cK hK env venv
  obtain ⟨C4, l4, b4⟩ := sumIn_parsedCallG F (G + 14) dim (n - 1) (qb + st) st (qz + 1) cS
    (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar])
    (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar])
    (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar]) env venv
  obtain ⟨C5, l5, b5⟩ := notB_parsedCallG F (G + 13) dim (n - 1) qb st cN
    (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
    (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
    env venv
  obtain ⟨C6, l6, b6⟩ := initP_parsedCallG F (G + 12) dim (n - 2) (qa + st) (qb + st) st cP
    (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar])
    (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar])
    (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar]) env venv
  obtain ⟨C7, l7, b7⟩ := computeInv_parsedCall F G dim (n - 1) L qa qb st qz qx cC hC env venv
  obtain ⟨C8, l8, b8⟩ := notB_parsedCallG F (G + 11) dim (n - 1) qb st cN
    (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
    (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar]) (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
    env venv
  refine ⟨Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 (Com.useq C5 (Com.useq C6
    (Com.useq C7 C8)))))), ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 22) env (callIP n lg qa qb st qz qx)
        = Circ.seq (elabAt cxGadgets [] (G + 20) env (callInitG (n - 1) qa qb st qz))
          (Circ.seq (elabAt cxGadgets [] (G + 19) env (callInitP n qa qb st))
          (Circ.seq (elabAt cxGadgets [] (G + 18) env (callGC "qclaCarry" (n - 1) L qb st qz qx))
          (Circ.seq (elabAt cxGadgets [] (G + 17) env (callSumIn (n - 1) (qb + st) st (qz + 1)))
          (Circ.seq (elabAt cxGadgets [] (G + 16) env (callNotB (n - 1) qb st))
          (Circ.seq (elabAt cxGadgets [] (G + 15) env (callInitP (n - 2) (qa + st) (qb + st) st))
          (Circ.seq (elabAt cxGadgets [] (G + 14) env (callCI (n - 1) L qa qb st qz qx))
            (elabAt cxGadgets [] (G + 14) env (callNotB (n - 1) qb st)))))))) := rfl
    rw [hel]
    exact toBaseCom_seq [] venv 0 _ _ _ _ l1 (toBaseCom_seq [] venv 0 _ _ _ _ l2
      (toBaseCom_seq [] venv 0 _ _ _ _ l3 (toBaseCom_seq [] venv 0 _ _ _ _ l4
      (toBaseCom_seq [] venv 0 _ _ _ _ l5 (toBaseCom_seq [] venv 0 _ _ _ _ l6
      (toBaseCom_seq [] venv 0 _ _ _ _ l7 l8))))))
  · apply block_of_pairAction sInPlace cxNewDefs (F + 2 * n + 9) dim c _ ciOutE ipOutE
      (ciOut n qz qx) (ipOut n qa qb st qz qx) rfl rfl rfl h.t.r.dim
    · intro a z
      exact fuel_cast (ciOutE_value (F + 4) (h.word a z) z (lookupVar_withVar_shadows _ _ _)) (by omega)
    · intro a z
      exact ipOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      obtain ⟨K, h2n, hlo⟩ := ipReq (h.amp a) hreq
      have T := K.T
      obtain ⟨hL1, hL2⟩ := lgIn_bounds n lg h2n hlo K.lg
      have K1 : CmpFacts dim (n - 1) L qa qb st qz qx := K.shrink (n - 1) L (by omega) (by omega)
        hL2
      have hst := T.st0
      have e1 : st + st * (n - 1) = st * n := by
        obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, mul_add, mul_one, add_comm]
      have e2 : st + st * (n - 2) ≤ st * n := by
        have : st * (n - 2) ≤ st * (n - 1) := Nat.mul_le_mul_left st (by omega)
        omega
      have le1 : st * (n - 1) ≤ st * n := Nat.mul_le_mul_left st (by omega)
      have tgt : ∀ k, qb + st + st * k = qb + st * (k + 1) := fun k ↦ by ring
      have tga : ∀ k, qa + st + st * k = qa + st * (k + 1) := fun k ↦ by ring
      -- the stage words stay inside the machine
      have lt0 : ∀ z, z < 2 ^ dim → ciOut n qz qx z < 2 ^ dim := fun z hz ↦ (ipS0 K h2n z).lt K hz
      have lt1 : ∀ z, z < 2 ^ dim → ipW1 n qa qb st qz qx z < 2 ^ dim :=
        fun z hz ↦ (ipS1 K h2n z).lt K hz
      have lt2 : ∀ z, z < 2 ^ dim → ipW2 n qa qb st qz qx z < 2 ^ dim :=
        fun z hz ↦ (ipS2 K h2n z).lt K hz
      have lt3 : ∀ z, z < 2 ^ dim → ipW3 n qa qb st qz qx z < 2 ^ dim :=
        fun z hz ↦ (ipS3 K h2n z).lt K hz
      have lt4 : ∀ z, z < 2 ^ dim → ipW4 n qa qb st qz qx z < 2 ^ dim :=
        fun z hz ↦ (ipS4 K h2n z).lt K hz
      have lt5 : ∀ z, z < 2 ^ dim → ipW5 n qa qb st qz qx z < 2 ^ dim :=
        fun z hz ↦ (ipS5 K h2n z).lt K hz
      have lt6 : ∀ z, z < 2 ^ dim → ipY7 n qa qb st qz qx z < 2 ^ dim :=
        fun z hz ↦ (Shape.setB K (m := n - 1) (V := ipW n (ipS n qa qb st z)) (by omega)
          (ipS6 K h2n z)).lt K hz
      have lt7 : ∀ z, z < 2 ^ dim → ipW7 n qa qb st qz qx z < 2 ^ dim :=
        fun z hz ↦ setRegN_lt (setRegN_lt (lt6 z hz) (by have := T.fx; omega))
          (by have := T.fz; omega)
      have a1 := PairAction.precomp (initG_rowAction (F := F) (dim := dim) (n := n - 1) (qa := qa)
        (qb := qb) (st := st) (qz := qz) (cc := cG)
        (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cG, bandCtx, bindCtx, Ctx.lookupVar]) (by omega) hst
        (fun i hi j hj ↦ K.ab i (by omega) j (by omega))
        (fun i hi j hj he ↦ K.az i (by omega) (j + 1) (by omega) (by omega))
        (fun i hi j hj he ↦ T.bz i (by omega) (j + 1) (by omega) (by omega))
        (by have := K.fa; omega) (by have := T.fb; omega) (by have := T.fz; omega) b1)
        (ciOut n qz qx) lt0
      have a2 := PairAction.precomp (initP_rowAction (F := F) h.t.r.dim h.t.r.n h.qa h.t.r.qb
        h.t.r.st (by omega) hst K.ab K.fa T.fb b2) (ipW1 n qa qb st qz qx) lt1
      have a3 := PairAction.congr_inp (PairAction.precomp (carry_rowAction hK K1.T hL2 b3)
        (ipW2 n qa qb st qz qx) lt2) (fun z _ ↦ ip_join3 K h2n z)
      have a4 := PairAction.precomp (sumIn_rowAction (F := F) (dim := dim) (m := n - 1)
        (qb := qb + st) (st := st) (qz := qz + 1) (cc := cS)
        (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cS, bandCtx, bindCtx, Ctx.lookupVar]) (by omega) hst
        (fun i hi j hj he ↦ T.bz (i + 1) (by omega) (j + 1) (by omega)
          (by rw [← tgt]; omega))
        (by have := T.fb; omega) (by have := T.fz; omega) b4) (ipW3 n qa qb st qz qx) lt3
      have a5 := PairAction.precomp (notB_rowAction (F := F) (dim := dim) (m := n - 1) (qb := qb)
        (st := st) (cc := cN)
        (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar]) (by omega) hst
        (by have := T.fb; omega) b5) (ipW4 n qa qb st qz qx) lt4
      have a6 := PairAction.precomp (initP_rowAction (F := F) (dim := dim) (m := n - 2)
        (qa := qa + st) (qb := qb + st) (st := st) (cc := cP)
        (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cP, bandCtx, bindCtx, Ctx.lookupVar]) (by omega) hst
        (fun i hi j hj he ↦ K.ab (i + 1) (by omega) (j + 1) (by omega)
          (by rw [← tga, ← tgt]; omega))
        (by have := K.fa; omega) (by have := T.fb; omega) b6) (ipW5 n qa qb st qz qx) lt5
      have a7 := PairAction.congr_inp (PairAction.precomp (computeInv_rowAction hC K1 b7)
        (ipY7 n qa qb st qz qx) lt6) (fun z _ ↦ ip_join7 K h2n z)
      have a8 := PairAction.congr (PairAction.precomp (notB_rowAction (F := F) (dim := dim)
        (m := n - 1) (qb := qb) (st := st) (cc := cN)
        (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar])
        (by simp [cN, bandCtx, bindCtx, Ctx.lookupVar]) (by omega) hst
        (by have := T.fb; omega) b8) (ipW7 n qa qb st qz qx) lt7)
        (fun z _ ↦ by
          show word dim (ipW8 n qa qb st qz qx z) = _
          rw [ip_join_out K h2n z])
      exact PairAction.then a1 (PairAction.then a2 (PairAction.then a3 (PairAction.then a4
        (PairAction.then a5 (PairAction.then a6 (PairAction.then a7 a8))))))

#verify_clean inPlace_parsedCall

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## `qclaPieceAddC`, from the `qclaInPlace` row

    qclaPieceAddC(n, lg, accBase, addBase, qanc)
      = qclaInPlace(n, lg, addBase, accBase, 1, qanc, qanc + n + 1)

At stride `1` the strided registers are plain ones, so the in-place row's
`setRegS(…, accBase, 1, n, (u + v) % 2^n)` is `addWord(n, accBase, addBase, …)`. -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

qparmspec_def sPiece from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaPieceAddC"

/-- the in-place row's action — its only use -/
theorem inPlace_rowAction {F dim n lg qa qb st qz qx : Nat} {cc : Ctx} {C : BaseCom dim}
    (h : CILk cc dim n lg qa qb st qz qx) (K : CmpFacts dim n lg qa qb st qz qx) (h2n : 2 < n)
    (hlo : 2 ^ lg ≤ n) (hrow : Block sInPlace cxNewDefs (F + 2 * n + 9) cc dim C) :
    PairAction C (ciOut n qz qx) (fun z ↦ word dim (ipOut n qa qb st qz qx z)) := by
  refine pairAction_of_block sInPlace cxNewDefs _ dim cc C ciOutE ipOutE _ _ rfl rfl rfl h.t.r.dim
    (fun a z ↦ fuel_cast (ciOutE_value (F + 4) (h.word a z) z (lookupVar_withVar_shadows _ _ _))
    (by omega))
    (fun a z ↦ ipOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)) (fun a ↦ ?_) hrow
  have ha := h.amp a
  obtain ⟨_, h2, h3, rest⟩ := ciReq_holds (fu := F + 2 * n + 9) ha K
  exact ⟨holds_lt _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ ha.t.r.n) h2n, h2,
    holds_le _ _ _ _ _ (2 ^ lg) n (valN_pow _ _ _ _ _ 2 lg (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ ha.t.r.lg)) (valN_var _ _ _ _ _ ha.t.r.n) hlo, h3, rest⟩

/-- at stride `1` a strided write is a register write -/
theorem setRegSN_one (w b n V : Nat) : setRegSN w b 1 n V = setRegN w b n V := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_setRegN]
  by_cases hq : b ≤ q ∧ q < b + n
  · rw [ite_eq_left hq, show q = b + 1 * (q - b) by omega, setRegSN_at Nat.one_pos (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hq, setRegSN_off Nat.one_pos (fun i hi he ↦ hq ⟨by omega, by omega⟩)]

section Piece

variable {n accBase addBase qanc : Nat}

/-- the piece's clean word is already the in-place row's clean word -/
theorem piece_in (hn : 0 < n) (z : Nat) :
    ciOut n qanc (qanc + n + 1) (setRegN z qanc (2 * n + 1) 0) = setRegN z qanc (2 * n + 1) 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [ciOut, testBit_setRegN]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

/-- at stride `1` the in-place row's sum is `addWord` -/
theorem piece_out (hsep : accBase + n ≤ addBase) (hn : 0 < n) (w : Nat)
    (hw : ciOut n qanc (qanc + n + 1) w = w) :
    ipOut n addBase accBase 1 qanc (qanc + n + 1) w = addN n accBase addBase w := by
  rw [ipOut, hw, setRegSN_one, addN, ipS, ipU, ipV, getRegSN_one, getRegSN_one, Nat.add_comm]
  exact setRegN_bits_eq (Nat.mod_mod _ _)

end Piece

/-! ### The row -/

def pieceInE : SExpr := .app "setReg" [V "z", V "qanc", ((L 2).mul (V "n")).add (L 1), L 0]
def pieceOutE : SExpr := .app "addWord" [V "n", V "accBase", V "addBase", pieceInE]

theorem new_addWord_lookup : cxNewDefs.find? (fun p => p.1 == "addWord")
    = some ("addWord", { params := ["n", "accBase", "addBase", "z"], body := addBody }) := rfl

structure PieceLk (c : Ctx) (dim n lg accBase addBase qanc : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  lg : c.lookupVar "lg" = (lg : ℂ)
  acc : c.lookupVar "accBase" = (accBase : ℂ)
  add : c.lookupVar "addBase" = (addBase : ℂ)
  anc : c.lookupVar "qanc" = (qanc : ℂ)

theorem PieceLk.amp {c : Ctx} {dim n lg accBase addBase qanc : Nat}
    (h : PieceLk c dim n lg accBase addBase qanc) (a : Nat → ℂ) :
    PieceLk (ampCtx c a) dim n lg accBase addBase qanc :=
  ⟨lk_amp a h.dim, lk_amp a h.n, lk_amp a h.lg, lk_amp a h.acc, lk_amp a h.add, lk_amp a h.anc⟩

theorem PieceLk.word {c : Ctx} {dim n lg accBase addBase qanc : Nat}
    (h : PieceLk c dim n lg accBase addBase qanc) (a : Nat → ℂ) (z : Nat) :
    PieceLk ((ampCtx c a).withVar "z" (z : ℂ)) dim n lg accBase addBase qanc :=
  ⟨lk_ne _ (by decide) (lk_amp a h.dim), lk_ne _ (by decide) (lk_amp a h.n),
    lk_ne _ (by decide) (lk_amp a h.lg), lk_ne _ (by decide) (lk_amp a h.acc),
    lk_ne _ (by decide) (lk_amp a h.add), lk_ne _ (by decide) (lk_amp a h.anc)⟩

theorem pieceInE_value (F : Nat) {c : Ctx} {dim n lg accBase addBase qanc : Nat}
    (h : PieceLk c dim n lg accBase addBase qanc) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 1) c pieceInE = (setRegN z qanc (2 * n + 1) 0 : ℂ) :=
  setReg_value cxNewDefs new_setReg_lookup F c _ _ _ _ z qanc (2 * n + 1) 0
    (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ h.anc)
    (evalF_add_nat _ _ _ _ _ _ 1
      (evalF_mul_nat _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.n))
      (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _)

theorem pieceOutE_value (F : Nat) {c : Ctx} {dim n lg accBase addBase qanc : Nat}
    (h : PieceLk c dim n lg accBase addBase qanc) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 3) c pieceOutE
      = (addN n accBase addBase (setRegN z qanc (2 * n + 1) 0) : ℂ) := by
  have hin := pieceInE_value (F + 1) h z hz
  rw [pieceOutE, evalF_app_any cxNewDefs (F + 2) c "addWord" "addWord" _ _ new_addWord_lookup]
  exact addBody_value cxNewDefs new_setReg_lookup new_getReg_lookup F _ n accBase addBase _
    (by simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.n])
    (by simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.acc])
    (by simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.add])
    (by simp [Ctx.lookupVar, hin])

theorem pieceReq {fu : Nat} {c : Ctx} {dim n lg accBase addBase qanc : Nat}
    (h : PieceLk c dim n lg accBase addBase qanc)
    (hr : SProp'.holds cxNewDefs fu c sPiece.requires) :
    2 < n ∧ 2 ^ lg ≤ n ∧ n < 2 * 2 ^ lg ∧ accBase + n ≤ addBase ∧ addBase + n + 1 ≤ qanc
      ∧ qanc + 2 * n + 1 ≤ dim := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  have vn := valN_var cxNewDefs fu c "n" n h.n
  exact ⟨lt_of_holds _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) vn h1,
    le_of_holds _ _ _ _ _ (2 ^ lg) n (valN_pow _ _ _ _ _ 2 lg (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ h.lg)) vn h2,
    lt_of_holds _ _ _ _ _ n (2 * 2 ^ lg) vn (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_pow _ _ _ _ _ 2 lg (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.lg))) h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.acc) vn)
      (valN_var _ _ _ _ _ h.add) h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ h.add) vn) (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ h.anc) h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ h.anc) (evalF_mul_nat _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) vn))
      (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ h.dim) h6⟩

def callPiece (n lg accBase addBase qanc : Nat) : Circ := Circ.call "qclaPieceAddC"
  [GExpr.lit n, GExpr.lit lg, GExpr.lit accBase, GExpr.lit addBase, GExpr.lit qanc]
  (MapExpr.gen (GExpr.var "#i"))

/-- **`qclaPieceAddC` from the `qclaInPlace` row.** -/
theorem piece_parsedCall (F G dim n lg accBase addBase qanc : Nat) (c : Ctx)
    (h : PieceLk c dim n lg accBase addBase qanc) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 23) env (callPiece n lg accBase addBase qanc)).toBaseCom
        [] dim venv 0 = some C
      ∧ Block sPiece cxNewDefs (F + 3) c dim C := by
  set cI := bandCtx c [("dim", dim), ("n", n), ("lg", lg), ("qa", addBase), ("qb", accBase),
    ("st", 1), ("qz", qanc), ("qx", qanc + n + 1)]
  have hI : CILk cI dim n lg addBase accBase 1 qanc (qanc + n + 1) := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;> simp [cI, bandCtx, bindCtx, Ctx.lookupVar]
  obtain ⟨C1, l1, b1⟩ := inPlace_parsedCall F G dim n lg addBase accBase 1 qanc (qanc + n + 1) cI
    hI env venv
  refine ⟨C1, ?_, ?_⟩
  · have hel : elabAt cxGadgets [] (G + 23) env (callPiece n lg accBase addBase qanc)
        = elabAt cxGadgets [] (G + 22) env (callIP n lg addBase accBase 1 qanc (qanc + n + 1)) :=
      rfl
    rw [hel]
    exact l1
  · apply block_of_pairAction sPiece cxNewDefs (F + 3) dim c _ pieceInE pieceOutE
      (fun z ↦ setRegN z qanc (2 * n + 1) 0)
      (fun z ↦ addN n accBase addBase (setRegN z qanc (2 * n + 1) 0)) rfl rfl rfl h.dim
    · intro a z; exact fuel_cast
        (pieceInE_value (F + 2) (h.word a z) z (lookupVar_withVar_shadows _ _ _)) rfl
    · intro a z; exact pieceOutE_value F (h.word a z) z (lookupVar_withVar_shadows _ _ _)
    · intro a hreq
      obtain ⟨h2n, hlo, hhi, hs1, hs2, hs3⟩ := pieceReq (h.amp a) hreq
      have K : CmpFacts dim n lg addBase accBase 1 qanc (qanc + n + 1) :=
        ⟨by omega, hhi, fun i _ j _ ↦ by omega, fun i _ j _ ↦ by omega, fun i _ j _ ↦ by omega,
          by omega, ⟨by omega, Nat.one_pos, fun i _ j _ ↦ by omega, fun i _ j _ ↦ by omega,
            fun i _ j _ ↦ by omega, by omega, by omega, by omega⟩⟩
      have a1 := PairAction.congr (PairAction.congr_inp (PairAction.precomp
        (inPlace_rowAction hI K h2n hlo b1) (fun z ↦ setRegN z qanc (2 * n + 1) 0)
        (fun z hz ↦ setRegN_lt hz (by omega))) (fun z _ ↦ piece_in (by omega) z))
        (fun z _ ↦ by rw [piece_out hs1 (by omega) _ (piece_in (by omega) z)])
      exact a1

#verify_clean setRegSN_one
#verify_clean piece_parsedCall

end FormalRV.Audit.CainXu2026.CxFullLeaves
