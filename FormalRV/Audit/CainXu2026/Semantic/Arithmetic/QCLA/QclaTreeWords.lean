import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry

/-!
# The QCLA propagate tree word, as the source defines it

This module evaluates the carry-lookahead propagate tree of the source `define`s. `spec qclaPLevel` and
`qclaPRounds` name the `qx` ancilla band by `pTreeWord(L, n, p)`: block `t+1` (wires `pBase n t + r`,
`1 ≤ r < n/2^(t+1)`) holds the propagate span `pSpan p (2^(t+1)·r) (2^(t+1))` for every level `t < L`, and
the word is `0` elsewhere. The module defines the Lean mirrors `pTreeBitB` and `pTreeWordN`, pins the parsed
bodies (`pAndBody`, `pTreeBitBody`, `pTreeWordBody`, `PTreeDefs`), evaluates them at sufficient fuel
(`pAnd_value`, `pTreeBit_value`, `pTreeWord_value`), and reads the word wire by wire (`pTreeBitB_block`,
`pTreeBitB_outside`, `pTreeWordN_zero`). Nothing here is about a channel.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.QclaTreeWords

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.Audit.CainXu2026.SemanticProof (pBase boolN boolN_mul bitN_eq_boolN bitWord_eq_foldl
  pBase_step pBase_mono)

/-! ## §1 Lean mirrors of the source words -/

/-- the `qx` band after the first `L` propagate levels -/
def pTreeBitB (n p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | t + 1, w =>
    if pBase n t + 1 ≤ w ∧ w + 1 ≤ pBase n t + n / 2 ^ (t + 1) then
      pSpan p (2 ^ (t + 1) * (w - pBase n t)) (2 ^ (t + 1))
    else pTreeBitB n p t w

/-- the LSB-first `n`-bit word of that band -/
def pTreeWordN (L n p : Nat) : Nat := bitWord (pTreeBitB n p L) n

/-! ## §2 The parsed bodies, pinned -/

abbrev bitBody : SExpr := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)

abbrev pAndBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "m") (.lit 0) (.lit 1)
    (SExpr.mul (SExpr.app "pAnd" [SExpr.sub (.var "m") (.lit 1), .var "p", .var "a"])
      (SExpr.app "bit" [.var "p", SExpr.add (.var "a") (SExpr.sub (.var "m") (.lit 1))]))

/-- `n - n // 2^(t-1)`, the base of the block level `t` writes -/
abbrev levelBase : SExpr :=
  SExpr.sub (.var "n")
    (SExpr.fdiv (.var "n") ((SExpr.lit 2).pow (SExpr.sub (.var "t") (.lit 1))))

/-- `2^((t-1)+1)`, the width of the spans level `t` writes -/
abbrev levelWidth : SExpr := (SExpr.lit 2).pow (SExpr.add (SExpr.sub (.var "t") (.lit 1)) (.lit 1))

abbrev recurse : SExpr :=
  SExpr.app "pTreeBit" [SExpr.sub (.var "t") (.lit 1), .var "n", .var "p", .var "w"]

abbrev pTreeBitBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "t") (.lit 0) (.lit 0)
    (SExpr.iteCmp CmpOp.le (SExpr.add levelBase (.lit 1)) (.var "w")
      (SExpr.iteCmp CmpOp.le (SExpr.add (.var "w") (.lit 1))
        (SExpr.add levelBase (SExpr.fdiv (.var "n") levelWidth))
        (SExpr.app "pAnd" [levelWidth, .var "p",
          SExpr.mul levelWidth (SExpr.sub (.var "w") levelBase)])
        recurse)
      recurse)

abbrev pTreeWordBody : SExpr :=
  SExpr.sum "w" (.var "n")
    (SExpr.mul (SExpr.app "pTreeBit" [.var "L", .var "n", .var "p", .var "w"])
      ((SExpr.lit 2).pow (.var "w")))

/-- the four defines the propagate word reads, as a definition environment must declare them -/
structure PTreeDefs (de : DefEnv) : Prop where
  bit : de.find? (fun p => p.1 == "bit") = some ("bit", { params := ["e", "k"], body := bitBody })
  pAnd : de.find? (fun p => p.1 == "pAnd")
    = some ("pAnd", { params := ["m", "p", "a"], body := pAndBody })
  pTreeBit : de.find? (fun p => p.1 == "pTreeBit")
    = some ("pTreeBit", { params := ["t", "n", "p", "w"], body := pTreeBitBody })
  pTreeWord : de.find? (fun p => p.1 == "pTreeWord")
    = some ("pTreeWord", { params := ["L", "n", "p"], body := pTreeWordBody })

/-! ## §3 `pAnd(m, p, a)` is `pSpan p a m` -/

theorem pAnd_unfold (de : DefEnv) (hd : PTreeDefs de) (F : Nat) (c : Ctx) (Me Pe Ae : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "pAnd" [Me, Pe, Ae])
      = SExpr.evalF de F
          { c with vars := [("m", SExpr.evalF de F c Me), ("p", SExpr.evalF de F c Pe),
                            ("a", SExpr.evalF de F c Ae)] ++ c.vars } pAndBody :=
  evalF_app_any de F c "pAnd" "pAnd" _ _ hd.pAnd

/-- the fuel grows with `m`: `pAnd` recurses `m` times. -/
theorem pAnd_value (de : DefEnv) (hd : PTreeDefs de) (pv a : Nat) :
    ∀ (m F : Nat) (c : Ctx) (Me Pe Ae : SExpr),
      SExpr.evalF de (F + m) c Me = (m : ℂ) →
      SExpr.evalF de (F + m) c Pe = (pv : ℂ) →
      SExpr.evalF de (F + m) c Ae = (a : ℂ) →
      SExpr.evalF de (F + (m + 1)) c (SExpr.app "pAnd" [Me, Pe, Ae])
        = ((boolN (pSpan pv a m) : Nat) : ℂ) := by
  intro m
  induction m with
  | zero =>
      intro F c Me Pe Ae hM _ _
      simp only [Nat.add_zero] at hM
      rw [show F + (0 + 1) = F + 1 from by omega, pAnd_unfold de hd F c Me Pe Ae, hM]
      set c' : Ctx := { c with vars := [("m", ((0 : Nat) : ℂ)), ("p", SExpr.evalF de F c Pe),
                                        ("a", SExpr.evalF de F c Ae)] ++ c.vars } with hc'
      refine valN_iteCmp_eq de F c' _ _ _ _ 0 0 (boolN (pSpan pv a 0))
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; rw [pSpan_zero]; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Me Pe Ae hM hP hA
      rw [show F + (K + 1 + 1) = (F + (K + 1)) + 1 from by omega,
        pAnd_unfold de hd (F + (K + 1)) c Me Pe Ae, hM, hP, hA]
      set c' : Ctx := { c with vars := [("m", ((K + 1 : Nat) : ℂ)), ("p", (pv : ℂ)),
                                        ("a", (a : ℂ))] ++ c.vars } with hc'
      have hvm : ∀ f, SExpr.evalF de f c' (SExpr.var "m") = ((K + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvp : ∀ f, SExpr.evalF de f c' (SExpr.var "p") = ((pv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hva : ∀ f, SExpr.evalF de f c' (SExpr.var "a") = ((a : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "m") (.lit 1))
          = ((K : Nat) : ℂ) := by
        intro f
        have h := valN_sub de f c' (.var "m") (.lit 1) (K + 1) 1 (hvm f) (evalF_lit_any _ _ _ _)
          (by omega)
        simpa using! h
      have hrec : SExpr.evalF de (F + (K + 1)) c'
          (SExpr.app "pAnd" [SExpr.sub (.var "m") (.lit 1), .var "p", .var "a"])
          = ((boolN (pSpan pv a K) : Nat) : ℂ) := ih F c' _ _ _ (hpred _) (hvp _) (hva _)
      have hbit : SExpr.evalF de (F + (K + 1)) c'
          (SExpr.app "bit" [.var "p", SExpr.add (.var "a") (SExpr.sub (.var "m") (.lit 1))])
          = ((bitN pv (a + K) : Nat) : ℂ) := by
        rw [show F + (K + 1) = (F + K) + 1 from by omega]
        exact bit_value_gen de hd.bit (F + K) c' _ _ pv (a + K) (hvp _)
          (evalF_add_nat _ _ _ _ _ _ _ (hva _) (hpred _))
      refine valN_iteCmp_eq de (F + (K + 1)) c' _ _ _ _ (K + 1) 0
        (boolN (pSpan pv a (K + 1))) (hvm _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        have hval : boolN (pSpan pv a K) * bitN pv (a + K) = boolN (pSpan pv a (K + 1)) := by
          rw [bitN_eq_boolN, boolN_mul]; rfl
        rw [← hval]
        exact evalF_mul_nat _ _ _ _ _ _ _ hrec hbit

/-! ## §4 `pTreeBit(L, n, p, w)` is `pTreeBitB n p L w` -/

theorem pTreeBit_unfold (de : DefEnv) (hd : PTreeDefs de) (F : Nat) (c : Ctx)
    (Te Ne Pe We : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "pTreeBit" [Te, Ne, Pe, We])
      = SExpr.evalF de F
          { c with vars := [("t", SExpr.evalF de F c Te), ("n", SExpr.evalF de F c Ne),
                            ("p", SExpr.evalF de F c Pe), ("w", SExpr.evalF de F c We)]
                            ++ c.vars } pTreeBitBody :=
  evalF_app_any de F c "pTreeBit" "pTreeBit" _ _ hd.pTreeBit

/-- the fuel budget `F + n + L` pays for `L` levels of recursion and for the `pAnd` of width
`2^(t+1) ≤ n` inside a taken block; a smaller budget silently reads `0`. -/
theorem pTreeBit_value (de : DefEnv) (hd : PTreeDefs de) (n pv w : Nat) :
    ∀ (L F : Nat) (c : Ctx) (Te Ne Pe We : SExpr),
      SExpr.evalF de (F + n + L) c Te = (L : ℂ) →
      SExpr.evalF de (F + n + L) c Ne = (n : ℂ) →
      SExpr.evalF de (F + n + L) c Pe = (pv : ℂ) →
      SExpr.evalF de (F + n + L) c We = (w : ℂ) →
      SExpr.evalF de (F + n + (L + 1)) c (SExpr.app "pTreeBit" [Te, Ne, Pe, We])
        = ((boolN (pTreeBitB n pv L w) : Nat) : ℂ) := by
  intro L
  induction L with
  | zero =>
      intro F c Te Ne Pe We hT hN hP hW
      simp only [Nat.add_zero] at hT hN hP hW
      rw [show F + n + (0 + 1) = (F + n) + 1 from by omega, pTreeBit_unfold de hd _ c _ _ _ _,
        hT, hN, hP, hW]
      set c' : Ctx := { c with vars := [("t", ((0 : Nat) : ℂ)), ("n", (n : ℂ)),
                                        ("p", (pv : ℂ)),
                                        ("w", (w : ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq de (F + n) c' _ _ _ _ 0 0 (boolN (pTreeBitB n pv 0 w))
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Te Ne Pe We hT hN hP hW
      rw [show F + n + (K + 1 + 1) = (F + n + (K + 1)) + 1 from by omega,
        pTreeBit_unfold de hd _ c _ _ _ _, hT, hN, hP, hW]
      set c' : Ctx := { c with vars := [("t", ((K + 1 : Nat) : ℂ)), ("n", (n : ℂ)),
                                        ("p", (pv : ℂ)), ("w", (w : ℂ))] ++ c.vars } with hc'
      have hvt : ∀ f, SExpr.evalF de f c' (SExpr.var "t") = ((K + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvn : ∀ f, SExpr.evalF de f c' (SExpr.var "n") = ((n : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvp : ∀ f, SExpr.evalF de f c' (SExpr.var "p") = ((pv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvw : ∀ f, SExpr.evalF de f c' (SExpr.var "w") = ((w : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "t") (.lit 1))
          = ((K : Nat) : ℂ) := by
        intro f
        have h := valN_sub de f c' (.var "t") (.lit 1) (K + 1) 1 (hvt f) (evalF_lit_any _ _ _ _)
          (by omega)
        simpa using! h
      have hbase : ∀ f, SExpr.evalF de f c' levelBase = ((pBase n K : Nat) : ℂ) := by
        intro f
        exact valN_sub de f c' _ _ n (n / 2 ^ K) (hvn f)
          (valN_fdiv de f c' _ _ n (2 ^ K) (hvn f)
            (valN_pow de f c' _ _ 2 K (evalF_lit_any _ _ _ _) (hpred f)) (Nat.two_pow_pos K))
          (Nat.div_le_self n (2 ^ K))
      have hwidth : ∀ f, SExpr.evalF de f c' levelWidth = ((2 ^ (K + 1) : Nat) : ℂ) := by
        intro f
        exact valN_pow de f c' _ _ 2 (K + 1) (evalF_lit_any _ _ _ _)
          (evalF_add_nat de f c' _ _ K 1 (hpred f) (evalF_lit_any _ _ _ _))
      have hrec : SExpr.evalF de (F + n + (K + 1)) c' recurse
          = ((boolN (pTreeBitB n pv K w) : Nat) : ℂ) :=
        ih F c' _ _ _ _ (hpred _) (hvn _) (hvp _) (hvw _)
      refine valN_iteCmp_eq de (F + n + (K + 1)) c' _ _ _ _ (K + 1) 0
        (boolN (pTreeBitB n pv (K + 1) w)) (hvt _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      intro _
      refine valN_iteCmp_le de (F + n + (K + 1)) c' _ _ _ _ (pBase n K + 1) w _
        (evalF_add_nat _ _ _ _ _ _ _ (hbase _) (evalF_lit_any _ _ _ _)) (hvw _) ?_ ?_
      · intro hlo
        refine valN_iteCmp_le de (F + n + (K + 1)) c' _ _ _ _ (w + 1)
          (pBase n K + n / 2 ^ (K + 1)) _
          (evalF_add_nat _ _ _ _ _ _ _ (hvw _) (evalF_lit_any _ _ _ _))
          (evalF_add_nat _ _ _ _ _ _ _ (hbase _)
            (valN_fdiv de _ c' _ _ n (2 ^ (K + 1)) (hvn _) (hwidth _) (Nat.two_pow_pos _))) ?_ ?_
        · intro hhi
          -- the taken block: `pAnd` of width `2^(K+1) ≤ n` at the block offset
          have hin : pBase n K + 1 ≤ w ∧ w + 1 ≤ pBase n K + n / 2 ^ (K + 1) := ⟨hlo, hhi⟩
          have hfit : 2 ^ (K + 1) + 1 ≤ n := by
            have h2 : 2 ≤ n / 2 ^ (K + 1) := by omega
            have := Nat.mul_le_of_le_div (2 ^ (K + 1)) 2 n h2
            have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
            omega
          have hoff : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "w") levelBase)
              = ((w - pBase n K : Nat) : ℂ) :=
            fun f => valN_sub de f c' _ _ w (pBase n K) (hvw f) (hbase f) (by omega)
          have hF : F + n + (K + 1) = (F + n + K - 2 ^ (K + 1)) + (2 ^ (K + 1) + 1) := by omega
          rw [show pTreeBitB n pv (K + 1) w
              = pSpan pv (2 ^ (K + 1) * (w - pBase n K)) (2 ^ (K + 1)) from by
                simp only [pTreeBitB, hin, and_self, ite_true], hF]
          exact pAnd_value de hd pv (2 ^ (K + 1) * (w - pBase n K)) (2 ^ (K + 1))
            (F + n + K - 2 ^ (K + 1)) c' _ _ _ (hwidth _) (hvp _)
            (evalF_mul_nat _ _ _ _ _ _ _ (hwidth _) (hoff _))
        · intro hhi
          rw [show pTreeBitB n pv (K + 1) w = pTreeBitB n pv K w from by
            simp only [pTreeBitB]; rw [ite_eq_right (fun h => hhi h.2)]]
          exact hrec
      · intro hlo
        rw [show pTreeBitB n pv (K + 1) w = pTreeBitB n pv K w from by
          simp only [pTreeBitB]; rw [ite_eq_right (fun h => hlo h.1)]]
        exact hrec

/-! ## §5 `pTreeWord(L, n, p)` is the word `pTreeWordN L n p` -/

theorem pTreeWord_unfold (de : DefEnv) (hd : PTreeDefs de) (F : Nat) (c : Ctx)
    (Le Ne Pe : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "pTreeWord" [Le, Ne, Pe])
      = SExpr.evalF de F
          { c with vars := [("L", SExpr.evalF de F c Le), ("n", SExpr.evalF de F c Ne),
                            ("p", SExpr.evalF de F c Pe)] ++ c.vars } pTreeWordBody :=
  evalF_app_any de F c "pTreeWord" "pTreeWord" _ _ hd.pTreeWord

theorem pTreeWord_value (de : DefEnv) (hd : PTreeDefs de) (L n pv F : Nat) (c : Ctx)
    (Le Ne Pe : SExpr)
    (hL : SExpr.evalF de (F + n + (L + 1)) c Le = (L : ℂ))
    (hN : SExpr.evalF de (F + n + (L + 1)) c Ne = (n : ℂ))
    (hP : SExpr.evalF de (F + n + (L + 1)) c Pe = (pv : ℂ)) :
    SExpr.evalF de (F + n + (L + 2)) c (SExpr.app "pTreeWord" [Le, Ne, Pe])
      = ((pTreeWordN L n pv : Nat) : ℂ) := by
  rw [show F + n + (L + 2) = (F + n + (L + 1)) + 1 from by omega, pTreeWord_unfold de hd, hL, hN,
    hP]
  set c' : Ctx := { c with vars := [("L", (L : ℂ)), ("n", (n : ℂ)), ("p", (pv : ℂ))]
                                    ++ c.vars }
    with hc'
  refine Eq.trans (valN_sum de (F + n + (L + 1)) c' "w" _ _ n
    (fun w => boolN (pTreeBitB n pv L w) * 2 ^ w) (valN_var _ _ _ _ _ rfl) (fun w _ => ?_)) ?_
  · refine evalF_mul_nat _ _ _ _ _ _ _ ?_
      (valN_pow _ _ _ _ _ 2 w (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl))
    exact pTreeBit_value de hd n pv w L F _ _ _ _ _ (valN_var _ _ _ _ _ rfl)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
  · rw [pTreeWordN, bitWord_eq_foldl]

/-! ## §6 The word, read wire by wire -/

/-- level `t+1`'s block ends before level `u+1`'s block starts, for `t < u` -/
theorem block_below (n t u : Nat) (htu : t < u) :
    pBase n t + n / 2 ^ (t + 1) ≤ pBase n u + 1 := by
  have h := pBase_step n t
  have hm := pBase_mono n (show t + 1 ≤ u by omega)
  omega

/-- a wire inside block `t+1` reads that block's span once level `t+1` has run -/
theorem pTreeBitB_block (n p : Nat) :
    ∀ (L t r : Nat), t < L → 1 ≤ r → r < n / 2 ^ (t + 1) →
    pTreeBitB n p L (pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1))
  | 0, _, _, ht, _, _ => absurd ht (Nat.not_lt_zero _)
  | u + 1, t, r, ht, hr1, hr2 => by
    by_cases hut : u = t
    · subst hut
      have hin : pBase n u + 1 ≤ pBase n u + r
          ∧ pBase n u + r + 1 ≤ pBase n u + n / 2 ^ (u + 1) := by
        omega
      simp only [pTreeBitB, hin, and_self, ite_true, Nat.add_sub_cancel_left]
    · have hlt : t < u := by omega
      have hb := block_below n t u hlt
      have hout : ¬ (pBase n u + 1 ≤ pBase n t + r ∧
          pBase n t + r + 1 ≤ pBase n u + n / 2 ^ (u + 1)) := by omega
      simp only [pTreeBitB, hout, ite_false]
      exact pTreeBitB_block n p u t r hlt hr1 hr2

/-- a wire in no block below level `L` reads `0` -/
theorem pTreeBitB_outside (n p : Nat) : ∀ (L w : Nat),
    (∀ t, t < L → ¬ (pBase n t + 1 ≤ w ∧ w + 1 ≤ pBase n t + n / 2 ^ (t + 1))) →
    pTreeBitB n p L w = false
  | 0, _, _ => rfl
  | u + 1, w, h => by
    simp only [pTreeBitB, h u (Nat.lt_succ_self u), ite_false]
    exact pTreeBitB_outside n p u w (fun t ht => h t (by omega))

/-- the empty tree is the zero word -/
theorem pTreeWordN_zero (n p : Nat) : pTreeWordN 0 n p = 0 := by
  rw [pTreeWordN, bitWord_eq_foldl]
  simp [pTreeBitB, boolN]

end FormalRV.Audit.CainXu2026.QclaTreeWords
