import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaTreeWords

/-!
# The QCLA generate and carry tree words, as the source defines them

This module evaluates the carry-lookahead generate and carry words of the source `define`s.
`gTreeWord(L, n, p, g)` is the `qz` band after the first `L` generate levels: wire `j ≥ 1` holds the
block generate `gSpan p g (j - 2^e) (2^e)`, with `e` the largest level at most `L` whose block
boundary divides `j` (`lowPow(L, j)`), and wire `0` holds the zero carry-in. `cTreeWord(s, n, p, g)`
is that band once every carry level `≥ s` has run: wires of valuation `≥ s` hold the true carry
`gSpan p g 0 j`, the others their generate-level value. The module defines the mirrors `lowPowN`,
`gTreeBitB`, `gTreeWordN`, `cTreeBitB` and `cTreeWordN`, pins the parsed bodies (`GCTreeDefs`) and
evaluates them (`gBlock_value`, `lowPow_value`, `gTreeWord_value`, `cTreeWord_value`). Nothing here
is about a channel.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.QclaTreeWords

open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.Audit.SharedGadgets.SemanticProof (boolN bitN_eq_boolN bitWord_eq_foldl boolN_xor_mul)

/-! ## §1 Lean mirrors -/

/-- the largest level at most `e` whose block boundary divides `j` -/
def lowPowN (j : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => if j % 2 ^ (e + 1) = 0 then e + 1 else lowPowN j e

/-- the `qz` band after the first `L` generate levels -/
def gTreeBitB (L p g j : Nat) : Bool :=
  if j = 0 then false else gSpan p g (j - 2 ^ lowPowN j L) (2 ^ lowPowN j L)

def gTreeWordN (L n p g : Nat) : Nat := bitWord (gTreeBitB L p g) (n + 1)

/-- the `qz` band once every carry level `≥ s` has run -/
def cTreeBitB (s n p g j : Nat) : Bool :=
  if j = 0 then false else
    if lowPowN j n + 1 ≤ s then gTreeBitB n p g j else gSpan p g 0 j

def cTreeWordN (s n p g : Nat) : Nat := bitWord (cTreeBitB s n p g) (n + 1)

/-! ## §2 The parsed bodies, pinned -/

abbrev gBlockBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "m") (.lit 0) (.lit 0)
    (SExpr.xor (SExpr.app "bit" [.var "g", SExpr.add (.var "a") (SExpr.sub (.var "m") (.lit 1))])
      (SExpr.mul (SExpr.app "bit" [.var "p", SExpr.add (.var "a") (SExpr.sub (.var "m") (.lit 1))])
        (SExpr.app "gBlock" [SExpr.sub (.var "m") (.lit 1), .var "p", .var "g", .var "a"])))

abbrev lowPowBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "e") (.lit 0) (.lit 0)
    (SExpr.iteCmp CmpOp.eq
      (SExpr.mod (.var "j")
        ((SExpr.lit 2).pow (SExpr.add (SExpr.sub (.var "e") (.lit 1)) (.lit 1))))
      (.lit 0)
      (SExpr.add (SExpr.sub (.var "e") (.lit 1)) (.lit 1))
      (SExpr.app "lowPow" [SExpr.sub (.var "e") (.lit 1), .var "j"]))

abbrev lowPowCall : SExpr := SExpr.app "lowPow" [.var "L", .var "j"]

abbrev gTreeBitBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "j") (.lit 0) (.lit 0)
    (SExpr.app "gBlock" [(SExpr.lit 2).pow lowPowCall, .var "p", .var "g",
      SExpr.sub (.var "j") ((SExpr.lit 2).pow lowPowCall)])

abbrev gTreeWordBody : SExpr :=
  SExpr.sum "j" (SExpr.add (.var "n") (.lit 1))
    (SExpr.mul (SExpr.app "gTreeBit" [.var "L", .var "p", .var "g", .var "j"])
      ((SExpr.lit 2).pow (.var "j")))

abbrev cTreeBitBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "j") (.lit 0) (.lit 0)
    (SExpr.iteCmp CmpOp.le (SExpr.add (SExpr.app "lowPow" [.var "n", .var "j"]) (.lit 1)) (.var "s")
      (SExpr.app "gTreeBit" [.var "n", .var "p", .var "g", .var "j"])
      (SExpr.app "gBlock" [.var "j", .var "p", .var "g", .lit 0]))

abbrev cTreeWordBody : SExpr :=
  SExpr.sum "j" (SExpr.add (.var "n") (.lit 1))
    (SExpr.mul (SExpr.app "cTreeBit" [.var "s", .var "n", .var "p", .var "g", .var "j"])
      ((SExpr.lit 2).pow (.var "j")))

structure GCTreeDefs (de : DefEnv) : Prop where
  bit : de.find? (fun p => p.1 == "bit") = some ("bit", { params := ["e", "k"], body :=
    SharedGadgets.QclaTreeWords.bitBody })
  gBlock : de.find? (fun p => p.1 == "gBlock")
    = some ("gBlock", { params := ["m", "p", "g", "a"], body := gBlockBody })
  lowPow : de.find? (fun p => p.1 == "lowPow")
    = some ("lowPow", { params := ["e", "j"], body := lowPowBody })
  gTreeBit : de.find? (fun p => p.1 == "gTreeBit")
    = some ("gTreeBit", { params := ["L", "p", "g", "j"], body := gTreeBitBody })
  gTreeWord : de.find? (fun p => p.1 == "gTreeWord")
    = some ("gTreeWord", { params := ["L", "n", "p", "g"], body := gTreeWordBody })
  cTreeBit : de.find? (fun p => p.1 == "cTreeBit")
    = some ("cTreeBit", { params := ["s", "n", "p", "g", "j"], body := cTreeBitBody })
  cTreeWord : de.find? (fun p => p.1 == "cTreeWord")
    = some ("cTreeWord", { params := ["s", "n", "p", "g"], body := cTreeWordBody })

/-! ## §3 `gBlock(m, p, g, a)` is `gSpan p g a m` -/

theorem gBlock_unfold (de : DefEnv) (hd : GCTreeDefs de) (F : Nat) (c : Ctx)
    (Me Pe Ge Ae : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "gBlock" [Me, Pe, Ge, Ae])
      = SExpr.evalF de F
          { c with vars := [("m", SExpr.evalF de F c Me), ("p", SExpr.evalF de F c Pe),
                            ("g", SExpr.evalF de F c Ge), ("a", SExpr.evalF de F c Ae)]
                            ++ c.vars } gBlockBody :=
  evalF_app_any de F c "gBlock" "gBlock" _ _ hd.gBlock

theorem gBlock_value (de : DefEnv) (hd : GCTreeDefs de) (pv gv a : Nat) :
    ∀ (m F : Nat) (c : Ctx) (Me Pe Ge Ae : SExpr),
      SExpr.evalF de (F + m) c Me = (m : ℂ) →
      SExpr.evalF de (F + m) c Pe = (pv : ℂ) →
      SExpr.evalF de (F + m) c Ge = (gv : ℂ) →
      SExpr.evalF de (F + m) c Ae = (a : ℂ) →
      SExpr.evalF de (F + (m + 1)) c (SExpr.app "gBlock" [Me, Pe, Ge, Ae])
        = ((boolN (gSpan pv gv a m) : Nat) : ℂ) := by
  intro m
  induction m with
  | zero =>
      intro F c Me Pe Ge Ae hM _ _ _
      simp only [Nat.add_zero] at hM
      rw [show F + (0 + 1) = F + 1 from by omega, gBlock_unfold de hd F c Me Pe Ge Ae, hM]
      set cc : Ctx := { c with vars := [("m", ((0 : Nat) : ℂ)), ("p", SExpr.evalF de F c Pe),
                                        ("g", SExpr.evalF de F c Ge),
                                        ("a", SExpr.evalF de F c Ae)] ++ c.vars } with hcc
      refine valN_iteCmp_eq de F cc _ _ _ _ 0 0 (boolN (gSpan pv gv a 0))
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Me Pe Ge Ae hM hP hG hA
      rw [show F + (K + 1 + 1) = (F + (K + 1)) + 1 from by omega,
        gBlock_unfold de hd (F + (K + 1)) c Me Pe Ge Ae, hM, hP, hG, hA]
      set cc : Ctx := { c with vars := [("m", ((K + 1 : Nat) : ℂ)), ("p", (pv : ℂ)),
                                        ("g", (gv : ℂ)), ("a", (a : ℂ))] ++ c.vars } with hcc
      have hvm : ∀ f, SExpr.evalF de f cc (SExpr.var "m") = ((K + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvp : ∀ f, SExpr.evalF de f cc (SExpr.var "p") = ((pv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvg : ∀ f, SExpr.evalF de f cc (SExpr.var "g") = ((gv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hva : ∀ f, SExpr.evalF de f cc (SExpr.var "a") = ((a : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF de f cc (SExpr.sub (.var "m") (.lit 1))
          = ((K : Nat) : ℂ) := by
        intro f
        have h := valN_sub de f cc (.var "m") (.lit 1) (K + 1) 1 (hvm f) (evalF_lit_any _ _ _ _)
          (by omega)
        simpa using h
      have hidx : ∀ f, SExpr.evalF de f cc (SExpr.add (.var "a") (SExpr.sub (.var "m") (.lit 1)))
          = ((a + K : Nat) : ℂ) := fun f => evalF_add_nat _ _ _ _ _ _ _ (hva f) (hpred f)
      have hrec : SExpr.evalF de (F + (K + 1)) cc
          (SExpr.app "gBlock" [SExpr.sub (.var "m") (.lit 1), .var "p", .var "g", .var "a"])
          = ((boolN (gSpan pv gv a K) : Nat) : ℂ) :=
        ih F cc _ _ _ _ (hpred _) (hvp _) (hvg _) (hva _)
      have hbg : SExpr.evalF de (F + (K + 1)) cc
          (SExpr.app "bit" [.var "g", SExpr.add (.var "a") (SExpr.sub (.var "m") (.lit 1))])
          = ((bitN gv (a + K) : Nat) : ℂ) := by
        rw [show F + (K + 1) = (F + K) + 1 from by omega]
        exact bit_value_gen de hd.bit (F + K) cc _ _ gv (a + K) (hvg _) (hidx _)
      have hbp : SExpr.evalF de (F + (K + 1)) cc
          (SExpr.app "bit" [.var "p", SExpr.add (.var "a") (SExpr.sub (.var "m") (.lit 1))])
          = ((bitN pv (a + K) : Nat) : ℂ) := by
        rw [show F + (K + 1) = (F + K) + 1 from by omega]
        exact bit_value_gen de hd.bit (F + K) cc _ _ pv (a + K) (hvp _) (hidx _)
      refine valN_iteCmp_eq de (F + (K + 1)) cc _ _ _ _ (K + 1) 0
        (boolN (gSpan pv gv a (K + 1))) (hvm _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        have hval : Nat.xor (bitN gv (a + K)) (bitN pv (a + K) * boolN (gSpan pv gv a K))
            = boolN (gSpan pv gv a (K + 1)) := by
          rw [bitN_eq_boolN, bitN_eq_boolN, boolN_xor_mul]; rfl
        rw [← hval]
        exact valN_xor _ _ _ _ _ _ _ hbg (evalF_mul_nat _ _ _ _ _ _ _ hbp hrec)

/-! ## §4 `lowPow(e, j)` is `lowPowN j e` -/

theorem lowPow_unfold (de : DefEnv) (hd : GCTreeDefs de) (F : Nat) (c : Ctx) (Ee Je : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "lowPow" [Ee, Je])
      = SExpr.evalF de F
          { c with vars := [("e", SExpr.evalF de F c Ee), ("j", SExpr.evalF de F c Je)]
                            ++ c.vars } lowPowBody :=
  evalF_app_any de F c "lowPow" "lowPow" _ _ hd.lowPow

theorem lowPow_value (de : DefEnv) (hd : GCTreeDefs de) (j : Nat) :
    ∀ (e F : Nat) (c : Ctx) (Ee Je : SExpr),
      SExpr.evalF de (F + e) c Ee = (e : ℂ) →
      SExpr.evalF de (F + e) c Je = (j : ℂ) →
      SExpr.evalF de (F + (e + 1)) c (SExpr.app "lowPow" [Ee, Je])
        = ((lowPowN j e : Nat) : ℂ) := by
  intro e
  induction e with
  | zero =>
      intro F c Ee Je hE hJ
      simp only [Nat.add_zero] at hE hJ
      rw [show F + (0 + 1) = F + 1 from by omega, lowPow_unfold de hd F c Ee Je, hE, hJ]
      set cc : Ctx := { c with vars := [("e", ((0 : Nat) : ℂ)), ("j", (j : ℂ))] ++ c.vars }
        with hcc
      refine valN_iteCmp_eq de F cc _ _ _ _ 0 0 (lowPowN j 0)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ee Je hE hJ
      rw [show F + (K + 1 + 1) = (F + (K + 1)) + 1 from by omega,
        lowPow_unfold de hd (F + (K + 1)) c Ee Je, hE, hJ]
      set cc : Ctx := { c with vars := [("e", ((K + 1 : Nat) : ℂ)), ("j", (j : ℂ))] ++ c.vars }
        with hcc
      have hve : ∀ f, SExpr.evalF de f cc (SExpr.var "e") = ((K + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvj : ∀ f, SExpr.evalF de f cc (SExpr.var "j") = ((j : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF de f cc (SExpr.sub (.var "e") (.lit 1))
          = ((K : Nat) : ℂ) := by
        intro f
        have h := valN_sub de f cc (.var "e") (.lit 1) (K + 1) 1 (hve f) (evalF_lit_any _ _ _ _)
          (by omega)
        simpa using h
      have hsucc : ∀ f, SExpr.evalF de f cc (SExpr.add (SExpr.sub (.var "e") (.lit 1)) (.lit 1))
          = ((K + 1 : Nat) : ℂ) :=
          fun f => evalF_add_nat _ _ _ _ _ _ _ (hpred f) (evalF_lit_any _ _ _ _)
      have hmod : ∀ f, SExpr.evalF de f cc
          (SExpr.mod (.var "j")
            ((SExpr.lit 2).pow (SExpr.add (SExpr.sub (.var "e") (.lit 1)) (.lit 1))))
          = ((j % 2 ^ (K + 1) : Nat) : ℂ) := fun f =>
        valN_mod de f cc _ _ j (2 ^ (K + 1)) (hvj f)
          (valN_pow de f cc _ _ 2 (K + 1) (evalF_lit_any _ _ _ _) (hsucc f)) (Nat.two_pow_pos _)
      have hrec : SExpr.evalF de (F + (K + 1)) cc
          (SExpr.app "lowPow" [SExpr.sub (.var "e") (.lit 1), .var "j"])
          = ((lowPowN j K : Nat) : ℂ) := ih F cc _ _ (hpred _) (hvj _)
      refine valN_iteCmp_eq de (F + (K + 1)) cc _ _ _ _ (K + 1) 0 (lowPowN j (K + 1))
        (hve _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      intro _
      refine valN_iteCmp_eq de (F + (K + 1)) cc _ _ _ _ (j % 2 ^ (K + 1)) 0 (lowPowN j (K + 1))
        (hmod _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro h0
        rw [show lowPowN j (K + 1) = K + 1 from by simp only [lowPowN, h0, ite_true]]
        exact hsucc _
      · intro hne
        rw [show lowPowN j (K + 1) = lowPowN j K from by simp only [lowPowN, hne, ite_false]]
        exact hrec

theorem lowPowN_le (j : Nat) : ∀ e, lowPowN j e ≤ e
  | 0 => le_rfl
  | e + 1 => by
    simp only [lowPowN]
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le (lowPowN_le j e)

theorem two_pow_lowPowN_dvd (j : Nat) : ∀ e, 2 ^ lowPowN j e ∣ j
  | 0 => by simp [lowPowN]
  | e + 1 => by
    simp only [lowPowN]
    split
    · exact Nat.dvd_of_mod_eq_zero (by assumption)
    · exact two_pow_lowPowN_dvd j e

theorem two_pow_lowPowN_le (j e : Nat) (hj : 1 ≤ j) : 2 ^ lowPowN j e ≤ j :=
  Nat.le_of_dvd hj (two_pow_lowPowN_dvd j e)

/-! ## §5 `gTreeBit(L, p, g, j)` is `gTreeBitB L p g j` -/

theorem gTreeBit_unfold (de : DefEnv) (hd : GCTreeDefs de) (F : Nat) (c : Ctx)
    (Le Pe Ge Je : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "gTreeBit" [Le, Pe, Ge, Je])
      = SExpr.evalF de F
          { c with vars := [("L", SExpr.evalF de F c Le), ("p", SExpr.evalF de F c Pe),
                            ("g", SExpr.evalF de F c Ge), ("j", SExpr.evalF de F c Je)]
                            ++ c.vars } gTreeBitBody :=
  evalF_app_any de F c "gTreeBit" "gTreeBit" _ _ hd.gTreeBit

/-- the fuel `F + n + L + 2` pays for `lowPow` (depth `L`) and for the `gBlock` of width
`2^lowPow ≤ j ≤ n` inside; the wire index must be at most `n`. -/
theorem gTreeBit_value (de : DefEnv) (hd : GCTreeDefs de) (L n pv gv j : Nat) (hj : j ≤ n)
    (F : Nat) (c : Ctx) (Le Pe Ge Je : SExpr)
    (hL : SExpr.evalF de (F + n + L + 2) c Le = (L : ℂ))
    (hP : SExpr.evalF de (F + n + L + 2) c Pe = (pv : ℂ))
    (hG : SExpr.evalF de (F + n + L + 2) c Ge = (gv : ℂ))
    (hJ : SExpr.evalF de (F + n + L + 2) c Je = (j : ℂ)) :
    SExpr.evalF de (F + n + L + 3) c (SExpr.app "gTreeBit" [Le, Pe, Ge, Je])
      = ((boolN (gTreeBitB L pv gv j) : Nat) : ℂ) := by
  rw [show F + n + L + 3 = (F + n + L + 2) + 1 from by omega, gTreeBit_unfold de hd, hL, hP, hG, hJ]
  set cc : Ctx := { c with vars := [("L", (L : ℂ)), ("p", (pv : ℂ)), ("g", (gv : ℂ)),
                                    ("j", (j : ℂ))] ++ c.vars } with hcc
  have hvL : ∀ f, SExpr.evalF de f cc (SExpr.var "L") = ((L : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvp : ∀ f, SExpr.evalF de f cc (SExpr.var "p") = ((pv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvg : ∀ f, SExpr.evalF de f cc (SExpr.var "g") = ((gv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvj : ∀ f, SExpr.evalF de f cc (SExpr.var "j") = ((j : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  refine valN_iteCmp_eq de (F + n + L + 2) cc _ _ _ _ j 0 (boolN (gTreeBitB L pv gv j))
    (hvj _) (evalF_lit_any _ _ _ _) ?_ ?_
  · intro h0
    rw [show gTreeBitB L pv gv j = false from by simp only [gTreeBitB, h0, ite_true]]
    exact evalF_lit_any _ _ _ _
  intro hne
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hne
  have hlow : ∀ f, L + 1 ≤ f →
      SExpr.evalF de f cc lowPowCall = ((lowPowN j L : Nat) : ℂ) := by
    intro f hf
    have := lowPow_value de hd j L (f - (L + 1)) cc _ _ (hvL _) (hvj _)
    rwa [show f - (L + 1) + (L + 1) = f from by omega] at this
  have hwidth : ∀ f, L + 1 ≤ f →
      SExpr.evalF de f cc ((SExpr.lit 2).pow lowPowCall) = ((2 ^ lowPowN j L : Nat) : ℂ) :=
    fun f hf => valN_pow de f cc _ _ 2 (lowPowN j L) (evalF_lit_any _ _ _ _) (hlow f hf)
  have hoff : ∀ f, L + 1 ≤ f →
      SExpr.evalF de f cc (SExpr.sub (.var "j") ((SExpr.lit 2).pow lowPowCall))
        = ((j - 2 ^ lowPowN j L : Nat) : ℂ) :=
    fun f hf => valN_sub de f cc _ _ j (2 ^ lowPowN j L) (hvj f) (hwidth f hf)
      (two_pow_lowPowN_le j L hj1)
  have hle : 2 ^ lowPowN j L ≤ n := le_trans (two_pow_lowPowN_le j L hj1) hj
  have hF : F + n + L + 2 = (F + n + L + 1 - 2 ^ lowPowN j L) + (2 ^ lowPowN j L + 1) := by omega
  rw [show gTreeBitB L pv gv j = gSpan pv gv (j - 2 ^ lowPowN j L) (2 ^ lowPowN j L) from by
    simp only [gTreeBitB, hne, ite_false], hF]
  exact gBlock_value de hd pv gv (j - 2 ^ lowPowN j L) (2 ^ lowPowN j L)
    (F + n + L + 1 - 2 ^ lowPowN j L) cc _ _ _ _ (hwidth _ (by omega)) (hvp _) (hvg _)
    (hoff _ (by omega))

theorem gTreeWord_unfold (de : DefEnv) (hd : GCTreeDefs de) (F : Nat) (c : Ctx)
    (Le Ne Pe Ge : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "gTreeWord" [Le, Ne, Pe, Ge])
      = SExpr.evalF de F
          { c with vars := [("L", SExpr.evalF de F c Le), ("n", SExpr.evalF de F c Ne),
                            ("p", SExpr.evalF de F c Pe), ("g", SExpr.evalF de F c Ge)]
                            ++ c.vars } gTreeWordBody :=
  evalF_app_any de F c "gTreeWord" "gTreeWord" _ _ hd.gTreeWord

theorem gTreeWord_value (de : DefEnv) (hd : GCTreeDefs de) (L n pv gv F : Nat) (c : Ctx)
    (Le Ne Pe Ge : SExpr)
    (hL : SExpr.evalF de (F + n + L + 3) c Le = (L : ℂ))
    (hN : SExpr.evalF de (F + n + L + 3) c Ne = (n : ℂ))
    (hP : SExpr.evalF de (F + n + L + 3) c Pe = (pv : ℂ))
    (hG : SExpr.evalF de (F + n + L + 3) c Ge = (gv : ℂ)) :
    SExpr.evalF de (F + n + L + 4) c (SExpr.app "gTreeWord" [Le, Ne, Pe, Ge])
      = ((gTreeWordN L n pv gv : Nat) : ℂ) := by
  rw [show F + n + L + 4 = (F + n + L + 3) + 1 from by omega, gTreeWord_unfold de hd,
    hL, hN, hP, hG]
  set cc : Ctx := { c with vars := [("L", (L : ℂ)), ("n", (n : ℂ)), ("p", (pv : ℂ)),
                                    ("g", (gv : ℂ))] ++ c.vars } with hcc
  refine Eq.trans (valN_sum de (F + n + L + 3) cc "j" _ _ (n + 1)
    (fun j => boolN (gTreeBitB L pv gv j) * 2 ^ j)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _)) (fun j hj => ?_))
      ?_
  · refine evalF_mul_nat _ _ _ _ _ _ _ ?_
      (valN_pow _ _ _ _ _ 2 j (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl))
    exact gTreeBit_value de hd L n pv gv j (by omega) F _ _ _ _ _ (valN_var _ _ _ _ _ rfl)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
  · rw [gTreeWordN, bitWord_eq_foldl]

/-! ## §6 `cTreeBit(s, n, p, g, j)` is `cTreeBitB s n p g j` -/

theorem cTreeBit_unfold (de : DefEnv) (hd : GCTreeDefs de) (F : Nat) (c : Ctx)
    (Se Ne Pe Ge Je : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "cTreeBit" [Se, Ne, Pe, Ge, Je])
      = SExpr.evalF de F
          { c with vars := [("s", SExpr.evalF de F c Se), ("n", SExpr.evalF de F c Ne),
                            ("p", SExpr.evalF de F c Pe), ("g", SExpr.evalF de F c Ge),
                            ("j", SExpr.evalF de F c Je)] ++ c.vars } cTreeBitBody :=
  evalF_app_any de F c "cTreeBit" "cTreeBit" _ _ hd.cTreeBit

theorem cTreeBit_value (de : DefEnv) (hd : GCTreeDefs de) (s n pv gv j : Nat) (hj : j ≤ n)
    (F : Nat) (c : Ctx) (Se Ne Pe Ge Je : SExpr)
    (hS : SExpr.evalF de (F + 2 * n + 3) c Se = (s : ℂ))
    (hN : SExpr.evalF de (F + 2 * n + 3) c Ne = (n : ℂ))
    (hP : SExpr.evalF de (F + 2 * n + 3) c Pe = (pv : ℂ))
    (hG : SExpr.evalF de (F + 2 * n + 3) c Ge = (gv : ℂ))
    (hJ : SExpr.evalF de (F + 2 * n + 3) c Je = (j : ℂ)) :
    SExpr.evalF de (F + 2 * n + 4) c (SExpr.app "cTreeBit" [Se, Ne, Pe, Ge, Je])
      = ((boolN (cTreeBitB s n pv gv j) : Nat) : ℂ) := by
  rw [show F + 2 * n + 4 = (F + 2 * n + 3) + 1 from by omega, cTreeBit_unfold de hd,
    hS, hN, hP, hG, hJ]
  set cc : Ctx := { c with vars := [("s", (s : ℂ)), ("n", (n : ℂ)), ("p", (pv : ℂ)),
                                    ("g", (gv : ℂ)), ("j", (j : ℂ))] ++ c.vars } with hcc
  have hvs : ∀ f, SExpr.evalF de f cc (SExpr.var "s") = ((s : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvn : ∀ f, SExpr.evalF de f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvp : ∀ f, SExpr.evalF de f cc (SExpr.var "p") = ((pv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvg : ∀ f, SExpr.evalF de f cc (SExpr.var "g") = ((gv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvj : ∀ f, SExpr.evalF de f cc (SExpr.var "j") = ((j : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  refine valN_iteCmp_eq de (F + 2 * n + 3) cc _ _ _ _ j 0 (boolN (cTreeBitB s n pv gv j))
    (hvj _) (evalF_lit_any _ _ _ _) ?_ ?_
  · intro h0
    rw [show cTreeBitB s n pv gv j = false from by simp only [cTreeBitB, h0, ite_true]]
    exact evalF_lit_any _ _ _ _
  intro hne
  have hlow : SExpr.evalF de (F + 2 * n + 3) cc (SExpr.app "lowPow" [.var "n", .var "j"])
      = ((lowPowN j n : Nat) : ℂ) := by
    have := lowPow_value de hd j n (F + n + 2) cc _ _ (hvn _) (hvj _)
    rwa [show F + n + 2 + (n + 1) = F + 2 * n + 3 from by omega] at this
  refine valN_iteCmp_le de (F + 2 * n + 3) cc _ _ _ _ (lowPowN j n + 1) s _
    (evalF_add_nat _ _ _ _ _ _ _ hlow (evalF_lit_any _ _ _ _)) (hvs _) ?_ ?_
  · intro hle
    rw [show cTreeBitB s n pv gv j = gTreeBitB n pv gv j from by
      simp only [cTreeBitB, hne, ite_false, hle, ite_true]]
    have := gTreeBit_value de hd n n pv gv j hj F cc _ _ _ _ (hvn _) (hvp _) (hvg _) (hvj _)
    rwa [show F + n + n + 3 = F + 2 * n + 3 from by omega] at this
  · intro hgt
    rw [show cTreeBitB s n pv gv j = gSpan pv gv 0 j from by
      simp only [cTreeBitB, hne, ite_false, hgt]]
    have hF : F + 2 * n + 3 = (F + 2 * n + 2 - j) + (j + 1) := by omega
    rw [hF]
    exact gBlock_value de hd pv gv 0 j (F + 2 * n + 2 - j) cc _ _ _ _ (hvj _) (hvp _) (hvg _)
      (evalF_lit_any _ _ _ _)

theorem cTreeWord_unfold (de : DefEnv) (hd : GCTreeDefs de) (F : Nat) (c : Ctx)
    (Se Ne Pe Ge : SExpr) :
    SExpr.evalF de (F + 1) c (SExpr.app "cTreeWord" [Se, Ne, Pe, Ge])
      = SExpr.evalF de F
          { c with vars := [("s", SExpr.evalF de F c Se), ("n", SExpr.evalF de F c Ne),
                            ("p", SExpr.evalF de F c Pe), ("g", SExpr.evalF de F c Ge)]
                            ++ c.vars } cTreeWordBody :=
  evalF_app_any de F c "cTreeWord" "cTreeWord" _ _ hd.cTreeWord

theorem cTreeWord_value (de : DefEnv) (hd : GCTreeDefs de) (s n pv gv F : Nat) (c : Ctx)
    (Se Ne Pe Ge : SExpr)
    (hS : SExpr.evalF de (F + 2 * n + 4) c Se = (s : ℂ))
    (hN : SExpr.evalF de (F + 2 * n + 4) c Ne = (n : ℂ))
    (hP : SExpr.evalF de (F + 2 * n + 4) c Pe = (pv : ℂ))
    (hG : SExpr.evalF de (F + 2 * n + 4) c Ge = (gv : ℂ)) :
    SExpr.evalF de (F + 2 * n + 5) c (SExpr.app "cTreeWord" [Se, Ne, Pe, Ge])
      = ((cTreeWordN s n pv gv : Nat) : ℂ) := by
  rw [show F + 2 * n + 5 = (F + 2 * n + 4) + 1 from by omega, cTreeWord_unfold de hd,
    hS, hN, hP, hG]
  set cc : Ctx := { c with vars := [("s", (s : ℂ)), ("n", (n : ℂ)), ("p", (pv : ℂ)),
                                    ("g", (gv : ℂ))] ++ c.vars } with hcc
  refine Eq.trans (valN_sum de (F + 2 * n + 4) cc "j" _ _ (n + 1)
    (fun j => boolN (cTreeBitB s n pv gv j) * 2 ^ j)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _)) (fun j hj => ?_))
      ?_
  · refine evalF_mul_nat _ _ _ _ _ _ _ ?_
      (valN_pow _ _ _ _ _ 2 j (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl))
    exact cTreeBit_value de hd s n pv gv j (by omega) F _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
      (valN_var _ _ _ _ _ rfl)
  · rw [cTreeWordN, bitWord_eq_foldl]

end FormalRV.Audit.CainXu2026.QclaTreeWords
