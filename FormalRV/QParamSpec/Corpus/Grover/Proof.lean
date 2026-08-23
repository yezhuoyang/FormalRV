import FormalRV.QParamSpec.Corpus.Shor.Proof

/-!
# `20_Grover.prog` MEETS THE CORPUS RAIL — the AND-chain's VALUE COLUMN

⚠⚠ **NOTHING BOUND THE DESIGN-CORPUS GROVER FILE BEFORE THIS.**  `GroverGadgets.lean` and
`QParamBinding.lean` bind `Exercise/programs/Grover.spec` and `programs/Grover.prog` — a DIFFERENT,
smaller file (3.4 kB vs 8.1 kB) with no `@ id()` maps and no `define` column.  So the eight blocks
`scripts/survey_basis_rows.py` counts for `20_Grover.prog` had no Lean binding at all, and the two
basis-reachable ones (`andChain`, `andChainRev`) could not even be STATED.  This file binds it.

★ What is proved here is the VALUE half of both rows: the `.prog`'s `andChainBit` recurrence and
its `Σ`-summed `andChainOut` word, as Nat functions with a `testBit` reading.  The CIRCUIT half
(the `CCX` fold, the lowering, the two rows) is next — and needs no new machinery: `elab_forRange`
already handles the NON-ZERO lower bound `for 1 ≤ j < n-2` by emitting cells at `lo + k` with trip
count `hi - lo`, so §10's `toBaseCom_unrollAsc` applies unchanged.

⚠ **THE FUEL IS `F + (k+2)`, NOT `F + (k+1)`.**  `xorN`'s zero branch is the literal `0`, so it
costs nothing; `andChainBit`'s zero branch is `bit(y,0) ⊕ bit(x,0)*bit(x,1)` and calls `bit` THREE
times.  One extra level, uniformly — and getting it wrong shows up only at `k = 0`.
-/

namespace FormalRV.QParamSpec.CorpusGrover

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.BQAlgo

prog_env grGadgets from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog"
qparmspec_defs grDefs from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog"
qparmspec_def grAndChainReq from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog" for "andChain"

theorem grAndChainReq_present :
    (grAndChainReq.assumes.isSome && grAndChainReq.ensures.isSome) = true := rfl

/-! ## the AND-chain BIT, as a Bool and as the file's number -/

def acBitB : Nat → Nat → Nat → Bool
  | 0,     x, y => xor (Nat.testBit y 0) (Nat.testBit x 0 && Nat.testBit x 1)
  | k + 1, x, y => xor (Nat.testBit y (k+1)) (Nat.testBit x (k+2) && acBitB k x y)

def acBitN (k x y : Nat) : Nat := if acBitB k x y then 1 else 0

theorem acBitN_rec (k x y : Nat) :
    acBitN (k+1) x y = Nat.xor (bitN y (k+1)) (bitN x (k+2) * acBitN k x y) := by
  unfold acBitN bitN
  show (if xor (Nat.testBit y (k+1)) (Nat.testBit x (k+2) && acBitB k x y) then 1 else 0) = _
  cases Nat.testBit y (k+1) <;> cases Nat.testBit x (k+2) <;> cases acBitB k x y <;> rfl

theorem acBitN_zero (x y : Nat) :
    acBitN 0 x y = Nat.xor (bitN y 0) (bitN x 0 * bitN x 1) := by
  unfold acBitN bitN
  show (if xor (Nat.testBit y 0) (Nat.testBit x 0 && Nat.testBit x 1) then 1 else 0) = _
  cases Nat.testBit y 0 <;> cases Nat.testBit x 0 <;> cases Nat.testBit x 1 <;> rfl

/-! ## the OUT word -/

def acOutN : Nat → Nat → Nat → Nat
  | 0,     _, _ => 0
  | m + 1, x, y => acOutN m x y + 2^m * acBitN m x y

theorem acOutN_fold (x y : Nat) : ∀ m,
    (List.range m).foldl (fun acc j => acc + 2^j * acBitN j x y) 0 = acOutN m x y := by
  intro m
  induction m with
  | zero => rfl
  | succ p ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

theorem acOutN_lt (x y : Nat) : ∀ m, acOutN m x y < 2^m := by
  intro m
  induction m with
  | zero => simp [acOutN]
  | succ p ih =>
      show acOutN p x y + 2^p * acBitN p x y < 2^(p+1)
      have h2 : acBitN p x y ≤ 1 := by unfold acBitN; split <;> omega
      have : 2^p * acBitN p x y ≤ 2^p := by
        calc 2^p * acBitN p x y ≤ 2^p * 1 := Nat.mul_le_mul_left _ h2
        _ = 2^p := by omega
      have := ih
      rw [pow_succ]
      omega

theorem testBit_acOutN (x y : Nat) : ∀ m j, j < m →
    Nat.testBit (acOutN m x y) j = acBitB j x y := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ p ih =>
      intro j hj
      have hlt : acOutN p x y < 2^p := acOutN_lt x y p
      show Nat.testBit (acOutN p x y + 2^p * acBitN p x y) j = _
      unfold acBitN
      by_cases hb : acBitB p x y
      · rw [if_pos hb, Nat.mul_one, Nat.add_comm]
        by_cases hjp : j = p
        · subst hjp
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hb]
          rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega : j < p), ih j (by omega)]
      · simp only [Bool.not_eq_true] at hb
        rw [if_neg (by simp [hb]), Nat.mul_zero, Nat.add_zero]
        by_cases hjp : j = p
        · subst hjp
          rw [Nat.testBit_lt_two_pow hlt, hb]
        · exact ih j (by omega)

/-! ## the VALUE CHAIN -/

theorem gr_bit_lookup : grDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem gr_bit_value (F : Nat) (c : Ctx) (A K : SExpr) (a k : Nat)
    (ha : SExpr.evalF grDefs F c A = (a : ℂ))
    (hk : SExpr.evalF grDefs F c K = (k : ℂ)) :
    SExpr.evalF grDefs (F+1) c (SExpr.app "bit" [A, K]) = ((bitN a k : Nat) : ℂ) :=
  bit_value_gen grDefs gr_bit_lookup F c A K a k ha hk

theorem gr_acBit_lookup : grDefs.find? (fun p => p.1 == "andChainBit")
    = some ("andChainBit",
        { params := ["k","x","y"],
          body :=
            SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0)
              (SExpr.xor (SExpr.app "bit" [.var "y", .lit 0])
                (SExpr.mul (SExpr.app "bit" [.var "x", .lit 0])
                  (SExpr.app "bit" [.var "x", .lit 1])))
              (SExpr.xor
                (SExpr.app "bit"
                  [.var "y", SExpr.add (SExpr.sub (.var "k") (.lit 1)) (.lit 1)])
                (SExpr.mul
                  (SExpr.app "bit"
                    [.var "x", SExpr.add (SExpr.sub (.var "k") (.lit 1)) (.lit 2)])
                  (SExpr.app "andChainBit"
                    [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"]))) }) := rfl

theorem gr_acBit_unfold (F : Nat) (c : Ctx) (K X Y : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.app "andChainBit" [K, X, Y])
      = SExpr.evalF grDefs F
          { c with vars := [("k", SExpr.evalF grDefs F c K),
                            ("x", SExpr.evalF grDefs F c X),
                            ("y", SExpr.evalF grDefs F c Y)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0)
            (SExpr.xor (SExpr.app "bit" [.var "y", .lit 0])
              (SExpr.mul (SExpr.app "bit" [.var "x", .lit 0])
                (SExpr.app "bit" [.var "x", .lit 1])))
            (SExpr.xor
              (SExpr.app "bit"
                [.var "y", SExpr.add (SExpr.sub (.var "k") (.lit 1)) (.lit 1)])
              (SExpr.mul
                (SExpr.app "bit"
                  [.var "x", SExpr.add (SExpr.sub (.var "k") (.lit 1)) (.lit 2)])
                (SExpr.app "andChainBit"
                  [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_acBit_lookup]
  rfl

set_option maxHeartbeats 1000000 in
theorem gr_acBit_value (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      (∀ f, SExpr.evalF grDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF grDefs f c Xe = (x : ℂ)) →
      (∀ f, SExpr.evalF grDefs f c Ye = (y : ℂ)) →
      SExpr.evalF grDefs (F + (k+2)) c (SExpr.app "andChainBit" [Ke, Xe, Ye])
        = ((acBitN k x y : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Xe Ye hK hX hY
      have hf : F + (0+2) = (F+1) + 1 := by omega
      rw [hf, gr_acBit_unfold (F+1) c Ke Xe Ye, hK (F+1), hX (F+1), hY (F+1)]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)), ("x", (x:ℂ)), ("y", (y:ℂ))]
                              ++ c.vars } with hc'
      have hvx : ∀ f, SExpr.evalF grDefs f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvy : ∀ f, SExpr.evalF grDefs f c' (SExpr.var "y") = ((y:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      refine valN_iteCmp_eq grDefs (F+1) c' _ _ _ _ 0 0 (acBitN 0 x y)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ (fun hne => absurd rfl hne)
      intro _
      rw [acBitN_zero]
      exact valN_xor _ _ _ _ _ (bitN y 0) (bitN x 0 * bitN x 1)
        (gr_bit_value F c' _ _ y 0 (hvy _) (valN_lit _ _ _ _))
        (valN_mul _ _ _ _ _ (bitN x 0) (bitN x 1)
          (gr_bit_value F c' _ _ x 0 (hvx _) (valN_lit _ _ _ _))
          (gr_bit_value F c' _ _ x 1 (hvx _) (valN_lit _ _ _ _)))
  | succ K ih =>
      intro F c Ke Xe Ye hK hX hY
      have hf : F + (K+1+2) = (F + (K+2)) + 1 := by omega
      rw [hf, gr_acBit_unfold (F + (K+2)) c Ke Xe Ye, hK (F+(K+2)), hX (F+(K+2)),
          hY (F+(K+2))]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("x", (x:ℂ)), ("y", (y:ℂ))]
                              ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF grDefs f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF grDefs f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvy : ∀ f, SExpr.evalF grDefs f c' (SExpr.var "y") = ((y:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF grDefs f c' (SExpr.sub (.var "k") (.lit 1))
          = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub grDefs f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hp1 : ∀ f, SExpr.evalF grDefs f c'
          (SExpr.add (SExpr.sub (.var "k") (.lit 1)) (.lit 1)) = ((K+1:Nat):ℂ) :=
        fun f => valN_add _ _ _ _ _ K 1 (hpred f) (valN_lit _ _ _ _)
      have hp2 : ∀ f, SExpr.evalF grDefs f c'
          (SExpr.add (SExpr.sub (.var "k") (.lit 1)) (.lit 2)) = ((K+2:Nat):ℂ) :=
        fun f => valN_add _ _ _ _ _ K 2 (hpred f) (valN_lit _ _ _ _)
      refine valN_iteCmp_eq grDefs (F+(K+2)) c' _ _ _ _ (K+1) 0 (acBitN (K+1) x y)
        (hvk _) (valN_lit _ _ _ _) (fun h => absurd h (by omega)) ?_
      intro _
      rw [acBitN_rec]
      have e : F + (K+2) = (F+K+1) + 1 := by omega
      exact valN_xor _ _ _ _ _ (bitN y (K+1)) (bitN x (K+2) * acBitN K x y)
        (by rw [e]; exact gr_bit_value (F+K+1) c' _ _ y (K+1) (hvy _) (hp1 _))
        (valN_mul _ _ _ _ _ (bitN x (K+2)) (acBitN K x y)
          (by rw [e]; exact gr_bit_value (F+K+1) c' _ _ x (K+2) (hvx _) (hp2 _))
          (ih F c' _ _ _ hpred hvx hvy))

theorem gr_acOut_lookup : grDefs.find? (fun p => p.1 == "andChainOut")
    = some ("andChainOut",
        { params := ["m","x","y"],
          body := SExpr.sum "j" (.var "m")
            (SExpr.mul (SExpr.pow (.lit 2) (.var "j"))
              (SExpr.app "andChainBit" [.var "j", .var "x", .var "y"])) }) := rfl

theorem gr_acOut_unfold (F : Nat) (c : Ctx) (M X Y : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.app "andChainOut" [M, X, Y])
      = SExpr.evalF grDefs F
          { c with vars := [("m", SExpr.evalF grDefs F c M),
                            ("x", SExpr.evalF grDefs F c X),
                            ("y", SExpr.evalF grDefs F c Y)] ++ c.vars }
          (SExpr.sum "j" (.var "m")
            (SExpr.mul (SExpr.pow (.lit 2) (.var "j"))
              (SExpr.app "andChainBit" [.var "j", .var "x", .var "y"]))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_acOut_lookup]
  rfl

/-- ★★★★★★ `andChainOut` AS A VALUE.  ⚠ The Σ body calls `andChainBit` at every `j < m`, and the
    DEEPEST of those needs `F + ((m-1)+1) = F + m`; `valN_sum` evaluates the body at the SAME fuel
    as the sum, so the whole thing sits at `F + m + 1` — one for the `andChainOut` unfold. -/
theorem gr_acOut_value (F : Nat) (c : Ctx) (M X Y : SExpr) (m x y : Nat)
    (hM : SExpr.evalF grDefs (F+m+1) c M = (m : ℂ))
    (hX : SExpr.evalF grDefs (F+m+1) c X = (x : ℂ))
    (hY : SExpr.evalF grDefs (F+m+1) c Y = (y : ℂ)) :
    SExpr.evalF grDefs (F + m + 2) c (SExpr.app "andChainOut" [M, X, Y])
      = ((acOutN m x y : Nat) : ℂ) := by
  rw [gr_acOut_unfold (F+m+1) c M X Y, hM, hX, hY]
  set c' : Ctx := { c with vars := [("m", (m:ℂ)), ("x", (x:ℂ)), ("y", (y:ℂ))] ++ c.vars }
    with hc'
  rw [valN_sum grDefs (F+m+1) c' "j" (.var "m") _ m (fun j => 2^j * acBitN j x y)
        (valN_var _ _ _ _ _ rfl) ?_, acOutN_fold]
  intro j hj
  refine valN_mul _ _ _ _ _ (2^j) (acBitN j x y)
    (valN_pow _ _ _ _ _ 2 j (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) ?_
  have e : F + m + 1 = (F + (m - 1 - j)) + (j+2) := by omega
  rw [e]
  exact gr_acBit_value x y j (F + (m - 1 - j)) _ _ _ _
    (fun f => valN_var _ _ _ _ _ rfl) (fun f => valN_var _ _ _ _ _ rfl)
    (fun f => valN_var _ _ _ _ _ rfl)



/-! ## ★★★★★★ **THE `andChain` ROW** — Grover's first, and the corpus's first NON-ZERO-LOWER-BOUND loop

```
gadget andChain[q: anc + n - 2](n, anc):
  CCX(0, 1, anc)
  for 1 ≤ j < n-2:
    CCX(j+1, anc+j-1, anc+j)
```

★ A leading cell, then a loop whose lower bound is **1, not 0** — and that needed no new machinery:
`elab_forRange` emits cells at `lo + k` with trip count `hi - lo`, so §10's `toBaseCom_unrollAsc`
applies unchanged and the trip count comes out `n-2-1`.
⚠ `n-2-1` is NOT definitionally `n-3` at a symbolic `n`; the lowering rewrites it once.

★ The state argument is POINTWISE and needs BOTH directions at each step: cell `k` reads
`anc+k` (the previous ancilla, by the induction hypothesis) and `k+2` (an INPUT wire, untouched
because every target is `≥ anc ≥ n`), and writes `anc+k+1` (fresh, untouched by earlier cells).
`acFold_off` supplies the two untouched halves.

⚠ **THE `1*j` TRAP, AGAIN.**  A contiguous band is `strideWires _ 1 _`, so a read is at `a + 1*j`.
Rewriting `i = 0 + 1*i` with a bare `rw` hits the `Nat.testBit jx i` on the RIGHT as well and the
goal stops being provable — `conv_lhs` is what confines it. -/

/-! ## the CCX cell -/

def ccxA (a b t : Nat) (f : BasisFn) : BasisFn := update f t (xor (f t) (f a && f b))

theorem ccxA_at (a b t : Nat) (f : BasisFn) :
    ccxA a b t f t = xor (f t) (f a && f b) := by
  unfold ccxA; rw [update_eq]

theorem ccxA_off (a b t : Nat) (f : BasisFn) (w : Nat) (h : w ≠ t) :
    ccxA a b t f w = f w := by
  unfold ccxA; rw [update_neq _ _ _ _ h]

noncomputable abbrev ccxCom (dim a b t : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.CCX a b t)

theorem ccxCom_basis (dim a b t : Nat) (ha : a < dim) (hb : b < dim) (ht : t < dim)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (f : BasisFn) :
    c_eval (ccxCom dim a b t) (pureOf dim f) = pureOf dim (ccxA a b t f) :=
  c_eval_ccx_basis dim a b t ha hb ht hab hat hbt f

theorem ccxLit_lower_G (genv : GadgetEnv) (dim a b t F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt genv [] (F+1) env
        (Circ.CCX (GExpr.lit a) (GExpr.lit b) (GExpr.lit t))).toBaseCom [] dim venv 0
      = some (ccxCom dim a b t) := by
  show some (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim
      (Gate.CCX (0+a) (0+b) (0+t)))) = _
  simp only [Nat.zero_add]
  rw [Gate.toUCom_CCX]

/-! ## the FOLD -/

def acFold (anc m : Nat) (g : BasisFn) : BasisFn :=
  (List.range m).foldl (fun h k => ccxA (k+2) (anc+k) (anc+k+1) h) g

theorem acFold_succ (anc m : Nat) (g : BasisFn) :
    acFold anc (m+1) g = ccxA (m+2) (anc+m) (anc+m+1) (acFold anc m g) := by
  unfold acFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem acFold_off (anc : Nat) (g : BasisFn) (w : Nat) :
    ∀ m, (∀ k, k < m → w ≠ anc+k+1) → acFold anc m g w = g w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ p ih =>
      intro hw
      rw [acFold_succ, ccxA_off _ _ _ _ w (hw p (by omega))]
      exact ih (fun k hk => hw k (by omega))

/-- ★★★★★★ the AND chain, POINTWISE: after the leading `CCX` and `m` cells, ancilla `anc+j`
    holds `andChainBit j`. -/
theorem acFold_at (n anc x y : Nat) (hn : 3 ≤ n) (hanc : n ≤ anc) (s : BasisFn)
    (hx : ∀ i, i < n → s i = Nat.testBit x i)
    (hy : ∀ j, j < n-2 → s (anc+j) = Nat.testBit y j) :
    ∀ m, m ≤ n-3 → ∀ j, j < m+1 →
      acFold anc m (ccxA 0 1 anc s) (anc+j) = acBitB j x y := by
  have hxk : ∀ i, i < n → ccxA 0 1 anc s i = Nat.testBit x i := by
    intro i hi
    rw [ccxA_off _ _ _ _ i (by omega)]
    exact hx i hi
  have hyk : ∀ j, 0 < j → j < n-2 → ccxA 0 1 anc s (anc+j) = Nat.testBit y j := by
    intro j hj0 hj
    rw [ccxA_off _ _ _ _ _ (by omega)]
    exact hy j hj
  have hzero : ccxA 0 1 anc s anc = acBitB 0 x y := by
    have e : anc = anc + 0 := by omega
    rw [show ccxA 0 1 anc s anc = xor (s anc) (s 0 && s 1) from ccxA_at 0 1 anc s,
        hx 0 (by omega), hx 1 (by omega), e, hy 0 (by omega)]
    rfl
  intro m
  induction m with
  | zero =>
      intro _ j hj
      have : j = 0 := by omega
      subst this
      rw [show acFold anc 0 (ccxA 0 1 anc s) = ccxA 0 1 anc s from rfl,
          show anc + 0 = anc from by omega]
      exact hzero
  | succ p ih =>
      intro hp j hj
      rw [acFold_succ]
      by_cases hjp : j = p + 1
      · subst hjp
        have hprev : acFold anc p (ccxA 0 1 anc s) (anc+p) = acBitB p x y :=
          ih (by omega) p (by omega)
        have hfresh : acFold anc p (ccxA 0 1 anc s) (anc+p+1) = Nat.testBit y (p+1) := by
          rw [acFold_off anc _ _ p (fun k hk => by omega),
              show anc+p+1 = anc+(p+1) from by omega]
          exact hyk (p+1) (by omega) (by omega)
        have hctl : acFold anc p (ccxA 0 1 anc s) (p+2) = Nat.testBit x (p+2) := by
          rw [acFold_off anc _ _ p (fun k hk => by omega)]
          exact hxk (p+2) (by omega)
        rw [show anc + (p+1) = anc + p + 1 from by omega, ccxA_at, hfresh, hctl, hprev]
        rfl
      · rw [ccxA_off _ _ _ _ _ (by omega)]
        exact ih (by omega) j (by omega)

theorem acFold_x (n anc x : Nat) (hanc : n ≤ anc) (s : BasisFn)
    (hx : ∀ i, i < n → s i = Nat.testBit x i) :
    ∀ m i, i < n → acFold anc m (ccxA 0 1 anc s) i = Nat.testBit x i := by
  intro m i hi
  rw [acFold_off anc _ _ m (fun k hk => by omega), ccxA_off _ _ _ _ i (by omega)]
  exact hx i hi


/-! ## the LOWERING -/

theorem andChain_lower_G (dim n anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+4) env
        (Circ.call "andChain" [GExpr.lit n, GExpr.lit anc] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (Com.useq (ccxCom dim 0 1 anc)
          ((List.range (n-3)).foldl
            (fun acc k => Com.useq acc (ccxCom dim (k+2) (anc+k) (anc+k+1))) Com.cskip)) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt grGadgets [] (F+2) env
            (Circ.CCX (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit anc)))
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+1) (("j", 1+k) :: env)
              (Circ.CCX (GExpr.lit ((1+k)+1)) (GExpr.lit ((anc+(1+k))-1))
                (GExpr.lit (anc+(1+k))))) (n-2-1))).toBaseCom [] dim venv 0 = _
  rw [show n - 2 - 1 = n - 3 from by omega]
  exact toBaseCom_seq [] venv 0 _ _ _ _ (ccxLit_lower_G grGadgets dim 0 1 anc (F+1) env venv)
    (toBaseCom_unrollAsc [] dim venv 0 _ _
      (fun k => by
        simpa [show (1+k)+1 = k+2 from by omega, show (anc+(1+k))-1 = anc+k from by omega,
               show anc+(1+k) = anc+k+1 from by omega] using
          ccxLit_lower_G grGadgets dim ((1+k)+1) ((anc+(1+k))-1) (anc+(1+k)) F _ venv)
      (n-3))

/-! ## the PINS -/

abbrev acXBand : Band := Band.range Space.q (.lit 0) (.var "n")
abbrev acYBand : Band :=
  Band.range Space.q (.var "anc") (SExpr.sub (SExpr.add (.var "anc") (.var "n")) (.lit 2))

abbrev acAssumesW : Writer :=
  (Writer.ketE (.var "x") acXBand).tensor (Writer.ketE (.var "y") acYBand)

abbrev acEnsuresW : Writer :=
  (Writer.ketE (.var "x") acXBand).tensor
    (Writer.ketE (SExpr.app "andChainOut"
      [SExpr.sub (.var "n") (.lit 2), .var "x", .var "y"]) acYBand)

theorem andChain_binders : grAndChainReq.binders
    = [("x", some (SExpr.pow (.lit 2) (.var "n"))),
       ("y", some (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.lit 2))))] := rfl

theorem andChain_assumes : grAndChainReq.assumes
    = some { ket := Ket.w acAssumesW } := rfl

theorem andChain_ensures : grAndChainReq.ensures
    = some { ket := Ket.w acEnsuresW } := rfl

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem andChain_correct (F : Nat) (c : Ctx) (dim n anc : Nat)
    (hnc : c.lookupVar "n" = (n : ℂ)) (hac : c.lookupVar "anc" = (anc : ℂ))
    (hn : 3 ≤ n) (hanc : n ≤ anc) (hdim : anc + n - 2 ≤ dim) :
    specTriple grAndChainReq grDefs (F + (n-2) + 2) c dim
      (Com.useq (ccxCom dim 0 1 anc)
        ((List.range (n-3)).foldl
          (fun acc k => Com.useq acc (ccxCom dim (k+2) (anc+k) (anc+k+1))) Com.cskip)) := by
  refine specTriple_of_basis_relabel grAndChainReq grDefs (F + (n-2) + 2) c dim _ _ _
    (fun c' => acFold anc (n-3)
        (ccxA 0 1 anc (basisOf grDefs (F + (n-2) + 2) c' acAssumesW (fun _ => false))))
    andChain_assumes andChain_ensures rfl rfl ?_
  rw [andChain_binders]
  intro jx hjx jy hjy
  set cc := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "y" ((jy : Nat) : ℂ) with hccx
  have hnv : ∀ g, SExpr.evalF grDefs g cc (SExpr.var "n") = (n : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hav : ∀ g, SExpr.evalF grDefs g cc (SExpr.var "anc") = (anc : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hxv : ∀ g, SExpr.evalF grDefs g cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hyv : ∀ g, SExpr.evalF grDefs g cc (SExpr.var "y") = ((jy : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hwX : Band.wires grDefs (F + (n-2) + 2) cc acXBand = strideWires 0 1 n :=
    wires_range2 grDefs _ cc _ _ 0 n (valN_lit _ _ _ _)
      (by rw [show 0 + n = n from by omega]; exact hnv _)
  have hwY : Band.wires grDefs (F + (n-2) + 2) cc acYBand = strideWires anc 1 (n-2) :=
    wires_range2 grDefs _ cc _ _ anc (n-2) (hav _)
      (by rw [show anc + (n-2) = anc + n - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+n) 2
            (valN_add _ _ _ _ _ anc n (hav _) (hnv _)) (valN_lit _ _ _ _) (by omega))
  have hs0 : basisOf grDefs (F + (n-2) + 2) cc acAssumesW (fun _ => false)
      = writeBits (strideWires anc 1 (n-2)) jy
          (writeBits (strideWires 0 1 n) jx (fun _ => false)) := by
    show writeBits (Band.wires grDefs (F + (n-2) + 2) cc acYBand)
          (toN (SExpr.evalF grDefs (F + (n-2) + 2) cc (SExpr.var "y")))
          (writeBits (Band.wires grDefs (F + (n-2) + 2) cc acXBand)
            (toN (SExpr.evalF grDefs (F + (n-2) + 2) cc (SExpr.var "x")))
            (fun _ => false)) = _
    rw [hwX, hwY, valN_toN (hxv _), valN_toN (hyv _)]
  have hrx : ∀ i, i < n →
      writeBits (strideWires anc 1 (n-2)) jy (writeBits (strideWires 0 1 n) jx (fun _ => false)) i
        = Nat.testBit jx i := by
    intro i hi
    rw [writeBits_stride_off anc 1 jy (n-2) _ i (fun p hp => by omega)]
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 jx (by omega) n _ i hi
  have hry : ∀ j, j < n-2 →
      writeBits (strideWires anc 1 (n-2)) jy (writeBits (strideWires 0 1 n) jx (fun _ => false))
        (anc+j) = Nat.testBit jy j := by
    intro j hj
    rw [show anc + j = anc + 1*j from by omega,
        writeBits_stride_at anc 1 jy (by omega) (n-2) _ j hj]
  have hV : toN (SExpr.evalF grDefs (F + (n-2) + 2) cc
      (SExpr.app "andChainOut" [SExpr.sub (.var "n") (.lit 2), .var "x", .var "y"]))
      = acOutN (n-2) jx jy :=
    valN_toN (gr_acOut_value F cc _ _ _ (n-2) jx jy
      (valN_sub _ _ _ _ _ n 2 (hnv _) (valN_lit _ _ _ _) (by omega)) (hxv _) (hyv _))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwX, hwY, hV, valN_toN (hxv _), List.mem_append,
               List.mem_map] at hp
    simp only [hs0]
    rcases hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show 0 + 1*q.2 = q.2 from by omega]
      exact acFold_x n anc jx hanc _ hrx (n-3) q.2 hlt
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem anc 1 (n-2) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show anc + 1*q.2 = anc + q.2 from by omega]
      rw [acFold_at n anc jx jy hn hanc _ hrx hry (n-3) (le_refl _) q.2 (by omega),
          testBit_acOutN jx jy (n-2) q.2 hlt]
  · simp only [hs0]
    refine c_eval_useq_basis _ _ (ccxA 0 1 anc) (acFold anc (n-3)) ?_ ?_ _
    · exact fun f => ccxCom_basis dim 0 1 anc (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) f
    · exact fun f => c_eval_loop_basis (dim := dim)
        (fun k => ccxCom dim (k+2) (anc+k) (anc+k+1))
        (fun k => ccxA (k+2) (anc+k) (anc+k+1)) (List.range (n-3))
        (fun k hk g => by
          have hkn := List.mem_range.mp hk
          exact ccxCom_basis dim (k+2) (anc+k) (anc+k+1) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) g) f

theorem andChain_meets_its_spec (F : Nat) (c : Ctx) (dim n anc : Nat)
    (hnc : c.lookupVar "n" = (n : ℂ)) (hac : c.lookupVar "anc" = (anc : ℂ))
    (hn : 3 ≤ n) (hanc : n ≤ anc) (hdim : anc + n - 2 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+4) env
            (Circ.call "andChain" [GExpr.lit n, GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grAndChainReq grDefs (F + (n-2) + 2) c dim Cm := by
  rw [andChain_lower_G] at hC
  cases hC
  exact andChain_correct F c dim n anc hnc hac hn hanc hdim

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering. -/
theorem andChain_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((3 : Nat) : ℂ)) :
    specTriple grAndChainReq grDefs (F + (3-2) + 2) c 4
      (Com.useq (ccxCom 4 0 1 3)
        ((List.range (3-3)).foldl
          (fun acc k => Com.useq acc (ccxCom 4 (k+2) (3+k) (3+k+1))) Com.cskip)) :=
  andChain_meets_its_spec F c 4 3 3 hnc hac (by omega) (by omega) (by omega) 0 [] [] _
    (andChain_lower_G 4 3 3 0 [] [])


/-! ## ★★★★★★ **THE `andChainRev` ROW** — the UNCOMPUTE, and Grover's basis column is CLOSED

```
gadget andChainRev[q: anc + n - 2](n, anc):
  for 1 ≤ j < n-2:
    CCX(n-1-j, anc+n-3-j, anc+n-2-j)
  CCX(0, 1, anc)
```

★ The same cells as `andChain`, in REVERSE, and its `assumes`/`ensures` are `andChain`'s writers
SWAPPED — so `acAssumesW` and `acEnsuresW` are both reused verbatim and only the value chain is
shared work.  Nothing about "reverse" needed a new concept: each `CCX` is its own inverse, and the
loop simply visits the ancillas top-down.

★ **THE INVARIANT CARRIES BOTH HALVES AT ONCE.**  After `m` reverse cells the TOP `m` ancillas hold
`y`'s bits and the rest still hold the chain's, so the statement is an `if m0 - m < j`, not two
separate lemmas — the step needs the PENDING half at `anc+(m0-1-m)` and the DONE half nowhere else.

⚠ **THE WHOLE ROW IS STATED AT `n = m0 + 3`, DELIBERATELY.**  The cell indices are
`n-1-j`, `anc+n-3-j`, `anc+n-2-j` with `j = 1+k`, and at a symbolic `n` with truncated subtraction
every `omega` side condition becomes a case analysis on whether `n ≥ 3`.  Substituting the
`requires` bound up front makes all of them linear.

⚠ `acRFold_x` NEEDS `m ≤ m0`.  Without it `anc + m0 - k` can truncate to `0` at a large `k` and
collide with an input wire — the "untouched" claim is then FALSE, not merely unprovable.  omega
found it.

⚠ `anc + 0` IS definitionally `anc` (`Nat.add` recurses on its SECOND argument), so the `j = 0`
branch needs no conversion — but `rw [show anc = anc + 0 …]` rewrites EVERY `anc`, including the
ones inside `acRFold anc` and `strideWires anc`, and the goal stops matching.  Normalise the
HYPOTHESIS with `Nat.add_zero` instead. -/

qparmspec_def grAndChainRevReq from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog" for "andChainRev"

theorem grAndChainRevReq_present :
    (grAndChainRevReq.assumes.isSome && grAndChainRevReq.ensures.isSome) = true := rfl

/-! ## the REVERSE fold -/

def acRFold (anc m0 m : Nat) (g : BasisFn) : BasisFn :=
  (List.range m).foldl (fun h k => ccxA (m0+1-k) (anc+m0-1-k) (anc+m0-k) h) g

theorem acRFold_succ (anc m0 m : Nat) (g : BasisFn) :
    acRFold anc m0 (m+1) g
      = ccxA (m0+1-m) (anc+m0-1-m) (anc+m0-m) (acRFold anc m0 m g) := by
  unfold acRFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem acRFold_off (anc m0 : Nat) (g : BasisFn) (w : Nat) :
    ∀ m, (∀ k, k < m → w ≠ anc+m0-k) → acRFold anc m0 m g w = g w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ p ih =>
      intro hw
      rw [acRFold_succ, ccxA_off _ _ _ _ w (hw p (by omega))]
      exact ih (fun k hk => hw k (by omega))

theorem acRFold_x (m0 anc x : Nat) (hanc : m0+3 ≤ anc) (s : BasisFn)
    (hx : ∀ i, i < m0+3 → s i = Nat.testBit x i) :
    ∀ m, m ≤ m0 → ∀ i, i < m0+3 → acRFold anc m0 m s i = Nat.testBit x i := by
  intro m hm i hi
  rw [acRFold_off anc m0 s i m (fun k hk => by omega)]
  exact hx i hi

/-- ★★★★★★ the AND chain, UNCOMPUTED.  After `m` reverse cells the TOP `m` ancillas hold `y`'s
    bits and the rest still hold the chain's; the invariant has to carry BOTH halves. -/
theorem acRFold_inv (m0 anc x y : Nat) (hanc : m0+3 ≤ anc) (s : BasisFn)
    (hx : ∀ i, i < m0+3 → s i = Nat.testBit x i)
    (hb : ∀ j, j ≤ m0 → s (anc+j) = acBitB j x y) :
    ∀ m, m ≤ m0 → ∀ j, j ≤ m0 →
      acRFold anc m0 m s (anc+j)
        = if m0 - m < j then Nat.testBit y j else acBitB j x y := by
  intro m
  induction m with
  | zero =>
      intro _ j hj
      rw [show acRFold anc m0 0 s = s from rfl, if_neg (by omega)]
      exact hb j hj
  | succ p ih =>
      intro hp j hj
      rw [acRFold_succ]
      by_cases hjt : j = m0 - p
      · subst hjt
        have hprev : acRFold anc m0 p s (anc + (m0-p)) = acBitB (m0-p) x y := by
          rw [ih (by omega) (m0-p) (by omega), if_neg (by omega)]
        have hdn : acRFold anc m0 p s (anc + (m0-1-p)) = acBitB (m0-1-p) x y := by
          rw [ih (by omega) (m0-1-p) (by omega), if_neg (by omega)]
        have hctl : acRFold anc m0 p s (m0+1-p) = Nat.testBit x (m0+1-p) :=
          acRFold_x m0 anc x hanc s hx p (by omega) (m0+1-p) (by omega)
        rw [show anc + (m0-p) = anc + m0 - p from by omega, ccxA_at,
            show anc + m0 - p = anc + (m0-p) from by omega, hprev,
            show anc + m0 - 1 - p = anc + (m0-1-p) from by omega, hdn, hctl,
            if_pos (by omega)]
        have hrec : acBitB (m0-p) x y
            = xor (Nat.testBit y (m0-p))
                (Nat.testBit x (m0+1-p) && acBitB (m0-1-p) x y) := by
          obtain ⟨q, hq⟩ : ∃ q, m0 - p = q + 1 := ⟨m0 - p - 1, by omega⟩
          rw [hq]
          show xor (Nat.testBit y (q+1)) (Nat.testBit x (q+2) && acBitB q x y) = _
          rw [show m0 + 1 - p = q + 2 from by omega, show m0 - 1 - p = q from by omega]
        rw [hrec]
        cases Nat.testBit y (m0-p) <;>
          cases (Nat.testBit x (m0+1-p) && acBitB (m0-1-p) x y) <;> rfl
      · rw [ccxA_off _ _ _ _ _ (by omega), ih (by omega) j hj]
        by_cases hgt : m0 - p < j
        · rw [if_pos hgt, if_pos (by omega)]
        · rw [if_neg hgt, if_neg (by omega)]


/-! ## the LOWERING -/

theorem andChainRev_lower_G (dim m0 anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+4) env
        (Circ.call "andChainRev" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (Com.useq
          ((List.range m0).foldl
            (fun acc k => Com.useq acc (ccxCom dim (m0+1-k) (anc+m0-1-k) (anc+m0-k)))
            Com.cskip)
          (ccxCom dim 0 1 anc)) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+1) (("j", 1+k) :: env)
              (Circ.CCX (GExpr.lit ((m0+3-1)-(1+k)))
                (GExpr.lit (((anc+(m0+3))-3)-(1+k)))
                (GExpr.lit (((anc+(m0+3))-2)-(1+k))))) ((m0+3-2) - 1))
          (FormalRV.QParam.elabAt grGadgets [] (F+2) env
            (Circ.CCX (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit anc)))).toBaseCom
            [] dim venv 0 = _
  rw [show m0+3-2-1 = m0 from by omega]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (toBaseCom_unrollAsc [] dim venv 0 _ _
      (fun k => by
        rw [show m0+1-k = (m0+3-1)-(1+k) from by omega,
            show anc+m0-1-k = ((anc+(m0+3))-3)-(1+k) from by omega,
            show anc+m0-k = ((anc+(m0+3))-2)-(1+k) from by omega]
        exact ccxLit_lower_G grGadgets dim ((m0+3-1)-(1+k)) (((anc+(m0+3))-3)-(1+k))
            (((anc+(m0+3))-2)-(1+k)) F _ venv) m0)
    (ccxLit_lower_G grGadgets dim 0 1 anc (F+1) env venv)

/-! ## the PINS -/

theorem andChainRev_binders : grAndChainRevReq.binders
    = [("x", some (SExpr.pow (.lit 2) (.var "n"))),
       ("y", some (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.lit 2))))] := rfl

theorem andChainRev_assumes : grAndChainRevReq.assumes
    = some { ket := Ket.w acEnsuresW } := rfl

theorem andChainRev_ensures : grAndChainRevReq.ensures
    = some { ket := Ket.w acAssumesW } := rfl

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem andChainRev_correct (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = (anc : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) - 2 ≤ dim) :
    specTriple grAndChainRevReq grDefs (F + (m0+1) + 2) c dim
      (Com.useq
        ((List.range m0).foldl
          (fun acc k => Com.useq acc (ccxCom dim (m0+1-k) (anc+m0-1-k) (anc+m0-k)))
          Com.cskip)
        (ccxCom dim 0 1 anc)) := by
  refine specTriple_of_basis_relabel grAndChainRevReq grDefs (F + (m0+1) + 2) c dim _ _ _
    (fun c' => ccxA 0 1 anc
        (acRFold anc m0 m0 (basisOf grDefs (F + (m0+1) + 2) c' acEnsuresW (fun _ => false))))
    andChainRev_assumes andChainRev_ensures rfl rfl ?_
  rw [andChainRev_binders]
  intro jx hjx jy hjy
  set cc := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "y" ((jy : Nat) : ℂ) with hccx
  have hnv : ∀ g, SExpr.evalF grDefs g cc (SExpr.var "n") = ((m0+3 : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hav : ∀ g, SExpr.evalF grDefs g cc (SExpr.var "anc") = (anc : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hxv : ∀ g, SExpr.evalF grDefs g cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hyv : ∀ g, SExpr.evalF grDefs g cc (SExpr.var "y") = ((jy : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hwX : Band.wires grDefs (F + (m0+1) + 2) cc acXBand = strideWires 0 1 (m0+3) :=
    wires_range2 grDefs _ cc _ _ 0 (m0+3) (valN_lit _ _ _ _)
      (by rw [show 0 + (m0+3) = m0+3 from by omega]; exact hnv _)
  have hwY : Band.wires grDefs (F + (m0+1) + 2) cc acYBand = strideWires anc 1 (m0+1) :=
    wires_range2 grDefs _ cc _ _ anc (m0+1) (hav _)
      (by rw [show anc + (m0+1) = anc + (m0+3) - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+(m0+3)) 2
            (valN_add _ _ _ _ _ anc (m0+3) (hav _) (hnv _)) (valN_lit _ _ _ _) (by omega))
  have hV : toN (SExpr.evalF grDefs (F + (m0+1) + 2) cc
      (SExpr.app "andChainOut" [SExpr.sub (.var "n") (.lit 2), .var "x", .var "y"]))
      = acOutN (m0+1) jx jy :=
    valN_toN (gr_acOut_value F cc _ _ _ (m0+1) jx jy
      (by have e : (m0+3) - 2 = m0+1 := by omega
          rw [← e]
          exact valN_sub _ _ _ _ _ (m0+3) 2 (hnv _) (valN_lit _ _ _ _) (by omega))
      (hxv _) (hyv _))
  have hs0 : basisOf grDefs (F + (m0+1) + 2) cc acEnsuresW (fun _ => false)
      = writeBits (strideWires anc 1 (m0+1)) (acOutN (m0+1) jx jy)
          (writeBits (strideWires 0 1 (m0+3)) jx (fun _ => false)) := by
    show writeBits (Band.wires grDefs (F + (m0+1) + 2) cc acYBand)
          (toN (SExpr.evalF grDefs (F + (m0+1) + 2) cc
            (SExpr.app "andChainOut" [SExpr.sub (.var "n") (.lit 2), .var "x", .var "y"])))
          (writeBits (Band.wires grDefs (F + (m0+1) + 2) cc acXBand)
            (toN (SExpr.evalF grDefs (F + (m0+1) + 2) cc (SExpr.var "x")))
            (fun _ => false)) = _
    rw [hwX, hwY, valN_toN (hxv _), hV]
  have hrx : ∀ i, i < m0+3 →
      writeBits (strideWires anc 1 (m0+1)) (acOutN (m0+1) jx jy)
        (writeBits (strideWires 0 1 (m0+3)) jx (fun _ => false)) i = Nat.testBit jx i := by
    intro i hi
    rw [writeBits_stride_off anc 1 _ (m0+1) _ i (fun p hp => by omega)]
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 jx (by omega) (m0+3) _ i hi
  have hrb : ∀ j, j ≤ m0 →
      writeBits (strideWires anc 1 (m0+1)) (acOutN (m0+1) jx jy)
        (writeBits (strideWires 0 1 (m0+3)) jx (fun _ => false)) (anc+j)
        = acBitB j jx jy := by
    intro j hj
    rw [show anc + j = anc + 1*j from by omega,
        writeBits_stride_at anc 1 _ (by omega) (m0+1) _ j (by omega),
        testBit_acOutN jx jy (m0+1) j (by omega)]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwX, hwY, valN_toN (hxv _), valN_toN (hyv _),
               List.mem_append, List.mem_map] at hp
    simp only [hs0]
    rcases hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 1 (m0+3) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show 0 + 1*q.2 = q.2 from by omega]
      rw [ccxA_off _ _ _ _ _ (by omega)]
      exact acRFold_x m0 anc jx hanc _ hrx m0 (le_refl _) q.2 hlt
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem anc 1 (m0+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show anc + 1*q.2 = anc + q.2 from by omega]
      by_cases hz : q.2 = 0
      · rw [hz]
        show ccxA 0 1 anc (acRFold anc m0 m0 _) anc = Nat.testBit jy 0
        rw [ccxA_at]
        have h0 := acRFold_inv m0 anc jx jy hanc _ hrx hrb m0 (le_refl _) 0 (by omega)
        rw [if_neg (by omega)] at h0
        simp only [Nat.add_zero] at h0
        rw [h0, acRFold_x m0 anc jx hanc _ hrx m0 (le_refl _) 0 (by omega),
            acRFold_x m0 anc jx hanc _ hrx m0 (le_refl _) 1 (by omega)]
        show xor (xor (Nat.testBit jy 0) (Nat.testBit jx 0 && Nat.testBit jx 1))
              (Nat.testBit jx 0 && Nat.testBit jx 1) = _
        cases Nat.testBit jy 0 <;> cases (Nat.testBit jx 0 && Nat.testBit jx 1) <;> rfl
      · rw [ccxA_off _ _ _ _ _ (by omega),
            acRFold_inv m0 anc jx jy hanc _ hrx hrb m0 (le_refl _) q.2 (by omega),
            if_pos (by omega)]
  · simp only [hs0]
    refine c_eval_useq_basis _ _ (acRFold anc m0 m0) (ccxA 0 1 anc) ?_ ?_ _
    · exact fun f => c_eval_loop_basis (dim := dim)
        (fun k => ccxCom dim (m0+1-k) (anc+m0-1-k) (anc+m0-k))
        (fun k => ccxA (m0+1-k) (anc+m0-1-k) (anc+m0-k)) (List.range m0)
        (fun k hk g => by
          have hkn := List.mem_range.mp hk
          exact ccxCom_basis dim (m0+1-k) (anc+m0-1-k) (anc+m0-k) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) g) f
    · exact fun f => ccxCom_basis dim 0 1 anc (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) f

theorem andChainRev_meets_its_spec (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = (anc : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) - 2 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+4) env
            (Circ.call "andChainRev" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grAndChainRevReq grDefs (F + (m0+1) + 2) c dim Cm := by
  rw [andChainRev_lower_G] at hC
  cases hC
  exact andChainRev_correct F c dim m0 anc hnc hac hanc hdim

theorem andChainRev_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((3 : Nat) : ℂ)) :
    specTriple grAndChainRevReq grDefs (F + (0+1) + 2) c 4
      (Com.useq
        ((List.range 0).foldl
          (fun acc k => Com.useq acc (ccxCom 4 (0+1-k) (3+0-1-k) (3+0-k))) Com.cskip)
        (ccxCom 4 0 1 3)) :=
  andChainRev_meets_its_spec F c 4 0 3 hnc hac (by omega) (by omega) 0 [] [] _
    (andChainRev_lower_G 4 0 3 0 [] [])

end FormalRV.QParamSpec.CorpusGrover
