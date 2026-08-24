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


/-!
# ★★★★★★ THE `mcz` ROW OF `20_Grover.prog`, BOTH ARMS

`mcz` is the corpus's first Σ-with-amplitudes row: its `assumes` is
`Σ x < 2^n . α(x) * (|x⟩_q[0,n) ⊗ |0⟩_q[anc, anc+n-2))` and its `ensures` is the same with
`grvMcz(n, α)(x) = α(x) - 2·δ(x, 2ⁿ-1)·α(2ⁿ-1)`.  So it is NOT a basis row and
`specTriple_of_basis_relabel` cannot state it; it lands in `specTriple`'s state-EQUALITY arm and
is discharged by Rail §14 `specTriple_of_conjugation`.

★ THE DRIVER'S ARBITRARY `M` IS WHAT MAKES THIS WORK.  The corpus's `andChain` lowers to a
LEFT-nested `List.range.foldl` and its `andChainRev` to another one, so the composite has no
`comUnitary` normal form to match against a hand-built right-nested chain.  `ConjBy` (§M2) builds
`M` compositionally out of the lowering's own shape, and `PermAct` (§M3) reads its basis action off
the same shape — nothing is ever re-associated.

★ §M10b is the physics, in one line: on a clean-ancilla input word the whole gadget is the SIGN
`(-1)^[x = 2ⁿ-1]`.  §M11/§M12 are bookkeeping over the Σ.

⚠ BOTH ARMS OF THE GADGET'S COMPILE-TIME `if n - 2 ≠ 0` ARE PROVED: `mcz_correct` at `n = m0+3`
(the AND-chain arm) and `mcz_correct_n2` at `n = 2` (the bare `CZ(0,1)`).  Together they cover the
whole parsed `requires 2 ≤ n ∧ n ≤ anc ∧ anc + n ≤ dim`.

⚠ `ConjBy`/`PermAct`/`conjBy_*`/`permAct_*` (§M2–§M3) are RAIL material, not `mcz` material — they
belong in `Corpus/Rail.lean` beside §13 once a second row wants them.
-/

qparmspec_def grMczReq from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog" for "mcz"

theorem grMczReq_present :
    (grMczReq.assumes.isSome && grMczReq.ensures.isSome) = true := rfl

/-! ## §M0 the CZ cell -/

noncomputable abbrev czCom (dim a b : Nat) : BaseCom dim :=
  Com.embedU (FormalRV.SQIRPort.controlled_Rz a b (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))

noncomputable abbrev mczChainCom (dim m0 anc : Nat) : BaseCom dim :=
  Com.useq (ccxCom dim 0 1 anc)
    ((List.range m0).foldl
      (fun acc k => Com.useq acc (ccxCom dim (k+2) (anc+k) (anc+k+1))) Com.cskip)

noncomputable abbrev mczRevCom (dim m0 anc : Nat) : BaseCom dim :=
  Com.useq
    ((List.range m0).foldl
      (fun acc k => Com.useq acc (ccxCom dim (m0+1-k) (anc+m0-1-k) (anc+m0-k))) Com.cskip)
    (ccxCom dim 0 1 anc)

/-! ## §M1 the LOWERING -/

theorem mcz_lower_G (dim m0 anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+8) env
        (Circ.call "mcz" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (mczChainCom dim m0 anc)
          (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt grGadgets [] (F+5) env
            (Circ.call "andChain" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM))
          (Circ.seq
            (Circ.ctrl (GExpr.lit (anc+m0)) (Circ.Rz (GExpr.lit (m0+2)) (GExpr.lit 0)))
            (FormalRV.QParam.elabAt grGadgets [] (F+4) env
              (Circ.call "andChainRev" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)))).toBaseCom
        [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ ?_ ?_
  · exact andChain_lower_G dim (m0+3) anc (F+1) env venv
  · refine toBaseCom_seq [] venv 0 _ _ _ _ ?_ ?_
    · show some (Com.embedU (FormalRV.SQIRPort.controlled_Rz (0+(anc+m0)) (0+(m0+2))
            (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))) = _
      simp only [Nat.zero_add]
    · exact andChainRev_lower_G dim m0 anc F env venv

/-! ## §M2 CONJUGATION — a measurement-free `BaseCom` is a matrix -/

/-- `C`'s channel is conjugation by `M`.

    ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
def ConjBy {dim : Nat} (C : BaseCom dim)
    (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) : Prop :=
  ∀ ρ : DensityMat dim, c_eval C ρ = M * ρ * Matrix.conjTranspose M

/-- ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem conjBy_embedU {dim : Nat} (u : BaseUCom dim) : ConjBy (Com.embedU u) (uc_eval u) :=
  fun ρ => c_eval_embedU u ρ

/-- ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem conjBy_cskip {dim : Nat} : ConjBy (Com.cskip : BaseCom dim) 1 := by
  intro ρ
  show ρ = _
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem conjBy_useq {dim : Nat} {A B : BaseCom dim}
    {MA MB : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ}
    (hA : ConjBy A MA) (hB : ConjBy B MB) : ConjBy (Com.useq A B) (MB * MA) := by
  intro ρ
  rw [c_eval_useq, hA, hB, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem conjBy_foldl {dim : Nat} (cell : Nat → BaseCom dim)
    (mc : Nat → Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hcell : ∀ k, ConjBy (cell k) (mc k)) :
    ∀ (l : List Nat) (C0 : BaseCom dim) (M0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ),
      ConjBy C0 M0 →
      ConjBy (l.foldl (fun acc k => Com.useq acc (cell k)) C0)
             (l.foldl (fun m k => mc k * m) M0) := by
  intro l
  induction l with
  | nil => intro _ _ h; exact h
  | cons a t ih => intro C0 M0 h; exact ih _ _ (conjBy_useq h (hcell a))

/-! ## §M3 the BASIS ACTION of a matrix -/

/-- `M` sends every basis vector to a basis vector.

    ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
def PermAct {dim : Nat} (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (π : BasisFn → BasisFn) : Prop :=
  ∀ g : BasisFn, M * f_to_vec dim g = f_to_vec dim (π g)

/-- ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem permAct_one {dim : Nat} : PermAct (1 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) id := by
  intro g; rw [Matrix.one_mul]; rfl

/-- ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem permAct_comp {dim : Nat} {MA MB : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ}
    {πA πB : BasisFn → BasisFn} (hA : PermAct MA πA) (hB : PermAct MB πB) :
    PermAct (MB * MA) (fun g => πB (πA g)) := by
  intro g
  rw [Matrix.mul_assoc, hA, hB]

/-- ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem permAct_ccx {dim : Nat} (a b t : Nat) (ha : a < dim) (hb : b < dim) (ht : t < dim)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    PermAct (uc_eval (BaseUCom.CCX a b t : BaseUCom dim)) (ccxA a b t) := by
  intro g
  have h := gate_ccx_acts_on_basis dim a b t ha hb ht hab hat hbt g
  rw [Gate.toUCom_CCX] at h
  rw [h]
  rfl

/-- ⚠ RAIL MATERIAL — this belongs beside `Corpus/Rail.lean` §13, not here: it is about
    conjugation/basis-action in general, not about `mcz`.  Move it there the moment a SECOND row
    wants it, so a third copy is never written. -/
theorem permAct_foldl {dim : Nat} (mc : Nat → Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (act : Nat → BasisFn → BasisFn) :
    ∀ (l : List Nat), (∀ k, k ∈ l → PermAct (mc k) (act k)) →
      ∀ (M0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (π0 : BasisFn → BasisFn),
        PermAct M0 π0 →
        PermAct (l.foldl (fun m k => mc k * m) M0)
                (fun g => l.foldl (fun h k => act k h) (π0 g)) := by
  intro l
  induction l with
  | nil => intro _ _ _ h; exact h
  | cons a t ih =>
      intro hcell M0 π0 h
      exact ih (fun k hk => hcell k (List.mem_cons_of_mem _ hk)) _ _
        (permAct_comp h (hcell a (List.mem_cons_self ..)))

/-! ## §M4 the CZ cell is a SIGN -/

theorem czU_act {dim : Nat} (a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (g : BasisFn) :
    uc_eval (FormalRV.SQIRPort.controlled_Rz a b (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
        : BaseUCom dim) * f_to_vec dim g
      = (if g a = true ∧ g b = true then (-1 : ℂ) else 1) • f_to_vec dim g := by
  rw [FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim a b ha hb hab _ g]
  have hang : ((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I
      = -((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  have hexp : Complex.exp (((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I)
      = (-1 : ℂ) := by
    rw [hang, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp]

/-! ## §M5 `ccxA` IS AN INVOLUTION, and the chain UNCOMPUTES -/

theorem ccxA_involutive (a b t : Nat) (hat : a ≠ t) (hbt : b ≠ t) (f : BasisFn) :
    ccxA a b t (ccxA a b t f) = f := by
  funext w
  by_cases hw : w = t
  · subst hw
    rw [ccxA_at, ccxA_at, ccxA_off a b w f a hat, ccxA_off a b w f b hbt,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [ccxA_off _ _ _ _ w hw, ccxA_off _ _ _ _ w hw]

theorem acRFold_acFold (anc m0 : Nat) (hanc : m0 + 3 ≤ anc) (g : BasisFn) :
    ∀ j, j ≤ m0 → acRFold anc m0 j (acFold anc m0 g) = acFold anc (m0 - j) g := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ p ih =>
      intro hp
      rw [acRFold_succ, ih (by omega)]
      rw [show m0 - p = (m0 - p - 1) + 1 from by omega, acFold_succ]
      rw [show m0 + 1 - p = (m0 - p - 1) + 2 from by omega,
          show anc + m0 - 1 - p = anc + (m0 - p - 1) from by omega,
          show anc + m0 - p = anc + (m0 - p - 1) + 1 from by omega]
      rw [ccxA_involutive _ _ _ (by omega) (by omega)]
      exact congrArg (fun q => acFold anc q g) (by omega)

theorem mcz_perm_id (anc m0 : Nat) (hanc : m0 + 3 ≤ anc) (g : BasisFn) :
    ccxA 0 1 anc (acRFold anc m0 m0 (acFold anc m0 (ccxA 0 1 anc g))) = g := by
  rw [acRFold_acFold anc m0 hanc (ccxA 0 1 anc g) m0 (le_refl _), Nat.sub_self]
  show ccxA 0 1 anc (ccxA 0 1 anc g) = g
  exact ccxA_involutive 0 1 anc (by omega) (by omega) g

/-! ## §M6 the WHOLE `mcz` MATRIX -/

noncomputable def mczMat (dim m0 anc : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  ((uc_eval (BaseUCom.CCX 0 1 anc : BaseUCom dim)
      * (List.range m0).foldl
          (fun m k => uc_eval (BaseUCom.CCX (m0+1-k) (anc+m0-1-k) (anc+m0-k) : BaseUCom dim) * m) 1)
    * uc_eval (FormalRV.SQIRPort.controlled_Rz (anc+m0) (m0+2)
        (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom dim))
  * ((List.range m0).foldl
      (fun m k => uc_eval (BaseUCom.CCX (k+2) (anc+k) (anc+k+1) : BaseUCom dim) * m) 1
     * uc_eval (BaseUCom.CCX 0 1 anc : BaseUCom dim))

theorem mcz_conj (dim m0 anc : Nat) :
    ConjBy (Com.useq (mczChainCom dim m0 anc)
        (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc)))
      (mczMat dim m0 anc) :=
  conjBy_useq
    (conjBy_useq (conjBy_embedU _)
      (conjBy_foldl _ _ (fun _ => conjBy_embedU _) _ _ _ conjBy_cskip))
    (conjBy_useq (conjBy_embedU _)
      (conjBy_useq
        (conjBy_foldl _ _ (fun _ => conjBy_embedU _) _ _ _ conjBy_cskip)
        (conjBy_embedU _)))

theorem mcz_mat_act (dim m0 anc : Nat) (hanc : m0 + 3 ≤ anc) (hdim : anc + m0 < dim)
    (g : BasisFn) :
    mczMat dim m0 anc * f_to_vec dim g
      = (if acFold anc m0 (ccxA 0 1 anc g) (anc+m0) = true
             ∧ acFold anc m0 (ccxA 0 1 anc g) (m0+2) = true then (-1 : ℂ) else 1)
        • f_to_vec dim g := by
  have hchain : PermAct
      ((List.range m0).foldl
        (fun m k => uc_eval (BaseUCom.CCX (k+2) (anc+k) (anc+k+1) : BaseUCom dim) * m) 1
       * uc_eval (BaseUCom.CCX 0 1 anc : BaseUCom dim))
      (fun g => acFold anc m0 (ccxA 0 1 anc g)) :=
    permAct_comp (permAct_ccx 0 1 anc (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
      (permAct_foldl _ _ (List.range m0)
        (fun k hk => by
          have := List.mem_range.mp hk
          exact permAct_ccx (k+2) (anc+k) (anc+k+1) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)) 1 id permAct_one)
  have hrev : PermAct
      (uc_eval (BaseUCom.CCX 0 1 anc : BaseUCom dim)
        * (List.range m0).foldl
            (fun m k => uc_eval (BaseUCom.CCX (m0+1-k) (anc+m0-1-k) (anc+m0-k) : BaseUCom dim) * m)
            1)
      (fun g => ccxA 0 1 anc (acRFold anc m0 m0 g)) :=
    permAct_comp
      (permAct_foldl _ _ (List.range m0)
        (fun k hk => by
          have := List.mem_range.mp hk
          exact permAct_ccx (m0+1-k) (anc+m0-1-k) (anc+m0-k) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)) 1 id permAct_one)
      (permAct_ccx 0 1 anc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  show ((_ * _) * _) * f_to_vec dim g = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hchain g, czU_act (anc+m0) (m0+2)
        (by omega) (by omega) (by omega), Matrix.mul_smul, hrev _]
  simp only []
  rw [mcz_perm_id anc m0 hanc g]

/-! ## §M7 the AND-chain at `y = 0` IS the conjunction of the low bits -/

theorem acBitB_zero_iff (x : Nat) :
    ∀ k, acBitB k x 0 = true ↔ ∀ i, i ≤ k + 1 → Nat.testBit x i = true := by
  intro k
  induction k with
  | zero =>
      show (xor (Nat.testBit 0 0) (Nat.testBit x 0 && Nat.testBit x 1)) = true ↔ _
      rw [Nat.zero_testBit, Bool.false_xor, Bool.and_eq_true]
      constructor
      · rintro ⟨h0, h1⟩ i hi
        interval_cases i
        · exact h0
        · exact h1
      · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  | succ p ih =>
      show (xor (Nat.testBit 0 (p+1)) (Nat.testBit x (p+2) && acBitB p x 0)) = true ↔ _
      rw [Nat.zero_testBit, Bool.false_xor, Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases hip : i ≤ p + 1
        · exact (ih.mp h2) i hip
        · rw [show i = p + 2 from by omega]; exact h1
      · intro h
        exact ⟨h (p+2) (by omega), ih.mpr (fun i hi => h i (by omega))⟩

theorem allLowBits_eq (n x : Nat) (hx : x < 2^n)
    (h : ∀ i, i < n → Nat.testBit x i = true) : x = 2^n - 1 := by
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · rw [h i hi]; simp [hi]
  · have hle : (2:Nat)^n ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle)]; simp [hi]

theorem lowBits_of_eq (n i : Nat) (hi : i < n) : Nat.testBit (2^n - 1) i = true := by
  rw [Nat.testBit_two_pow_sub_one]; simp [hi]

/-- the `mcz` SIGN, AS A NUMBER: the chain's top ancilla AND the top input wire is
    `x = 2^n - 1`, and nothing else. -/
theorem mcz_sign_iff (m0 j : Nat) (hj : j < 2^(m0+3)) :
    (acBitB m0 j 0 = true ∧ Nat.testBit j (m0+2) = true) ↔ j = 2^(m0+3) - 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine allLowBits_eq (m0+3) j hj (fun i hi => ?_)
    by_cases hip : i ≤ m0 + 1
    · exact (acBitB_zero_iff j m0).mp h1 i hip
    · rw [show i = m0 + 2 from by omega]; exact h2
  · intro h
    subst h
    exact ⟨(acBitB_zero_iff _ m0).mpr (fun i hi => lowBits_of_eq (m0+3) i (by omega)),
           lowBits_of_eq (m0+3) (m0+2) (by omega)⟩

/-! ## §M8 `grvMcz`, AS A VALUE -/

theorem gr_evalF_amp (F : Nat) (c : Ctx) (nm : String) (i : SExpr) :
    SExpr.evalF grDefs F c (SExpr.amp nm i)
      = c.lookupAmp nm (toN (SExpr.evalF grDefs F c i)) := by
  simp only [SExpr.evalF]

theorem gr_grvDelta_lookup : grDefs.find? (fun p => p.1 == "grvDelta")
    = some ("grvDelta",
        { params := ["x","y"], second := [],
          body := SExpr.iteCmp CmpOp.eq (.var "x") (.var "y") (.lit 1) (.lit 0) }) := rfl

theorem gr_grvMark_lookup : grDefs.find? (fun p => p.1 == "grvMark")
    = some ("grvMark",
        { params := ["s","α"], second := ["x"],
          body := SExpr.sub (SExpr.amp "α" (.var "x"))
            (SExpr.mul (SExpr.mul (.lit 2) (SExpr.app "grvDelta" [.var "x", .var "s"]))
              (SExpr.amp "α" (.var "s"))) }) := rfl

theorem gr_grvMcz_lookup : grDefs.find? (fun p => p.1 == "grvMcz")
    = some ("grvMcz",
        { params := ["n","α"], second := ["x"],
          body := SExpr.appFun "grvMark"
            [SExpr.sub (SExpr.pow (.lit 2) (.var "n")) (.lit 1), .var "α"] (.var "x") }) := rfl

theorem gr_grvDelta_unfold (F : Nat) (c : Ctx) (X Y : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.app "grvDelta" [X, Y])
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("y", SExpr.evalF grDefs F c Y)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "x") (.var "y") (.lit 1) (.lit 0)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvDelta_lookup]
  rfl

theorem gr_grvMark_unfold (F : Nat) (c : Ctx) (S A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "grvMark" [S, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("s", SExpr.evalF grDefs F c S),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          (SExpr.sub (SExpr.amp "α" (.var "x"))
            (SExpr.mul (SExpr.mul (.lit 2) (SExpr.app "grvDelta" [.var "x", .var "s"]))
              (SExpr.amp "α" (.var "s")))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvMark_lookup]
  rfl

theorem gr_grvMcz_unfold (F : Nat) (c : Ctx) (N A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "grvMcz" [N, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("n", SExpr.evalF grDefs F c N),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          (SExpr.appFun "grvMark"
            [SExpr.sub (SExpr.pow (.lit 2) (.var "n")) (.lit 1), .var "α"] (.var "x")) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvMcz_lookup]
  rfl

set_option maxHeartbeats 1000000 in
theorem gr_grvMcz_value (F : Nat) (c : Ctx) (n j : Nat)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+3) c
        (SExpr.appFun "grvMcz" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
      = c.lookupAmp "α" j
        - 2 * ((if j = 2^n - 1 then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" (2^n - 1) := by
  have hf3 : F + 3 = ((F + 1) + 1) + 1 := by omega
  rw [hf3, gr_grvMcz_unfold ((F+1)+1) c (SExpr.var "n") (SExpr.var "α") (SExpr.var "x"),
      valN_var grDefs ((F+1)+1) c "x" j hx, valN_var grDefs ((F+1)+1) c "n" n hn]
  set av : ℂ := SExpr.evalF grDefs ((F+1)+1) c (SExpr.var "α") with hav
  set c1 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("n", ((n:Nat):ℂ)), ("α", av)] ++ c.vars }
    with hc1
  have hc1x : c1.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc1n : c1.lookupVar "n" = ((n:Nat):ℂ) := rfl
  have hS : SExpr.evalF grDefs (F+1) c1
      (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))
      = ((2^n - 1 : Nat) : ℂ) :=
    valN_sub grDefs (F+1) c1 _ _ (2^n) 1
      (valN_pow grDefs (F+1) c1 _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc1n))
      (valN_lit _ _ _ _) (Nat.one_le_two_pow)
  rw [gr_grvMark_unfold (F+1) c1 _ _ _, valN_var grDefs (F+1) c1 "x" j hc1x, hS]
  set av2 : ℂ := SExpr.evalF grDefs (F+1) c1 (SExpr.var "α") with hav2
  set c2 : Ctx := { c1 with vars := [("x", ((j:Nat):ℂ)), ("s", ((2^n-1 : Nat):ℂ)), ("α", av2)]
                            ++ c1.vars } with hc2
  have hc2x : c2.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc2s : c2.lookupVar "s" = ((2^n-1 : Nat):ℂ) := rfl
  have hc2a : c2.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hD : SExpr.evalF grDefs (F+1) c2 (SExpr.app "grvDelta" [SExpr.var "x", SExpr.var "s"])
      = ((if j = 2^n - 1 then 1 else 0 : Nat) : ℂ) := by
    rw [gr_grvDelta_unfold F c2 (SExpr.var "x") (SExpr.var "s"),
        valN_var grDefs F c2 "x" j hc2x, valN_var grDefs F c2 "s" (2^n-1) hc2s]
    refine valN_iteCmp_eq grDefs F _ _ _ _ _ j (2^n-1) (if j = 2^n - 1 then 1 else 0)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) ?_ ?_
    · intro h; rw [if_pos h]; exact valN_lit _ _ _ _
    · intro h; rw [if_neg h]; exact valN_lit _ _ _ _
  rw [evalF_sub_any, evalF_mul_any, evalF_mul_any, gr_evalF_amp, gr_evalF_amp, hD,
      valN_var grDefs (F+1) c2 "x" j hc2x, valN_var grDefs (F+1) c2 "s" (2^n-1) hc2s,
      valN_lit, toN_cast, toN_cast, hc2a]
  norm_num

/-! ## §M9 the PINS -/

abbrev mczW : Writer :=
  (Writer.ketE (SExpr.var "x") acXBand).tensor (Writer.ketConst false acYBand)

abbrev mczKet (e : SExpr) : Ket :=
  Ket.sum "x" (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (Ket.smul e (Ket.w mczW))

theorem mcz_binders : grMczReq.binders = [("α", none)] := rfl

theorem mcz_assumes : grMczReq.assumes
    = some { ket := mczKet (SExpr.amp "α" (SExpr.var "x")) } := rfl

theorem mcz_ensures : grMczReq.ensures
    = some { ket := mczKet (SExpr.appFun "grvMcz"
        [SExpr.var "n", SExpr.var "α"] (SExpr.var "x")) } := rfl

/-! ## §M10 two list arms -/

/-- `toVec_sum` with the branch index kept at ℕ. -/
theorem toVec_sumN (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (v : String) (bd : SExpr) (k : Ket) :
    Ket.toVec de fuel c dim (.sum v bd k)
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map
           (fun j : Nat => Ket.toVec de fuel (c.withVar v ((j : Nat) : ℂ)) dim k)).sum := by
  rw [toVec_sum]
  exact congrArg List.sum (map_flatMap_singleton _ _ _)

theorem mul_list_sum {dim : Nat} (M : Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ)
    (v : Nat → Matrix (Fin (2^dim)) (Fin 1) ℂ) (l : List Nat) :
    M * (l.map v).sum = (l.map (fun j => M * v j)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Matrix.mul_add, ih]

/-! ## §M10b THE `mcz` MATRIX ON THE INPUT BAND — the whole physical content, once -/

/-- ★★★★★★ the `mcz` matrix is a PURE SIGN on a clean-ancilla input word, and the sign is
    `-1` exactly at the all-ones word. -/
theorem mczMat_on_input_band (dim m0 anc j : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) (hjlt : j < 2^(m0+3)) :
    mczMat dim m0 anc * f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false))
      = (if j = 2^(m0+3) - 1 then (-1 : ℂ) else 1)
        • f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false)) := by
  have hrx : ∀ i, i < m0+3 →
      writeBits (strideWires 0 1 (m0+3)) j (fun _ => false) i = Nat.testBit j i := by
    intro i hi
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 j (by omega) (m0+3) _ i hi
  have hry : ∀ p, p < m0+1 →
      writeBits (strideWires 0 1 (m0+3)) j (fun _ => false) (anc+p) = Nat.testBit 0 p := by
    intro p hp
    rw [Nat.zero_testBit, writeBits_stride_off 0 1 j (m0+3) _ (anc+p) (fun q hq => by omega)]
  have htop := acFold_at (m0+3) anc j 0 (by omega) hanc
      (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false)) hrx hry m0 (by omega) m0 (by omega)
  have hbot := acFold_x (m0+3) anc j hanc
      (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false)) hrx m0 (m0+2) (by omega)
  rw [mcz_mat_act dim m0 anc hanc (by omega)
        (writeBits (strideWires 0 1 (m0+3)) j (fun _ => false)), htop, hbot]
  by_cases hje : j = 2^(m0+3) - 1
  · rw [if_pos ((mcz_sign_iff m0 j hjlt).mpr hje), if_pos hje]
  · rw [if_neg (fun h => hje ((mcz_sign_iff m0 j hjlt).mp h)), if_neg hje]

/-- ⚠⚠ ANTI-VACUITY: the sign really IS `-1` somewhere, so `mczMat` is not the identity and
    the row is not a fixed-point claim. -/
theorem mczMat_is_not_the_identity (dim m0 anc : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    mczMat dim m0 anc
        * f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) (2^(m0+3)-1) (fun _ => false))
      = (-1 : ℂ)
        • f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) (2^(m0+3)-1) (fun _ => false)) := by
  have h1 : 1 ≤ 2^(m0+3) := Nat.one_le_two_pow
  rw [mczMat_on_input_band dim m0 anc (2^(m0+3)-1) hanc hdim (by omega), if_pos rfl]

/-- ⚠⚠ ANTI-VACUITY on the SPEC side: the parsed `ensures` amplitude really is the NEGATION of
    the `assumes` amplitude at the marked word — `grvMcz` is not the identity either. -/
theorem grvMcz_flips_the_marked_amplitude (F : Nat) (c : Ctx) (n : Nat)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hx : c.lookupVar "x" = (((2^n - 1 : Nat)) : ℂ)) :
    SExpr.evalF grDefs (F+3) c
        (SExpr.appFun "grvMcz" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
      = -(c.lookupAmp "α" (2^n - 1)) := by
  rw [gr_grvMcz_value F c n (2^n - 1) hn hx, if_pos rfl]
  push_cast
  ring

/-! ## §M11 ONE BRANCH of the Σ -/

set_option maxHeartbeats 4000000 in
theorem mcz_branch (F : Nat) (dim m0 anc j : Nat) (cx : Ctx)
    (hcxn : cx.lookupVar "n" = ((m0+3 : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) (hjlt : j < 2^(m0+3)) :
    mczMat dim m0 anc * Ket.toVec grDefs (F+3) cx dim
        (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
      = Ket.toVec grDefs (F+3) cx dim
        (Ket.smul (SExpr.appFun "grvMcz" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
          (Ket.w mczW)) := by
  have hwX : Band.wires grDefs (F+3) cx acXBand = strideWires 0 1 (m0+3) :=
    wires_range2 grDefs _ cx _ _ 0 (m0+3) (valN_lit _ _ _ _)
      (by rw [show 0 + (m0+3) = m0+3 from by omega]; exact valN_var _ _ _ _ _ hcxn)
  have hwY : Band.wires grDefs (F+3) cx acYBand = strideWires anc 1 (m0+1) :=
    wires_range2 grDefs _ cx _ _ anc (m0+1) (valN_var _ _ _ _ _ hcxa)
      (by rw [show anc + (m0+1) = anc + (m0+3) - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+(m0+3)) 2
            (valN_add _ _ _ _ _ anc (m0+3) (valN_var _ _ _ _ _ hcxa) (valN_var _ _ _ _ _ hcxn))
            (valN_lit _ _ _ _) (by omega))
  have hagree : ∀ w ∈ Band.wires grDefs (F+3) cx acYBand,
      basisOf grDefs (F+3) cx (Writer.ketE (SExpr.var "x") acXBand) (fun _ => false) w
        = false := by
    intro w hw
    rw [hwY] at hw
    have hw' : w ∈ (List.range (m0+1)).map (fun p => anc + 1*p) := hw
    have hge : anc ≤ w := by
      rcases List.mem_map.mp hw' with ⟨p, _, hp⟩
      omega
    show writeBits (Band.wires grDefs (F+3) cx acXBand)
        (toN (SExpr.evalF grDefs (F+3) cx (SExpr.var "x"))) (fun _ => false) w = false
    rw [hwX, writeBits_stride_off 0 1 _ (m0+3) _ w (fun p hp => by omega)]
  have hbase : basisOf grDefs (F+3) cx mczW (fun _ => false)
      = writeBits (strideWires 0 1 (m0+3)) j (fun _ => false) := by
    rw [basisOf_tensor_ketConst_of_agrees grDefs (F+3) cx
        (Writer.ketE (SExpr.var "x") acXBand) false acYBand (fun _ => false) hagree]
    show writeBits (Band.wires grDefs (F+3) cx acXBand)
        (toN (SExpr.evalF grDefs (F+3) cx (SExpr.var "x"))) (fun _ => false) = _
    rw [hwX, valN_toN (valN_var grDefs (F+3) cx "x" j hcxx)]
  rw [toVec_smul, toVec_smul, toVec_of_isBasis grDefs (F+3) cx dim mczW rfl, hbase,
      Matrix.mul_smul, mczMat_on_input_band dim m0 anc j hanc hdim hjlt, smul_smul]
  congr 1
  rw [gr_evalF_amp, valN_var grDefs (F+3) cx "x" j hcxx, toN_cast,
      gr_grvMcz_value F cx (m0+3) j hcxn hcxx]
  by_cases hje : j = 2^(m0+3) - 1
  · rw [if_pos hje, if_pos hje, hje]
    push_cast
    ring
  · rw [if_neg hje, if_neg hje]
    push_cast
    ring

/-! ## §M12 THE ROW -/

set_option maxHeartbeats 4000000 in
theorem mcz_correct (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grMczReq grDefs (F+3) c dim
      (Com.useq (mczChainCom dim m0 anc)
        (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))) := by
  refine specTriple_of_conjugation grMczReq grDefs (F+3) c dim _ (mczMat dim m0 anc)
    (mcz_conj dim m0 anc) _ _ mcz_assumes mcz_ensures rfl ?_
  rw [mcz_binders]
  intro α
  have hbound : toN (SExpr.evalF grDefs (F+3) ({ c with amps := ("α", α) :: c.amps } : Ctx)
      (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))) = 2^(m0+3) :=
    valN_toN (valN_pow grDefs (F+3) _ _ _ 2 (m0+3) (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hnc))
  show mczMat dim m0 anc * Ket.toVec grDefs (F+3) _ dim
      (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  exact mcz_branch F dim m0 anc j _
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hac)
    (by simp [Ctx.withVar, Ctx.lookupVar])
    hanc hdim (List.mem_range.mp hj)

/-! ## §M13 the row, FROM THE CORPUS'S OWN LOWERING -/

theorem mcz_meets_its_spec (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+8) env
            (Circ.call "mcz" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grMczReq grDefs (F+3) c dim Cm := by
  rw [mcz_lower_G] at hC
  cases hC
  exact mcz_correct F c dim m0 anc hnc hac hanc hdim

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` supplied from the corpus's own lowering. -/
theorem mcz_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((3 : Nat) : ℂ)) :
    specTriple grMczReq grDefs (F+3) c 6
      (Com.useq (mczChainCom 6 0 3) (Com.useq (czCom 6 (3+0) (0+2)) (mczRevCom 6 0 3))) :=
  mcz_meets_its_spec F c 6 0 3 hnc hac (by omega) (by omega) 0 [] [] _
    (mcz_lower_G 6 0 3 0 [] [])

/-! ## §M14 …AND THE WITNESS POINT IS ONE THE PARSED `requires` ADMITS -/

abbrev mczWitCtx : Ctx :=
  { vars := [("n", ((3:Nat):ℂ)), ("anc", ((3:Nat):ℂ)), ("dim", ((6:Nat):ℂ))] }

/-- ⚠⚠ the anti-vacuity companion: `mcz_row_is_satisfiable`'s environment is not merely
    consistent, it SATISFIES the block's own `requires` (`2 ≤ 3`, `3 ≤ 3`, `3 + 3 ≤ 6`). -/
theorem mcz_requires_is_satisfiable :
    SProp'.holds grDefs (0+3) mczWitCtx grMczReq.requires := by
  have hn : SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "n") = ((3:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have ha : SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "anc") = ((3:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hd : SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "dim") = ((6:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  refine ⟨?_, ?_, ?_⟩
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.lit 2))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "n"))
    rw [valN_lit, hn]
    simp only [toI_cast]
    omega
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "n"))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "anc"))
    rw [hn, ha]
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx
          (SExpr.add (SExpr.var "anc") (SExpr.var "n")))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx (SExpr.var "dim"))
    rw [valN_add _ _ _ _ _ 3 3 ha hn, hd]

/-- …and the ROW holds at that very context. -/
theorem mcz_row_holds_at_the_witness :
    specTriple grMczReq grDefs (0+3) mczWitCtx 6
      (Com.useq (mczChainCom 6 0 3) (Com.useq (czCom 6 (3+0) (0+2)) (mczRevCom 6 0 3))) :=
  mcz_row_is_satisfiable 0 mczWitCtx rfl rfl

#print axioms mcz_lower_G
#print axioms mcz_correct
#print axioms mcz_meets_its_spec
#print axioms mcz_row_is_satisfiable
#print axioms mcz_requires_is_satisfiable
#print axioms mcz_row_holds_at_the_witness

/-! ## §M15 THE OTHER ARM — `n = 2`, where the gadget's compile-time `if` takes the bare `CZ`

`mcz`'s `requires` is `2 ≤ n`, and at `n = 2` the body is `CZ(0,1)` with NO ancilla: the whole
AND-chain is compiled away.  Stating the row only at `n = m0+3` would leave a third of the
`requires` unproved, so the second arm is discharged here from the SAME driver. -/

theorem mcz_lower_G_n2 (dim anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+8) env
        (Circ.call "mcz" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (czCom dim 0 1) := by
  show (Circ.ctrl (GExpr.lit 0) (Circ.Rz (GExpr.lit 1) (GExpr.lit 0))).toBaseCom
      [] dim venv 0 = _
  show some (Com.embedU (FormalRV.SQIRPort.controlled_Rz (0+0) (0+1)
      (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))) = _
  simp only [Nat.zero_add]

theorem mcz_sign_iff2 (j : Nat) (hj : j < 2^2) :
    (Nat.testBit j 0 = true ∧ Nat.testBit j 1 = true) ↔ j = 2^2 - 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    refine allLowBits_eq 2 j hj (fun i hi => ?_)
    interval_cases i
    · exact h0
    · exact h1
  · intro h
    subst h
    exact ⟨lowBits_of_eq 2 0 (by omega), lowBits_of_eq 2 1 (by omega)⟩

set_option maxHeartbeats 4000000 in
theorem mcz_branch_n2 (F : Nat) (dim anc j : Nat) (cx : Ctx)
    (hcxn : cx.lookupVar "n" = ((2 : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim) (hjlt : j < 2^2) :
    uc_eval (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
        : BaseUCom dim)
      * Ket.toVec grDefs (F+3) cx dim
        (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
      = Ket.toVec grDefs (F+3) cx dim
        (Ket.smul (SExpr.appFun "grvMcz" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
          (Ket.w mczW)) := by
  have hwX : Band.wires grDefs (F+3) cx acXBand = strideWires 0 1 2 :=
    wires_range2 grDefs _ cx _ _ 0 2 (valN_lit _ _ _ _)
      (by rw [show 0 + 2 = 2 from by omega]; exact valN_var _ _ _ _ _ hcxn)
  have hwY : Band.wires grDefs (F+3) cx acYBand = strideWires anc 1 0 :=
    wires_range2 grDefs _ cx _ _ anc 0 (valN_var _ _ _ _ _ hcxa)
      (by rw [show anc + 0 = anc + 2 - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+2) 2
            (valN_add _ _ _ _ _ anc 2 (valN_var _ _ _ _ _ hcxa) (valN_var _ _ _ _ _ hcxn))
            (valN_lit _ _ _ _) (by omega))
  have hagree : ∀ w ∈ Band.wires grDefs (F+3) cx acYBand,
      basisOf grDefs (F+3) cx (Writer.ketE (SExpr.var "x") acXBand) (fun _ => false) w
        = false := by
    intro w hw
    rw [hwY] at hw
    exact absurd hw (by simp [strideWires])
  have hbase : basisOf grDefs (F+3) cx mczW (fun _ => false)
      = writeBits (strideWires 0 1 2) j (fun _ => false) := by
    rw [basisOf_tensor_ketConst_of_agrees grDefs (F+3) cx
        (Writer.ketE (SExpr.var "x") acXBand) false acYBand (fun _ => false) hagree]
    show writeBits (Band.wires grDefs (F+3) cx acXBand)
        (toN (SExpr.evalF grDefs (F+3) cx (SExpr.var "x"))) (fun _ => false) = _
    rw [hwX, valN_toN (valN_var grDefs (F+3) cx "x" j hcxx)]
  have hrx : ∀ i, i < 2 →
      writeBits (strideWires 0 1 2) j (fun _ => false) i = Nat.testBit j i := by
    intro i hi
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 j (by omega) 2 _ i hi
  rw [toVec_smul, toVec_smul, toVec_of_isBasis grDefs (F+3) cx dim mczW rfl, hbase,
      Matrix.mul_smul,
      czU_act 0 1 (by omega) (by omega) (by omega)
        (writeBits (strideWires 0 1 2) j (fun _ => false)),
      hrx 0 (by omega), hrx 1 (by omega), smul_smul]
  congr 1
  rw [gr_evalF_amp, valN_var grDefs (F+3) cx "x" j hcxx, toN_cast,
      gr_grvMcz_value F cx 2 j hcxn hcxx]
  by_cases hje : j = 2^2 - 1
  · rw [if_pos ((mcz_sign_iff2 j hjlt).mpr hje), if_pos hje, hje]
    push_cast
    ring
  · rw [if_neg (fun h => hje ((mcz_sign_iff2 j hjlt).mp h)), if_neg hje]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
theorem mcz_correct_n2 (F : Nat) (c : Ctx) (dim anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim) :
    specTriple grMczReq grDefs (F+3) c dim (czCom dim 0 1) := by
  refine specTriple_of_conjugation grMczReq grDefs (F+3) c dim _
    (uc_eval (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
      : BaseUCom dim))
    (conjBy_embedU _) _ _ mcz_assumes mcz_ensures rfl ?_
  rw [mcz_binders]
  intro α
  have hbound : toN (SExpr.evalF grDefs (F+3) ({ c with amps := ("α", α) :: c.amps } : Ctx)
      (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))) = 2^2 :=
    valN_toN (valN_pow grDefs (F+3) _ _ _ 2 2 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hnc))
  show uc_eval _ * Ket.toVec grDefs (F+3) _ dim
      (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  exact mcz_branch_n2 F dim anc j _
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hac)
    (by simp [Ctx.withVar, Ctx.lookupVar])
    hanc hdim (List.mem_range.mp hj)

theorem mcz_meets_its_spec_n2 (F : Nat) (c : Ctx) (dim anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+8) env
            (Circ.call "mcz" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grMczReq grDefs (F+3) c dim Cm := by
  rw [mcz_lower_G_n2] at hC
  cases hC
  exact mcz_correct_n2 F c dim anc hnc hac hanc hdim

abbrev mczWitCtx2 : Ctx :=
  { vars := [("n", ((2:Nat):ℂ)), ("anc", ((2:Nat):ℂ)), ("dim", ((4:Nat):ℂ))] }

theorem mcz_n2_requires_is_satisfiable :
    SProp'.holds grDefs (0+3) mczWitCtx2 grMczReq.requires := by
  have hn : SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "n") = ((2:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have ha : SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "anc") = ((2:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hd : SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "dim") = ((4:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  refine ⟨?_, ?_, ?_⟩
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.lit 2))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "n"))
    rw [valN_lit, hn]
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "n"))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "anc"))
    rw [hn, ha]
  · show toI (SExpr.evalF grDefs (0+3) mczWitCtx2
          (SExpr.add (SExpr.var "anc") (SExpr.var "n")))
        ≤ toI (SExpr.evalF grDefs (0+3) mczWitCtx2 (SExpr.var "dim"))
    rw [valN_add _ _ _ _ _ 2 2 ha hn, hd]

theorem mcz_n2_row_holds_at_the_witness :
    specTriple grMczReq grDefs (0+3) mczWitCtx2 4 (czCom 4 0 1) :=
  mcz_meets_its_spec_n2 0 mczWitCtx2 4 2 rfl rfl (by omega) (by omega) 0 [] []
    _ (mcz_lower_G_n2 4 2 0 [] [])

#print axioms mczMat_on_input_band
#print axioms mczMat_is_not_the_identity
#print axioms grvMcz_flips_the_marked_amplitude
#print axioms mcz_lower_G_n2
#print axioms mcz_correct_n2
#print axioms mcz_meets_its_spec_n2
#print axioms mcz_n2_requires_is_satisfiable
#print axioms mcz_n2_row_holds_at_the_witness

/-! ## §M16 ⚠⚠ A WITNESS WHERE THE AND-CHAIN LOOP ACTUALLY RUNS, AND THE `∀α` `requires`

`mcz_row_holds_at_the_witness` above sits at `n = 3`, i.e. `m0 = 0`, where the AND-chain's
`(List.range m0).foldl` is the EMPTY fold — the loop body is never entered, so that witness alone
does not show a real chain cell is reachable.  `n = 4` (`m0 = 1`) does, and the `Ctx` is
CONSTRUCTED rather than hypothesised while the lowering is SUPPLIED rather than assumed. -/

/-- one `≤` conjunct of the parsed `requires`, from its two numeric values. -/
theorem holds_le (de : DefEnv) (f : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de f c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de f c r = ((b : Nat) : ℂ))
    (hab : a ≤ b) : SProp'.holds de f c (SProp'.cmp CmpOp.le l r) := by
  simp only [SProp'.holds, hl, hr, toI_cast]
  show ((a : Nat) : ℤ) ≤ ((b : Nat) : ℤ)
  exact_mod_cast hab

abbrev mczWitCtxL : Ctx :=
  { vars := [("n", ((4:Nat):ℂ)), ("anc", ((4:Nat):ℂ)), ("dim", ((8:Nat):ℂ))] }

/-- ⚠⚠ THE LOAD-BEARING ANTI-VACUITY WITNESS: `n = 4`, so `m0 = 1` and the chain's `List.range m0`
    really has a cell.  The lowering is produced here, not assumed. -/
theorem mcz_row_holds_at_a_real_loop_cell :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt grGadgets [] 8 []
          (Circ.call "mcz" [GExpr.lit 4, GExpr.lit 4] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple grMczReq grDefs (0+3) mczWitCtxL 8 C :=
  ⟨_, mcz_lower_G 8 1 4 0 [] [],
    mcz_meets_its_spec 0 mczWitCtxL 8 1 4 rfl rfl (by omega) (by omega) 0 [] [] _
      (mcz_lower_G 8 1 4 0 [] [])⟩

/-- …and the block's OWN precondition column — `∀α` binder included — holds at that point. -/
theorem mcz_pre_holds_at_a_real_loop_cell : grMczReq.pre grDefs (0+3) mczWitCtxL := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+3)
      { vars := [("n", ((4:Nat):ℂ)), ("anc", ((4:Nat):ℂ)), ("dim", ((8:Nat):ℂ))],
        amps := ("α", g) :: [] } grMczReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 4 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 8 8
           (valN_add _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

/-- the `n = 2` arm, in the same ∃-shape: lowering SUPPLIED, `Ctx` CONSTRUCTED. -/
theorem mcz_n2_row_holds_with_the_lowering :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt grGadgets [] 8 []
          (Circ.call "mcz" [GExpr.lit 2, GExpr.lit 2] MapExpr.idM)).toBaseCom [] 4 [] 0 = some C
      ∧ specTriple grMczReq grDefs (0+3) mczWitCtx2 4 C :=
  ⟨_, mcz_lower_G_n2 4 2 0 [] [],
    mcz_meets_its_spec_n2 0 mczWitCtx2 4 2 rfl rfl (by omega) (by omega) 0 [] [] _
      (mcz_lower_G_n2 4 2 0 [] [])⟩

/-- …and the `∀α` `requires` at the `n = 2` witness. -/
theorem mcz_n2_pre_holds_at_the_witness : grMczReq.pre grDefs (0+3) mczWitCtx2 := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+3)
      { vars := [("n", ((2:Nat):ℂ)), ("anc", ((2:Nat):ℂ)), ("dim", ((4:Nat):ℂ))],
        amps := ("α", g) :: [] } grMczReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 2 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4
           (valN_add _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

#print axioms mcz_row_holds_at_a_real_loop_cell
#print axioms mcz_pre_holds_at_a_real_loop_cell
#print axioms mcz_n2_row_holds_with_the_lowering
#print axioms mcz_n2_pre_holds_at_the_witness

end FormalRV.QParamSpec.CorpusGrover
