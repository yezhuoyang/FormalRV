import FormalRV.QParamSpec.Corpus.Shor.Proof
-- groverOracle/groverDiffusion need the band-span column.  ACYCLIC, checked:
-- no FormalRV/QParamSpec/Grover*.lean imports anything under Corpus/.
import FormalRV.QParamSpec.GroverBandSpan
import FormalRV.QParamSpec.GroverAncilla
import FormalRV.QParamSpec.GroverReadout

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

-- ===================== PASTE FROM HERE INTO Corpus/Grover/Proof.lean =====================

/-!
# ★★★★★★ THE `groverOracle` ROW OF `20_Grover.prog`, BOTH ARMS

```
gadget groverOracle[q: anc + n - 2](n, s, anc):
  for 0 ≤ i < n:
    if (s >> i) % 2 = 0:
      X(i)
  mcz(n, anc) @ id()
  for 0 ≤ i < n:
    if (s >> i) % 2 = 0:
      X(i)
```

`groverOracle` is `mcz` CONJUGATED BY AN X-MASK, and its `ensures` is `mcz`'s with the marked word
moved from `2ⁿ-1` to `s`: `grvMark(s, α)(x) = α(x) − 2·δ(x,s)·α(s)`.  Its `assumes` writer is
`mcz`'s VERBATIM (`mczW` / `mczKet` are reused unchanged), so everything new here is the mask.

★ **THE ROW IS PROVED ONCE, AT A SYMBOLIC `n`.**  `groverOracle_correct_of_kernel` takes the
sandwiched kernel as a PARAMETER — a `BaseCom`, its conjugating matrix, and one hypothesis saying
the matrix is the sign "every one of the `n` input wires is set" — and both arms of `mcz`'s own
compile-time `if n - 2 ≠ 0` are then instantiations of it (§O9).  Nothing about the mask, the Σ or
`grvMark` is proved twice.

★ **THE SIGN IS CARRIED ON BITS, NOT ON A NUMBER.**  `mczMat_on_input_band` (§M10b) is stated at
the literal word `writeBits (strideWires 0 1 n) x 0`; the MASKED state is not that term, and
manufacturing the masked NUMBER `x ⊕ ((2ⁿ-1) ⊕ s)` would drag `Nat.xor` bounds in for nothing.
`acFold_conj` (§O4) restates the AND-chain's top ancilla as the CONJUNCTION of the low wires — a
statement about `BasisFn`s — and `mczMat_sign_bits` takes the marker as a `Bool` PARAMETER with an
`↔` characterisation, so the oracle simply supplies `decide (x = s)`.

★ `oracleMat_act` (§O7) is `Grover.L1.BasisAct.conj_perm`'s content on the corpus rail's own
`ConjBy`/`PermAct` pair (`GroverIterate.lean:236` is stated over `Square dim`/`BasisAct`, a
different column that the rail does not import).  The mask cancels because `maskFold_involutive`,
which is proved POINTWISE — the cells commute, and a fold-level involution argument would have had
to say so.

⚠ **THE `.prog`'s `if (s >> i) % 2 = 0:` PARSES WITH THE BRANCHES SWAPPED.**  `Parser.lean:1029`
returns `(GPred.testBit s i, NEGATED)` and `Parser.lean:1222` turns the polarity bit into
`Circ.ite p b a`, so the parse is `ite (testBit s i) skip (X i)` — `skip` in the THEN arm.  Reading
the source text instead of the parse would have produced the mask with the polarity flipped, and
`maskCell_lower_G` REFUSES that (checked as a negative control).

⚠ Both `_lower` pins are at `off = 0`, like every other row in this lane: they compose
`mcz_lower_G`, which is itself stated only at `0`.  Generalising the offset is a `mcz`/`andChain`
change, not a `groverOracle` one.
-/

qparmspec_def grOracleReq from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog" for "groverOracle"

theorem grOracleReq_present :
    (grOracleReq.assumes.isSome && grOracleReq.ensures.isSome) = true := rfl

/-! ## §O1 the PINS — the `assumes` is `mcz`'s writer verbatim -/

theorem oracle_binders : grOracleReq.binders = [("α", none)] := rfl

theorem oracle_assumes : grOracleReq.assumes
    = some { ket := mczKet (SExpr.amp "α" (SExpr.var "x")) } := rfl

theorem oracle_ensures : grOracleReq.ensures
    = some { ket := mczKet (SExpr.appFun "grvMark"
        [SExpr.var "s", SExpr.var "α"] (SExpr.var "x")) } := rfl

/-! ## §O2 the X-MASK CELL -/

def xA (q : Nat) (f : BasisFn) : BasisFn := update f q (!f q)

noncomputable abbrev xCom (dim q : Nat) : BaseCom dim := Com.embedU (BaseUCom.X q)

/-- the mask CELL: an `X` exactly where `s`'s bit is ZERO.  ⚠ `Com.cskip` sits in the `testBit`
    arm because that is where the PARSE puts it — see the header. -/
noncomputable def maskCell (dim s k : Nat) : BaseCom dim :=
  if Nat.testBit s k then Com.cskip else xCom dim k

noncomputable def maskCellMat (dim s k : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  if Nat.testBit s k then 1 else uc_eval (BaseUCom.X k : BaseUCom dim)

def maskAct (s k : Nat) (f : BasisFn) : BasisFn := if Nat.testBit s k then f else xA k f

noncomputable abbrev maskCom (dim s n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k => Com.useq acc (maskCell dim s k)) Com.cskip

noncomputable def maskMat (dim s n : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  (List.range n).foldl (fun m k => maskCellMat dim s k * m) 1

def maskFold (s n : Nat) (f : BasisFn) : BasisFn :=
  (List.range n).foldl (fun g k => maskAct s k g) f

theorem maskCom_conj (dim s n : Nat) : ConjBy (maskCom dim s n) (maskMat dim s n) :=
  conjBy_foldl _ _
    (fun k => by
      unfold maskCell maskCellMat
      by_cases hb : Nat.testBit s k
      · rw [if_pos hb, if_pos hb]; exact conjBy_cskip
      · rw [if_neg hb, if_neg hb]; exact conjBy_embedU _)
    (List.range n) _ _ conjBy_cskip

/-- the `X` companion of §M3's `permAct_ccx`.  ⚠ RAIL MATERIAL, like the rest of §M2–§M3. -/
theorem permAct_x {dim : Nat} (q : Nat) (hq : q < dim) :
    PermAct (uc_eval (BaseUCom.X q : BaseUCom dim)) (xA q) := by
  intro g
  have h := gate_x_acts_on_basis dim q hq g
  rw [Gate.toUCom_X] at h
  rw [h]
  rfl

theorem maskMat_perm (dim s n : Nat) (hn : n ≤ dim) :
    PermAct (maskMat dim s n) (maskFold s n) := by
  have h := permAct_foldl (dim := dim) (maskCellMat dim s) (maskAct s) (List.range n)
    (fun k hk => by
      have hk' := List.mem_range.mp hk
      unfold maskCellMat maskAct
      by_cases hb : Nat.testBit s k
      · rw [if_pos hb]
        intro g
        rw [Matrix.one_mul]
        simp only [if_pos hb]
      · rw [if_neg hb]
        intro g
        rw [permAct_x k (by omega) g]
        simp only [if_neg hb]) 1 id permAct_one
  intro g
  exact h g

/-! ## §O3 the mask, POINTWISE — and therefore SELF-INVERSE -/

theorem xA_at (q : Nat) (f : BasisFn) : xA q f q = !f q := by
  unfold xA; rw [update_eq]

theorem xA_off (q : Nat) (f : BasisFn) (w : Nat) (h : w ≠ q) : xA q f w = f w := by
  unfold xA; rw [update_neq _ _ _ _ h]

theorem maskFold_succ (s m : Nat) (g : BasisFn) :
    maskFold s (m+1) g = maskAct s m (maskFold s m g) := by
  unfold maskFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem maskAct_off (s k : Nat) (g : BasisFn) (w : Nat) (h : w ≠ k) :
    maskAct s k g w = g w := by
  unfold maskAct
  by_cases hb : Nat.testBit s k
  · rw [if_pos hb]
  · rw [if_neg hb, xA_off _ _ _ h]

theorem maskFold_off (s : Nat) (g : BasisFn) (w : Nat) :
    ∀ n, w ∉ List.range n → maskFold s n g w = g w := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ p ih =>
      intro hw
      have hw' : w ≠ p := by
        intro h; exact hw (List.mem_range.mpr (by omega))
      rw [maskFold_succ, maskAct_off _ _ _ _ hw']
      exact ih (fun hm => hw (List.mem_range.mpr (by have := List.mem_range.mp hm; omega)))

theorem maskFold_ge (s : Nat) (g : BasisFn) (n w : Nat) (hw : n ≤ w) :
    maskFold s n g w = g w :=
  maskFold_off s g w n (fun hm => absurd (List.mem_range.mp hm) (by omega))

/-- ★★★★★ the X-mask, READ OFF: inside the band a wire is flipped exactly where `s` is ZERO. -/
theorem maskFold_at (s : Nat) (g : BasisFn) :
    ∀ n i, i < n → maskFold s n g i = xor (g i) (!Nat.testBit s i) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ p ih =>
      intro i hi
      rw [maskFold_succ]
      by_cases hip : i = p
      · subst hip
        unfold maskAct
        by_cases hb : Nat.testBit s i
        · rw [if_pos hb, maskFold_ge s g i i (le_refl _), hb]
          cases g i <;> rfl
        · rw [if_neg hb, xA_at, maskFold_ge s g i i (le_refl _)]
          simp only [Bool.not_eq_true] at hb
          rw [hb]
          cases g i <;> rfl
      · rw [maskAct_off _ _ _ _ hip]
        exact ih i (by omega)

/-- ★ the hypothesis `conj_perm` consumes — proved POINTWISE, because the cells commute. -/
theorem maskFold_involutive (s n : Nat) (g : BasisFn) :
    maskFold s n (maskFold s n g) = g := by
  funext w
  by_cases hw : w < n
  · rw [maskFold_at s _ n w hw, maskFold_at s g n w hw, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false]
  · rw [maskFold_ge s _ n w (by omega), maskFold_ge s g n w (by omega)]

/-! ## §O4 the LOWERING -/

theorem xLit_lower_G (genv : GadgetEnv) (dim q F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt genv [] (F+1) env (Circ.X (GExpr.lit q))).toBaseCom [] dim venv 0
      = some (xCom dim q) := by
  show some (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (Gate.X (0+q)))) = _
  simp only [Nat.zero_add]
  rw [Gate.toUCom_X]

/-- ★★★★★★ **THE COMPILE-TIME `if` INSIDE A LOOP BODY.**  `elab_ite` resolves the predicate at
    elaboration time against the loop's own binding of `i`, so the cell is a `BaseCom`-level `if`
    on `Nat.testBit s k` and nothing conditional survives into the circuit. -/
theorem maskCell_lower_G (dim s k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+2) (("i", k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
          (Circ.X (GExpr.var "i")))).toBaseCom [] dim venv 0
      = some (maskCell dim s k) := by
  show (if Nat.testBit s k then
          FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", k) :: env) Circ.skip
        else FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", k) :: env)
          (Circ.X (GExpr.var "i"))).toBaseCom [] dim venv 0 = some (maskCell dim s k)
  unfold maskCell
  cases hb : Nat.testBit s k
  · show (FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", k) :: env)
            (Circ.X (GExpr.var "i"))).toBaseCom [] dim venv 0 = some (xCom dim k)
    exact xLit_lower_G grGadgets dim k F (("i", k) :: env) venv
  · rfl

theorem maskLoop_lower_G (dim s n F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollAsc
      (fun k => FormalRV.QParam.elabAt grGadgets [] (F+2) (("i", 0+k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
          (Circ.X (GExpr.var "i")))) n).toBaseCom [] dim venv 0
      = some (maskCom dim s n) :=
  toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => by
      rw [show (0:Nat) + k = k from Nat.zero_add k]
      exact maskCell_lower_G dim s k F env venv) n

noncomputable abbrev mczFullCom (dim m0 anc : Nat) : BaseCom dim :=
  Com.useq (mczChainCom dim m0 anc)
    (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))

theorem groverOracle_lower_G (dim m0 s anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+12) env
        (Circ.call "groverOracle" [GExpr.lit (m0+3), GExpr.lit s, GExpr.lit anc]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (maskCom dim s (m0+3))
          (Com.useq (mczFullCom dim m0 anc) (maskCom dim s (m0+3)))) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+9) (("i", 0+k) :: env)
              (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
                (Circ.X (GExpr.var "i"))))
            (m0+3))
          (Circ.seq
            (FormalRV.QParam.elabAt grGadgets [] (F+9) env
              (Circ.call "mcz" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM))
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt grGadgets [] (F+8) (("i", 0+k) :: env)
                (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
                  (Circ.X (GExpr.var "i"))))
              (m0+3)))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ (maskLoop_lower_G dim s (m0+3) (F+7) env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _ (mcz_lower_G dim m0 anc (F+1) env venv)
    (maskLoop_lower_G dim s (m0+3) (F+6) env venv)

theorem groverOracle_lower_G_n2 (dim s anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+12) env
        (Circ.call "groverOracle" [GExpr.lit 2, GExpr.lit s, GExpr.lit anc]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (maskCom dim s 2) (Com.useq (czCom dim 0 1) (maskCom dim s 2))) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+9) (("i", 0+k) :: env)
              (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
                (Circ.X (GExpr.var "i"))))
            2)
          (Circ.seq
            (FormalRV.QParam.elabAt grGadgets [] (F+9) env
              (Circ.call "mcz" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM))
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt grGadgets [] (F+8) (("i", 0+k) :: env)
                (Circ.ite (GPred.testBit (GExpr.lit s) (GExpr.var "i")) Circ.skip
                  (Circ.X (GExpr.var "i"))))
              2))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ (maskLoop_lower_G dim s 2 (F+7) env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _ (mcz_lower_G_n2 dim anc (F+1) env venv)
    (maskLoop_lower_G dim s 2 (F+6) env venv)

/-! ## §O5 the SIGN KERNEL, ON BITS -/

/-- ★★★★★★ the AND chain's TOP ancilla is the CONJUNCTION of the low wires — stated on BITS, so
    no `Nat` has to be manufactured for the X-MASKED word.  (`acFold_at` gives the same fact
    against a NUMBER `x`; the masked state has no such number to hand.) -/
theorem acFold_conj (m0 anc : Nat) (hanc : m0+3 ≤ anc) (g : BasisFn)
    (hy : ∀ p, p ≤ m0 → g (anc+p) = false) :
    ∀ m, m ≤ m0 →
      (acFold anc m (ccxA 0 1 anc g) (anc+m) = true ↔ ∀ i, i ≤ m+1 → g i = true) := by
  intro m
  induction m with
  | zero =>
      intro _
      have h0 : g anc = false := hy 0 (by omega)
      show (ccxA 0 1 anc g anc = true) ↔ _
      rw [ccxA_at, h0, Bool.false_xor, Bool.and_eq_true]
      constructor
      · rintro ⟨ha, hbb⟩ i hi
        interval_cases i
        · exact ha
        · exact hbb
      · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  | succ p ih =>
      intro hp
      have hprev := ih (by omega)
      rw [acFold_succ]
      show (ccxA (p+2) (anc+p) (anc+p+1) (acFold anc p (ccxA 0 1 anc g)) (anc+p+1) = true) ↔ _
      rw [ccxA_at]
      have h1 : acFold anc p (ccxA 0 1 anc g) (anc+p+1) = false := by
        rw [acFold_off anc _ _ p (fun k hk => by omega), ccxA_off _ _ _ _ _ (by omega)]
        exact hy (p+1) (by omega)
      have h2 : acFold anc p (ccxA 0 1 anc g) (p+2) = g (p+2) := by
        rw [acFold_off anc _ _ p (fun k hk => by omega), ccxA_off _ _ _ _ _ (by omega)]
      rw [h1, h2, Bool.false_xor, Bool.and_eq_true, hprev]
      constructor
      · rintro ⟨ha, hbb⟩ i hi
        by_cases hip : i ≤ p+1
        · exact hbb i hip
        · rw [show i = p+2 from by omega]; exact ha
      · intro h
        exact ⟨h (p+2) (by omega), fun i hi => h i (by omega)⟩

/-- ★★★★★★ **THE `mcz` KERNEL, ON BITS.**  On a clean-ancilla assignment the whole AND-chain /
    `CZ` / uncompute sandwich is the SIGN `-1` exactly when every one of the `n` input wires is
    set.  ★ The marker is a `Bool` PARAMETER plus its `↔` characterisation, so a caller may supply
    any decision procedure it likes — the oracle supplies `decide (x = s)`, and no `Decidable`
    instance for a `∀ i < n` has to be conjured inside an `if`. -/
theorem mczMat_sign_bits (dim m0 anc : Nat) (hanc : m0+3 ≤ anc) (hdim : anc+(m0+3) ≤ dim)
    (g : BasisFn) (hy : ∀ p, p < m0+1 → g (anc+p) = false) (b : Bool)
    (hb : b = true ↔ ∀ i, i < m0+3 → g i = true) :
    mczMat dim m0 anc * f_to_vec dim g = (if b then (-1:ℂ) else 1) • f_to_vec dim g := by
  rw [mcz_mat_act dim m0 anc hanc (by omega) g]
  have htop := acFold_conj m0 anc hanc g (fun p hp => hy p (by omega)) m0 (le_refl _)
  have hbot : acFold anc m0 (ccxA 0 1 anc g) (m0+2) = g (m0+2) := by
    rw [acFold_off anc _ _ m0 (fun k hk => by omega), ccxA_off _ _ _ _ _ (by omega)]
  rw [hbot]
  have hiff : (acFold anc m0 (ccxA 0 1 anc g) (anc+m0) = true ∧ g (m0+2) = true) ↔ b = true := by
    rw [htop]
    constructor
    · rintro ⟨h1, h2⟩
      refine hb.mpr (fun i hi => ?_)
      by_cases hip : i ≤ m0+1
      · exact h1 i hip
      · rw [show i = m0+2 from by omega]; exact h2
    · intro h
      exact ⟨fun i hi => (hb.mp h) i (by omega), (hb.mp h) (m0+2) (by omega)⟩
  by_cases hbv : b = true
  · rw [if_pos (hiff.mpr hbv), if_pos hbv]
  · rw [if_neg (fun hc => hbv (hiff.mp hc)), if_neg hbv]

/-- the `n = 2` arm's kernel: the bare `CZ(0,1)`, in the SAME shape. -/
theorem czMat_sign_bits (dim : Nat) (h0 : 0 < dim) (h1 : 1 < dim)
    (g : BasisFn) (b : Bool) (hb : b = true ↔ ∀ i, i < 2 → g i = true) :
    uc_eval (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
        : BaseUCom dim) * f_to_vec dim g
      = (if b then (-1:ℂ) else 1) • f_to_vec dim g := by
  rw [czU_act 0 1 h0 h1 (by omega) g]
  have hiff : (g 0 = true ∧ g 1 = true) ↔ b = true := by
    constructor
    · rintro ⟨ha, hbb⟩
      refine hb.mpr (fun i hi => ?_)
      interval_cases i
      · exact ha
      · exact hbb
    · intro h; exact ⟨(hb.mp h) 0 (by omega), (hb.mp h) 1 (by omega)⟩
  by_cases hbv : b = true
  · rw [if_pos (hiff.mpr hbv), if_pos hbv]
  · rw [if_neg (fun hc => hbv (hiff.mp hc)), if_neg hbv]

/-! ## §O6 `grvMark`, AS A VALUE -/

set_option maxHeartbeats 1000000 in
theorem gr_grvMark_value (F : Nat) (c : Ctx) (sv j : Nat)
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
      = c.lookupAmp "α" j
        - 2 * ((if j = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv := by
  rw [gr_grvMark_unfold (F+1) c (SExpr.var "s") (SExpr.var "α") (SExpr.var "x"),
      valN_var grDefs (F+1) c "x" j hx, valN_var grDefs (F+1) c "s" sv hs]
  set av : ℂ := SExpr.evalF grDefs (F+1) c (SExpr.var "α") with hav
  set c2 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("s", ((sv:Nat):ℂ)), ("α", av)] ++ c.vars }
    with hc2
  have hc2x : c2.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc2s : c2.lookupVar "s" = ((sv:Nat):ℂ) := rfl
  have hc2a : c2.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hD : SExpr.evalF grDefs (F+1) c2 (SExpr.app "grvDelta" [SExpr.var "x", SExpr.var "s"])
      = ((if j = sv then 1 else 0 : Nat) : ℂ) := by
    rw [gr_grvDelta_unfold F c2 (SExpr.var "x") (SExpr.var "s"),
        valN_var grDefs F c2 "x" j hc2x, valN_var grDefs F c2 "s" sv hc2s]
    refine valN_iteCmp_eq grDefs F _ _ _ _ _ j sv (if j = sv then 1 else 0)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) ?_ ?_
    · intro h; rw [if_pos h]; exact valN_lit _ _ _ _
    · intro h; rw [if_neg h]; exact valN_lit _ _ _ _
  rw [evalF_sub_any, evalF_mul_any, evalF_mul_any, gr_evalF_amp, gr_evalF_amp, hD,
      valN_var grDefs (F+1) c2 "x" j hc2x, valN_var grDefs (F+1) c2 "s" sv hc2s,
      valN_lit, toN_cast, toN_cast, hc2a]
  norm_num

/-- ⚠⚠ ANTI-VACUITY on the SPEC side: at the marked word the parsed `ensures` amplitude really is
    the NEGATION of the `assumes` amplitude, so `grvMark` is not the identity. -/
theorem grvMark_flips_the_marked_amplitude (F : Nat) (c : Ctx) (sv : Nat)
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((sv : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
      = -(c.lookupAmp "α" sv) := by
  rw [gr_grvMark_value F c sv sv hs hx, if_pos rfl]
  push_cast
  ring

/-- the one `Nat` fact the mask needs: two words below `2ⁿ` that agree on every low bit are equal.
    (`allLowBits_eq` is the `2ⁿ-1` special case; the oracle's marked word is `s`.) -/
theorem eq_of_lowBits (n x y : Nat) (hx : x < 2^n) (hy : y < 2^n)
    (h : ∀ i, i < n → Nat.testBit x i = Nat.testBit y i) : x = y := by
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  by_cases hi : i < n
  · exact h i hi
  · have hle : (2:Nat)^n ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hle)]

/-! ## §O7 the CONJUGATED sign, and ONE BRANCH of the Σ -/

/-- ★★★★★★ `X-mask ⨾ K ⨾ X-mask` is the kernel's sign RE-INDEXED, and the mask cancels because it
    is its own inverse.  This is `Grover.L1.BasisAct.conj_perm`'s content on the corpus rail's own
    `PermAct`/`ConjBy` pair. -/
theorem oracleMat_act (dim s n : Nat) (hn : n ≤ dim)
    (MK : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (g : BasisFn) (b : Bool)
    (hsg : MK * f_to_vec dim (maskFold s n g)
        = (if b then (-1:ℂ) else 1) • f_to_vec dim (maskFold s n g)) :
    ((maskMat dim s n * MK) * maskMat dim s n) * f_to_vec dim g
      = (if b then (-1:ℂ) else 1) • f_to_vec dim g := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, maskMat_perm dim s n hn g, hsg, Matrix.mul_smul,
      maskMat_perm dim s n hn (maskFold s n g), maskFold_involutive]

set_option maxHeartbeats 4000000 in
theorem oracle_branch (F : Nat) (dim n s anc j : Nat) (cx : Ctx)
    (MK : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hsign : ∀ (h : BasisFn) (b : Bool), (∀ p, p < n-2 → h (anc+p) = false) →
        (b = true ↔ ∀ i, i < n → h i = true) →
        MK * f_to_vec dim h = (if b then (-1:ℂ) else 1) • f_to_vec dim h)
    (hcxn : cx.lookupVar "n" = ((n : Nat) : ℂ))
    (hcxs : cx.lookupVar "s" = ((s : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (h2n : 2 ≤ n) (hanc : n ≤ anc) (hdim : anc + n ≤ dim)
    (hjlt : j < 2^n) (hslt : s < 2^n) :
    ((maskMat dim s n * MK) * maskMat dim s n) * Ket.toVec grDefs (F+2) cx dim
        (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
      = Ket.toVec grDefs (F+2) cx dim
        (Ket.smul (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
          (Ket.w mczW)) := by
  have hwX : Band.wires grDefs (F+2) cx acXBand = strideWires 0 1 n :=
    wires_range2 grDefs _ cx _ _ 0 n (valN_lit _ _ _ _)
      (by rw [show 0 + n = n from by omega]; exact valN_var _ _ _ _ _ hcxn)
  have hwY : Band.wires grDefs (F+2) cx acYBand = strideWires anc 1 (n-2) :=
    wires_range2 grDefs _ cx _ _ anc (n-2) (valN_var _ _ _ _ _ hcxa)
      (by rw [show anc + (n-2) = anc + n - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+n) 2
            (valN_add _ _ _ _ _ anc n (valN_var _ _ _ _ _ hcxa) (valN_var _ _ _ _ _ hcxn))
            (valN_lit _ _ _ _) (by omega))
  have hagree : ∀ w ∈ Band.wires grDefs (F+2) cx acYBand,
      basisOf grDefs (F+2) cx (Writer.ketE (SExpr.var "x") acXBand) (fun _ => false) w
        = false := by
    intro w hw
    rw [hwY] at hw
    have hw' : w ∈ (List.range (n-2)).map (fun p => anc + 1*p) := hw
    have hge : anc ≤ w := by
      rcases List.mem_map.mp hw' with ⟨p, _, hp⟩
      omega
    show writeBits (Band.wires grDefs (F+2) cx acXBand)
        (toN (SExpr.evalF grDefs (F+2) cx (SExpr.var "x"))) (fun _ => false) w = false
    rw [hwX, writeBits_stride_off 0 1 _ n _ w (fun p hp => by omega)]
  have hbase : basisOf grDefs (F+2) cx mczW (fun _ => false)
      = writeBits (strideWires 0 1 n) j (fun _ => false) := by
    rw [basisOf_tensor_ketConst_of_agrees grDefs (F+2) cx
        (Writer.ketE (SExpr.var "x") acXBand) false acYBand (fun _ => false) hagree]
    show writeBits (Band.wires grDefs (F+2) cx acXBand)
        (toN (SExpr.evalF grDefs (F+2) cx (SExpr.var "x"))) (fun _ => false) = _
    rw [hwX, valN_toN (valN_var grDefs (F+2) cx "x" j hcxx)]
  have hrx : ∀ i, i < n →
      writeBits (strideWires 0 1 n) j (fun _ => false) i = Nat.testBit j i := by
    intro i hi
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 j (by omega) n _ i hi
  have hy : ∀ p, p < n-2 →
      maskFold s n (writeBits (strideWires 0 1 n) j (fun _ => false)) (anc+p) = false := by
    intro p hp
    rw [maskFold_ge s _ n (anc+p) (by omega),
        writeBits_stride_off 0 1 j n _ (anc+p) (fun q hq => by omega)]
  have hbit : ∀ i, i < n →
      maskFold s n (writeBits (strideWires 0 1 n) j (fun _ => false)) i
        = xor (Nat.testBit j i) (!Nat.testBit s i) := by
    intro i hi
    rw [maskFold_at s _ n i hi, hrx i hi]
  have hmark : (decide (j = s) = true)
      ↔ ∀ i, i < n → maskFold s n (writeBits (strideWires 0 1 n) j (fun _ => false)) i = true := by
    constructor
    · intro h i hi
      have hjs : j = s := of_decide_eq_true h
      rw [hbit i hi, hjs]
      cases Nat.testBit s i <;> rfl
    · intro h
      refine decide_eq_true (eq_of_lowBits n j s hjlt hslt (fun i hi => ?_))
      have hi2 := h i hi
      rw [hbit i hi] at hi2
      revert hi2
      cases Nat.testBit j i <;> cases Nat.testBit s i <;> simp
  rw [toVec_smul, toVec_smul, toVec_of_isBasis grDefs (F+2) cx dim mczW rfl, hbase,
      Matrix.mul_smul,
      oracleMat_act dim s n (by omega) MK (writeBits (strideWires 0 1 n) j (fun _ => false))
        (decide (j = s)) (hsign _ (decide (j = s)) hy hmark),
      smul_smul]
  congr 1
  rw [gr_evalF_amp, valN_var grDefs (F+2) cx "x" j hcxx, toN_cast,
      gr_grvMark_value F cx s j hcxs hcxx]
  by_cases hje : j = s
  · rw [decide_eq_true hje, if_pos rfl, if_pos hje, hje]
    push_cast
    ring
  · rw [decide_eq_false hje, if_neg (by simp), if_neg hje]
    push_cast
    ring

/-! ## §O8 THE ROW, ONCE, AT A SYMBOLIC `n` -/

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE `groverOracle` ROW, KERNEL-PARAMETRIC.**  Everything that is about the ORACLE —
    the X-mask, the Σ, `grvMark` — is here, at a symbolic `n`; everything that is about the
    MULTI-CONTROLLED `Z` is in the `hsign` hypothesis.  Both arms of `mcz`'s compile-time
    `if n - 2 ≠ 0` are instantiations (§O9). -/
theorem groverOracle_correct_of_kernel (F : Nat) (c : Ctx) (dim n s anc : Nat)
    (K : BaseCom dim) (MK : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hK : ConjBy K MK)
    (hsign : ∀ (h : BasisFn) (b : Bool), (∀ p, p < n-2 → h (anc+p) = false) →
        (b = true ↔ ∀ i, i < n → h i = true) →
        MK * f_to_vec dim h = (if b then (-1:ℂ) else 1) • f_to_vec dim h)
    (hnc : c.lookupVar "n" = ((n : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (h2n : 2 ≤ n) (hslt : s < 2^n) (hanc : n ≤ anc) (hdim : anc + n ≤ dim) :
    specTriple grOracleReq grDefs (F+2) c dim
      (Com.useq (maskCom dim s n) (Com.useq K (maskCom dim s n))) := by
  refine specTriple_of_conjugation grOracleReq grDefs (F+2) c dim _
    ((maskMat dim s n * MK) * maskMat dim s n)
    (conjBy_useq (maskCom_conj dim s n) (conjBy_useq hK (maskCom_conj dim s n)))
    _ _ oracle_assumes oracle_ensures rfl ?_
  rw [oracle_binders]
  intro α
  have hbound : toN (SExpr.evalF grDefs (F+2) ({ c with amps := ("α", α) :: c.amps } : Ctx)
      (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))) = 2^n :=
    valN_toN (valN_pow grDefs (F+2) _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hnc))
  show ((maskMat dim s n * MK) * maskMat dim s n) * Ket.toVec grDefs (F+2) _ dim
      (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  exact oracle_branch F dim n s anc j _ MK hsign
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hsc)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using hac)
    (by simp [Ctx.withVar, Ctx.lookupVar])
    h2n hanc hdim (List.mem_range.mp hj) hslt

/-! ## §O9 THE TWO ARMS, AND THE ROW FROM THE CORPUS'S OWN LOWERING -/

theorem groverOracle_correct (F : Nat) (c : Ctx) (dim m0 s anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^(m0+3)) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grOracleReq grDefs (F+2) c dim
      (Com.useq (maskCom dim s (m0+3))
        (Com.useq (mczFullCom dim m0 anc) (maskCom dim s (m0+3)))) :=
  groverOracle_correct_of_kernel F c dim (m0+3) s anc _ (mczMat dim m0 anc)
    (mcz_conj dim m0 anc)
    (fun h b hy hb => mczMat_sign_bits dim m0 anc hanc hdim h (fun p hp => hy p (by omega)) b hb)
    hnc hsc hac (by omega) hslt hanc hdim

theorem groverOracle_correct_n2 (F : Nat) (c : Ctx) (dim s anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^2) (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim) :
    specTriple grOracleReq grDefs (F+2) c dim
      (Com.useq (maskCom dim s 2) (Com.useq (czCom dim 0 1) (maskCom dim s 2))) :=
  groverOracle_correct_of_kernel F c dim 2 s anc _
    (uc_eval (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
      : BaseUCom dim))
    (conjBy_embedU _)
    (fun h b _ hb => czMat_sign_bits dim (by omega) (by omega) h b hb)
    hnc hsc hac (by omega) hslt hanc hdim

theorem groverOracle_meets_its_spec (F : Nat) (c : Ctx) (dim m0 s anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^(m0+3)) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+12) env
            (Circ.call "groverOracle" [GExpr.lit (m0+3), GExpr.lit s, GExpr.lit anc]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple grOracleReq grDefs (F+2) c dim Cm := by
  rw [groverOracle_lower_G] at hC
  cases hC
  exact groverOracle_correct F c dim m0 s anc hnc hsc hac hslt hanc hdim

theorem groverOracle_meets_its_spec_n2 (F : Nat) (c : Ctx) (dim s anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^2) (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+12) env
            (Circ.call "groverOracle" [GExpr.lit 2, GExpr.lit s, GExpr.lit anc]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple grOracleReq grDefs (F+2) c dim Cm := by
  rw [groverOracle_lower_G_n2] at hC
  cases hC
  exact groverOracle_correct_n2 F c dim s anc hnc hsc hac hslt hanc hdim

/-! ## §O10 ANTI-VACUITY -/

/-- ⚠⚠ THE CIRCUIT SIDE: the oracle really is `-1` at the SEARCHED word `s` — so `oracleMat` is
    not the identity, the mask is not cancelling the sign, and the row is not a fixed-point
    claim. -/
theorem groverOracle_flips_the_marked_word (dim m0 s anc : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    ((maskMat dim s (m0+3) * mczMat dim m0 anc) * maskMat dim s (m0+3))
        * f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false))
      = (-1 : ℂ) • f_to_vec dim (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false)) := by
  have hrx : ∀ i, i < m0+3 →
      writeBits (strideWires 0 1 (m0+3)) s (fun _ => false) i = Nat.testBit s i := by
    intro i hi
    conv_lhs => rw [show i = 0 + 1*i from by omega]
    exact writeBits_stride_at 0 1 s (by omega) (m0+3) _ i hi
  have hy : ∀ p, p < m0+1 →
      maskFold s (m0+3) (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false)) (anc+p)
        = false := by
    intro p hp
    rw [maskFold_ge s _ (m0+3) (anc+p) (by omega),
        writeBits_stride_off 0 1 s (m0+3) _ (anc+p) (fun q hq => by omega)]
  have hall : ∀ i, i < m0+3 →
      maskFold s (m0+3) (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false)) i = true := by
    intro i hi
    rw [maskFold_at s _ (m0+3) i hi, hrx i hi]
    cases Nat.testBit s i <;> rfl
  have h := oracleMat_act dim s (m0+3) (by omega) (mczMat dim m0 anc)
      (writeBits (strideWires 0 1 (m0+3)) s (fun _ => false)) true
      (mczMat_sign_bits dim m0 anc hanc hdim _ hy true ⟨fun _ => hall, fun _ => rfl⟩)
  simpa using h

/-- one `<` conjunct of the parsed `requires`, from its two numeric values.  (`holds_le` §M16 is
    the `≤` companion; `groverOracle`'s `requires` is the first in the lane with a strict `<`.) -/
theorem holds_lt (de : DefEnv) (f : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de f c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de f c r = ((b : Nat) : ℂ))
    (hab : a < b) : SProp'.holds de f c (SProp'.cmp CmpOp.lt l r) := by
  simp only [SProp'.holds, hl, hr, toI_cast]
  show ((a : Nat) : ℤ) < ((b : Nat) : ℤ)
  exact_mod_cast hab

/-- ⚠⚠ **THE PARAMETER POINT, AND WHY IT IS REAL.**  `n = 4`, i.e. `m0 = 1`, so the AND-chain's
    `List.range m0` really has a cell (at `n = 3` it is the EMPTY fold and no chain cell would be
    exercised).  `s = 5 = 0b0101`, so the X-mask's compile-time `if` takes BOTH arms — `X` on wires
    1 and 3, nothing on wires 0 and 2 — and a mask that was constantly-`skip` or constantly-`X`
    would not be tested.  `anc = 4`, `dim = 8`. -/
abbrev grOracleWitCtx : Ctx :=
  { vars := [("n", ((4:Nat):ℂ)), ("s", ((5:Nat):ℂ)), ("anc", ((4:Nat):ℂ)),
             ("dim", ((8:Nat):ℂ))] }

theorem grOracleWit_mask_takes_both_arms :
    maskCell 8 5 0 = (Com.cskip : BaseCom 8) ∧ maskCell 8 5 1 = xCom 8 1 ∧
    maskCell 8 5 2 = (Com.cskip : BaseCom 8) ∧ maskCell 8 5 3 = xCom 8 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠⚠ THE LOAD-BEARING ANTI-VACUITY WITNESS: the lowering is PRODUCED here, not assumed, and the
    `Ctx` is CONSTRUCTED rather than hypothesised. -/
theorem groverOracle_row_holds_at_a_real_loop_cell :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt grGadgets [] 12 []
          (Circ.call "groverOracle" [GExpr.lit 4, GExpr.lit 5, GExpr.lit 4]
            MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple grOracleReq grDefs (0+2) grOracleWitCtx 8 C :=
  ⟨_, groverOracle_lower_G 8 1 5 4 0 [] [],
    groverOracle_meets_its_spec 0 grOracleWitCtx 8 1 5 4 rfl rfl rfl (by norm_num)
      (by omega) (by omega) 0 [] [] _ (groverOracle_lower_G 8 1 5 4 0 [] [])⟩

/-- …and the block's OWN precondition column — `∀α` binder and the `s < 2ⁿ` conjunct included —
    holds at that point. -/
theorem groverOracle_pre_holds_at_the_witness :
    grOracleReq.pre grDefs (0+2) grOracleWitCtx := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+2)
      { vars := [("n", ((4:Nat):ℂ)), ("s", ((5:Nat):ℂ)), ("anc", ((4:Nat):ℂ)),
                 ("dim", ((8:Nat):ℂ))], amps := ("α", g) :: [] } grOracleReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 4 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_lt _ _ _ _ _ 5 (2^4) (valN_var _ _ _ _ _ rfl)
           (valN_pow _ _ _ _ _ 2 4 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) (by norm_num),
         holds_le _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 8 8
           (valN_add _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

/-- the `n = 2` arm, at `s = 1`: the mask again takes both arms (`X` on wire 1 only). -/
abbrev grOracleWitCtx2 : Ctx :=
  { vars := [("n", ((2:Nat):ℂ)), ("s", ((1:Nat):ℂ)), ("anc", ((2:Nat):ℂ)),
             ("dim", ((4:Nat):ℂ))] }

theorem grOracleWit2_mask_takes_both_arms :
    maskCell 4 1 0 = (Com.cskip : BaseCom 4) ∧ maskCell 4 1 1 = xCom 4 1 :=
  ⟨rfl, rfl⟩

theorem groverOracle_n2_row_holds_with_the_lowering :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt grGadgets [] 12 []
          (Circ.call "groverOracle" [GExpr.lit 2, GExpr.lit 1, GExpr.lit 2]
            MapExpr.idM)).toBaseCom [] 4 [] 0 = some C
      ∧ specTriple grOracleReq grDefs (0+2) grOracleWitCtx2 4 C :=
  ⟨_, groverOracle_lower_G_n2 4 1 2 0 [] [],
    groverOracle_meets_its_spec_n2 0 grOracleWitCtx2 4 1 2 rfl rfl rfl (by norm_num)
      (by omega) (by omega) 0 [] [] _ (groverOracle_lower_G_n2 4 1 2 0 [] [])⟩

theorem groverOracle_n2_pre_holds_at_the_witness :
    grOracleReq.pre grDefs (0+2) grOracleWitCtx2 := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+2)
      { vars := [("n", ((2:Nat):ℂ)), ("s", ((1:Nat):ℂ)), ("anc", ((2:Nat):ℂ)),
                 ("dim", ((4:Nat):ℂ))], amps := ("α", g) :: [] } grOracleReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 2 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_lt _ _ _ _ _ 1 (2^2) (valN_var _ _ _ _ _ rfl)
           (valN_pow _ _ _ _ _ 2 2 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) (by norm_num),
         holds_le _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4
           (valN_add _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

#print axioms groverOracle_lower_G
#print axioms groverOracle_lower_G_n2
#print axioms groverOracle_correct_of_kernel
#print axioms groverOracle_correct
#print axioms groverOracle_correct_n2
#print axioms groverOracle_meets_its_spec
#print axioms groverOracle_meets_its_spec_n2
#print axioms groverOracle_flips_the_marked_word
#print axioms grvMark_flips_the_marked_amplitude
#print axioms groverOracle_row_holds_at_a_real_loop_cell
#print axioms groverOracle_pre_holds_at_the_witness
#print axioms groverOracle_n2_row_holds_with_the_lowering
#print axioms groverOracle_n2_pre_holds_at_the_witness


-- ================= groverDiffusion section =================


qparmspec_def grDiffReq from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog"
  for "groverDiffusion"

theorem grDiffReq_present :
    (grDiffReq.assumes.isSome && grDiffReq.ensures.isSome) = true := rfl

/-! ## §D0 the X cell and the X band -/

noncomputable abbrev xBandCom (dim n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) Com.cskip

theorem xBand_lower_G (dim n F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", 0+k) :: env)
          (Circ.X (GExpr.var "i"))) n).toBaseCom [] dim venv 0
      = some (xBandCom dim n) :=
  toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => by simpa [Nat.zero_add] using xLit_lower_G grGadgets dim (0+k) F (("i", 0+k) :: env) venv)
    n

theorem hBand_lower_G (dim n F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", 0+k) :: env)
          (Circ.H (GExpr.var "i"))) n).toBaseCom [] dim venv 0
      = some (FormalRV.QParam.Ex1.hBandCom dim 0 n) :=
  FormalRV.QParam.Ex1.toBaseCom_unrollAsc_H [] dim 0 venv 0 n

/-! ## §D1 THE LOWERING -/

noncomputable abbrev mczCom (dim m0 anc : Nat) : BaseCom dim :=
  Com.useq (mczChainCom dim m0 anc)
    (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))

noncomputable abbrev gdCom (dim n : Nat) (M : BaseCom dim) : BaseCom dim :=
  Com.useq (FormalRV.QParam.Ex1.hBandCom dim 0 n)
    (Com.useq (xBandCom dim n)
      (Com.useq M (Com.useq (xBandCom dim n) (FormalRV.QParam.Ex1.hBandCom dim 0 n))))

theorem groverDiffusion_lower_G (dim m0 anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+12) env
        (Circ.call "groverDiffusion" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gdCom dim (m0+3) (mczCom dim m0 anc)) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+9) (("i", 0+k) :: env)
              (Circ.H (GExpr.var "i"))) (m0+3))
          (Circ.seq
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt grGadgets [] (F+8) (("i", 0+k) :: env)
                (Circ.X (GExpr.var "i"))) (m0+3))
            (Circ.seq
              (FormalRV.QParam.elabAt grGadgets [] (F+8) env
                (Circ.call "mcz" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM))
              (Circ.seq
                (FormalRV.QParam.unrollAsc
                  (fun k => FormalRV.QParam.elabAt grGadgets [] (F+6) (("i", 0+k) :: env)
                    (Circ.X (GExpr.var "i"))) (m0+3))
                (FormalRV.QParam.unrollAsc
                  (fun k => FormalRV.QParam.elabAt grGadgets [] (F+6) (("i", 0+k) :: env)
                    (Circ.H (GExpr.var "i"))) (m0+3)))))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ (hBand_lower_G dim (m0+3) (F+8) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ (xBand_lower_G dim (m0+3) (F+7) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ (mcz_lower_G dim m0 anc F env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _ (xBand_lower_G dim (m0+3) (F+5) env venv)
    (hBand_lower_G dim (m0+3) (F+5) env venv)

/-! ## §D2 the X BAND, as a matrix and as a basis permutation -/

noncomputable def xBandMat (dim n : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  (List.range n).foldl (fun m k => uc_eval (BaseUCom.X k : BaseUCom dim) * m) 1

theorem xBand_conj (dim n : Nat) : ConjBy (xBandCom dim n) (xBandMat dim n) :=
  conjBy_foldl _ _ (fun _ => conjBy_embedU _) _ _ _ conjBy_cskip

def xbAct (n : Nat) (g : BasisFn) : BasisFn :=
  (List.range n).foldl (fun h k => update h k (!h k)) g

theorem xBand_act (dim n : Nat) (hn : n ≤ dim) : PermAct (xBandMat dim n) (xbAct n) :=
  permAct_foldl _ _ (List.range n)
    (fun k hk => permAct_x k (by have := List.mem_range.mp hk; omega)) 1 id permAct_one

theorem xbAct_succ (n : Nat) (g : BasisFn) :
    xbAct (n+1) g = update (xbAct n g) n (!(xbAct n g n)) := by
  unfold xbAct
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem xbAct_off (g : BasisFn) : ∀ (n w : Nat), n ≤ w → xbAct n g w = g w := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ p ih =>
      intro w hw
      rw [xbAct_succ, update_neq _ _ _ _ (by omega)]
      exact ih w (by omega)

theorem xbAct_at (g : BasisFn) : ∀ (n w : Nat), w < n → xbAct n g w = !(g w) := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ p ih =>
      intro w hw
      rw [xbAct_succ]
      by_cases hwp : w = p
      · rw [hwp, update_eq, xbAct_off g p p (le_refl _)]
      · rw [update_neq _ _ _ _ hwp]
        exact ih w (by omega)

theorem xbAct_involutive (n : Nat) (g : BasisFn) : xbAct n (xbAct n g) = g := by
  funext w
  by_cases hw : w < n
  · rw [xbAct_at _ n w hw, xbAct_at _ n w hw, Bool.not_not]
  · rw [xbAct_off _ n w (by omega), xbAct_off _ n w (by omega)]

theorem xbAct_offBandZero (n : Nat) (g : BasisFn) (hg : ∀ w, n ≤ w → g w = false) :
    ∀ w, n ≤ w → xbAct n g w = false := by
  intro w hw
  rw [xbAct_off g n w hw]
  exact hg w hw

/-! ## §D3 an OFF-BAND-ZERO label IS a `bandAssign` -/

def bandIdx (n : Nat) (g : BasisFn) : Nat := funbool_to_nat n (fun j => g (n - 1 - j))

theorem bandIdx_lt (n : Nat) (g : BasisFn) : bandIdx n g < 2 ^ n :=
  funbool_to_nat_lt n _

theorem testBit_bandIdx (n : Nat) (g : BasisFn) (i : Nat) (hi : i < n) :
    Nat.testBit (bandIdx n g) i = g i := by
  rw [bandIdx, funbool_to_nat_testBit n _ i hi]
  exact congrArg g (by omega)

theorem bandAssign_bandIdx (n : Nat) (g : BasisFn) (hg : ∀ w, n ≤ w → g w = false) :
    FormalRV.QParam.Ex1.bandAssign 0 n (bandIdx n g) = g := by
  funext j
  simp only [FormalRV.QParam.Ex1.bandAssign]
  by_cases hj : j < n
  · rw [if_pos ⟨by omega, by omega⟩, show j - 0 = j from by omega]
    exact testBit_bandIdx n g j hj
  · rw [if_neg (by omega)]
    exact (hg j (by omega)).symm

/-! ## §D4 the X-MASKED `mcz` IS THE ZERO-REFLECTION -/

noncomputable def gdMid (dim n m0 anc : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  xBandMat dim n * mczMat dim m0 anc * xBandMat dim n

/-- ⚠ `MidSpecOffBandZero`'s `±1` is at **ℤ** (`zsmul`); the corpus's `mczMat_on_input_band`
    delivers a **ℂ** scalar.  This is the one-line bridge. -/
theorem zsmul_pm_one {dim : Nat} (P : Prop) [Decidable P]
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (if P then (-1 : ℤ) else 1) • v = (if P then (-1 : ℂ) else 1) • v := by
  by_cases h : P <;> simp [h]

/-- the marked word of the X-masked chain is the **all-zero** band word. -/
theorem gd_sign_iff (m0 : Nat) (g : BasisFn) :
    bandIdx (m0+3) (xbAct (m0+3) g) = 2 ^ (m0+3) - 1 ↔ ∀ i, i < m0+3 → g (0+i) = false := by
  constructor
  · intro h i hi
    have hb : Nat.testBit (bandIdx (m0+3) (xbAct (m0+3) g)) i = true := by
      rw [h]; exact lowBits_of_eq (m0+3) i hi
    rw [testBit_bandIdx (m0+3) _ i hi, xbAct_at g (m0+3) i hi] at hb
    rw [show 0 + i = i from by omega]
    exact Bool.not_eq_true' .. |>.mp hb
  · intro h
    refine allLowBits_eq (m0+3) _ (bandIdx_lt _ _) (fun i hi => ?_)
    rw [testBit_bandIdx (m0+3) _ i hi, xbAct_at g (m0+3) i hi,
        show g i = g (0+i) from congrArg g (by omega), h i hi]
    rfl

theorem gd_midSpec (dim m0 anc : Nat) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    FormalRV.QParamSpec.GroverMcz.MidSpecOffBandZero dim 0 (m0+3) (gdMid dim (m0+3) m0 anc) := by
  intro g hg
  have hg' : ∀ w, m0+3 ≤ w → g w = false := fun w hw => hg w (by omega)
  have hxg : ∀ w, m0+3 ≤ w → xbAct (m0+3) g w = false := xbAct_offBandZero (m0+3) g hg'
  have hba : FormalRV.QParam.Ex1.bandAssign 0 (m0+3) (bandIdx (m0+3) (xbAct (m0+3) g))
      = xbAct (m0+3) g := bandAssign_bandIdx (m0+3) _ hxg
  have hw : writeBits (strideWires 0 1 (m0+3)) (bandIdx (m0+3) (xbAct (m0+3) g)) (fun _ => false)
      = xbAct (m0+3) g := by
    rw [writeBits_range_base 0 (m0+3) _]; exact hba
  show xBandMat dim (m0+3) * mczMat dim m0 anc * xBandMat dim (m0+3) * f_to_vec dim g = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, xBand_act dim (m0+3) (by omega) g, ← hw,
      mczMat_on_input_band dim m0 anc _ hanc hdim (bandIdx_lt _ _), Matrix.mul_smul, hw,
      xBand_act dim (m0+3) (by omega) (xbAct (m0+3) g), xbAct_involutive, zsmul_pm_one]
  by_cases hc : bandIdx (m0+3) (xbAct (m0+3) g) = 2 ^ (m0+3) - 1
  · rw [if_pos hc, if_pos ((gd_sign_iff m0 g).mp hc)]
  · rw [if_neg hc, if_neg (fun hcon => hc ((gd_sign_iff m0 g).mpr hcon))]

/-! ## §D5 the WHOLE `groverDiffusion` MATRIX -/

noncomputable def gdMat (dim n m0 anc : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  FormalRV.QParam.Ex1.bandMat dim 0 n * gdMid dim n m0 anc
    * FormalRV.QParam.Ex1.bandMat dim 0 n

theorem gd_conj (dim m0 anc : Nat) :
    ConjBy (gdCom dim (m0+3) (mczCom dim m0 anc)) (gdMat dim (m0+3) m0 anc) := by
  have h := conjBy_useq (FormalRV.QParam.Ex1.c_eval_hBandCom dim 0 (m0+3))
    (conjBy_useq (xBand_conj dim (m0+3))
      (conjBy_useq (mcz_conj dim m0 anc)
        (conjBy_useq (xBand_conj dim (m0+3))
          (FormalRV.QParam.Ex1.c_eval_hBandCom dim 0 (m0+3)))))
  intro ρ
  rw [h ρ]
  simp only [gdMat, gdMid, Matrix.mul_assoc]

/-! ## §D6 the DIFFUSION on ONE band word — `bandSpan_holds` + the restricted middle -/

theorem gdMat_on_input_band (dim m0 anc j : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) (hj : j < 2 ^ (m0+3)) :
    gdMat dim (m0+3) m0 anc * f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 (m0+3) j)
      = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 (m0+3) j)
        - ((2 : ℂ) / ((2 : ℂ) ^ (m0+3))) •
            ∑ y ∈ Finset.range (2 ^ (m0+3)),
              f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 (m0+3) y) := by
  obtain ⟨cf, hcf⟩ := FormalRV.QParamSpec.Grover.L1.BandSpanProof.bandSpan_holds
    dim 0 (m0+3) j (by omega) hj
  exact FormalRV.QParamSpec.GroverMcz.diffusion_from_bandSpan_clean dim 0 (m0+3) (by omega)
    (gdMid dim (m0+3) m0 anc) (gd_midSpec dim m0 anc hanc hdim) j hj cf hcf

/-! ## §D7 `grvNegDiffuse`, AS A VALUE -/

/-- ⚠ `QParamEval` ships `evalF_mul_any`/`evalF_sub_any`/`evalF_neg_any` but NO `div` arm. -/
theorem gr_evalF_div (F : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF grDefs F c (SExpr.div a b)
      = SExpr.evalF grDefs F c a / SExpr.evalF grDefs F c b := by
  simp only [SExpr.evalF]

/-- the parsed `Σ y < 2ⁿ . α(y)`, as a number. -/
def ampSum (c : Ctx) (N : Nat) : ℂ :=
  (List.range N).foldl (fun acc k => acc + c.lookupAmp "α" k) 0

theorem gr_grvDiffuse_lookup : grDefs.find? (fun p => p.1 == "grvDiffuse")
    = some ("grvDiffuse",
        { params := ["n","α"], second := ["x"],
          body := SExpr.sub
            (SExpr.div
              (SExpr.mul (.lit 2)
                (SExpr.sum "y" (SExpr.pow (.lit 2) (.var "n")) (SExpr.amp "α" (.var "y"))))
              (SExpr.pow (.lit 2) (.var "n")))
            (SExpr.amp "α" (.var "x")) }) := rfl

theorem gr_grvNegDiffuse_lookup : grDefs.find? (fun p => p.1 == "grvNegDiffuse")
    = some ("grvNegDiffuse",
        { params := ["n","α"], second := ["x"],
          body := SExpr.neg
            (SExpr.appFun "grvDiffuse" [.var "n", .var "α"] (.var "x")) }) := rfl

theorem gr_grvDiffuse_unfold (F : Nat) (c : Ctx) (N A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "grvDiffuse" [N, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("n", SExpr.evalF grDefs F c N),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          (SExpr.sub
            (SExpr.div
              (SExpr.mul (.lit 2)
                (SExpr.sum "y" (SExpr.pow (.lit 2) (.var "n")) (SExpr.amp "α" (.var "y"))))
              (SExpr.pow (.lit 2) (.var "n")))
            (SExpr.amp "α" (.var "x"))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvDiffuse_lookup]
  rfl

theorem gr_grvNegDiffuse_unfold (F : Nat) (c : Ctx) (N A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "grvNegDiffuse" [N, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("n", SExpr.evalF grDefs F c N),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          (SExpr.neg (SExpr.appFun "grvDiffuse" [.var "n", .var "α"] (.var "x"))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvNegDiffuse_lookup]
  rfl

/-- the `Σ` arm of the corpus's `grvDiffuse` body, over the AMPLITUDE family. -/
theorem gr_ampSum_value (F : Nat) (c : Ctx) (bd : SExpr) (N : Nat)
    (hbd : toN (SExpr.evalF grDefs F c bd) = N) :
    SExpr.evalF grDefs F c (SExpr.sum "y" bd (SExpr.amp "α" (SExpr.var "y")))
      = ampSum c N := by
  have hcell : ∀ k : Nat,
      SExpr.evalF grDefs F (c.withVar "y" ((k : Nat) : ℂ)) (SExpr.amp "α" (SExpr.var "y"))
        = c.lookupAmp "α" k := by
    intro k
    rw [gr_evalF_amp, valN_var grDefs F (c.withVar "y" ((k : Nat) : ℂ)) "y" k
          (by simp [Ctx.withVar, Ctx.lookupVar]), toN_cast]
    rfl
  rw [evalF_sum_any, hbd]
  simp only [hcell, ampSum]

set_option maxHeartbeats 1000000 in
theorem gr_grvNegDiffuse_value (F : Nat) (c : Ctx) (n j : Nat)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.appFun "grvNegDiffuse" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
      = c.lookupAmp "α" j
        - 2 * ampSum c (2 ^ n) / ((2 ^ n : Nat) : ℂ) := by
  have hf2 : F + 2 = (F + 1) + 1 := by omega
  rw [hf2, gr_grvNegDiffuse_unfold (F+1) c (SExpr.var "n") (SExpr.var "α") (SExpr.var "x"),
      valN_var grDefs (F+1) c "x" j hx, valN_var grDefs (F+1) c "n" n hn]
  set av : ℂ := SExpr.evalF grDefs (F+1) c (SExpr.var "α") with hav
  set c1 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("n", ((n:Nat):ℂ)), ("α", av)] ++ c.vars }
    with hc1
  have hc1x : c1.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc1n : c1.lookupVar "n" = ((n:Nat):ℂ) := rfl
  rw [evalF_neg_any,
      gr_grvDiffuse_unfold F c1 (SExpr.var "n") (SExpr.var "α") (SExpr.var "x"),
      valN_var grDefs F c1 "x" j hc1x, valN_var grDefs F c1 "n" n hc1n]
  set av2 : ℂ := SExpr.evalF grDefs F c1 (SExpr.var "α") with hav2
  set c2 : Ctx := { c1 with vars := [("x", ((j:Nat):ℂ)), ("n", ((n:Nat):ℂ)), ("α", av2)] ++ c1.vars }
    with hc2
  have hc2x : c2.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc2n : c2.lookupVar "n" = ((n:Nat):ℂ) := rfl
  have hc2a : c2.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hP : SExpr.evalF grDefs F c2 (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))
      = ((2 ^ n : Nat) : ℂ) :=
    valN_pow grDefs F c2 _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc2n)
  have hS : SExpr.evalF grDefs F c2
      (SExpr.sum "y" (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.amp "α" (SExpr.var "y")))
      = ampSum c (2 ^ n) := by
    rw [gr_ampSum_value F c2 _ (2 ^ n) (valN_toN hP)]
    rfl
  rw [evalF_sub_any, gr_evalF_div, evalF_mul_any, hS, hP, valN_lit, gr_evalF_amp,
      valN_var grDefs F c2 "x" j hc2x, toN_cast, hc2a]
  ring

/-! ## §D8 the PINS -/

theorem groverDiffusion_binders : grDiffReq.binders = [("α", none)] := rfl

theorem groverDiffusion_assumes : grDiffReq.assumes
    = some { ket := mczKet (SExpr.amp "α" (SExpr.var "x")) } := rfl

theorem groverDiffusion_ensures : grDiffReq.ensures
    = some { ket := mczKet (SExpr.appFun "grvNegDiffuse"
        [SExpr.var "n", SExpr.var "α"] (SExpr.var "x")) } := rfl

/-! ## §D9 the parsed WRITER is the band word `bandAssign 0 n j` -/

theorem gd_writer_basis (F : Nat) (n anc j : Nat) (cx : Ctx)
    (hcxn : cx.lookupVar "n" = ((n : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (hn : 2 ≤ n) (hanc : n ≤ anc) :
    basisOf grDefs F cx mczW (fun _ => false)
      = FormalRV.QParam.Ex1.bandAssign 0 n j := by
  have hwX : Band.wires grDefs F cx acXBand = strideWires 0 1 n :=
    wires_range2 grDefs _ cx _ _ 0 n (valN_lit _ _ _ _)
      (by rw [show 0 + n = n from by omega]; exact valN_var _ _ _ _ _ hcxn)
  have hwY : Band.wires grDefs F cx acYBand = strideWires anc 1 (n-2) :=
    wires_range2 grDefs _ cx _ _ anc (n-2) (valN_var _ _ _ _ _ hcxa)
      (by rw [show anc + (n-2) = anc + n - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+n) 2
            (valN_add _ _ _ _ _ anc n (valN_var _ _ _ _ _ hcxa) (valN_var _ _ _ _ _ hcxn))
            (valN_lit _ _ _ _) (by omega))
  have hagree : ∀ w ∈ Band.wires grDefs F cx acYBand,
      basisOf grDefs F cx (Writer.ketE (SExpr.var "x") acXBand) (fun _ => false) w = false := by
    intro w hw
    rw [hwY] at hw
    have hw' : w ∈ (List.range (n-2)).map (fun p => anc + 1*p) := hw
    have hge : anc ≤ w := by
      rcases List.mem_map.mp hw' with ⟨p, _, hp⟩
      omega
    show writeBits (Band.wires grDefs F cx acXBand)
        (toN (SExpr.evalF grDefs F cx (SExpr.var "x"))) (fun _ => false) w = false
    rw [hwX, writeBits_stride_off 0 1 _ n _ w (fun p hp => by omega)]
  rw [basisOf_tensor_ketConst_of_agrees grDefs F cx
      (Writer.ketE (SExpr.var "x") acXBand) false acYBand (fun _ => false) hagree]
  show writeBits (Band.wires grDefs F cx acXBand)
      (toN (SExpr.evalF grDefs F cx (SExpr.var "x"))) (fun _ => false) = _
  rw [hwX, valN_toN (valN_var grDefs F cx "x" j hcxx)]
  exact writeBits_range_base 0 n j

theorem gd_toVec_branch (F : Nat) (dim n anc j : Nat) (cx : Ctx) (e : SExpr)
    (hcxn : cx.lookupVar "n" = ((n : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (hn : 2 ≤ n) (hanc : n ≤ anc) :
    Ket.toVec grDefs F cx dim (Ket.smul e (Ket.w mczW))
      = SExpr.evalF grDefs F cx e
        • f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j) := by
  rw [toVec_smul, toVec_of_isBasis grDefs F cx dim mczW rfl,
      gd_writer_basis F n anc j cx hcxn hcxa hcxx hn hanc]

/-! ## §D10 the Σ ALGEBRA — the one step that is NOT per-branch -/

theorem foldl_add_eq_sum (f : Nat → ℂ) : ∀ N : Nat,
    (List.range N).foldl (fun acc k => acc + f k) 0 = ∑ j ∈ Finset.range N, f j := by
  intro N
  induction N with
  | zero => rfl
  | succ p ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Finset.sum_range_succ]

/-- ★★★★★ **THE DIFFUSION IS NOT DIAGONAL, SO THE ROW CANNOT CLOSE BRANCHWISE.**  Every branch's
    image carries the WHOLE band sum; this is the one identity that puts them back together. -/
theorem gd_sum_identity {dim : Nat} (N : Nat) (a : Nat → ℂ)
    (v : Nat → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (K : ℂ) :
    ∑ j ∈ Finset.range N, a j • (v j - K • ∑ y ∈ Finset.range N, v y)
      = ∑ j ∈ Finset.range N, ((a j - (∑ i ∈ Finset.range N, a i) * K) • v j) := by
  simp only [smul_sub, smul_smul, sub_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
      ← Finset.sum_mul]

/-! ## §D11 THE ROW -/

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE `groverDiffusion` DRIVER.**  Every step that is about the PARSE — the `∀α`
    binder, the `Σ x < 2ⁿ`, the parsed writer, the `grvNegDiffuse` value chain — is discharged
    here, at an ARBITRARY `n ≥ 2` and an ARBITRARY matrix.  A caller owes exactly two facts: the
    circuit conjugates by `M`, and `M` reflects about the band's uniform vector.  Both arms of the
    inner `mcz`'s compile-time `if` are then two-line corollaries. -/
theorem groverDiffusion_row_of_matrix (F : Nat) (c : Ctx) (dim n anc : Nat) (C : BaseCom dim)
    (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hconj : ConjBy C M)
    (hn : 2 ≤ n) (hanc : n ≤ anc)
    (hact : ∀ j, j < 2 ^ n →
      M * f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
        = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
          - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
              ∑ y ∈ Finset.range (2 ^ n), f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n y))
    (hnc : c.lookupVar "n" = ((n : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ)) :
    specTriple grDiffReq grDefs (F+2) c dim C := by
  refine specTriple_of_conjugation grDiffReq grDefs (F+2) c dim _ M
    hconj _ _ groverDiffusion_assumes groverDiffusion_ensures rfl ?_
  rw [groverDiffusion_binders]
  intro α
  have hbound : toN (SExpr.evalF grDefs (F+2)
      ({ c with amps := ("α", α) :: c.amps } : Ctx) (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
      = 2 ^ n :=
    valN_toN (valN_pow grDefs (F+2) _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hnc))
  show M * Ket.toVec grDefs (F+2)
      ({ c with amps := ("α", α) :: c.amps } : Ctx) dim
      (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum,
      ← finset_range_sum_eq_list, ← finset_range_sum_eq_list]
  have hn' : ∀ j : Nat, ((({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x"
      ((j : Nat) : ℂ)) : Ctx).lookupVar "n" = ((n : Nat) : ℂ) := fun _ => by
    simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have ha' : ∀ j : Nat, ((({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x"
      ((j : Nat) : ℂ)) : Ctx).lookupVar "anc" = ((anc : Nat) : ℂ) := fun _ => by
    simpa [Ctx.withVar, Ctx.lookupVar] using hac
  have hx' : ∀ j : Nat, ((({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x"
      ((j : Nat) : ℂ)) : Ctx).lookupVar "x" = ((j : Nat) : ℂ) := fun _ => by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hamp : ∀ j : Nat, ((({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x"
      ((j : Nat) : ℂ)) : Ctx).lookupAmp "α" = α := fun _ => rfl
  have hLb : ∀ j ∈ Finset.range (2 ^ n),
      M * Ket.toVec grDefs (F+2)
          (({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x" ((j : Nat) : ℂ)) dim
          (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
        = α j • (f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
            - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
                ∑ y ∈ Finset.range (2 ^ n),
                  f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n y)) := by
    intro j hj
    rw [gd_toVec_branch (F+2) dim n anc j _ _ (hn' j) (ha' j) (hx' j) hn hanc, Matrix.mul_smul,
        hact j (Finset.mem_range.mp hj)]
    congr 1
    rw [gr_evalF_amp, valN_var grDefs (F+2) _ "x" j (hx' j), toN_cast, hamp j]
  have hRb : ∀ j ∈ Finset.range (2 ^ n),
      Ket.toVec grDefs (F+2)
          (({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x" ((j : Nat) : ℂ)) dim
          (Ket.smul (SExpr.appFun "grvNegDiffuse"
            [SExpr.var "n", SExpr.var "α"] (SExpr.var "x")) (Ket.w mczW))
        = (α j - (∑ i ∈ Finset.range (2 ^ n), α i) * ((2 : ℂ) / ((2 : ℂ) ^ n)))
          • f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j) := by
    intro j _
    rw [gd_toVec_branch (F+2) dim n anc j _ _ (hn' j) (ha' j) (hx' j) hn hanc,
        gr_grvNegDiffuse_value F _ n j (hn' j) (hx' j)]
    congr 1
    simp only [ampSum, hamp j, foldl_add_eq_sum]
    have h2 : ((2 ^ n : Nat) : ℂ) = (2 : ℂ) ^ n := by push_cast; ring
    rw [h2]
    ring
  rw [Finset.sum_congr rfl hLb, Finset.sum_congr rfl hRb]
  exact gd_sum_identity (2 ^ n) α _ _

/-- the row at `n ≥ 3` — the arm where the inner `mcz` takes its AND-chain branch. -/
theorem groverDiffusion_correct (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grDiffReq grDefs (F+2) c dim (gdCom dim (m0+3) (mczCom dim m0 anc)) :=
  groverDiffusion_row_of_matrix F c dim (m0+3) anc _ (gdMat dim (m0+3) m0 anc) (gd_conj dim m0 anc)
    (by omega) hanc (fun j hj => gdMat_on_input_band dim m0 anc j hanc hdim hj) hnc hac

/-! ## §D12 the row, FROM THE CORPUS'S OWN LOWERING -/

theorem groverDiffusion_meets_its_spec (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+12) env
            (Circ.call "groverDiffusion" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grDiffReq grDefs (F+2) c dim Cm := by
  rw [groverDiffusion_lower_G] at hC
  cases hC
  exact groverDiffusion_correct F c dim m0 anc hnc hac hanc hdim

/-! ## §D13 …AT A WITNESS WHERE EVERY LOOP IN THE GADGET REALLY RUNS

⚠ `n = 3` (`m0 = 0`) would already exercise the two H bands and the two X bands (3 cells each),
but the `mcz` it wraps degenerates there: its AND-chain fold is `List.range 0`.  `n = 4` runs
every loop in the block — 4 H cells, 4 X cells, one AND-chain cell, one reverse cell — and the
`Σ x < 2⁴` of the assumes/ensures has 16 branches. -/

abbrev gdiffWitCtx : Ctx :=
  { vars := [("n", ((4:Nat):ℂ)), ("anc", ((4:Nat):ℂ)), ("dim", ((8:Nat):ℂ))] }

theorem groverDiffusion_row_holds_at_a_real_loop_cell :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt grGadgets [] (0+12) []
          (Circ.call "groverDiffusion" [GExpr.lit 4, GExpr.lit 4] MapExpr.idM)).toBaseCom
            [] 8 [] 0 = some C
      ∧ specTriple grDiffReq grDefs (0+2) gdiffWitCtx 8 C :=
  ⟨_, groverDiffusion_lower_G 8 1 4 0 [] [],
    groverDiffusion_meets_its_spec 0 gdiffWitCtx 8 1 4 rfl rfl (by omega) (by omega) 0 [] [] _
      (groverDiffusion_lower_G 8 1 4 0 [] [])⟩

/-- …and the block's OWN precondition column — `∀α` binder included — holds at that point. -/
theorem groverDiffusion_pre_holds_at_a_real_loop_cell : grDiffReq.pre grDefs (0+2) gdiffWitCtx := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+2)
      { vars := [("n", ((4:Nat):ℂ)), ("anc", ((4:Nat):ℂ)), ("dim", ((8:Nat):ℂ))],
        amps := ("α", g) :: [] } grDiffReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 4 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 8 8
           (valN_add _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

/-! ## §D14 THE OTHER ARM — `n = 2`, where the inner `mcz` is a bare `CZ(0,1)`

`groverDiffusion`'s `requires` is `2 ≤ n`, and at `n = 2` the `mcz` it wraps compiles to
`CZ(0, 1)` with no ancilla at all.  Stating the row only at `n = m0+3` would leave a third of the
`requires` unproved, so the second arm is discharged here from the SAME driver.  ★ Note it needs
NO off-band-zero hypothesis: the bare `CZ` is diagonal on every label, so this arm inhabits the
FULL middle spec and `MidSpecOffBandZero` is obtained by forgetting the hypothesis. -/

noncomputable def czMat (dim a b : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  uc_eval (FormalRV.SQIRPort.controlled_Rz a b (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
    : BaseUCom dim)

noncomputable def gdMid2 (dim : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  xBandMat dim 2 * czMat dim 0 1 * xBandMat dim 2

noncomputable def gdMat2 (dim : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  FormalRV.QParam.Ex1.bandMat dim 0 2 * gdMid2 dim * FormalRV.QParam.Ex1.bandMat dim 0 2

theorem groverDiffusion_lower_G_n2 (dim anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+12) env
        (Circ.call "groverDiffusion" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gdCom dim 2 (czCom dim 0 1)) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+9) (("i", 0+k) :: env)
              (Circ.H (GExpr.var "i"))) 2)
          (Circ.seq
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt grGadgets [] (F+8) (("i", 0+k) :: env)
                (Circ.X (GExpr.var "i"))) 2)
            (Circ.seq
              (FormalRV.QParam.elabAt grGadgets [] (F+8) env
                (Circ.call "mcz" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM))
              (Circ.seq
                (FormalRV.QParam.unrollAsc
                  (fun k => FormalRV.QParam.elabAt grGadgets [] (F+6) (("i", 0+k) :: env)
                    (Circ.X (GExpr.var "i"))) 2)
                (FormalRV.QParam.unrollAsc
                  (fun k => FormalRV.QParam.elabAt grGadgets [] (F+6) (("i", 0+k) :: env)
                    (Circ.H (GExpr.var "i"))) 2))))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ (hBand_lower_G dim 2 (F+8) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ (xBand_lower_G dim 2 (F+7) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ (mcz_lower_G_n2 dim anc F env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _ (xBand_lower_G dim 2 (F+5) env venv)
    (hBand_lower_G dim 2 (F+5) env venv)

theorem gd_conj_n2 (dim : Nat) : ConjBy (gdCom dim 2 (czCom dim 0 1)) (gdMat2 dim) := by
  have h := conjBy_useq (FormalRV.QParam.Ex1.c_eval_hBandCom dim 0 2)
    (conjBy_useq (xBand_conj dim 2)
      (conjBy_useq (conjBy_embedU (FormalRV.SQIRPort.controlled_Rz 0 1
          (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom dim))
        (conjBy_useq (xBand_conj dim 2)
          (FormalRV.QParam.Ex1.c_eval_hBandCom dim 0 2))))
  intro ρ
  rw [h ρ]
  simp only [gdMat2, gdMid2, czMat, Matrix.mul_assoc]

theorem gd_midSpec_n2 (dim : Nat) (hdim : 2 ≤ dim) :
    FormalRV.QParamSpec.GroverMcz.MidSpecOffBandZero dim 0 2 (gdMid2 dim) := by
  intro g _
  show xBandMat dim 2 * czMat dim 0 1 * xBandMat dim 2 * f_to_vec dim g = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, xBand_act dim 2 hdim g, czMat,
      czU_act 0 1 (by omega) (by omega) (by omega) (xbAct 2 g), Matrix.mul_smul,
      xBand_act dim 2 hdim (xbAct 2 g), xbAct_involutive, zsmul_pm_one]
  have h0 : xbAct 2 g 0 = !(g 0) := xbAct_at g 2 0 (by omega)
  have h1 : xbAct 2 g 1 = !(g 1) := xbAct_at g 2 1 (by omega)
  have hiff : (xbAct 2 g 0 = true ∧ xbAct 2 g 1 = true) ↔ (∀ i, i < 2 → g (0+i) = false) := by
    constructor
    · rintro ⟨ha, hb⟩ i hi
      rw [h0] at ha
      rw [h1] at hb
      simp only [Nat.zero_add]
      interval_cases i
      · simpa using ha
      · simpa using hb
    · intro h
      have ha := h 0 (by omega)
      have hb := h 1 (by omega)
      simp only [Nat.zero_add] at ha hb
      exact ⟨by rw [h0, ha]; rfl, by rw [h1, hb]; rfl⟩
  by_cases hcc : xbAct 2 g 0 = true ∧ xbAct 2 g 1 = true
  · rw [if_pos hcc, if_pos (hiff.mp hcc)]
  · rw [if_neg hcc, if_neg (fun hcon => hcc (hiff.mpr hcon))]

theorem gdMat2_on_input_band (dim j : Nat) (hdim : 2 ≤ dim) (hj : j < 2 ^ 2) :
    gdMat2 dim * f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 2 j)
      = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 2 j)
        - ((2 : ℂ) / ((2 : ℂ) ^ 2)) •
            ∑ y ∈ Finset.range (2 ^ 2),
              f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 2 y) := by
  obtain ⟨cf, hcf⟩ := FormalRV.QParamSpec.Grover.L1.BandSpanProof.bandSpan_holds
    dim 0 2 j (by omega) hj
  exact FormalRV.QParamSpec.GroverMcz.diffusion_from_bandSpan_clean dim 0 2 (by omega)
    (gdMid2 dim) (gd_midSpec_n2 dim hdim) j hj cf hcf

theorem groverDiffusion_correct_n2 (F : Nat) (c : Ctx) (dim anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim) :
    specTriple grDiffReq grDefs (F+2) c dim (gdCom dim 2 (czCom dim 0 1)) :=
  groverDiffusion_row_of_matrix F c dim 2 anc _ (gdMat2 dim) (gd_conj_n2 dim) (by omega) hanc
    (fun j hj => gdMat2_on_input_band dim j (by omega) hj) hnc hac

theorem groverDiffusion_meets_its_spec_n2 (F : Nat) (c : Ctx) (dim anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+12) env
            (Circ.call "groverDiffusion" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grDiffReq grDefs (F+2) c dim Cm := by
  rw [groverDiffusion_lower_G_n2] at hC
  cases hC
  exact groverDiffusion_correct_n2 F c dim anc hnc hac hanc hdim

abbrev gdiffWitCtx2 : Ctx :=
  { vars := [("n", ((2:Nat):ℂ)), ("anc", ((2:Nat):ℂ)), ("dim", ((4:Nat):ℂ))] }

theorem groverDiffusion_n2_row_holds_with_the_lowering :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt grGadgets [] (0+12) []
          (Circ.call "groverDiffusion" [GExpr.lit 2, GExpr.lit 2] MapExpr.idM)).toBaseCom
            [] 4 [] 0 = some C
      ∧ specTriple grDiffReq grDefs (0+2) gdiffWitCtx2 4 C :=
  ⟨_, groverDiffusion_lower_G_n2 4 2 0 [] [],
    groverDiffusion_meets_its_spec_n2 0 gdiffWitCtx2 4 2 rfl rfl (by omega) (by omega) 0 [] [] _
      (groverDiffusion_lower_G_n2 4 2 0 [] [])⟩

theorem groverDiffusion_n2_pre_holds_at_the_witness : grDiffReq.pre grDefs (0+2) gdiffWitCtx2 := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+2)
      { vars := [("n", ((2:Nat):ℂ)), ("anc", ((2:Nat):ℂ)), ("dim", ((4:Nat):ℂ))],
        amps := ("α", g) :: [] } grDiffReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 2 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4
           (valN_add _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

/-! ## §D15 ⚠⚠ THE TWO ANTI-VACUITY CONTROLS

The row is an EQUALITY between two states, and an equality is cheap if either side is secretly
the identity.  Both sides are checked here: the middle really carries `-1` at the all-zero band
word (so `gdMid` is a reflection, not `I`), and the parsed `ensures` amplitude really differs from
the parsed `assumes` amplitude at a legal `α` (so `grvNegDiffuse` is not the identity either). -/

/-- ⚠⚠ CIRCUIT SIDE: the X-masked `mcz` really is `-1` on the all-zero word. -/
theorem gdMid_flips_the_zero_word (dim m0 anc : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    gdMid dim (m0+3) m0 anc * f_to_vec dim (fun _ => false)
      = (-1 : ℂ) • f_to_vec dim (fun _ => false) := by
  rw [gd_midSpec dim m0 anc hanc hdim (fun _ => false) (fun _ _ => rfl), zsmul_pm_one,
      if_pos (fun _ _ => rfl)]

/-- the flat amplitude family `α ≡ 1`, which the block's `∀α` binder admits. -/
abbrev flatCtx (n j : Nat) : Ctx :=
  { vars := [("n", ((n : Nat) : ℂ)), ("x", ((j : Nat) : ℂ))],
    amps := [("α", fun _ => (1 : ℂ))] }

/-- ⚠⚠ SPEC SIDE: at the flat family `α ≡ 1` the parsed `ensures` amplitude is `-1`, not `1` —
    so the `ensures` is not a restatement of the `assumes`. -/
theorem grvNegDiffuse_is_not_the_identity (F n j : Nat) :
    SExpr.evalF grDefs (F+2) (flatCtx n j)
        (SExpr.appFun "grvNegDiffuse" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
      = -1 := by
  rw [gr_grvNegDiffuse_value F (flatCtx n j) n j rfl rfl]
  have hsum : ampSum (flatCtx n j) (2 ^ n) = ((2 ^ n : Nat) : ℂ) := by
    show (List.range (2 ^ n)).foldl (fun acc _ => acc + (1 : ℂ)) 0 = _
    rw [foldl_add_eq_sum (fun _ => (1 : ℂ)) (2 ^ n)]
    simp
  have hne : ((2 ^ n : Nat) : ℂ) ≠ 0 := by
    have : (0 : Nat) < 2 ^ n := Nat.two_pow_pos n
    exact_mod_cast (Nat.cast_ne_zero (R := ℂ)).mpr (by omega)
  have hamp1 : (flatCtx n j).lookupAmp "α" j = 1 := rfl
  rw [hamp1, hsum, mul_div_assoc, div_self hne]
  ring

/-! ## §D16 the row at the witness, in the `_row_is_satisfiable` shape -/

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` supplied from the corpus's own lowering. -/
theorem groverDiffusion_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((4 : Nat) : ℂ)) :
    specTriple grDiffReq grDefs (F+2) c 8 (gdCom 8 (1+3) (mczCom 8 1 4)) :=
  groverDiffusion_meets_its_spec F c 8 1 4 hnc hac (by omega) (by omega) 0 [] [] _
    (groverDiffusion_lower_G 8 1 4 0 [] [])

#print axioms groverDiffusion_lower_G
#print axioms gd_midSpec
#print axioms gdMat_on_input_band
#print axioms groverDiffusion_row_of_matrix
#print axioms groverDiffusion_correct
#print axioms groverDiffusion_meets_its_spec
#print axioms groverDiffusion_row_is_satisfiable
#print axioms groverDiffusion_row_holds_at_a_real_loop_cell
#print axioms groverDiffusion_pre_holds_at_a_real_loop_cell
#print axioms groverDiffusion_lower_G_n2
#print axioms gd_midSpec_n2
#print axioms groverDiffusion_correct_n2
#print axioms groverDiffusion_meets_its_spec_n2
#print axioms groverDiffusion_n2_row_holds_with_the_lowering
#print axioms groverDiffusion_n2_pre_holds_at_the_witness
#print axioms gdMid_flips_the_zero_word
#print axioms grvNegDiffuse_is_not_the_identity

/-! ## §16 ★★★★ THE THREE REMAINING GROVER BLOCKS, **BOUND** — and their arms, pinned

⚠⚠ **THESE THREE ROWS WERE NOT "UNPROVED". THEY WERE UNSTATABLE.**  `specTriple <Req> …` needs a
`Req`, and until this section `20_Grover.prog`'s `groverStep`, `groverIterate` and `groverProgram`
had NO `qparmspec_def` anywhere in the tree — so no theorem about them could be written down at
all.  The survey counted them as ordinary open rows and every handoff costed them as glue.
`scripts/survey_basis_rows.py` now separates the two grades and names them.

★ Binding them is also the only compiled proof that the blocks PARSE.  All three elaborate.

★★ **THE PINS BELOW ARE THE POINT, NOT DECORATION.**  Each is `rfl` against the `qparmspec_def`
constant, so it states what the FILE says — and it is what turns a `.prog` edit, or a change to
`Parser.lean` underneath, from a silent re-meaning into a RED build.  (`20_Grover.prog` was edited
at `e4bb41dc` and `prog-edit-does-not-invalidate-the-olean` means a green build can be reading the
old text; these pins are the counter-measure.) -/

qparmspec_def grStepReq    from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog" for "groverStep"
qparmspec_def grIterReq    from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog" for "groverIterate"
qparmspec_def grProgramReq from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog" for "groverProgram"

/-- ★ the two gadget blocks open with the AMPLITUDE binder `∀α`; the PROGRAM opens with none. -/
theorem grStep_binders    : grStepReq.binders    = [("α", none)] := rfl
theorem grIter_binders    : grIterReq.binders    = [("α", none)] := rfl
theorem grProgram_binders : grProgramReq.binders = []            := rfl

/-! ### §16a ★★★★★ **WHICH `specTriple` ARM EACH ROW TAKES — one `rfl` decides the bucket**

`specTriple` dispatches on `Assertion.asWriter ensures`: `some w` is BAND STABILISATION (a
measurement on wires the `ensures` does not name is harmless), `none` is a FULL `dim`-wire
rank-one DENSITY EQUALITY.  For a block that MEASURES, the `none` arm is false by construction —
the record band carries a mixture the `ensures` grammar cannot name.  So this pair of facts, and
not a reading of the gadget body, is what sorts a row into "reachable" or "blocked". -/

/-- ⚠ `none` arm — but `groverStep` does NOT measure, so the equality is sound for it.  ★ An
    EQUALITY composes by transitivity, which is exactly the route: `groverOracle ⨾ groverDiffusion`. -/
theorem grStep_ensures_is_not_a_writer :
    grStepReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some false := rfl

theorem grIter_ensures_is_not_a_writer :
    grIterReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some false := rfl

/-- ★★★ **AND THE PROGRAM IS THE OTHER WAY ROUND.**  `groverProgram` measures every data wire and
    conditionally resets it, yet its `ensures` is the bare writer `|0⟩_q[0, rec+n)` — so it takes
    the STABILISATION arm, which ignores the record band.  That is why a measuring PROGRAM is
    reachable while the measuring gadget `gadgetPaper` is not: the difference is the shape of the
    `ensures`, not the presence of a measurement. -/
theorem grProgram_ensures_is_a_writer :
    grProgramReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some true := rfl

/-! ### §16b ⚠ `groverStep` and `groverIterate` are NOT equal as blocks — the transfer is at the
OBLIGATION

The two blocks are written identically in `20_Grover.prog` (bodies and spec columns alike), and a
handoff recorded them as "field-for-field equal".  **They are not**: `grStepReq = grIterReq` is
NOT a definitional equality — at minimum the `name` field differs, and `SpecBlock` carries more
than the three fields the obligation reads.

★ What IS true is better, because it is exactly what a row needs: `specTriple` reads `binders`,
`assumes` and `ensures` and nothing else, and those three ARE `rfl`-equal.  So ONE proof discharges
BOTH rows — via `specTriple_grStep_eq_grIter` below, not via block equality. -/

theorem grStep_assumes_eq_grIter  : grStepReq.assumes  = grIterReq.assumes  := rfl
theorem grStep_ensures_eq_grIter  : grStepReq.ensures  = grIterReq.ensures  := rfl
theorem grStep_requires_eq_grIter : grStepReq.requires = grIterReq.requires := rfl
theorem grStep_binders_eq_grIter  : grStepReq.binders  = grIterReq.binders  := rfl

/-- ★★★★★ **ONE PROOF CLOSES BOTH ROWS.**  The two obligations are the SAME `Prop`, definitionally
    — so whichever of `groverStep` / `groverIterate` is proved first, this transports it to the
    other with no second argument.  ⚠ Stated as an equality of `Prop`s rather than an `Iff` so it
    can be used by `rw` in either direction. -/
theorem specTriple_grStep_eq_grIter (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (C : FormalRV.Framework.BaseCom dim) :
    specTriple grStepReq de fuel c dim C = specTriple grIterReq de fuel c dim C := rfl

/-- ⚠⚠ **ANTI-VACUITY FOR §16.**  Every theorem above is an `rfl`, and an `rfl` about a constant
    that failed to parse would still typecheck if the constant were a default/empty block.  This
    witnesses that the three `Req`s carry REAL content: each has both an `assumes` and an
    `ensures`, and the two gadget blocks really do carry the `∀α` prefix (an empty binder list
    would make `grStep_binders` above vacuously agree with `grProgram_binders`). -/
theorem grNewRows_are_present :
    (grStepReq.assumes.isSome    && grStepReq.ensures.isSome
  && grIterReq.assumes.isSome    && grIterReq.ensures.isSome
  && grProgramReq.assumes.isSome && grProgramReq.ensures.isSome) = true := rfl

/-- ★ and the two binder pins are not the SAME pin: the gadget prefix and the program's really do
    differ, so `grStep_binders` is not vacuously agreeing with `grProgram_binders`.
    ⚠ `SpecBlock`/`SExpr` have no `DecidableEq` (a `decide` here fails to synthesise one), so this
    goes through the two `rfl` pins rather than through a decision procedure. -/
theorem grStep_binders_ne_grProgram : grStepReq.binders ≠ grProgramReq.binders := by
  rw [grStep_binders, grProgram_binders]
  simp

#print axioms grStep_binders
#print axioms grProgram_binders
#print axioms grStep_ensures_is_not_a_writer
#print axioms grProgram_ensures_is_a_writer
#print axioms specTriple_grStep_eq_grIter

/-! ## §L ★★★★★★ `l1Update` AS A VALUE — the piece `groverStep`/`groverIterate` were missing

⚠⚠ `l1Update` APPEARED NOWHERE IN THIS FILE: no lookup pin, no unfold, no value lemma — while
every other Grover define has all three.  That, and not the physics, is what left the two step
rows open.

★ AND THE REASON IT WAS MISSING IS ONE GENERALISATION.  `l1Update`'s body sums `grvMark(s,α)(y)`
over the `Σ`-binder `y`, but the shipped `gr_grvMark_value` is pinned to the variable `x`, so it
does not apply to the cell.  `gr_grvMark_unfold` already takes the argument as an arbitrary
`SExpr`, so `gr_grvMark_value_gen` below is the SAME proof with `X` free.

★ WHAT IT SAYS: `l1Update` is `grvMark` minus twice the marked mean — i.e. `grvNegDiffuse` applied
to the MARKED family, since `−(2·S/2ⁿ − m(x)) = m(x) − 2·S/2ⁿ`.  That identity is exactly why one
Grover iteration is `groverOracle ⨾ groverDiffusion`, and it was checked numerically (0.000e+00
over 109200 points) BEFORE any of this was written.
⚠ It is NOT the nested call `grvNegDiffuse(n, grvMark(s,α))(x)` — that parses with the inner
`grvMark` as a scalar `.app` and silently drops the oracle, which is the defect `e4bb41dc` deleted.
The VALUES coincide; the SPELLINGS must not. -/

/-- ★ `gr_grvMark_value` AT AN ARBITRARY ARGUMENT EXPRESSION.

⚠ The shipped `gr_grvMark_value` is pinned to the variable `x`.  `l1Update`'s `Σ` binds `y`, so
its cell is `grvMark(s,α)(y)` and that lemma does not apply.  `gr_grvMark_unfold` already takes
the argument as an arbitrary `SExpr`, so this is the same proof with `X` free — the generalisation
the `Σ` needed and the reason `l1Update` had no value chain. -/
theorem gr_grvMark_value_gen (F : Nat) (c : Ctx) (X : SExpr) (sv j : Nat)
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hx : SExpr.evalF grDefs (F+1) c X = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] X)
      = c.lookupAmp "α" j
        - 2 * ((if j = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv := by
  rw [gr_grvMark_unfold (F+1) c (SExpr.var "s") (SExpr.var "α") X, hx,
      valN_var grDefs (F+1) c "s" sv hs]
  set av : ℂ := SExpr.evalF grDefs (F+1) c (SExpr.var "α") with hav
  set c2 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("s", ((sv:Nat):ℂ)), ("α", av)] ++ c.vars }
    with hc2
  have hc2x : c2.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc2s : c2.lookupVar "s" = ((sv:Nat):ℂ) := rfl
  have hc2a : c2.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hD : SExpr.evalF grDefs (F+1) c2 (SExpr.app "grvDelta" [SExpr.var "x", SExpr.var "s"])
      = ((if j = sv then 1 else 0 : Nat) : ℂ) := by
    rw [gr_grvDelta_unfold F c2 (SExpr.var "x") (SExpr.var "s"),
        valN_var grDefs F c2 "x" j hc2x, valN_var grDefs F c2 "s" sv hc2s]
    refine valN_iteCmp_eq grDefs F _ _ _ _ _ j sv (if j = sv then 1 else 0)
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) ?_ ?_
    · intro h; rw [if_pos h]; exact valN_lit _ _ _ _
    · intro h; rw [if_neg h]; exact valN_lit _ _ _ _
  rw [evalF_sub_any, evalF_mul_any, evalF_mul_any, gr_evalF_amp, gr_evalF_amp, hD,
      valN_var grDefs (F+1) c2 "x" j hc2x, valN_var grDefs (F+1) c2 "s" sv hc2s,
      valN_lit, toN_cast, toN_cast, hc2a]
  norm_num

/-! ### `l1Update`, the define the Grover step row is written in -/

abbrev l1Body : SExpr :=
  SExpr.sub
    (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
    (SExpr.div
      (SExpr.mul (.lit 2)
        (SExpr.sum "y" (SExpr.pow (.lit 2) (.var "n"))
          (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "y"))))
      (SExpr.pow (.lit 2) (.var "n")))

theorem gr_l1Update_lookup : grDefs.find? (fun p => p.1 == "l1Update")
    = some ("l1Update", { params := ["n","s","α"], second := ["x"], body := l1Body }) := rfl

theorem gr_l1Update_unfold (F : Nat) (c : Ctx) (N S A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "l1Update" [N, S, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("n", SExpr.evalF grDefs F c N),
                            ("s", SExpr.evalF grDefs F c S),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          l1Body := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_l1Update_lookup]
  rfl

/-- the MARKED family summed over the band — `ampSum`'s counterpart for `grvMark(s,α)`. -/
def markSum (c : Ctx) (sv N : Nat) : ℂ :=
  (List.range N).foldl
    (fun acc k => acc + (c.lookupAmp "α" k
      - 2 * ((if k = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv)) 0

theorem gr_markSum_value (F : Nat) (c : Ctx) (bd : SExpr) (sv N : Nat)
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hbd : toN (SExpr.evalF grDefs (F+2) c bd) = N) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.sum "y" bd (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "y")))
      = markSum c sv N := by
  have hcell : ∀ k : Nat,
      SExpr.evalF grDefs (F+2) (c.withVar "y" ((k : Nat) : ℂ))
          (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "y"))
        = c.lookupAmp "α" k
          - 2 * ((if k = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv := by
    intro k
    have hsy : (c.withVar "y" ((k : Nat) : ℂ)).lookupVar "s" = ((sv : Nat) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hs
    have hyy : SExpr.evalF grDefs (F+1) (c.withVar "y" ((k : Nat) : ℂ)) (SExpr.var "y")
        = ((k : Nat) : ℂ) :=
      valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    have h := gr_grvMark_value_gen F (c.withVar "y" ((k : Nat) : ℂ)) (SExpr.var "y") sv k hsy hyy
    simpa [Ctx.withVar, Ctx.lookupAmp] using h
  rw [evalF_sum_any, hbd]
  simp only [hcell, markSum]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`l1Update` AS A VALUE** — the piece `groverStep`'s row was missing.

★ It is `grvMark` minus twice the marked mean, which is exactly `grvNegDiffuse` applied to the
MARKED family: `−(2·S/2ⁿ − m(x)) = m(x) − 2·S/2ⁿ`.  That identity is what makes one Grover
iteration `oracle ⨾ negDiffusion` — verified numerically at 0.000e+00 over 109200 points before
this was written. -/
theorem gr_l1Update_value (F : Nat) (c : Ctx) (n sv j : Nat)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hs : c.lookupVar "s" = ((sv : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+3) c
        (SExpr.appFun "l1Update" [SExpr.var "n", SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
      = (c.lookupAmp "α" j
          - 2 * ((if j = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv)
        - 2 * markSum c sv (2 ^ n) / ((2 ^ n : Nat) : ℂ) := by
  have hf : F + 3 = (F + 2) + 1 := by omega
  rw [hf, gr_l1Update_unfold (F+2) c (SExpr.var "n") (SExpr.var "s") (SExpr.var "α")
        (SExpr.var "x"),
      valN_var grDefs (F+2) c "x" j hx, valN_var grDefs (F+2) c "n" n hn,
      valN_var grDefs (F+2) c "s" sv hs]
  set av : ℂ := SExpr.evalF grDefs (F+2) c (SExpr.var "α") with hav
  set c1 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("n", ((n:Nat):ℂ)),
                                    ("s", ((sv:Nat):ℂ)), ("α", av)] ++ c.vars } with hc1
  have hc1x : c1.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc1n : c1.lookupVar "n" = ((n:Nat):ℂ) := rfl
  have hc1s : c1.lookupVar "s" = ((sv:Nat):ℂ) := rfl
  have hc1a : c1.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hP : SExpr.evalF grDefs (F+2) c1 (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))
      = ((2 ^ n : Nat) : ℂ) :=
    valN_pow grDefs (F+2) c1 _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc1n)
  have hHead : SExpr.evalF grDefs (F+2) c1
      (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "x"))
      = c.lookupAmp "α" j
        - 2 * ((if j = sv then 1 else 0 : Nat) : ℂ) * c.lookupAmp "α" sv := by
    have := gr_grvMark_value_gen F c1 (SExpr.var "x") sv j hc1s
      (valN_var grDefs (F+1) c1 "x" j hc1x)
    simpa [hc1a] using this
  have hS : SExpr.evalF grDefs (F+2) c1
      (SExpr.sum "y" (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))
        (SExpr.appFun "grvMark" [SExpr.var "s", SExpr.var "α"] (SExpr.var "y")))
      = markSum c sv (2 ^ n) := by
    rw [gr_markSum_value F c1 _ sv (2 ^ n) hc1s (valN_toN hP)]
    simp [markSum, hc1a]
  rw [evalF_sub_any, gr_evalF_div, evalF_mul_any, hHead, hS, hP, valN_lit]
  norm_num

#print axioms gr_grvMark_value_gen
#print axioms gr_l1Update_value

/-! ## §16c ★★★★★★ THE STEP ROW — `groverOracle ⨾ groverDiffusion`, AND BOTH ROWS WITH IT

★ §16a already said the route: the `none` arm is an EQUALITY and an equality composes by
transitivity.  Both neighbours go through `specTriple_of_conjugation`, so the composition happens
at the MATRIX level — `M_step = gdMat ∘ (maskMat·mczMat·maskMat)`, with `conjBy_useq` supplying the
`ConjBy` for the sequence.  Nothing is added to the rail.

★ THE ONE THING THAT WAS MISSING WAS §L's `l1Update` VALUE CHAIN, and with it the branch algebra is
the diffusion driver's, instantiated at the MARKED amplitudes instead of at `α`: `oracle_branch`
turns `α j` into `grvMark`'s value, `hact` applies the reflection, and `gd_sum_identity` collects
the sum.  `gr_l1Update_value` is what makes the right-hand side meet it.

★★ THE MATHS WAS SETTLED NUMERICALLY BEFORE ANY OF IT WAS WRITTEN — `l1Update ≡ negDiffuse ∘ mark`
to 0.000e+00 over 109200 points, one iteration reproducing `l1Update` to 1.6e-15, and a `+diffusion`
control breaking by 3.0.  That is why the driver landed on the first compile.

⚠ FUEL: the row sits at `F+3` because `l1Update` needs three levels; `oracle_branch` is
instantiated at `F+1` so its own `F'+2` lands on the same `F+3`.  One off and the `l1Update` call
bottoms out at `0` and the row would be a well-typed false claim. -/

theorem grStep_assumes : grStepReq.assumes
    = some { ket := mczKet (SExpr.amp "α" (SExpr.var "x")) } := rfl

theorem grStep_ensures : grStepReq.ensures
    = some { ket := mczKet (SExpr.appFun "l1Update"
        [SExpr.var "n", SExpr.var "s", SExpr.var "α"] (SExpr.var "x")) } := rfl

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **ONE GROVER ITERATION MEETS ITS SPEC** — `groverOracle ⨾ groverDiffusion`. -/
theorem groverStep_row_of_matrices (F : Nat) (c : Ctx) (dim n s anc : Nat)
    (CO CD : FormalRV.Framework.BaseCom dim)
    (MK MD : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hO : ConjBy CO ((maskMat dim s n * MK) * maskMat dim s n))
    (hD : ConjBy CD MD)
    (hsign : ∀ (h : BasisFn) (b : Bool), (∀ p, p < n-2 → h (anc+p) = false) →
        (b = true ↔ ∀ i, i < n → h i = true) →
        MK * f_to_vec dim h = (if b then (-1:ℂ) else 1) • f_to_vec dim h)
    (hact : ∀ j, j < 2 ^ n →
      MD * f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
        = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
          - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
              ∑ y ∈ Finset.range (2 ^ n), f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n y))
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hdim : anc + n ≤ dim) (hslt : s < 2 ^ n)
    (hnc : c.lookupVar "n" = ((n : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ)) :
    specTriple grStepReq grDefs (F+3) c dim (FormalRV.Framework.Com.useq CO CD) := by
  refine specTriple_of_conjugation grStepReq grDefs (F+3) c dim _
    (MD * ((maskMat dim s n * MK) * maskMat dim s n)) (conjBy_useq hO hD)
    _ _ grStep_assumes grStep_ensures rfl ?_
  rw [grStep_binders]
  intro α
  set cA : Ctx := { c with amps := ("α", α) :: c.amps } with hcA
  have hbound : toN (SExpr.evalF grDefs (F+3) cA (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
      = 2 ^ n :=
    valN_toN (valN_pow grDefs (F+3) _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hnc))
  show (MD * ((maskMat dim s n * MK) * maskMat dim s n))
      * Ket.toVec grDefs (F+3) cA dim (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum,
      ← finset_range_sum_eq_list, ← finset_range_sum_eq_list]
  -- per-branch context facts
  have hn' : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupVar "n" = ((n:Nat):ℂ) := fun _ => by
    simpa [hcA, Ctx.withVar, Ctx.lookupVar] using hnc
  have hs' : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupVar "s" = ((s:Nat):ℂ) := fun _ => by
    simpa [hcA, Ctx.withVar, Ctx.lookupVar] using hsc
  have ha' : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupVar "anc" = ((anc:Nat):ℂ) := fun _ => by
    simpa [hcA, Ctx.withVar, Ctx.lookupVar] using hac
  have hx' : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupVar "x" = ((j:Nat):ℂ) := fun _ => by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hamp : ∀ j : Nat, (cA.withVar "x" ((j:Nat):ℂ)).lookupAmp "α" = α := fun _ => rfl
  -- the marked amplitude at branch `j`
  set mk : Nat → ℂ := fun j => α j - 2 * ((if j = s then 1 else 0 : Nat) : ℂ) * α s with hmk
  -- LHS branch: oracle then diffusion
  have hL : ∀ j ∈ Finset.range (2 ^ n),
      (MD * ((maskMat dim s n * MK) * maskMat dim s n))
        * Ket.toVec grDefs (F+3) (cA.withVar "x" ((j:Nat):ℂ)) dim
            (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
        = mk j • (f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
            - ((2:ℂ)/((2:ℂ)^n)) •
                ∑ y ∈ Finset.range (2^n), f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n y)) := by
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    rw [Matrix.mul_assoc,
        oracle_branch (F+1) dim n s anc j _ MK hsign (hn' j) (hs' j) (ha' j) (hx' j)
          hn hanc hdim hjlt hslt,
        gd_toVec_branch (F+3) dim n anc j _ _ (hn' j) (ha' j) (hx' j) hn hanc,
        Matrix.mul_smul, hact j hjlt]
    congr 1
    have := gr_grvMark_value_gen (F+1) (cA.withVar "x" ((j:Nat):ℂ)) (SExpr.var "x") s j
      (hs' j) (valN_var grDefs (F+2) _ "x" j (hx' j))
    simpa [hmk, hamp j] using this
  -- RHS branch: the `l1Update` value
  have hR : ∀ j ∈ Finset.range (2 ^ n),
      Ket.toVec grDefs (F+3) (cA.withVar "x" ((j:Nat):ℂ)) dim
          (Ket.smul (SExpr.appFun "l1Update"
            [SExpr.var "n", SExpr.var "s", SExpr.var "α"] (SExpr.var "x")) (Ket.w mczW))
        = (mk j - (∑ i ∈ Finset.range (2^n), mk i) * ((2:ℂ)/((2:ℂ)^n)))
          • f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j) := by
    intro j _
    rw [gd_toVec_branch (F+3) dim n anc j _ _ (hn' j) (ha' j) (hx' j) hn hanc,
        gr_l1Update_value F _ n s j (hn' j) (hs' j) (hx' j)]
    congr 1
    simp only [markSum, hamp j, hmk, foldl_add_eq_sum]
    have h2 : ((2 ^ n : Nat) : ℂ) = (2:ℂ) ^ n := by push_cast; ring
    rw [h2]
    ring
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  exact gd_sum_identity (2 ^ n) mk _ _

/-- ★★★★★★ **`groverStep` MEETS ITS SPEC** at `n ≥ 3`. -/
theorem groverStep_correct (F : Nat) (c : Ctx) (dim m0 s anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^(m0+3)) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grStepReq grDefs (F+3) c dim
      (Com.useq
        (Com.useq (maskCom dim s (m0+3))
          (Com.useq (mczFullCom dim m0 anc) (maskCom dim s (m0+3))))
        (gdCom dim (m0+3) (mczCom dim m0 anc))) :=
  groverStep_row_of_matrices F c dim (m0+3) s anc _ _
    (mczMat dim m0 anc) (gdMat dim (m0+3) m0 anc)
    (conjBy_useq (maskCom_conj dim s (m0+3))
      (conjBy_useq (mcz_conj dim m0 anc) (maskCom_conj dim s (m0+3))))
    (gd_conj dim m0 anc)
    (fun h b hy hb => mczMat_sign_bits dim m0 anc hanc hdim h (fun p hp => hy p (by omega)) b hb)
    (fun j hj => gdMat_on_input_band dim m0 anc j hanc hdim hj)
    (by omega) hanc hdim hslt hnc hsc hac

/-- ★★★★★★ **AND `groverIterate` — the SAME obligation, so one proof closes both.** -/
theorem groverIterate_correct (F : Nat) (c : Ctx) (dim m0 s anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hsc : c.lookupVar "s" = ((s : Nat) : ℂ))
    (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hslt : s < 2^(m0+3)) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grIterReq grDefs (F+3) c dim
      (Com.useq
        (Com.useq (maskCom dim s (m0+3))
          (Com.useq (mczFullCom dim m0 anc) (maskCom dim s (m0+3))))
        (gdCom dim (m0+3) (mczCom dim m0 anc))) := by
  rw [← specTriple_grStep_eq_grIter]
  exact groverStep_correct F c dim m0 s anc hnc hsc hac hslt hanc hdim

#print axioms groverStep_row_of_matrices
#print axioms groverStep_correct
#print axioms groverIterate_correct


/-! # §17 THE PROGRAM ROW `groverProgram` — the release calculus over `grGadgets`.

⚠ These `open`s are placed HERE, not in the file header, so the 3600 lines above are unaffected.
-/

open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.Grover (ZeroAt zeroAt_conj groverEnv)
open FormalRV.QParamSpec.Grover.L1 (BasisAct)
open FormalRV.QParamSpec.GroverAncilla
open Matrix



/-! ## §0 the corpus gadget definitions -/

theorem mcz_defines_C :
    ∃ d : GadgetDef, GadgetEnv.find grGadgets "mcz" = some d
      ∧ d.params = ["n", "anc"]
      ∧ d.body = Circ.ite (GPred.nonzero ((GExpr.var "n").sub (.lit 2)))
          (Circ.call "andChain" [.var "n", .var "anc"] MapExpr.idM
            ⨾ Circ.ctrl (((GExpr.var "anc").add (GExpr.var "n")).sub (.lit 3))
                (Circ.Z ((GExpr.var "n").sub (.lit 1)))
            ⨾ Circ.call "andChainRev" [.var "n", .var "anc"] MapExpr.idM)
          (Circ.CZ (.lit 0) (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem groverOracle_defines_C :
    ∃ d : GadgetDef, GadgetEnv.find grGadgets "groverOracle" = some d
      ∧ d.params = ["n", "s", "anc"]
      ∧ d.body = (Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "s") (.var "i")) Circ.skip (Circ.X (.var "i")))
          ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.ite (GPred.testBit (.var "s") (.var "i")) Circ.skip (Circ.X (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem groverDiffusion_defines_C :
    ∃ d : GadgetDef, GadgetEnv.find grGadgets "groverDiffusion" = some d
      ∧ d.params = ["n", "anc"]
      ∧ d.body = (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
          ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem groverIterate_defines_C :
    ∃ d : GadgetDef, GadgetEnv.find grGadgets "groverIterate" = some d
      ∧ d.params = ["n", "s", "anc"]
      ∧ d.body = (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ Circ.call "groverDiffusion" [.var "n", .var "anc"] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## §1 `KZ` from a KNOWN lowering, and `PZ` from a diagonal conjugation -/

theorem kz_of_lower {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {c : Circ}
    {C₀ : BaseCom dim} (hl : c.toBaseCom aenv dim envL off = some C₀) (h : PZ dim q C₀) :
    KZ dim q aenv envL off c := by
  intro C hC
  have hE : C₀ = C := Option.some.inj (hl.symm.trans hC)
  subst hE
  exact h

theorem pz_of_conjBy_basisAct_id {dim q : Nat} (hq : q < dim) (C : BaseCom dim)
    (M : Square dim) (hC : ConjBy C M) (φ : (Nat → Bool) → ℂ)
    (h : BasisAct dim M φ id) : PZ dim q C := by
  intro ρ hρ
  rw [hC ρ]
  exact zeroAt_conj dim q M ρ (proj_comm_of_basisAct_id dim q hq M φ h) hρ

/-- the `n = 2` arm's block: a bare `CZ(0,1)` is diagonal. -/
theorem pz_czCom {dim q : Nat} (hq : q < dim) (h1 : 1 < dim) :
    PZ dim q (czCom dim 0 1) :=
  pz_of_conjBy_basisAct_id hq _ _ (conjBy_embedU _)
    (fun g => if g 0 = true ∧ g 1 = true then (-1 : ℂ) else 1)
    (fun g => czU_act 0 1 (by omega) (by omega) (by omega) g)

/-- the AND-chain arm's block: `mczMat` is diagonal, permutation `id`. -/
theorem pz_mczFullCom {dim q m0 anc : Nat} (hq : q < dim) (hanc : m0 + 3 ≤ anc)
    (hdim : anc + m0 < dim) :
    PZ dim q (Com.useq (mczChainCom dim m0 anc)
      (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))) :=
  pz_of_conjBy_basisAct_id hq _ _ (mcz_conj dim m0 anc)
    (fun g => if acFold anc m0 (ccxA 0 1 anc g) (anc+m0) = true
             ∧ acFold anc m0 (ccxA 0 1 anc g) (m0+2) = true then (-1 : ℂ) else 1)
    (fun g => mcz_mat_act dim m0 anc hanc hdim g)

/-! ## §2 (a) THE `mcz` CALL -/

theorem kz_mcz_call_C {dim q : Nat} (env envL : VarEnv) (fu : Nat) (nE ancE : GExpr)
    (hq : q < dim)
    (hn : 2 ≤ nE.eval env []) (hanc : nE.eval env [] ≤ ancE.eval env [])
    (hfit : 0 + ancE.eval env [] + (nE.eval env [] - 2 - 1) < dim) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (fu + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) := by
  have hlit : elabAt grGadgets [] (fu + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)
      = elabAt grGadgets [] (fu + 9) env
          (Circ.call "mcz" [GExpr.lit (nE.eval env []), GExpr.lit (ancE.eval env [])]
            MapExpr.idM) := rfl
  rw [hlit]
  rcases Nat.lt_or_ge (nE.eval env []) 3 with h2 | h3
  · have hn2 : nE.eval env [] = 2 := by omega
    have hd1 : 1 < dim := by omega
    have hlow : (elabAt grGadgets [] (fu + 9) env
        (Circ.call "mcz" [GExpr.lit (nE.eval env []), GExpr.lit (ancE.eval env [])]
          MapExpr.idM)).toBaseCom [] dim envL 0 = some (czCom dim 0 1) := by
      rw [hn2]; exact mcz_lower_G_n2 dim (ancE.eval env []) (fu + 1) env envL
    exact kz_of_lower hlow (pz_czCom hq hd1)
  · obtain ⟨m0, hm0⟩ : ∃ m0, nE.eval env [] = m0 + 3 := ⟨nE.eval env [] - 3, by omega⟩
    have hancm : m0 + 3 ≤ ancE.eval env [] := by omega
    have hdimm : ancE.eval env [] + m0 < dim := by omega
    have hlow : (elabAt grGadgets [] (fu + 9) env
        (Circ.call "mcz" [GExpr.lit (nE.eval env []), GExpr.lit (ancE.eval env [])]
          MapExpr.idM)).toBaseCom [] dim envL 0
        = some (Com.useq (mczChainCom dim m0 (ancE.eval env []))
            (Com.useq (czCom dim (ancE.eval env [] + m0) (m0 + 2))
              (mczRevCom dim m0 (ancE.eval env [])))) := by
      rw [hm0]; exact mcz_lower_G dim m0 (ancE.eval env []) (fu + 1) env envL
    exact kz_of_lower hlow (pz_mczFullCom hq hancm hdimm)

/-! ## §3 THE BANDS, over `grGadgets` -/

theorem kz_hBand_C {dim q : Nat} (env envL : VarEnv) (g : Nat) (nE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_H]
  refine kz_H [] envL 0 _ ?_
  have hh := h i (by omega)
  show q ≠ 0 + (0 + i)
  omega

theorem kz_xBand_C {dim q : Nat} (env envL : VarEnv) (g : Nat) (nE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_X]
  refine kz_X [] envL 0 _ ?_
  have hh := h i (by omega)
  show q ≠ 0 + (0 + i)
  omega

theorem kz_xMask_C {dim q : Nat} (env envL : VarEnv) (g : Nat) (nE sE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (g + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit sE (.var "i")) Circ.skip (Circ.X (.var "i"))))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_ite]
  by_cases hb : (GPred.testBit sE (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env [] + i) :: env) [] = true
  · rw [if_pos hb, FormalRV.QParam.elab_skip]
    exact kz_skip [] envL 0
  · rw [if_neg hb, FormalRV.QParam.elab_X]
    refine kz_X [] envL 0 _ ?_
    have hh := h i (by omega)
    show q ≠ 0 + (0 + i)
    omega

/-! ## §4 (b) THE ORACLE CALL -/

theorem kz_groverOracle_call_C {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (nE sE ancE : GExpr) (hq : q < dim)
    (hn : 2 ≤ nE.eval env []) (hanc : nE.eval env [] ≤ ancE.eval env [])
    (hfit : 0 + ancE.eval env [] + (nE.eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (fu + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines_C
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 11 + 1) env
    (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM))
  rw [FormalRV.QParam.elab_call_idM grGadgets [] (fu + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 9 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.ite (GPred.testBit (.lit (sE.eval env [])) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env []), .lit (ancE.eval env [])] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
          (Circ.ite (GPred.testBit (.lit (sE.eval env [])) (.var "i")) Circ.skip
            (Circ.X (.var "i")))))
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact kz_seq (kz_xMask_C env envL _ _ _ h)
    (kz_seq (kz_mcz_call_C env envL _ _ _ hq hn hanc hfit)
      (kz_xMask_C env envL _ _ _ h))

/-! ## §5 (c) THE DIFFUSION CALL -/

theorem kz_groverDiffusion_call_C {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (nE ancE : GExpr) (hq : q < dim)
    (hn : 2 ≤ nE.eval env []) (hanc : nE.eval env [] ≤ ancE.eval env [])
    (hfit : 0 + ancE.eval env [] + (nE.eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (fu + 14) env
        (Circ.call "groverDiffusion" [nE, ancE] MapExpr.idM)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverDiffusion_defines_C
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 13 + 1) env
    (Circ.call "groverDiffusion" [nE, ancE] MapExpr.idM))
  rw [FormalRV.QParam.elab_call_idM grGadgets [] (fu + 13) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 9 + 1 + 1 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env [])) (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env [])) (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.lit (nE.eval env []), .lit (ancE.eval env [])] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env [])) (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env [])) (Circ.H (.var "i"))))
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  exact kz_seq (kz_hBand_C env envL _ _ h)
    (kz_seq (kz_xBand_C env envL _ _ h)
      (kz_seq (kz_mcz_call_C env envL _ _ _ hq hn hanc hfit)
        (kz_seq (kz_xBand_C env envL _ _ h)
          (kz_hBand_C env envL _ _ h))))

/-! ## §6 (d) ONE `groverIterate` CALL -/

theorem kz_groverIterate_call_C {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (nE sE ancE : GExpr) (hq : q < dim)
    (hn : 2 ≤ nE.eval env []) (hanc : nE.eval env [] ≤ ancE.eval env [])
    (hfit : 0 + ancE.eval env [] + (nE.eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (fu + 16) env
        (Circ.call "groverIterate" [nE, sE, ancE] MapExpr.idM)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverIterate_defines_C
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 15 + 1) env
    (Circ.call "groverIterate" [nE, sE, ancE] MapExpr.idM))
  rw [FormalRV.QParam.elab_call_idM grGadgets [] (fu + 15) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 14 + 1) env
    (Circ.call "groverOracle"
        [.lit (nE.eval env []), .lit (sE.eval env []), .lit (ancE.eval env [])] MapExpr.idM
      ⨾ Circ.call "groverDiffusion"
          [.lit (nE.eval env []), .lit (ancE.eval env [])] MapExpr.idM))
  rw [FormalRV.QParam.elab_seq]
  exact kz_seq (kz_groverOracle_call_C env envL (fu + 2) _ _ _ hq hn hanc hfit h)
    (kz_groverDiffusion_call_C env envL fu _ _ hq hn hanc hfit h)

/-! ## §7 (e) THE `k` ITERATIONS -/

theorem kz_groverIterationsC {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (hq : q < dim)
    (hn : 2 ≤ (GExpr.var "n").eval env [])
    (hanc : (GExpr.var "n").eval env [] ≤ (GExpr.var "anc").eval env [])
    (hfit : 0 + (GExpr.var "anc").eval env [] + ((GExpr.var "n").eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < (GExpr.var "n").eval env [] → q ≠ 0 + w)
    (hkn : ∀ x : Nat, (GExpr.var "n").eval (("r", x) :: env) []
      = (GExpr.var "n").eval env [])
    (hka : ∀ x : Nat, (GExpr.var "anc").eval (("r", x) :: env) []
      = (GExpr.var "anc").eval env []) :
    KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 17) env
      (Circ.forRange "r" (.lit 0) (.var "k")
        (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i _ => ?_)
  refine kz_groverIterate_call_C _ envL fu _ _ _ hq ?_ ?_ ?_ ?_
  · rw [hkn]; exact hn
  · rw [hkn, hka]; exact hanc
  · rw [hkn, hka]; exact hfit
  · rw [hkn]; exact h

/-! ## §8 THE ASSEMBLER'S INSTANCE — (e) AT FUEL **30**, at `groverEnv`

`30 = 13 + 17`, and `30 + 1 + 1 = 32` is the whole program's fuel.  ⚠ `hkn`/`hka` are `rfl` at
`groverEnv` because the loop binder is `"r"` and `groverEnv` binds `"n"`/`"anc"` — a binder named
`"n"` would have SHADOWED and this would be false. -/

theorem kz_groverIterationsC_at30 {dim q : Nat} (n k s anc rec : Nat) (envL : VarEnv)
    (hq : q < dim) (hn : 2 ≤ n) (hanc : n ≤ anc) (hfit : 0 + anc + (n - 2 - 1) < dim)
    (h : ∀ w : Nat, w < n → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] 30 (groverEnv n k s anc rec)
        (Circ.forRange "r" (.lit 0) (.var "k")
          (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM))) :=
  kz_groverIterationsC (groverEnv n k s anc rec) envL 13 hq
    hn hanc hfit h (fun _ => rfl) (fun _ => rfl)

/-! ## §9 ANTI-VACUITY — the loop really LOWERS at a live point, so `KZ` is not empty there. -/

theorem kz_iterations_lowering_exists :
    ∃ C : BaseCom 16,
      (elabAt grGadgets [] 30 (groverEnv 4 1 3 4 8)
        (Circ.forRange "r" (.lit 0) (.var "k")
          (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM))).toBaseCom
          [] 16 (groverEnv 4 1 3 4 8) 0 = some C := ⟨_, rfl⟩

/-! ## §10 BONUS — the READOUT band and the WHOLE corpus program, at fuel 32 -/

theorem kz_recordBand_C {dim q : Nat} (env envL : VarEnv) (g : Nat) (nE recE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w)
    (hr : ∀ x w : Nat, w < nE.eval env [] → q ≠ recE.eval (("i", x) :: env) [] + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  have hh := h i (by omega)
  have hhr := hr (0 + i) i (by omega)
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
  refine kz_seq (kz_measure [] envL 0 _ _ ?_ ?_) (kz_cif ?_ (kz_X [] envL 0 _ ?_))
  · show q ≠ 0 + (0 + i); omega
  · show q ≠ recE.eval (("i", 0 + i) :: env) [] + (0 + i); omega
  · show q ≠ recE.eval (("i", 0 + i) :: env) [] + (0 + i); omega
  · show q ≠ 0 + (0 + i); omega

/-- the WHOLE corpus `groverProgram` circuit — the exact term `prog_def grProgC` produces. -/
def grProgTerm : Circ :=
  Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
    ⨾ Circ.forRange "r" (.lit 0) (.var "k")
        (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM)
    ⨾ Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))

theorem kz_groverProgC {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (hq : q < dim)
    (hn : 2 ≤ (GExpr.var "n").eval env [])
    (hanc : (GExpr.var "n").eval env [] ≤ (GExpr.var "anc").eval env [])
    (hfit : 0 + (GExpr.var "anc").eval env [] + ((GExpr.var "n").eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < (GExpr.var "n").eval env [] → q ≠ 0 + w)
    (hr : ∀ w : Nat, w < (GExpr.var "n").eval env [] →
      q ≠ (GExpr.var "rec").eval env [] + (GExpr.var "n").eval env [] + w)
    (hkn : ∀ x : Nat, (GExpr.var "n").eval (("r", x) :: env) []
      = (GExpr.var "n").eval env [])
    (hka : ∀ x : Nat, (GExpr.var "anc").eval (("r", x) :: env) []
      = (GExpr.var "anc").eval env [])
    (hkr : ∀ x : Nat, ((GExpr.var "rec").add (GExpr.var "n")).eval (("i", x) :: env) []
      = (GExpr.var "rec").eval env [] + (GExpr.var "n").eval env []) :
    KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 19) env grProgTerm) := by
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 17 + 1 + 1) env grProgTerm)
  rw [grProgTerm, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact kz_seq (kz_hBand_C env envL _ _ h)
    (kz_seq (kz_groverIterationsC env envL fu hq hn hanc hfit h hkn hka)
      (kz_recordBand_C env envL _ _ _ h (fun x w hw => by rw [hkr x]; exact hr w hw)))

prog_def grProgC from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog"

/-- ★ the parsed corpus program IS `grProgTerm`. -/
theorem grProgC_eq : grProgC = grProgTerm := rfl

/-- ★★★★★ the whole corpus program keeps every ancilla wire `anc + j` clean, at fuel 32. -/
theorem kz_grProgC_at32 {dim : Nat} (n k s anc rec j : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdim : rec + n + n ≤ dim)
    (hj : j < n - 2) :
    KZ dim (anc + j) [] (groverEnv n k s anc rec) 0
      (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC) := by
  rw [grProgC_eq]
  refine kz_groverProgC (groverEnv n k s anc rec) _ 13
    (by show anc + j < dim; omega) (by show 2 ≤ n; omega) (by show n ≤ anc; omega)
    (by show 0 + anc + (n - 2 - 1) < dim; omega) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
  · intro w hw
    have : w < n := hw
    show anc + j ≠ 0 + w
    omega
  · intro w hw
    have : w < n := hw
    show anc + j ≠ rec + n + w
    omega


/-- ⚠ **AND THE COLUMN IS NOT EMPTY THERE.**  `KZ` is vacuously true whenever the lowering fails,
    so existence alone is not enough and neither is the `KZ` alone — this pairs them at a point
    where `n = 4` forces the `mcz` gadget's compile-time `if` into the **AND-chain** arm
    (`m0 = 1`, one real chain trip) and `k = 1` makes the iteration loop run. -/
theorem kz_iterations_is_not_vacuous :
    ∃ C : BaseCom 16,
      (elabAt grGadgets [] 30 (groverEnv 4 1 3 4 8)
        (Circ.forRange "r" (.lit 0) (.var "k")
          (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM))).toBaseCom
          [] 16 (groverEnv 4 1 3 4 8) 0 = some C
      ∧ PZ 16 4 C := by
  obtain ⟨C, hC⟩ := kz_iterations_lowering_exists
  refine ⟨C, hC, ?_⟩
  exact kz_groverIterationsC_at30 (dim := 16) (q := 4) 4 1 3 4 8 (groverEnv 4 1 3 4 8)
    (by omega) (by omega) (by omega) (by omega) (fun w hw => by omega) C hC

#print axioms mcz_defines_C
#print axioms groverOracle_defines_C
#print axioms groverDiffusion_defines_C
#print axioms groverIterate_defines_C
#print axioms kz_of_lower
#print axioms pz_of_conjBy_basisAct_id
#print axioms pz_czCom
#print axioms pz_mczFullCom
#print axioms kz_mcz_call_C
#print axioms kz_hBand_C
#print axioms kz_xBand_C
#print axioms kz_xMask_C
#print axioms kz_groverOracle_call_C
#print axioms kz_groverDiffusion_call_C
#print axioms kz_groverIterate_call_C
#print axioms kz_groverIterationsC
#print axioms kz_groverIterationsC_at30
#print axioms kz_iterations_lowering_exists
#print axioms kz_recordBand_C
#print axioms kz_groverProgC
#print axioms grProgC_eq
#print axioms kz_grProgC_at32
#print axioms kz_iterations_is_not_vacuous


/-! ## §11 ★★★ THE DATA BAND `[0, n)` — RELEASED BY THE READOUT

Not preserved: the `H` band and the iterations WRITE these wires.  They come back to `|0⟩` because
the readout MEASURES each one into its record slot and then `X`-corrects — the release calculus,
not a freshness argument.  Three factors welded by `cz_seq_right`: `KZ` at the SLOT on the prefix,
`EZ` on the readout suffix. -/

theorem grProgC_zeroAt_inputs {dim : Nat} (n k s anc rec : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdimW : rec + n + n ≤ dim)
    (i : Nat) (hi : i < n)
    (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
            [] dim (groverEnv n k s anc rec) 0 = some C) :
    ZeroAt dim i (c_eval C (pureOf dim (fun _ => false))) := by
  have hsd : rec + n + i < dim := by omega
  have hez : FormalRV.QParamSpec.MeasAdderAncilla.CZc dim (0 + i) (rec + n + i) []
      (groverEnv n k s anc rec)
      (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC) := by
    rw [grProgC_eq, grProgTerm, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    refine FormalRV.QParamSpec.MeasAdderAncilla.cz_seq_right
      (kz_hBand_C (groverEnv n k s anc rec) (groverEnv n k s anc rec) 29 (GExpr.var "n") ?_)
      (FormalRV.QParamSpec.MeasAdderAncilla.cz_seq_right
        (kz_groverIterationsC_at30 n k s anc rec (groverEnv n k s anc rec)
          hsd hn hanc (by omega) ?_)
        (FormalRV.QParamSpec.GroverReadout.ez_recordBand (genv := grGadgets) []
          (groverEnv n k s anc rec) (groverEnv n k s anc rec) 25 0
          (GExpr.var "n") ((GExpr.var "rec").add (GExpr.var "n")) (rec + n)
          (fun _ => rfl)
          (FormalRV.QParamSpec.GroverReadout.grover_hband_is_satisfiable n anc rec hanc hrec)
          i hi))
    · intro w hw
      have hw' : w < n := hw
      show rec + n + i ≠ 0 + w
      omega
    · intro w hw
      have hw' : w < n := hw
      show rec + n + i ≠ 0 + w
      omega
  have hres := hez C hC (pureOf dim (fun _ => false))
    (FormalRV.QParamSpec.Grover.zeroAt_pureOf dim (rec + n + i) _ hsd rfl)
  rwa [Nat.zero_add] at hres

/-! ## §12 ★★★ THE REST OF THE BAND `[n, rec + n)` — NEVER TOUCHED, OR UNCOMPUTED

Includes the ancilla band `[anc, anc + n - 2)`, which IS written (by `andChain`) and comes back to
`|0⟩` only because `mcz` uncomputes it — that is `mcz_mat_act`'s permutation `id`, inside
`kz_groverProgC`. -/

theorem grProgC_zeroAt_above_inputs {dim : Nat} (n k s anc rec : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdimW : rec + n + n ≤ dim)
    (q : Nat) (hlo : n ≤ q) (hhi : q < rec + n)
    (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
            [] dim (groverEnv n k s anc rec) 0 = some C) :
    ZeroAt dim q (c_eval C (pureOf dim (fun _ => false))) := by
  have hqd : q < dim := by omega
  have hkz : KZ dim q [] (groverEnv n k s anc rec) 0
      (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC) := by
    rw [grProgC_eq]
    refine kz_groverProgC (groverEnv n k s anc rec) (groverEnv n k s anc rec) 13
      hqd (by show 2 ≤ n; omega) (by show n ≤ anc; omega)
      (by show 0 + anc + (n - 2 - 1) < dim; omega) ?_ ?_
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · intro w hw
      have hw' : w < n := hw
      show q ≠ 0 + w
      omega
    · intro w hw
      have hw' : w < n := hw
      show q ≠ rec + n + w
      omega
  exact hkz C hC _ (FormalRV.QParamSpec.Grover.zeroAt_pureOf dim q _ hqd rfl)

/-! ## §13 ★★★★★ THE WHOLE `ensures` BAND `[0, rec + n)`, END TO END -/

theorem grProgC_zeroAt_below_records {dim : Nat} (n k s anc rec : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdimW : rec + n + n ≤ dim)
    (q : Nat) (hq : q < rec + n)
    (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
            [] dim (groverEnv n k s anc rec) 0 = some C) :
    ZeroAt dim q (c_eval C (pureOf dim (fun _ => false))) := by
  by_cases h : q < n
  · exact grProgC_zeroAt_inputs n k s anc rec hn hanc hrec hdimW q h C hC
  · exact grProgC_zeroAt_above_inputs n k s anc rec hn hanc hrec hdimW q (by omega) hq C hC

/-! ## §14 THE ROW -/

qparmspec_def grProgReq from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog" for "groverProgram"

/-- ★ the two parses agree — no second block was introduced. -/
theorem gp_is_grProgramReq : grProgReq = grProgramReq := rfl

theorem gp_binders : grProgReq.binders = [] := rfl

theorem gp_ensures_is_a_writer :
    grProgReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some true := rfl

/-- ★ THE OBLIGATION, REDUCED — as a top-level `rfl` (an inline `show` measurably fails). -/
theorem gp_obligation (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    specTriple grProgReq de F c dim C
      = satisfiesWriter de F c dim
          (Writer.ketConst false (.range .q (.lit 0) ((SExpr.var "rec").add (SExpr.var "n"))))
          (c_eval C
            (Ket.toVec de F c dim
                (.w (.ketConst false
                  (.range .q (.lit 0) ((SExpr.var "rec").add (SExpr.var "n")))))
              * (Ket.toVec de F c dim
                  (.w (.ketConst false
                    (.range .q (.lit 0) ((SExpr.var "rec").add (SExpr.var "n"))))))ᴴ)) := rfl

/-- ★★★ **`groverProgram` MEETS ITS CORPUS SPEC**, given the per-wire release family. -/
theorem groverProgram_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim n k s anc rec : Nat)
    (hRN : SExpr.evalF de F c ((SExpr.var "rec").add (SExpr.var "n")) = ((rec + n : Nat) : ℂ))
    (C : BaseCom dim)
    (hzero : ∀ q : Nat, q < rec + n →
      ZeroAt dim q (c_eval C (pureOf dim (fun _ => false)))) :
    specTriple grProgReq de F c dim C := by
  rw [gp_obligation, toVec_ketConst_false de F c dim
        (.range .q (.lit 0) ((SExpr.var "rec").add (SExpr.var "n")))]
  refine satisfiesWriter_ketConst_of_support de F c dim _ false C _
    (outer_conjTranspose _) (fun q hq => ?_)
  rw [wires_range_zero de F c ((SExpr.var "rec").add (SExpr.var "n")) (rec + n) hRN,
      List.mem_range] at hq
  exact hzero q hq

/-- ★★★★★★ **THE ROW, CLOSED — NO `hzero` HYPOTHESIS LEFT.**

Every hypothesis is a conjunct of the block's own `requires`, and the circuit is the PARSE of
`20_Grover.prog`'s `groverProgram` (`grProgC`), lowered over the file's own gadget env
(`grGadgets`).  ⚠ `rec + n + n ≤ dim` is the record-band bound the `requires` line was MISSING —
the readout writes `c[i]` at absolute wire `rec + n + i`, so without it the lowering refuses and
`specSat`'s existence conjunct is unsatisfiable.  It was added to the `.prog` text. -/
theorem groverProgram_row_closed (de : DefEnv) (F : Nat) (c : Ctx) (dim n k s anc rec : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdimW : rec + n + n ≤ dim)
    (hRN : SExpr.evalF de F c ((SExpr.var "rec").add (SExpr.var "n")) = ((rec + n : Nat) : ℂ))
    (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
            [] dim (groverEnv n k s anc rec) 0 = some C) :
    specTriple grProgReq de F c dim C :=
  groverProgram_correct de F c dim n k s anc rec hRN C
    (fun q hq => grProgC_zeroAt_below_records n k s anc rec hn hanc hrec hdimW q hq C hC)

/-! ## §15 ANTI-VACUITY -/

/-- ⚠ **THE ROW IS NOT MET BY REFUSAL** — the lowering EXISTS at a live point, and the `ensures`
    band there has TWELVE wires, so `padBand dim [] M = 1` is not what makes it true. -/
theorem groverProgram_row_is_satisfiable :
    ∃ C : BaseCom 16,
      (elabAt grGadgets [] 32 (groverEnv 4 1 9 4 8) grProgC).toBaseCom
          [] 16 (groverEnv 4 1 9 4 8) 0 = some C
        ∧ 0 < comOps C
        ∧ ∀ q : Nat, q < 12 → ZeroAt 16 q (c_eval C (pureOf 16 (fun _ => false))) :=
  ⟨_, rfl, by decide,
   fun q hq => grProgC_zeroAt_below_records 4 1 9 4 8 (by omega) (by omega) (by omega)
     (by omega) q hq _ rfl⟩

#print axioms grProgC_zeroAt_inputs
#print axioms grProgC_zeroAt_above_inputs
#print axioms grProgC_zeroAt_below_records
#print axioms groverProgram_correct
#print axioms groverProgram_row_closed
#print axioms groverProgram_row_is_satisfiable
end FormalRV.QParamSpec.CorpusGrover
