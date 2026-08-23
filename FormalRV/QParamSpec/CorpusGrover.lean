import FormalRV.QParamSpec.CorpusShor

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

prog_env grGadgets from "FormalRV/QParamSpec/QParam/20_Grover.prog"
qparmspec_defs grDefs from "FormalRV/QParamSpec/QParam/20_Grover.prog"
qparmspec_def grAndChainReq from "FormalRV/QParamSpec/QParam/20_Grover.prog" for "andChain"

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


end FormalRV.QParamSpec.CorpusGrover
