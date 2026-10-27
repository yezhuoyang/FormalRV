import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaBands
import FormalRV.QParamSpec.Basis.Arithmetic.CarryTreeBasis
import FormalRV.QParamSpec.Basis.Arithmetic.CarryAddBridge
import FormalRV.QParamSpec.Basis.Arithmetic.CcxLevelBasis
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent

/-!
# Draper's carry-lookahead tree: the value chain and the P rounds

The artifact as parsed; the value chain for the recursive `cFromPG` and `cWordPG`
(`cx_cFromPG_value`, `cx_cWordPG_value`), without which an unresolved `define` would evaluate to
`0`; the ancilla layout (`pBase`); one P level lowered at both of the artifact's branches
(`qclaPLevel_lower_one`, `qclaPLevel_lower_up`) and what it computes (`pLevel_one_value`,
`pLevel_up_value`); and the P rounds lowered (`qclaPRounds_lower`) with their invariant: after `m`
levels every block below `m` holds its propagate. Anti-vacuity checks that a level reads `p` and
that the rounds merge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

qparmspec_def cxCarryReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaCarry"

/-! ## §1 THE ARTIFACT, AS PARSED -/

/-! ## §2 THE VALUE CHAIN — `cFromPG` and `cWordPG`

`SExpr.evalF`'s `.app` arm resolves a `define` through `cxDefs.find?`, and **A `define` THAT
DOES NOT RESOLVE EVALUATES TO `0`, SILENTLY**.  Both pins below are `rfl` against the current
parse, so a rename or a re-spelling of either body is a RED BUILD rather than a row that quietly
becomes about the constant zero.

SHAPE FOLLOWED, NOT COPIED: `Rail` §8a′'s `xorN_value_at` is the same recursive-`define`
chain — `iteCmp` on `k = 0`, recursion on `k − 1` — and this is that argument at `cFromPG`'s body.
If a second `.prog` ever declares `cFromPG`, generalise over the `DefEnv` exactly as §8a′ did
rather than copying this. -/

/-- the body, as the parser folds the artifact's two clauses into one `iteCmp` on `k = 0`. -/
abbrev cFromPGBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.xor
      (SExpr.app "bit" [.var "g", SExpr.sub (.var "k") (.lit 1)])
      (SExpr.mul (SExpr.app "bit" [.var "p", SExpr.sub (.var "k") (.lit 1)])
        (SExpr.app "cFromPG" [SExpr.sub (.var "k") (.lit 1), .var "p", .var "g"])))

/-- `define cFromPG(0,p,g) = 0`, `cFromPG(k+1,p,g) = bit(g,k) ⊕ (bit(p,k) * cFromPG(k,p,g))`. -/
theorem cx_cFromPG_lookup : cxDefs.find? (fun q => q.1 == "cFromPG")
    = some ("cFromPG", { params := ["k", "p", "g"], body := cFromPGBody }) := rfl

/-- `define cWordPG(n,p,g) = Σ j < n+1 . cFromPG(j,p,g) * 2^j`. -/
theorem cx_cWordPG_lookup : cxDefs.find? (fun q => q.1 == "cWordPG")
    = some ("cWordPG",
        { params := ["n", "p", "g"],
          body := SExpr.sum "j" ((SExpr.var "n").add (.lit 1))
            (SExpr.mul (SExpr.app "cFromPG" [.var "j", .var "p", .var "g"])
              ((SExpr.lit 2).pow (.var "j"))) }) := rfl

theorem cFromPG_unfold (F : Nat) (c : Ctx) (Ke Pe Ge : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "cFromPG" [Ke, Pe, Ge])
      = SExpr.evalF cxDefs F
          { c with vars := [("k", SExpr.evalF cxDefs F c Ke),
                            ("p", SExpr.evalF cxDefs F c Pe),
                            ("g", SExpr.evalF cxDefs F c Ge)] ++ c.vars }
          cFromPGBody :=
  evalF_app_any cxDefs F c "cFromPG" "cFromPG" _ _ cx_cFromPG_lookup

/-- the `Nat` a `Bool` occupies in an `SExpr` position. -/
def boolN (b : Bool) : Nat := if b then 1 else 0

theorem bitN_eq_boolN (x k : Nat) : bitN x k = boolN (Nat.testBit x k) := rfl

/-- the one `Bool`↔`Nat` step the recursion takes: `⊕` on bits is `Nat.xor` on their codes, and
`&&` is multiplication.  `*` is only `&&` because both factors are `0` or `1`. -/
theorem boolN_xor_mul (a b c : Bool) :
    Nat.xor (boolN a) (boolN b * boolN c) = boolN (xor a (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **`cFromPG(j, p, g)` IS `CarryTreeBasis.cPG`.**

**THE FUEL IS `F + j`, AND IT HAS TO GROW WITH `j`.**  `cFromPG` recurses on `k − 1`, so
evaluating it at `j` costs `j` nested `.app` steps; at less fuel the arm returns `0` and the chain
would silently read a SHORTER carry — the same over-strength-vs-unmeetable trap `valN_sum`'s
bounded `hbo` records. -/
theorem cx_cFromPG_value (pv gv : Nat) :
    ∀ (j F : Nat) (c : Ctx) (Ke Pe Ge : SExpr),
      SExpr.evalF cxDefs (F + j) c Ke = (j : ℂ) →
      SExpr.evalF cxDefs (F + j) c Pe = (pv : ℂ) →
      SExpr.evalF cxDefs (F + j) c Ge = (gv : ℂ) →
      SExpr.evalF cxDefs (F + (j + 1)) c (SExpr.app "cFromPG" [Ke, Pe, Ge])
        = ((boolN (cPG pv gv j) : Nat) : ℂ) := by
  intro j
  induction j with
  | zero =>
      intro F c Ke Pe Ge hK _ _
      simp only [Nat.add_zero] at hK
      rw [show F + (0 + 1) = F + 1 from by omega, cFromPG_unfold F c Ke Pe Ge, hK]
      set c' : Ctx := { c with vars := [("k", ((0 : Nat) : ℂ)),
                                        ("p", SExpr.evalF cxDefs F c Pe),
                                        ("g", SExpr.evalF cxDefs F c Ge)] ++ c.vars } with hc'
      refine valN_iteCmp_eq cxDefs F c' _ _ _ _ 0 0 (boolN (cPG pv gv 0))
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; rw [cPG_zero, boolN]; exact valN_lit _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Pe Ge hK hP hG
      rw [show F + (K + 1 + 1) = (F + (K + 1)) + 1 from by omega,
        cFromPG_unfold (F + (K + 1)) c Ke Pe Ge, hK, hP, hG]
      set c' : Ctx := { c with vars := [("k", ((K + 1 : Nat) : ℂ)), ("p", (pv : ℂ)),
                                        ("g", (gv : ℂ))] ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "k") = ((K + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvp : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "p") = ((pv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvg : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "g") = ((gv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF cxDefs f c' (SExpr.sub (.var "k") (.lit 1))
          = ((K : Nat) : ℂ) := by
        intro f
        have h := valN_sub cxDefs f c' (.var "k") (.lit 1) (K + 1) 1 (hvk f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF cxDefs (F + (K + 1)) c'
          (SExpr.app "cFromPG" [SExpr.sub (.var "k") (.lit 1), .var "p", .var "g"])
          = ((boolN (cPG pv gv K) : Nat) : ℂ) := ih F c' _ _ _ (hpred _) (hvp _) (hvg _)
      have hbg : SExpr.evalF cxDefs (F + (K + 1)) c'
          (SExpr.app "bit" [.var "g", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN gv K : Nat) : ℂ) := by
        rw [show F + (K + 1) = (F + K) + 1 from by omega]
        exact bit_value_gen cxDefs cx_bit_lookup (F + K) c' _ _ gv K (hvg _) (hpred _)
      have hbp : SExpr.evalF cxDefs (F + (K + 1)) c'
          (SExpr.app "bit" [.var "p", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN pv K : Nat) : ℂ) := by
        rw [show F + (K + 1) = (F + K) + 1 from by omega]
        exact bit_value_gen cxDefs cx_bit_lookup (F + K) c' _ _ pv K (hvp _) (hpred _)
      refine valN_iteCmp_eq cxDefs (F + (K + 1)) c' _ _ _ _ (K + 1) 0
        (boolN (cPG pv gv (K + 1))) (hvk _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        have hval : Nat.xor (bitN gv K) (bitN pv K * boolN (cPG pv gv K))
            = boolN (cPG pv gv (K + 1)) := by
          rw [cPG_succ, bitN_eq_boolN, bitN_eq_boolN, boolN_xor_mul]
        rw [← hval]
        exact valN_xor _ _ _ _ _ _ _ hbg (valN_mul _ _ _ _ _ _ _ hbp hrec)

/-! ### §2b THE WORD -/

/-- the `List.range` fold `valN_sum` hands back IS `Rail.bitWord`. -/
theorem bitWord_eq_foldl (b : Nat → Bool) : ∀ w,
    bitWord b w = (List.range w).foldl (fun acc j => acc + boolN (b j) * 2 ^ j) 0 := by
  intro w
  simpa only [boolN, ite_mul, one_mul, zero_mul] using
    FormalRV.QParamSpec.BasisReadoutEvent.bitWord_eq_foldl b w

/-- **`cWordPG(n, p, g)` IS THE WORD WHOSE BIT `j` IS THE CARRY INTO POSITION `j`.**

THE FUEL IS `F + (n + 2)`: the `Σ` itself costs one `.app`, and its body must afford
`cFromPG` at the LARGEST index the binder reaches, which is `n`. -/
theorem cx_cWordPG_value (pv gv n F : Nat) (c : Ctx) (Ne Pe Ge : SExpr)
    (hN : SExpr.evalF cxDefs (F + (n + 1)) c Ne = (n : ℂ))
    (hP : SExpr.evalF cxDefs (F + (n + 1)) c Pe = (pv : ℂ))
    (hG : SExpr.evalF cxDefs (F + (n + 1)) c Ge = (gv : ℂ)) :
    SExpr.evalF cxDefs (F + (n + 2)) c (SExpr.app "cWordPG" [Ne, Pe, Ge])
      = ((bitWord (cPG pv gv) (n + 1) : Nat) : ℂ) := by
  have hunf : SExpr.evalF cxDefs ((F + (n + 1)) + 1) c (SExpr.app "cWordPG" [Ne, Pe, Ge])
      = SExpr.evalF cxDefs (F + (n + 1))
          { c with vars := [("n", SExpr.evalF cxDefs (F + (n + 1)) c Ne),
                            ("p", SExpr.evalF cxDefs (F + (n + 1)) c Pe),
                            ("g", SExpr.evalF cxDefs (F + (n + 1)) c Ge)] ++ c.vars }
          (SExpr.sum "j" ((SExpr.var "n").add (.lit 1))
            (SExpr.mul (SExpr.app "cFromPG" [.var "j", .var "p", .var "g"])
              ((SExpr.lit 2).pow (.var "j")))) :=
    evalF_app_any cxDefs (F + (n + 1)) c "cWordPG" "cWordPG" _ _ cx_cWordPG_lookup
  rw [show F + (n + 2) = (F + (n + 1)) + 1 from by omega, hunf, hN, hP, hG]
  set c' : Ctx := { c with vars := [("n", ((n : Nat) : ℂ)), ("p", (pv : ℂ)), ("g", (gv : ℂ))]
                          ++ c.vars } with hc'
  have hbd : SExpr.evalF cxDefs (F + (n + 1)) c' ((SExpr.var "n").add (.lit 1))
      = ((n + 1 : Nat) : ℂ) :=
    valN_add _ _ _ _ _ n 1 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
  refine Eq.trans (valN_sum cxDefs (F + (n + 1)) c' "j" _ _ (n + 1)
    (fun j => boolN (cPG pv gv j) * 2 ^ j) hbd (fun j hj => ?_)) ?_
  · -- the body at trip `j`: `cFromPG` gets fuel `(F + n - j) + (j + 1) = F + (n + 1)`, which is
    --   why the budget had to be stated as a SUM and not as a bound.
    have hsplit : F + (n + 1) = (F + n - j) + (j + 1) := by omega
    have hsplit' : F + (n + 1) = (F + n - j) + j + 1 := by omega
    refine valN_mul _ _ _ _ _ _ _ ?_
      (valN_pow _ _ _ _ _ 2 j (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
    rw [hsplit]
    refine cx_cFromPG_value pv gv j (F + n - j) _ _ _ _ ?_ ?_ ?_
    · rw [show F + n - j + j = F + n from by omega]
      exact valN_var _ _ _ _ _ rfl
    · rw [show F + n - j + j = F + n from by omega]
      exact valN_var _ _ _ _ _ rfl
    · rw [show F + n - j + j = F + n from by omega]
      exact valN_var _ _ _ _ _ rfl
  · rw [bitWord_eq_foldl]

/-! ## §3 THE ANCILLA LAYOUT

`qclaPLevel` at level `s` targets `qx + (n − n/2^(s−1)) + r` for `1 ≤ r < n/2^s`, and at `s ≥ 2`
its CONTROLS are level `s−1`'s targets — a DIFFERENT block of the SAME band.  So `ccxLevel_at`'s
two disjointness hypotheses are exactly the claim that the blocks do not overlap, and that is an
arithmetic fact about `⌊n/2^s⌋` rather than a band separation the `requires` could supply.

Indexed by the CHILD level `t = s − 1` so that no `Nat` subtraction appears in an exponent. -/

/-- the base of the block level `t+1` writes, as the artifact computes it. -/
def pBase (n t : Nat) : Nat := n - n / 2 ^ t

theorem pBase_zero (n : Nat) : pBase n 0 = 0 := by
  rw [pBase, Nat.pow_zero, Nat.div_one, Nat.sub_self]

/-- **THE BLOCKS ARE ORDERED AND DO NOT OVERLAP.**  Level `t+1` occupies
`[pBase n t + 1, pBase n t + n/2^(t+1))` and level `t+2` starts at `pBase n (t+1) + 1`, which is at
or above where level `t+1` stopped.

The whole content is `2·⌊n/2^(t+1)⌋ ≤ ⌊n/2^t⌋`, i.e. `2·⌊m/2⌋ ≤ m` — the ONE place the halving
is not exact, and the reason the tree fits in `n` ancilla rather than `n log n`. -/
theorem pBase_step (n t : Nat) : pBase n t + n / 2 ^ (t + 1) ≤ pBase n (t + 1) + 1 := by
  have hhalf : n / 2 ^ (t + 1) = n / 2 ^ t / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hle : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  have hle' : n / 2 ^ (t + 1) ≤ n := Nat.div_le_self n (2 ^ (t + 1))
  have h2 : 2 * (n / 2 ^ t / 2) ≤ n / 2 ^ t := by omega
  rw [pBase, pBase, hhalf]
  omega

/-! ## §4 ONE P LEVEL, LOWERED

**TWO LEMMAS, BECAUSE THE CIRCUIT HAS TWO BRANCHES.**  `qclaPLevel`'s body is
`ite (isZero (s − 1)) … …`, resolved at ELABORATION time, so at a SYMBOLIC `s` it does not reduce
at all.  Level `1` reads the `qb` band; every level above reads the ancilla block the level below
wrote.  Splitting here is not a convenience — it is the artifact's own branch.

Both are `F + 4`, and each fuel is a constructor: `call`, `forRange`, `ite`, `CCX`.

THE LOOP STARTS AT `r = 1`, so cell `k` is trip `r = k + 1` and every base below carries one
extra step.  `qclaGLevel` starts at `r = 0` and `qclaCLevel` at `r = 1`; getting this wrong shifts
a whole level by one block and still type-checks. -/

/-- **LITERAL ARGS, AND THAT IS WHAT MAKES THESE ENV-GENERIC.**  `elabAt`'s call arm
LITERALISES its arguments before substituting, so a call written with `GExpr.var` and the same call
written with `GExpr.lit` of the looked-up value are the SAME elaboration.  Stating the two lemmas
below at literals frees them from the caller's `VarEnv` SHAPE — which matters because
`qclaPRounds` reaches this call under one more binder (`s`) than `qclaCarry` does. -/
abbrev qcCallPLevel (n qb st qx s : Nat) : Circ := Circ.call "qclaPLevel"
  [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qx, GExpr.lit s]
  (MapExpr.gen (GExpr.var "#i"))

/-- level `1`: both controls in the `qb` band at stride `2·st`, targets at `qx + 1` upward. -/
theorem qclaPLevel_lower_one (dim n qb st qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallPLevel n qb st qx 1)).toBaseCom [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st) (qx + 1) 1 (n / 2 - 1))) := by
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallPLevel n qb st qx 1)
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qb + st * (2 * (1 + k))))
                   (GExpr.lit (qb + st * (2 * (1 + k) + 1)))
                   (GExpr.lit (qx + n - n / 2 ^ (1 - 1) + (1 + k))))
          (n / 2 ^ 1 - 1) := rfl
  rw [hel, show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
  refine toBaseCom_ccxLevel [] venv 0 _ (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
    (qx + 1) 1 (fun k => ?_) _
  rw [show qb + st * (2 * (1 + k)) = qb + 2 * st + 2 * st * k from by ring,
    show qb + st * (2 * (1 + k) + 1) = qb + 3 * st + 2 * st * k from by ring,
    show qx + n - n / 2 ^ (1 - 1) + (1 + k) = qx + 1 + 1 * k from by
      norm_num; omega]
  show some (Com.embedU (BaseUCom.CCX (0 + (qb + 2 * st + 2 * st * k))
      (0 + (qb + 3 * st + 2 * st * k)) (0 + (qx + 1 + 1 * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-- level `t + 2`: BOTH controls are the level below's own block, read at even/odd index. -/
theorem qclaPLevel_lower_up (dim n qb st qx t F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallPLevel n qb st qx (t + 2))).toBaseCom [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
            (qx + pBase n (t + 1) + 1) 1 (n / 2 ^ (t + 2) - 1))) := by
  have hd0 : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  have hd1 : n / 2 ^ (t + 1) ≤ n := Nat.div_le_self n (2 ^ (t + 1))
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallPLevel n qb st qx (t + 2))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qx + n - n / 2 ^ (t + 2 - 2) + 2 * (1 + k)))
                   (GExpr.lit (qx + n - n / 2 ^ (t + 2 - 2) + 2 * (1 + k) + 1))
                   (GExpr.lit (qx + n - n / 2 ^ (t + 2 - 1) + (1 + k))))
          (n / 2 ^ (t + 2) - 1) := rfl
  rw [hel]
  refine toBaseCom_ccxLevel [] venv 0 _ (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
    (qx + pBase n (t + 1) + 1) 1 (fun k => ?_) _
  rw [pBase, pBase,
    show qx + n - n / 2 ^ (t + 2 - 2) + 2 * (1 + k) = qx + (n - n / 2 ^ t) + 2 + 2 * k from by
      rw [show t + 2 - 2 = t from by omega]; omega,
    show qx + (n - n / 2 ^ t) + 2 + 2 * k + 1 = qx + (n - n / 2 ^ t) + 3 + 2 * k from by omega,
    show qx + n - n / 2 ^ (t + 2 - 1) + (1 + k) = qx + (n - n / 2 ^ (t + 1)) + 1 + 1 * k from by
      rw [show t + 2 - 1 = t + 1 from by omega]; omega]
  show some (Com.embedU (BaseUCom.CCX (0 + (qx + (n - n / 2 ^ t) + 2 + 2 * k))
      (0 + (qx + (n - n / 2 ^ t) + 3 + 2 * k))
      (0 + (qx + (n - n / 2 ^ (t + 1)) + 1 + 1 * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-! ## §5 WHAT ONE P LEVEL COMPUTES

`pSpan_P_step` does the arithmetic; everything here is about WHICH WIRE holds what. -/

/-- a two-bit block is just the two bits. -/
theorem pSpan_two (p a : Nat) : pSpan p a 2 = (Nat.testBit p a && Nat.testBit p (a + 1)) := by
  rw [show (2 : Nat) = 1 + 1 from rfl, pSpan_split p a 1 1, pSpan_one, pSpan_one]

/-- **LEVEL 1 READS THE `qb` BAND AND WRITES WIDTH-2 BLOCKS.**

`hfresh` is the ancilla's `|0⟩`: without it the `CCX` would XOR onto whatever was there and the
level would not COMPUTE the block, it would toggle it. -/
theorem pLevel_one_value (n qb st qx p : Nat) (hst : 0 < st) (f : BasisFn)
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hfresh : ∀ k, k < n / 2 - 1 → f (qx + 1 + k) = false)
    (hqbx : ∀ i, i < n → ∀ j, j < n / 2 - 1 → qb + st * i ≠ qx + 1 + j)
    (k : Nat) (hk : k < n / 2 - 1) (hn : 2 * (n / 2) ≤ n) :
    Gate.applyNat (ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st) (qx + 1) 1
        (n / 2 - 1)) f (qx + 1 + 1 * k)
      = pSpan p (2 ^ 1 * (1 + k)) (2 ^ 1) := by
  have hlo : 2 * (1 + k) < n := by omega
  have hhi : 2 * (1 + k) + 1 < n := by omega
  rw [ccxLevel_at (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st) (qx + 1) 1 (by omega) f
      (n / 2 - 1)
      (fun i hi j hj => by
        rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
          show qx + 1 + 1 * j = qx + 1 + j from by ring]
        exact hqbx (2 * (1 + i)) (by omega) j (by omega))
      (fun i hi j hj => by
        rw [show qb + 3 * st + 2 * st * i = qb + st * (2 * (1 + i) + 1) from by ring,
          show qx + 1 + 1 * j = qx + 1 + j from by ring]
        exact hqbx (2 * (1 + i) + 1) (by omega) j (by omega))
      k hk,
    show qx + 1 + 1 * k = qx + 1 + k from by ring,
    hfresh k hk, Bool.false_xor,
    show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
    show qb + 3 * st + 2 * st * k = qb + st * (2 * (1 + k) + 1) from by ring,
    hbits (2 * (1 + k)) hlo, hbits (2 * (1 + k) + 1) hhi,
    show (2 : Nat) ^ 1 * (1 + k) = 2 * (1 + k) from by ring,
    show (2 : Nat) ^ 1 = 2 from by norm_num, pSpan_two]

/-- **LEVEL `t+2` MERGES THE LEVEL BELOW.**  This is `pSpan_P_step`, wired: the two
controls hold the two children and the target is fresh. -/
theorem pLevel_up_value (n qx p t : Nat) (f : BasisFn)
    (hchild : ∀ r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)))
    (hfresh : ∀ k, k < n / 2 ^ (t + 2) - 1 → f (qx + pBase n (t + 1) + 1 + k) = false)
    (hdisj : ∀ i, i < n / 2 ^ (t + 1) → ∀ j, j < n / 2 ^ (t + 2) →
      qx + pBase n t + i ≠ qx + pBase n (t + 1) + 1 + j)
    (k : Nat) (hk : k < n / 2 ^ (t + 2) - 1) (hhalf : 2 * (n / 2 ^ (t + 2)) ≤ n / 2 ^ (t + 1)) :
    Gate.applyNat (ccxLevel (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
        (qx + pBase n (t + 1) + 1) 1 (n / 2 ^ (t + 2) - 1)) f
        (qx + pBase n (t + 1) + 1 + 1 * k)
      = pSpan p (2 ^ (t + 2) * (1 + k)) (2 ^ (t + 2)) := by
  rw [ccxLevel_at (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2 (qx + pBase n (t + 1) + 1) 1
      (by omega) f (n / 2 ^ (t + 2) - 1)
      (fun i hi j hj => by
        rw [show qx + pBase n t + 2 + 2 * i = qx + pBase n t + (2 * (1 + i)) from by ring,
          show qx + pBase n (t + 1) + 1 + 1 * j = qx + pBase n (t + 1) + 1 + j from by ring]
        exact hdisj (2 * (1 + i)) (by omega) j (by omega))
      (fun i hi j hj => by
        rw [show qx + pBase n t + 3 + 2 * i = qx + pBase n t + (2 * (1 + i) + 1) from by ring,
          show qx + pBase n (t + 1) + 1 + 1 * j = qx + pBase n (t + 1) + 1 + j from by ring]
        exact hdisj (2 * (1 + i) + 1) (by omega) j (by omega))
      k hk,
    show qx + pBase n (t + 1) + 1 + 1 * k = qx + pBase n (t + 1) + 1 + k from by ring,
    hfresh k hk, Bool.false_xor,
    show qx + pBase n t + 2 + 2 * k = qx + pBase n t + (2 * (1 + k)) from by ring,
    show qx + pBase n t + 3 + 2 * k = qx + pBase n t + (2 * (1 + k) + 1) from by ring,
    hchild (2 * (1 + k)) (by omega) (by omega),
    hchild (2 * (1 + k) + 1) (by omega) (by omega),
    show (2 : Nat) ^ (t + 1) * (2 * (1 + k)) = 2 ^ (t + 1) * (2 * (1 + k)) from rfl]
  exact pSpan_P_step p (t + 1) (1 + k)

/-! ### §5b ANTI-VACUITY — the level is not constant, and it reads `p`

`n = 8`, `qb = 0`, `st = 2`, `qx = 20`, `p = 207 = 0b11001111`.  The three width-2 blocks
`[2,4)`, `[4,6)`, `[6,8)` read `11`, `00`, `11`, so level 1 must write `true`, `false`, `true` —
a level that ignored `p`, or read the wrong wire, could not produce all three. -/

/-! ## §6 THE P ROUNDS, LOWERED

`qclaPRounds` is `for 1 ≤ s < lg: qclaPLevel(…, s)`, so its cell at loop index `k` is level
`s = k + 1` — and THAT is why `pLevelGate`'s two arms are indexed `0` and `t + 1` rather than `1`
and `t + 2`.  Both arms are written with `pBase`, so level `m`'s targets are uniformly
`qx + pBase n m + 1 + k`; §7 needs that uniformity and `pBase_zero` is what buys it. -/

noncomputable def pLevelGate (n qb st qx : Nat) : Nat → Gate
  | 0     => ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
               (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1)
  | t + 1 => ccxLevel (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
               (qx + pBase n (t + 1) + 1) 1 (n / 2 ^ (t + 2) - 1)

theorem qclaPRounds_lower (dim n lg qb st qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 6) env
        (Circ.call "qclaPRounds"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (pLevelGate n qb st qx) (lg - 1))) := by
  have hel : elabAt cxGadgets [] (F + 6) env
      (Circ.call "qclaPRounds"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          elabAt cxGadgets [] (F + 4)
            (("s", 1 + k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx)
              :: env)
            (qcCallPLevel n qb st qx (1 + k)))
          (lg - 1) := rfl
  rw [hel]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (pLevelGate n qb st qx) (fun k => ?_) _
  cases k with
  | zero =>
      rw [show 1 + 0 = 1 from rfl, qclaPLevel_lower_one dim n qb st qx F _ venv,
        show pLevelGate n qb st qx 0
          = ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
              (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1) from rfl,
        pBase_zero, show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
  | succ t =>
      rw [show 1 + (t + 1) = t + 2 from by omega,
        qclaPLevel_lower_up dim n qb st qx t F _ venv]
      rfl

/-! ## §7 WHAT THE P ROUNDS COMPUTE

**THE INDUCTION IS OVER LEVELS, AND EVERY LEVEL READS THE ONE BELOW IT.**  So the invariant
cannot be "level `m`'s block is right" — it has to be "EVERY level below `m` is right", and the
step needs three things at once: the CHILD block (from the IH), its own targets still FRESH (from
`pRounds_off`, because the blocks are disjoint), and that disjointness (§3's `pBase_step`). -/

theorem pBase_mono (n : Nat) {t u : Nat} (h : t ≤ u) : pBase n t ≤ pBase n u := by
  have h1 : n / 2 ^ u ≤ n / 2 ^ t :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) h) (Nat.two_pow_pos t)
  have h2 : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  rw [pBase, pBase]
  omega

/-- level `t`'s block sits strictly BELOW level `u`'s, for `t < u` — the blocks are ORDERED, not
merely distinct, which is what lets a single `<` discharge every disjointness side goal. -/
theorem pBlock_lt (n t u r : Nat) (htu : t < u) (hr : r < n / 2 ^ (t + 1)) :
    pBase n t + r < pBase n u + 1 := by
  have h1 := pBase_step n t
  have h2 := pBase_mono n (show t + 1 ≤ u from htu)
  omega

/-- …and every block stays inside the `n`-wire ancilla band.  `r < n/2^(m+1)` is what forces
`n/2^m ≥ 2`; at an EMPTY block the bound would be false and there is nothing to prove. -/
theorem pBlock_lt_n (n m r : Nat) (hr : r < n / 2 ^ (m + 1)) : pBase n m + r < n := by
  have hhalf : n / 2 ^ (m + 1) = n / 2 ^ m / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hle : n / 2 ^ m ≤ n := Nat.div_le_self n (2 ^ m)
  rw [pBase]
  omega

/-- one level touches only its own block. -/
theorem pLevelGate_off (n qb st qx m : Nat) (f : BasisFn) (w : Nat)
    (hw : ∀ k, k < n / 2 ^ (m + 1) - 1 → w ≠ qx + pBase n m + 1 + k) :
    Gate.applyNat (pLevelGate n qb st qx m) f w = f w := by
  cases m with
  | zero =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qx + pBase n 0 + 1 + 1 * k = qx + pBase n 0 + 1 + k from by ring]
      exact hw k (by simpa using hk)
  | succ t =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qx + pBase n (t + 1) + 1 + 1 * k = qx + pBase n (t + 1) + 1 + k from by ring]
      exact hw k hk

/-- the rounds leave everything off the ancilla blocks — the `qb` band included — as they found
it.  This is what carries `hbits` and the `|0⟩` through the whole tree. -/
theorem pRounds_off (n qb st qx : Nat) (f : BasisFn) (w : Nat) :
    ∀ m, (∀ t, t < m → ∀ k, k < n / 2 ^ (t + 1) - 1 → w ≠ qx + pBase n t + 1 + k) →
      Gate.applyNat (ascGate (pLevelGate n qb st qx) m) f w = f w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hw
      rw [applyNat_ascGate_succ,
        pLevelGate_off n qb st qx M _ w (fun k hk => hw M (by omega) k hk),
        ih (fun t ht k hk => hw t (by omega) k hk)]

/-! ### §7b ANTI-VACUITY — the ROUNDS really merge

`n = 8`, `qb = 0`, `st = 2`, `qx = 20`, `p = 243 = 0b11110011`, two levels run.

    width-2 blocks   [2,4) = 00 → false      [4,6) = 11 → true    [6,8) = 11 → true
    width-4 block    [4,8) = 1111 → true

So ONE run of the rounds leaves `false` at level 1's first block and `true` at level 2's — the
level-2 value is the AND of the two level-1 values above it, which is exactly the merge.  A tree
that never ran its second level, or that read the wrong child block, could not produce both.

`qx + pBase 8 1 + 1 = 20 + 4 + 1 = 25` is the wire the CONCRETE elaboration of `qclaPLevel` at
`s = 2` targets — the same `25` that appears in the `#eval` this file's §4 was read off. -/

end FormalRV.Audit.CainXu2026.SemanticProof
