/-
  FormalRV.Audit.CainXu2026.Semantic.QclaCarry — Draper's carry-lookahead tree, in pieces.

      gadget qclaCarry[…](n, lg, qb, st, qz, qx):
        qclaPRounds(n, lg, qb, st, qx)          @ id()   -- build the propagate tree in qx
        qclaGRounds(n, lg, qb, st, qz, qx)      @ id()   -- generate up the tree, into qz
        qclaCRounds(n, lg, qb, st, qz, qx)      @ id()   -- push carries back down
        qclaPRoundsInv(n, lg, qb, st, qx)       @ id()   -- restore qx to |0>

      assumes  {{ |p>_q[qb, … : st) ⊗ |2*g>_q[qz, qz+n+1) ⊗ |0>_q[qx, qx+n) }}
      ensures  {{ |p>_q[qb, … : st) ⊗ |cWordPG(n,p,g)>_q[qz, qz+n+1) ⊗ |0>_q[qx, qx+n) }}

  ⭐ **THIS ROW GATES FOURTEEN.**  Every open Cain–Xu basis row — `qclaCompute`, `qclaOutOfPlace`,
  `qclaInPlace`, the four `*Std` variants, the four `qcla*Add*` — is a composite over `qclaCarry`
  and `qclaCarryInv`.  Those two are the only leaves left.

  ⚠⚠ **THE ARTIFACT DECLINES TO STATE THE INTERMEDIATE TREE STATES** (`80_CainXu2026.prog:405-408`:
  *"stateable in this grammar but I could not transcribe them with confidence, and a wrong `ensures`
  here is worse than none"*).  They are not guesswork here either — each was CHECKED against a
  transcription of the circuit before any Lean was written (`scratchpad/qcla_levels.py`), at the
  indices the artifact writes and over the inputs its `requires` admits:

      after P level s   X[s][r] = pSpan p (2^s r) (2^s)                    45,780 cells, 0 wrong
      after G level s   Z[j]    = gSpan p g (j - 2^e) (2^e), e = min(ν j, s)  97,470 cells, 0 wrong
      after C level s   Z[j]    = cPG p g j            once ν(j) ≥ s        97,470 cells, 0 wrong
      after P inverse   qx = 0                                             23,370 wires, 0 nonzero

  and the composite itself on 13,120 exhaustive (n ≤ 8) plus 5,600 sampled (n ≤ 64) inputs, all
  admitted, none falsified.

  ⚠⚠⚠ **AND ONE FINDING: `qclaCarry`'s `p·g = 0` CLAUSE IS NOT NEEDED FOR THIS COLUMN.**  Over the
  17,472 inputs that VIOLATE `∀ i < n-1 . bit(p,i+1)*bit(g,i+1) = 0`, the circuit still computes
  `cWordPG` exactly — 0 falsified.  The reason is that `cFromPG` is written with `⊕`, matching the
  `CCX`, where a textbook writes `∨`; the two differ only on `p·g ≠ 0`, which is precisely what the
  clause excludes.  ★ The artifact ALREADY weakened this clause once for the same kind of reason
  (`80_CainXu2026.prog:466-472`).  Nothing here assumes it, so the theorems below are stronger than
  the block requires; the `.prog` is left alone because its RESOURCE column is another lane's.

  ## STATUS

  §1–§3 are done and are the parts that do not depend on the round inductions: the parse, the value
  chain for the recursive `cFromPG`/`cWordPG` (an unresolved `define` evaluates to `0` SILENTLY, so
  without this the row would be green about the constant zero), and the ancilla LAYOUT.  The four
  round inductions and the composite are not written yet.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaBands
import FormalRV.QParamSpec.Corpus.CarryTreeBasis
import FormalRV.QParamSpec.Corpus.CcxLevelBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusCarryTree
open FormalRV.QParamSpec.CorpusCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxCarryReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaCarry"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxCarryReq_is_a_full_triple :
    (cxCarryReq.assumes.isSome && cxCarryReq.ensures.isSome) = true := rfl

/-! ## §1 THE ARTIFACT, AS PARSED -/

def qcPBand : Band :=
  .strided .q (.var "qb") ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "n"))) (.var "st")

def qcZBand : Band :=
  .range .q (.var "qz") (((SExpr.var "qz").add (.var "n")).add (.lit 1))

def qcXBand : Band := .range .q (.var "qx") ((SExpr.var "qx").add (.var "n"))

def qcPre : Writer :=
  .tensor (.tensor (.ketE (.var "p") qcPBand)
    (.ketE ((SExpr.lit 2).mul (.var "g")) qcZBand)) (.ketConst false qcXBand)

def qcPost : Writer :=
  .tensor (.tensor (.ketE (.var "p") qcPBand)
    (.ketE (SExpr.app "cWordPG" [.var "n", .var "p", .var "g"]) qcZBand))
    (.ketConst false qcXBand)

theorem qc_binders : cxCarryReq.binders
    = [("p", some ((SExpr.lit 2).pow (.var "n"))),
       ("g", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem qc_assumes : cxCarryReq.assumes = some { ket := .w qcPre } := rfl

theorem qc_ensures : cxCarryReq.ensures = some { ket := .w qcPost } := rfl

/-! ## §2 THE VALUE CHAIN — `cFromPG` and `cWordPG`

⚠⚠ `SExpr.evalF`'s `.app` arm resolves a `define` through `cxDefs.find?`, and **A `define` THAT
DOES NOT RESOLVE EVALUATES TO `0`, SILENTLY**.  Both pins below are `rfl` against the current
parse, so a rename or a re-spelling of either body is a RED BUILD rather than a row that quietly
becomes about the constant zero.

★ SHAPE FOLLOWED, NOT COPIED: `Rail` §8a′'s `xorN_value_at` is the same recursive-`define`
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

/-- ★ `define cFromPG(0,p,g) = 0`, `cFromPG(k+1,p,g) = bit(g,k) ⊕ (bit(p,k) * cFromPG(k,p,g))`. -/
theorem cx_cFromPG_lookup : cxDefs.find? (fun q => q.1 == "cFromPG")
    = some ("cFromPG", { params := ["k", "p", "g"], body := cFromPGBody }) := rfl

/-- ★ `define cWordPG(n,p,g) = Σ j < n+1 . cFromPG(j,p,g) * 2^j`. -/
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

/-- ★ the one `Bool`↔`Nat` step the recursion takes: `⊕` on bits is `Nat.xor` on their codes, and
`&&` is multiplication.  ⚠ `*` is only `&&` because both factors are `0` or `1`. -/
theorem boolN_xor_mul (a b c : Bool) :
    Nat.xor (boolN a) (boolN b * boolN c) = boolN (xor a (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- ★★★★★★ **`cFromPG(j, p, g)` IS `CarryTreeBasis.cPG`.**

⚠⚠ **THE FUEL IS `F + j`, AND IT HAS TO GROW WITH `j`.**  `cFromPG` recurses on `k − 1`, so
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

/-- ★ the `List.range` fold `valN_sum` hands back IS `Rail.bitWord`. -/
theorem bitWord_eq_foldl (b : Nat → Bool) : ∀ w,
    bitWord b w = (List.range w).foldl (fun acc j => acc + boolN (b j) * 2 ^ j) 0 := by
  intro w
  induction w with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, ← ih, bitWord_succ]
      cases hb : b m <;> simp [boolN, hb]

/-- ★★★★★★ **`cWordPG(n, p, g)` IS THE WORD WHOSE BIT `j` IS THE CARRY INTO POSITION `j`.**

⚠ THE FUEL IS `F + (n + 2)`: the `Σ` itself costs one `.app`, and its body must afford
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
  · -- ★ the body at trip `j`: `cFromPG` gets fuel `(F + n - j) + (j + 1) = F + (n + 1)`, which is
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

/-- ⚠⚠ ANTI-VACUITY.  §2 COMPUTES, and at a carry that really PROPAGATES: with `p = 0b111` and
`g = 0b001` the carry born at position `0` reaches position `3`, so `cWordPG(3, 7, 1) = 0b1110`. -/
theorem cx_cWordPG_is_not_zero : bitWord (cPG 7 1) 4 = 14 := by decide

/-- …and it is the PROPAGATE bits that decide it: clearing `p₁` gives a different word. -/
theorem cx_cWordPG_reads_p : bitWord (cPG 5 1) 4 = 2 := by decide

/-! ## §3 THE ANCILLA LAYOUT

⚠ `qclaPLevel` at level `s` targets `qx + (n − n/2^(s−1)) + r` for `1 ≤ r < n/2^s`, and at `s ≥ 2`
its CONTROLS are level `s−1`'s targets — a DIFFERENT block of the SAME band.  So `ccxLevel_at`'s
two disjointness hypotheses are exactly the claim that the blocks do not overlap, and that is an
arithmetic fact about `⌊n/2^s⌋` rather than a band separation the `requires` could supply.

★ Indexed by the CHILD level `t = s − 1` so that no `Nat` subtraction appears in an exponent. -/

/-- the base of the block level `t+1` writes, as the artifact computes it. -/
def pBase (n t : Nat) : Nat := n - n / 2 ^ t

theorem pBase_zero (n : Nat) : pBase n 0 = 0 := by
  rw [pBase, Nat.pow_zero, Nat.div_one, Nat.sub_self]

/-- ★★★★★ **THE BLOCKS ARE ORDERED AND DO NOT OVERLAP.**  Level `t+1` occupies
`[pBase n t + 1, pBase n t + n/2^(t+1))` and level `t+2` starts at `pBase n (t+1) + 1`, which is at
or above where level `t+1` stopped.

⚠ The whole content is `2·⌊n/2^(t+1)⌋ ≤ ⌊n/2^t⌋`, i.e. `2·⌊m/2⌋ ≤ m` — the ONE place the halving
is not exact, and the reason the tree fits in `n` ancilla rather than `n log n`. -/
theorem pBase_step (n t : Nat) : pBase n t + n / 2 ^ (t + 1) ≤ pBase n (t + 1) + 1 := by
  have hhalf : n / 2 ^ (t + 1) = n / 2 ^ t / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hle : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  have hle' : n / 2 ^ (t + 1) ≤ n := Nat.div_le_self n (2 ^ (t + 1))
  have h2 : 2 * (n / 2 ^ t / 2) ≤ n / 2 ^ t := by omega
  rw [pBase, pBase, hhalf]
  omega

end FormalRV.Audit.CainXu2026.SemanticProof
