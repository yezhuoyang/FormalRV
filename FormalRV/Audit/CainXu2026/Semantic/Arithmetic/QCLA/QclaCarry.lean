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

  ⚠⚠ **THE ARTIFACT DECLINES TO STATE THE INTERMEDIATE TREE STATES** (`CainXu2026.prog:405-408`:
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
  (`CainXu2026.prog:466-472`).  Nothing here assumes it, so the theorems below are stronger than
  the block requires; the `.prog` is left alone because its RESOURCE column is another lane's.

  ## STATUS — ⭐ CLOSED

  DONE — §1 the parse; §2 the value chain for the recursive `cFromPG`/`cWordPG` (an unresolved
  `define` evaluates to `0` SILENTLY, so without this the row would be green about the constant
  zero); §3 the ancilla LAYOUT; §4 ONE P LEVEL lowered, at both of the artifact's branches; §5 what
  one P level COMPUTES; §6 the P ROUNDS lowered; §7 **the P-rounds INVARIANT** — after `m` levels
  every block below `m` holds its propagate, which is the first of the four measured invariants
  actually proved.

  §8 ONE G LEVEL lowered, at both branches; §9 what one G level COMPUTES — and its upper arm is
  `gSpan_G_step` VERBATIM, which is the payoff of stating the monoid law at the artifact's own
  indices.

  §10 the G ROUNDS lowered; §11 **the G-rounds INVARIANT** — the second of the four measured
  invariants proved.  ⭐⭐ It is SIMPLER than the measurement suggested: the measurement reports
  `Z[j] = gSpan p g (j − 2^e) (2^e)` with `e = min(ν j, s)`, but the only clause the next level ever
  READS is the one at `ν j ≥ s`, so the inductive statement is just “after `m` levels every
  MULTIPLE of `2^m` holds its width-`2^m` generate”.  Carrying `ν` would have been a second, harder
  proof about the same circuit.

  §12 ONE C LEVEL lowered, at both branches; §13 what one C level COMPUTES — and BOTH arms are
  `gSpan_C_step`, so all three of §3's steps have now been spent exactly once each.

  §14 the ν-BRIDGE — after ANY `M ≥ e` G levels, an ODD multiple of `2^e` still holds its
  width-`2^e` generate, because no level above `e` ever targets one.  That is the join between
  §11 (multiples of `2^m` after `m` levels) and §13 (which reads wires of valuation EXACTLY `e`).
  §15 the C ROUNDS lowered — the file's first DESCENDING loop — plus `applyNat_cRun_succ`, the
  outer peel the C-rounds induction will recurse on.

  §16 **the C-rounds INVARIANT** — the third of the four measured invariants.  After the levels
  `s+d-1 … s`, every multiple of `2^s` holds `cPG`.  Three cases at the step, and only ONE is the
  circuit doing work: an EVEN multiple (untouched, from the IH), `u = 1` (never targeted — and that
  is exactly why `qclaCLevel` starts its loop at `r = 1`: the G rounds already left `cPG` on the
  tree's leftmost wire at every level), and an odd `u ≥ 3` (the C level's own cell, i.e. §13).

  §17 **the P INVERSE** — the fourth and last measured invariant, and the one that needs NO
  arithmetic: `qclaPRoundsInv` runs the SAME levels reversed and each level is an INVOLUTION, so
  the composite is the identity on `qx` by `Rail.downGate_ascGate_cancel` without any reference to
  what the levels compute.  ★ The G and C rounds in between never touch `qx`, which is why the
  cancellation still applies across them.

  ⭐ ALL FOUR MEASURED INVARIANTS ARE NOW THEOREMS.

  §18 the COMPOSITE, LOWERED — the four-call body reaches `carryGate`, and the four round lemmas
  are env-generic (literal args) so `qclaCarry`'s SIX-parameter frame can cite them.

  §19 the FRAME for the P inverse — the obligation §18 named, now closed.  `pInv_restores_framed`
  says the ancilla comes back even though the uncompute's input is only AGREED with the forward
  pass's output on `qb ∪ qx`, which is all the G and C rounds leave intact.

  §20 **THE COMPOSITE'S ACTION** — the four stages chained.  After all four,

      qb band  |p⟩ unchanged        qz band  cPG p g j        qx band  back to |0⟩

  and §20b checks it end to end on a run that uses every stage: at `g = 1` the carry crosses all
  four positions when `p = 0b1110` and dies at position 2 when `p = 0b1010`, with the ancilla
  restored either way.

  §21 the ENCODING — `qcEnc`, and `carryGate_enc`: the circuit takes one encoding to the other AT
  EVERY WIRE, which is the equality `specTriple` asks for and what §20's three band facts do not
  yet say.  ⚠ FOUR CASES, and two exist only because `BasisFn` is TOTAL: the carry-IN wire
  `qz + 0`, which lies in the band and is written by NOTHING (the G levels start at `qz + 2^(e+1)`,
  the C levels at `qz + 3·2^e`), and a wire in no band at all.

  §22 WELL-TYPEDNESS — six conditions per `CCX` across four level families, and the two P families
  share their tuples because the inverse runs the SAME levels.

  §23 **THE ROW** — `specTriple_of_basis_relabel`, whose two obligations are §21 (the cells) and
  `c_eval_gateCom` + §22 (the relabelling).  §24 the WELD (the row is about the PARSED call, not
  about a Lean definition) and the witness.

  ⭐ **`qclaCarry` AND `qclaCarryInv` ARE CLOSED** — the lane's two leaves.

  §25/§26 START `qclaCarryInv`, THE LANE'S OTHER LEAF, AND IT COMES ALMOST FREE.  It runs
  `P ; C⁻¹ ; G⁻¹ ; P⁻¹` where `qclaCarry` runs `P ; G ; C ; P⁻¹`, so the concatenation telescopes
  from the middle outwards — `P⁻¹P`, `CC⁻¹`, `GG⁻¹`, `PP⁻¹` — and `carryInv_cancels` never
  mentions a carry.  With `carryGate_enc` that already gives `carryInvGate_enc`, which IS the
  inverse row's content: its `assumes` is `qclaCarry`'s `ensures` and vice versa.

  §27 lowers it (`qclaCRoundsInv` ASCENDING over the C levels, `qclaGRoundsInv` DESCENDING over
  the G levels) and §28 is the row — §23 with the two writers swapped.  ⭐ **BOTH LEAVES ARE
  CLOSED.**  The lane's remaining twelve rows are all composites over them.

  §29–§36 ARE THE FIRST OF THOSE COMPOSITES, `qclaCompute` = `InitG ; InitP ; Carry`.  §29 lowers
  it, §30/§31 say what it does (`cmpP`/`cmpG`, and §6 is why the tree's (p,g) carry IS the ripple
  carry of the ORIGINAL operands), §32/§33 are the value chains its `ensures` names, and §34–§36
  are the encoding, the row and the weld.
  ⚠ THE FUEL JUMPS TO `F + (2n + 2)`, AND `carryWord` IS WHY: a writer reads ALL its values at the
  band fuel, so ONE deeply nested `define` prices the whole row.  `carryAt` costs TWO fuels per
  level because it recurses through `maj3`'s ARGUMENTS.
  §38–§40 CLOSE `qclaComputeInv`, WHICH IS THE SAME THREE STAGES REVERSED.  ★ The middle two cancel
  because `cxLevel`/`ccxLevel` are involutions and the outer two because §26 already telescoped the
  carry tree, so §39 says NOTHING about carries — exactly as §26 said nothing about them.
  ⚠ THE INVERSE ROW IS THE ONE THAT NEEDS THE FULL `BasisFn` EQUALITY (`computeGate_enc`, five
  cases) where §35 needed only the CELLS: its `act` is the inverse applied to the POST encoding,
  and the only cheap way to know that state is to say the forward circuit produced it.

  §41–§43 ARE `qclaOutOfPlace`, AND THEY ARE WHAT THE WHOLE LANE WAS FOR: `ensures |u + v⟩`, a real
  ADDITION.  §32's value chain gave `carryWord`; `Corpus/CarryAddBridge` is what says that word IS
  the ripple carry, by meeting `Adder.carry` — which the Arithmetic rail tied to `testBit (u + v)`
  long ago.  NO NEW ARITHMETIC IS PROVED IN THIS FILE.
  ★ THE FUEL DROPS BACK TO `F + 2`.  A ROW'S FUEL IS A PROPERTY OF ITS `ensures` TEXT, NOT OF ITS
  CIRCUIT: `u + v` is an SExpr `add` and costs nothing, though the circuit is strictly BIGGER than
  `qclaCompute`'s.
  ⚠ THE LONE `CX(qa, qz)` IS NOT AN AFTERTHOUGHT — `qclaInitP` runs from index 1, so `qb` bit 0
  keeps `v₀`, and this one CX is where `u₀` finally reaches the sum.

  §44–§47 ARE `qclaInPlace`, DRAPER'S IN-PLACE ADDER — EIGHT STAGES, AND THE ANSWER IS ALREADY
  THERE AFTER STAGE 4.  Stages 5–8 exist ONLY to clear `qz`, and they must do it WITHOUT `v`,
  which stage 4 overwrote.  §7 of `CarryTreeBasis` (“the carry cannot tell `v` from `¬s`”) is why
  that is possible; it is spent once, in `hZW`.
  ⚠⚠ STAGE 7 IS THE ONLY ONE THAT CANNOT BE TRACKED BAND BY BAND.  `computeInvGate` is known only
  through `computeInv_cancels`, an equality of WHOLE STATES — so §46 must produce a full `BasisFn`
  equality there, and THAT is why every intermediate carries an `off` fact and not just four band
  facts.  ★ Everything else is `_at`/`_off` bookkeeping.
  ⚠ `lgIn` IS A NAT-SUBTRACTION IDIOM FOR AN `if`: `lg - 1` when `n = 2^lg`, `lg` otherwise.
  ⚠ THE WIDTH-`n-1` STAGE SEES **MASKED** OPERANDS — `computeGate_action` wants both below
  `2^(n-1)` and `u` is only below `2^n`, hence `u2`/`W2` and `carryAtB_congr_below`.

  ⚠⚠ §35 NEEDS `qz + 0` SEPARATIONS THE BLOCK'S `requires` DOES NOT STATE — see the row's
  docstring.  The same hole is in `qclaCarry`/`qclaCarryInv`/`qclaComputeInv`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaBands
import FormalRV.QParamSpec.Basis.Arithmetic.CarryTreeBasis
import FormalRV.QParamSpec.Basis.Arithmetic.CarryAddBridge
import FormalRV.QParamSpec.Basis.Arithmetic.CcxLevelBasis
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent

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
open Matrix FormalRV.BQAlgo

qparmspec_def cxCarryReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaCarry"

/-! ## §1 THE ARTIFACT, AS PARSED -/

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
  simpa only [boolN, ite_mul, one_mul, zero_mul] using
    FormalRV.QParamSpec.BasisReadoutEvent.bitWord_eq_foldl b w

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

/-! ## §4 ONE P LEVEL, LOWERED

⚠⚠ **TWO LEMMAS, BECAUSE THE CIRCUIT HAS TWO BRANCHES.**  `qclaPLevel`'s body is
`ite (isZero (s − 1)) … …`, resolved at ELABORATION time, so at a SYMBOLIC `s` it does not reduce
at all.  Level `1` reads the `qb` band; every level above reads the ancilla block the level below
wrote.  Splitting here is not a convenience — it is the artifact's own branch.

★ Both are `F + 4`, and each fuel is a constructor: `call`, `forRange`, `ite`, `CCX`.

⚠ THE LOOP STARTS AT `r = 1`, so cell `k` is trip `r = k + 1` and every base below carries one
extra step.  `qclaGLevel` starts at `r = 0` and `qclaCLevel` at `r = 1`; getting this wrong shifts
a whole level by one block and still type-checks. -/

/-- ⚠⚠ **LITERAL ARGS, AND THAT IS WHAT MAKES THESE ENV-GENERIC.**  `elabAt`'s call arm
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

★ `pSpan_P_step` does the arithmetic; everything here is about WHICH WIRE holds what. -/

/-- ★ a two-bit block is just the two bits. -/
theorem pSpan_two (p a : Nat) : pSpan p a 2 = (Nat.testBit p a && Nat.testBit p (a + 1)) := by
  rw [show (2 : Nat) = 1 + 1 from rfl, pSpan_split p a 1 1, pSpan_one, pSpan_one]

/-- ★★★★★ **LEVEL 1 READS THE `qb` BAND AND WRITES WIDTH-2 BLOCKS.**

⚠ `hfresh` is the ancilla's `|0⟩`: without it the `CCX` would XOR onto whatever was there and the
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

/-- ★★★★★★ **LEVEL `t+2` MERGES THE LEVEL BELOW.**  This is `pSpan_P_step`, wired: the two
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

/-! ### §5b ⚠ ANTI-VACUITY — the level is not constant, and it reads `p`

★ `n = 8`, `qb = 0`, `st = 2`, `qx = 20`, `p = 207 = 0b11001111`.  The three width-2 blocks
`[2,4)`, `[4,6)`, `[6,8)` read `11`, `00`, `11`, so level 1 must write `true`, `false`, `true` —
a level that ignored `p`, or read the wrong wire, could not produce all three. -/

/-! ## §6 THE P ROUNDS, LOWERED

`qclaPRounds` is `for 1 ≤ s < lg: qclaPLevel(…, s)`, so its cell at loop index `k` is level
`s = k + 1` — and THAT is why `pLevelGate`'s two arms are indexed `0` and `t + 1` rather than `1`
and `t + 2`.  ★ Both arms are written with `pBase`, so level `m`'s targets are uniformly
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

⚠⚠ **THE INDUCTION IS OVER LEVELS, AND EVERY LEVEL READS THE ONE BELOW IT.**  So the invariant
cannot be "level `m`'s block is right" — it has to be "EVERY level below `m` is right", and the
step needs three things at once: the CHILD block (from the IH), its own targets still FRESH (from
`pRounds_off`, because the blocks are disjoint), and that disjointness (§3's `pBase_step`). -/

theorem pBase_mono (n : Nat) {t u : Nat} (h : t ≤ u) : pBase n t ≤ pBase n u := by
  have h1 : n / 2 ^ u ≤ n / 2 ^ t :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) h) (Nat.two_pow_pos t)
  have h2 : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  rw [pBase, pBase]
  omega

/-- ★ level `t`'s block sits strictly BELOW level `u`'s, for `t < u` — the blocks are ORDERED, not
merely distinct, which is what lets a single `<` discharge every disjointness side goal. -/
theorem pBlock_lt (n t u r : Nat) (htu : t < u) (hr : r < n / 2 ^ (t + 1)) :
    pBase n t + r < pBase n u + 1 := by
  have h1 := pBase_step n t
  have h2 := pBase_mono n (show t + 1 ≤ u from htu)
  omega

/-- ★ …and every block stays inside the `n`-wire ancilla band.  ⚠ `r < n/2^(m+1)` is what forces
`n/2^m ≥ 2`; at an EMPTY block the bound would be false and there is nothing to prove. -/
theorem pBlock_lt_n (n m r : Nat) (hr : r < n / 2 ^ (m + 1)) : pBase n m + r < n := by
  have hhalf : n / 2 ^ (m + 1) = n / 2 ^ m / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hle : n / 2 ^ m ≤ n := Nat.div_le_self n (2 ^ m)
  rw [pBase]
  omega

/-- ★ one level touches only its own block. -/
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

/-- ★★ the rounds leave everything off the ancilla blocks — the `qb` band included — as they found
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

/-! ### §7b ⚠ ANTI-VACUITY — the ROUNDS really merge

★ `n = 8`, `qb = 0`, `st = 2`, `qx = 20`, `p = 243 = 0b11110011`, two levels run.

    width-2 blocks   [2,4) = 00 → false      [4,6) = 11 → true    [6,8) = 11 → true
    width-4 block    [4,8) = 1111 → true

So ONE run of the rounds leaves `false` at level 1's first block and `true` at level 2's — the
level-2 value is the AND of the two level-1 values above it, which is exactly the merge.  ⚠ A tree
that never ran its second level, or that read the wrong child block, could not produce both.

⚠ `qx + pBase 8 1 + 1 = 20 + 4 + 1 = 25` is the wire the CONCRETE elaboration of `qclaPLevel` at
`s = 2` targets — the same `25` that appears in the `#eval` this file's §4 was read off. -/

/-! ## §8 ONE G LEVEL, LOWERED

`qclaGLevel` has the same two-branch shape as `qclaPLevel` and the same `F + 4`, but ⚠ **its loop
starts at `r = 0`, not `r = 1`** — so cell `k` is trip `r = k` and none of §4's `+1` shifts apply.
Level `s` targets `qz + 2^s (r+1)`, i.e. exactly the multiples of `2^s` in `(0, n]`. -/

abbrev qcCallGLevel (n qb st qz qx s : Nat) : Circ := Circ.call "qclaGLevel"
  [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx, GExpr.lit s]
  (MapExpr.gen (GExpr.var "#i"))

/-- level `1`: control the `qz` band's ODD wire, read `p` from `qb`, write the EVEN wire above. -/
theorem qclaGLevel_lower_one (dim n qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx 1)).toBaseCom [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2))) := by
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx 1)
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qz + 2 * (0 + k) + 1))
                   (GExpr.lit (qb + st * (2 * (0 + k) + 1)))
                   (GExpr.lit (qz + 2 * (0 + k) + 2)))
          (n / 2 ^ 1 - 0) := rfl
  rw [hel, show n / 2 ^ 1 - 0 = n / 2 from by norm_num]
  refine toBaseCom_ccxLevel [] venv 0 _ (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (fun k => ?_) _
  rw [show qz + 2 * (0 + k) + 1 = qz + 1 + 2 * k from by ring,
    show qb + st * (2 * (0 + k) + 1) = qb + st + 2 * st * k from by ring,
    show qz + 2 * (0 + k) + 2 = qz + 2 + 2 * k from by ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qz + 1 + 2 * k)) (0 + (qb + st + 2 * st * k))
      (0 + (qz + 2 + 2 * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-- level `t + 2`: control the `qz` wire one HALF-BLOCK down, read the propagate the P tree left in
`qx`, write the wire a FULL block up. -/
theorem qclaGLevel_lower_up (dim n qb st qz qx t F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx (t + 2))).toBaseCom
        [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
            (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2)))) := by
  have hd0 : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx (t + 2))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qz + 2 ^ (t + 2) * (0 + k) + 2 ^ (t + 2 - 1)))
                   (GExpr.lit (qx + n - n / 2 ^ (t + 2 - 2) + 2 * (0 + k) + 1))
                   (GExpr.lit (qz + 2 ^ (t + 2) * ((0 + k) + 1))))
          (n / 2 ^ (t + 2) - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_ccxLevel [] venv 0 _ (qz + 2 ^ (t + 1)) (2 ^ (t + 2))
    (qx + pBase n t + 1) 2 (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (fun k => ?_) _
  rw [pBase,
    show qz + 2 ^ (t + 2) * (0 + k) + 2 ^ (t + 2 - 1)
        = qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k from by
      rw [show t + 2 - 1 = t + 1 from by omega]; ring,
    show qx + n - n / 2 ^ (t + 2 - 2) + 2 * (0 + k) + 1
        = qx + (n - n / 2 ^ t) + 1 + 2 * k from by
      rw [show t + 2 - 2 = t from by omega]; omega,
    show qz + 2 ^ (t + 2) * ((0 + k) + 1) = qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k from by ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k))
      (0 + (qx + (n - n / 2 ^ t) + 1 + 2 * k))
      (0 + (qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-! ## §9 WHAT ONE G LEVEL COMPUTES

⭐ §9's `up` arm is `gSpan_G_step` VERBATIM — the merge, the operand order and the widths all come
from `CarryTreeBasis`, and everything here is about WHICH WIRE holds what. -/

/-- ★★★★★ **LEVEL 1 MERGES ADJACENT BITS.**  The `qz` band starts holding `|2g⟩`, so wire `j` holds
`g_(j−1)` = `gSpan p g (j−1) 1`; level 1 turns each even wire into a width-2 generate. -/
theorem gLevel_one_value (n qb st qz p g : Nat) (hst : 0 < st) (f : BasisFn)
    (hzg : ∀ j, 1 ≤ j → j ≤ n → f (qz + j) = Nat.testBit g (j - 1))
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (k : Nat) (hk : k < n / 2) :
    Gate.applyNat (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2)) f (qz + 2 + 2 * k)
      = gSpan p g (2 * (k + 1) - 2 ^ 1) (2 ^ 1) := by
  have hmul : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
  have hb2 : 2 * (k + 1) ≤ n := by omega
  rw [ccxLevel_at (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (by omega) f (n / 2)
      (fun i _ j _ => by omega)
      (fun i hi j hj => by
        rw [show qb + st + 2 * st * i = qb + st * (2 * i + 1) from by ring,
          show qz + 2 + 2 * j = qz + (2 * j + 2) from by ring]
        exact hqbz (2 * i + 1) (by omega) (2 * j + 2) (by omega))
      k hk,
    show qz + 2 + 2 * k = qz + (2 * k + 2) from by ring,
    show qz + 1 + 2 * k = qz + (2 * k + 1) from by ring,
    show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring,
    hzg (2 * k + 2) (by omega) (by omega), hzg (2 * k + 1) (by omega) (by omega),
    hbits (2 * k + 1) (by omega),
    show 2 * (k + 1) - 2 ^ 1 = 2 * k from by omega,
    show (2 : Nat) ^ 1 = 1 + 1 from by norm_num,
    gSpan_split p g (2 * k) 1 1, gSpan_one, gSpan_one, pSpan_one,
    show 2 * k + 1 - 1 = 2 * k from by omega, show 2 * k + 2 - 1 = 2 * k + 1 from by omega]
  -- ⚠ `ccxLevel_at` returns `target ^^ (control₁ && control₂)` in the CIRCUIT's order; §2 states
  --   the law with the PROPAGATE first.  Same value, and this is the one `Bool` step that says so.
  cases Nat.testBit g (2 * k + 1) <;> cases Nat.testBit g (2 * k) <;>
    cases Nat.testBit p (2 * k + 1) <;> rfl

/-- ★★★★★★ **LEVEL `t+2` IS `gSpan_G_step`.**  The target holds the UPPER half's generate, the
`qz` control the LOWER half's, and the `qx` control the upper half's propagate.

⚠ Every bound here is staged through `Nat.mul_le_mul_left` / `Nat.div_mul_le_self` before `omega`
sees it: omega cannot divide by a SYMBOLIC `2^(t+1)`, nor multiply two atoms, so asking it to do
either directly fails with a counterexample that looks like a real gap and is not one. -/
theorem gLevel_up_value (n qx qz p g t : Nat) (f : BasisFn)
    (hzprev : ∀ u, 1 ≤ u → 2 ^ (t + 1) * u ≤ n →
      f (qz + 2 ^ (t + 1) * u) = gSpan p g (2 ^ (t + 1) * u - 2 ^ (t + 1)) (2 ^ (t + 1)))
    (hxblk : ∀ r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)))
    (hqxz : ∀ r, r < n / 2 ^ (t + 1) → ∀ u, 2 ^ (t + 1) * u ≤ n →
      qx + pBase n t + r ≠ qz + 2 ^ (t + 1) * u)
    (k : Nat) (hk : k < n / 2 ^ (t + 2)) :
    Gate.applyNat (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
        (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2))) f (qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k)
      = gSpan p g (2 ^ (t + 2) * (k + 1) - 2 ^ (t + 2)) (2 ^ (t + 2)) := by
  have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
  have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
  have hhalf : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
    rw [show t + 2 = (t + 1) + 1 from by omega, pow_succ, Nat.div_div_eq_div_mul]
  -- ★ the block index bound, in the ONE form omega can chain
  have hA2 : 2 * (k + 1) ≤ n / 2 ^ (t + 1) := by
    have h1 : k + 1 ≤ n / 2 ^ (t + 2) := hk
    rw [hhalf] at h1
    omega
  -- ★ `j ≤ n` for every wire this cell touches
  have hfitAll : ∀ c, c ≤ 2 * (k + 1) → 2 ^ (t + 1) * c ≤ n := by
    intro c hc
    have h1 : 2 ^ (t + 1) * c ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ (t + 1) * (n / 2 ^ (t + 1)) ≤ n := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (t + 1))
    omega
  -- ★ `A * (x + 1) - A = A * x`, three times
  have hsub1 : 2 ^ (t + 1) * (2 * (k + 1)) - 2 ^ (t + 1) = 2 ^ (t + 1) * (2 * k + 1) := by
    rw [show 2 ^ (t + 1) * (2 * (k + 1)) = 2 ^ (t + 1) * (2 * k + 1) + 2 ^ (t + 1) from by ring]
    exact Nat.add_sub_cancel _ _
  have hsub2 : 2 ^ (t + 1) * (2 * k + 1) - 2 ^ (t + 1) = 2 ^ (t + 2) * k := by
    rw [show 2 ^ (t + 1) * (2 * k + 1) = 2 ^ (t + 2) * k + 2 ^ (t + 1) from by rw [hpow]; ring]
    exact Nat.add_sub_cancel _ _
  have hsub3 : 2 ^ (t + 2) * (k + 1) - 2 ^ (t + 2) = 2 ^ (t + 2) * k := by
    rw [show 2 ^ (t + 2) * (k + 1) = 2 ^ (t + 2) * k + 2 ^ (t + 2) from by ring]
    exact Nat.add_sub_cancel _ _
  rw [ccxLevel_at (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
      (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (by omega) f (n / 2 ^ (t + 2))
      (fun i _ j _ => by
        -- ⚠ NOT `omega` on `he` directly: after `hpow` the equation contains `2^(t+1) * 2 * i`,
        --   an atom times a VARIABLE, which omega cannot see through.  Re-associating BOTH sides
        --   into `2^(t+1) * _` first turns it into one cancellation.
        intro he
        have e1 : qz + 2 ^ (t + 1) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * i + 1) := by
          rw [hpow]; ring
        have e2 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 1) * (2 * (j + 1)) := by
          rw [hpow]; ring
        rw [e1, e2] at he
        have := Nat.eq_of_mul_eq_mul_left hpos (by omega : 2 ^ (t + 1) * (2 * i + 1)
          = 2 ^ (t + 1) * (2 * (j + 1)))
        omega)
      (fun i hi j hj => by
        have hj2 : 2 * (j + 1) ≤ n / 2 ^ (t + 1) := by
          have h1 : j + 1 ≤ n / 2 ^ (t + 2) := hj
          rw [hhalf] at h1
          omega
        have hjfit : 2 ^ (t + 1) * (2 * (j + 1)) ≤ n := by
          have h1 : 2 ^ (t + 1) * (2 * (j + 1)) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
            Nat.mul_le_mul_left _ hj2
          have h2 : 2 ^ (t + 1) * (n / 2 ^ (t + 1)) ≤ n := by
            rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (t + 1))
          omega
        have hi2 : 2 * (i + 1) ≤ n / 2 ^ (t + 1) := by
          have h1 : i + 1 ≤ n / 2 ^ (t + 2) := hi
          rw [hhalf] at h1
          omega
        rw [show qx + pBase n t + 1 + 2 * i = qx + pBase n t + (2 * i + 1) from by ring,
          show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 1) * (2 * (j + 1)) from by
            rw [hpow]; ring]
        exact hqxz (2 * i + 1) (by omega) (2 * (j + 1)) hjfit)
      k hk,
    show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 1) * (2 * (k + 1)) from by
      rw [hpow]; ring,
    show qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 1) * (2 * k + 1) from by
      rw [hpow]; ring,
    show qx + pBase n t + 1 + 2 * k = qx + pBase n t + (2 * k + 1) from by ring,
    hzprev (2 * (k + 1)) (by omega) (hfitAll _ (by omega)),
    hzprev (2 * k + 1) (by omega) (hfitAll _ (by omega)),
    hxblk (2 * k + 1) (by omega) (by omega), hsub1, hsub2, hsub3,
    Bool.and_comm (gSpan p g (2 ^ (t + 2) * k) (2 ^ (t + 1)))
      (pSpan p (2 ^ (t + 1) * (2 * k + 1)) (2 ^ (t + 1)))]
  exact gSpan_G_step p g (t + 1) k

/-! ### §9b ⚠ ANTI-VACUITY — the G level really PROPAGATES a carry

★ `n = 8`, `qb = 0`, `st = 2`, `qz = 100`, `g = 1` (a carry born at position 0), and the propagate
word switched between `p = 2` (`p₁ = 1`) and `p = 0`.

    gSpan p g 0 2  =  g₁ ⊕ (p₁ && g₀)  =  0 ⊕ (p₁ && 1)

so the merged wire is `true` exactly when `p₁` is set: at `p = 2` the carry travels through
position 1, at `p = 0` it dies there.  ⚠ A level that dropped the `&&`, or read the wrong `qb`
wire, would give the same answer to both. -/

/-! ## §10 THE G ROUNDS, LOWERED

`qclaGRounds` is `for 1 ≤ s < lg + 1`, so it runs `lg` levels and its cell at index `k` is level
`s = k + 1` — same indexing convention as §6. -/

noncomputable def gLevelGate (n qb st qz qx : Nat) : Nat → Gate
  | 0     => ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2)
  | t + 1 => ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
               (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2))

theorem qclaGRounds_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 6) env
        (Circ.call "qclaGRounds"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (gLevelGate n qb st qz qx) lg)) := by
  have hel : elabAt cxGadgets [] (F + 6) env
      (Circ.call "qclaGRounds"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          elabAt cxGadgets [] (F + 4)
            (("s", 1 + k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
              :: ("qx", qx) :: env)
            (qcCallGLevel n qb st qz qx (1 + k)))
          (lg + 1 - 1) := rfl
  rw [hel, show lg + 1 - 1 = lg from by omega]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (gLevelGate n qb st qz qx) (fun k => ?_) _
  cases k with
  | zero =>
      rw [show 1 + 0 = 1 from rfl, qclaGLevel_lower_one dim n qb st qz qx F _ venv]
      rfl
  | succ t =>
      rw [show 1 + (t + 1) = t + 2 from by omega,
        qclaGLevel_lower_up dim n qb st qz qx t F _ venv]
      rfl

/-! ## §11 WHAT THE G ROUNDS COMPUTE

⭐⭐ **THE INVARIANT IS SIMPLER THAN THE MEASUREMENT SUGGESTED.**  `qcla_levels.py` reports the
state after level `s` as `Z[j] = gSpan p g (j − 2^e) (2^e)` with `e = min(ν j, s)` — indexed by the
2-ADIC VALUATION of the wire.  But the only clause the NEXT level ever reads is the one at
`ν j ≥ s`, so the inductive statement can be just

    after `m` levels, EVERY MULTIPLE OF `2^m` holds its width-`2^m` generate.

That is exactly `gLevel_up_value`'s `hzprev`, and it is exactly what level `m` re-establishes at
`m + 1` — the wires with `ν j < m` are along for the ride and never consulted.  ★ Carrying `ν`
through the induction would have been a second, harder proof about the same circuit. -/

/-- ★ one G level touches only the multiples of `2^(m+1)`. -/
theorem gLevelGate_off (n qb st qz qx m : Nat) (f : BasisFn) (w : Nat)
    (hw : ∀ k, k < n / 2 ^ (m + 1) → w ≠ qz + 2 ^ (m + 1) * (k + 1)) :
    Gate.applyNat (gLevelGate n qb st qz qx m) f w = f w := by
  cases m with
  | zero =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qz + 2 + 2 * k = qz + 2 ^ (0 + 1) * (k + 1) from by norm_num; ring]
      exact hw k (by simpa using hk)
  | succ t =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 1 + 1) * (k + 1) from by ring]
      exact hw k hk

theorem gRounds_off (n qb st qz qx : Nat) (f : BasisFn) (w : Nat) :
    ∀ m, (∀ t, t < m → ∀ k, k < n / 2 ^ (t + 1) → w ≠ qz + 2 ^ (t + 1) * (k + 1)) →
      Gate.applyNat (ascGate (gLevelGate n qb st qz qx) m) f w = f w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hw
      rw [applyNat_ascGate_succ,
        gLevelGate_off n qb st qz qx M _ w (fun k hk => hw M (by omega) k hk),
        ih (fun t ht k hk => hw t (by omega) k hk)]

/-! ### §11b ⚠ ANTI-VACUITY — a carry really travels the WHOLE tree

★ `n = 4`, `qb = 0`, `st = 2`, `qz = 100`, `qx = 20`, `g = 1` (a carry born at position 0), two G
levels.  Wire `qz + 4` then holds the carry OUT of `[0, 4)`, and switching one propagate bit
switches it:

    p = 0b1110   c₁=1, c₂=1, c₃=1, c₄=1   the carry crosses all four positions
    p = 0b1010   c₁=1, c₂=1, c₃=0, c₄=0   it dies at position 2, where p₂ = 0

⚠ This is the FULL round induction, not one level: the answer at `qz + 4` is produced by level 2
reading what level 1 left at `qz + 2`, and by the P tree's block at `qx + 1`. -/

/-! ## §12 ONE C LEVEL, LOWERED

⚠ THE THIRD SET OF INDEX CONVENTIONS IN ONE GADGET.  `qclaCLevel`'s `if` tests `s = 0` (not
`s − 1 = 0` as the P and G levels do), its loop starts at `r = 1`, and its trip count is
`(n/2^s + 1)/2 − 1` — a CEILING half, not a floor.  Level `s` targets `qz + 2^s (2r+1)`: the wires
whose 2-adic valuation is EXACTLY `s`, which is precisely the set the G rounds left half-finished.

★ Both branches are `F + 4` again, and both were read off a concrete elaboration first
(`s = 0, 1, 2` at `n = 8`; at `s = 2` the trip count is already `0` and the level is `skip`). -/

abbrev qcCallCLevel (n qb st qz qx s : Nat) : Circ := Circ.call "qclaCLevel"
  [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx, GExpr.lit s]
  (MapExpr.gen (GExpr.var "#i"))

/-- level `0`: the finished EVEN wire and `p` itself decide the ODD wire above it. -/
theorem qclaCLevel_lower_zero (dim n qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx 0)).toBaseCom [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1))) := by
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx 0)
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qz + 2 * (1 + k)))
                   (GExpr.lit (qb + st * (2 * (1 + k))))
                   (GExpr.lit (qz + 2 * (1 + k) + 1)))
          ((n / 2 ^ 0 + 1) / 2 - 1) := rfl
  rw [hel, show (n / 2 ^ 0 + 1) / 2 - 1 = (n + 1) / 2 - 1 from by norm_num]
  refine toBaseCom_ccxLevel [] venv 0 _ (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2
    (fun k => ?_) _
  rw [show qz + 2 * (1 + k) = qz + 2 + 2 * k from by ring,
    show qb + st * (2 * (1 + k)) = qb + 2 * st + 2 * st * k from by ring,
    show qz + 2 + 2 * k + 1 = qz + 3 + 2 * k from by ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qz + 2 + 2 * k)) (0 + (qb + 2 * st + 2 * st * k))
      (0 + (qz + 3 + 2 * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-- level `t + 1`: the finished wire a FULL block down, and the P tree's block, decide the wire at
valuation exactly `t + 1`. -/
theorem qclaCLevel_lower_up (dim n qb st qz qx t F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx (t + 1))).toBaseCom
        [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
            (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1))) := by
  have hd0 : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx (t + 1))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qz + 2 ^ (t + 1 + 1) * (1 + k)))
                   (GExpr.lit (qx + n - n / 2 ^ (t + 1 - 1) + 2 * (1 + k)))
                   (GExpr.lit (qz + 2 ^ (t + 1) * (2 * (1 + k) + 1))))
          ((n / 2 ^ (t + 1) + 1) / 2 - 1) := rfl
  rw [hel]
  refine toBaseCom_ccxLevel [] venv 0 _ (qz + 2 ^ (t + 2)) (2 ^ (t + 2))
    (qx + pBase n t + 2) 2 (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) (fun k => ?_) _
  rw [pBase,
    show qz + 2 ^ (t + 1 + 1) * (1 + k) = qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k from by ring,
    show qx + n - n / 2 ^ (t + 1 - 1) + 2 * (1 + k) = qx + (n - n / 2 ^ t) + 2 + 2 * k from by
      rw [show t + 1 - 1 = t from by omega]; omega,
    show qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) = qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k from by
      rw [show (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 from by ring]; ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k))
      (0 + (qx + (n - n / 2 ^ t) + 2 + 2 * k))
      (0 + (qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-! ## §13 WHAT ONE C LEVEL COMPUTES — both arms are `gSpan_C_step`

★ A C level merges a FINISHED PREFIX `[0, 2^(s+1) r)` with the block `[2^(s+1) r, 2^s(2r+1))` its
target already holds.  That is §3's third step, and both arms cite it unchanged. -/

/-- ★★★★★ **LEVEL 0.**  The `qb` band supplies the one-bit propagate; the even wire below supplies
the finished carry. -/
theorem cLevel_zero_value (n qb st qz p g : Nat) (hst : 0 < st) (f : BasisFn)
    (hzodd : ∀ r, 1 ≤ r → 2 * r + 1 ≤ n → f (qz + (2 * r + 1)) = gSpan p g (2 * r) 1)
    (hzdone : ∀ r, 1 ≤ r → 2 * r ≤ n → f (qz + 2 * r) = gSpan p g 0 (2 * r))
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (k : Nat) (hk : k < (n + 1) / 2 - 1) :
    Gate.applyNat (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1)) f
        (qz + 3 + 2 * k)
      = gSpan p g 0 (2 ^ 0 * (2 * (1 + k) + 1)) := by
  have hb : 2 * (1 + k) + 1 ≤ n := by omega
  rw [ccxLevel_at (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 (by omega) f ((n + 1) / 2 - 1)
      (fun i _ j _ => by omega)
      (fun i hi j hj => by
        rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
          show qz + 3 + 2 * j = qz + (2 * (1 + j) + 1) from by ring]
        exact hqbz (2 * (1 + i)) (by omega) (2 * (1 + j) + 1) (by omega))
      k hk,
    show qz + 3 + 2 * k = qz + (2 * (1 + k) + 1) from by ring,
    show qz + 2 + 2 * k = qz + 2 * (1 + k) from by ring,
    show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
    hzodd (1 + k) (by omega) (by omega), hzdone (1 + k) (by omega) (by omega),
    hbits (2 * (1 + k)) (by omega), Bool.and_comm]
  exact gSpan_C_step p g 0 (1 + k)

/-- ★★★★★★ **LEVEL `t+1` IS `gSpan_C_step`.**  Same three reads, one block up.

⚠ Every cell is fitted from its OWN index (`hfitc`).  An earlier draft bounded cell `j`'s wire by
cell `k`'s — but `j` and `k` are INDEPENDENT indices of the same level and there is no `j ≤ k`.
`omega` refused it, and it was right to. -/
theorem cLevel_up_value (n qx qz p g t : Nat) (f : BasisFn)
    (hztgt : ∀ r, 1 ≤ r → 2 ^ (t + 1) * (2 * r + 1) ≤ n →
      f (qz + 2 ^ (t + 1) * (2 * r + 1)) = gSpan p g (2 ^ (t + 2) * r) (2 ^ (t + 1)))
    (hzdone : ∀ r, 1 ≤ r → 2 ^ (t + 2) * r ≤ n →
      f (qz + 2 ^ (t + 2) * r) = gSpan p g 0 (2 ^ (t + 2) * r))
    (hxblk : ∀ r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)))
    (hqxz : ∀ r, r < n / 2 ^ (t + 1) → ∀ j, j ≤ n → qx + pBase n t + r ≠ qz + j)
    (k : Nat) (hk : k < (n / 2 ^ (t + 1) + 1) / 2 - 1) :
    Gate.applyNat (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
        (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1)) f
        (qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k)
      = gSpan p g 0 (2 ^ (t + 1) * (2 * (1 + k) + 1)) := by
  have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
  have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
  have hdml : 2 ^ (t + 1) * (n / 2 ^ (t + 1)) ≤ n := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (t + 1))
  -- ★ omega cannot divide by a symbolic `2^(t+1)`; `generalize` makes the quotient a variable.
  have hcell : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 → 2 * (1 + i) < n / 2 ^ (t + 1) := by
    intro i hi
    generalize hA : n / 2 ^ (t + 1) = A at hi ⊢
    omega
  have hfitc : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 →
      2 ^ (t + 1) * (2 * (1 + i) + 1) ≤ n := by
    intro i hi
    have h1 : 2 * (1 + i) + 1 ≤ n / 2 ^ (t + 1) := by have := hcell i hi; omega
    have h2 : 2 ^ (t + 1) * (2 * (1 + i) + 1) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
      Nat.mul_le_mul_left _ h1
    omega
  have hfitEven : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 →
      2 ^ (t + 2) * (1 + i) ≤ n := by
    intro i hi
    have h := hfitc i hi
    calc 2 ^ (t + 2) * (1 + i) = 2 ^ (t + 1) * (2 * (1 + i)) := by rw [hpow]; ring
      _ ≤ 2 ^ (t + 1) * (2 * (1 + i) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := h
  rw [ccxLevel_at (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
      (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) (by omega) f ((n / 2 ^ (t + 1) + 1) / 2 - 1)
      (fun i _ j _ => by
        intro he
        have e1 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * (1 + i)) := by
          rw [hpow]; ring
        have e2 : qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
            = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) := by rw [hpow]; ring
        rw [e1, e2] at he
        have := Nat.eq_of_mul_eq_mul_left hpos
          (by omega : 2 ^ (t + 1) * (2 * (1 + i)) = 2 ^ (t + 1) * (2 * (1 + j) + 1))
        omega)
      (fun i hi j hj => by
        rw [show qx + pBase n t + 2 + 2 * i = qx + pBase n t + (2 * (1 + i)) from by ring,
          show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
              = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) from by rw [hpow]; ring]
        exact hqxz (2 * (1 + i)) (hcell i hi) (2 ^ (t + 1) * (2 * (1 + j) + 1)) (hfitc j hj))
      k hk,
    show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by
      rw [hpow]; ring,
    show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 2) * (1 + k) from by ring,
    show qx + pBase n t + 2 + 2 * k = qx + pBase n t + (2 * (1 + k)) from by ring,
    hztgt (1 + k) (by omega) (hfitc k hk),
    hzdone (1 + k) (by omega) (hfitEven k hk),
    hxblk (2 * (1 + k)) (by omega) (hcell k hk),
    show (2 : Nat) ^ (t + 1) * (2 * (1 + k)) = 2 ^ (t + 1 + 1) * (1 + k) from by
      rw [pow_succ]; ring,
    Bool.and_comm]
  exact gSpan_C_step p g (t + 1) (1 + k)

/-! ## §14 THE ν-BRIDGE — what the G rounds leave at a wire of valuation EXACTLY `e`

⚠⚠ **§11 IS NOT ENOUGH FOR §13, AND THIS IS THE GAP.**  §11 says: after `m` levels, every multiple
of `2^m` holds its width-`2^m` generate.  A C level at `s = e` reads the wire `qz + 2^e u` with `u`
ODD — whose valuation is exactly `e` — and asks what it holds after ALL `lg` G levels, not after
`e` of them.

★ THE ANSWER IS THAT NOTHING ABOVE LEVEL `e` TOUCHES IT.  G level `t` writes only multiples of
`2^(t+1)`, and an odd multiple of `2^e` is not one of those once `t ≥ e`.  So the value is still
what §11 established at `m = e`, and this section is that argument. -/

/-! ## §15 THE C ROUNDS, LOWERED — the FIRST DESCENDING loop in this file

⚠⚠ `qclaCRounds` is `for lg > s ≥ 0`, which elaborates through `unrollDown`, NOT `unrollAsc`.  The
tree it builds is `downGate`, whose recursion changes the **SEED** rather than the tail
(`Rail` §12b: *"a THIRD distinct induction … `Elab.lean` says outright that the descending shape
has no seed-independent peel rule"*).  So §6/§10 are not the template here, and the seed has to be
generalised — `toBaseCom_downFrom_gate` already does that, which is why this section is short.

★ The binder carries NO `lo` offset: `forRangeDown` binds `("s", k)` directly, where the ascending
loops bind `("s", lo + k)`.  Cell `k` is therefore level `s = k` exactly, and `cLevelGate`'s arms
are indexed `0` and `t + 1` to match the artifact's own `if s = 0`. -/

noncomputable def cLevelGate (n qb st qz qx : Nat) : Nat → Gate
  | 0     => ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1)
  | t + 1 => ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
               (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1)

theorem qclaCRounds_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 6) env
        (Circ.call "qclaCRounds"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (downGate (cLevelGate n qb st qz qx) Gate.I lg)) := by
  have hcell : ∀ k, (elabAt cxGadgets [] (F + 4)
      (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
        :: ("qx", qx) :: env)
      (qcCallCLevel n qb st qz qx k)).toBaseCom [] dim venv 0
      = some (gateCom dim (cLevelGate n qb st qz qx k)) := by
    intro k
    cases k with
    | zero => rw [qclaCLevel_lower_zero dim n qb st qz qx F _ venv]; rfl
    | succ t => rw [qclaCLevel_lower_up dim n qb st qz qx t F _ venv]; rfl
  have hel : elabAt cxGadgets [] (F + 6) env
      (Circ.call "qclaCRounds"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollDown (fun k =>
          elabAt cxGadgets [] (F + 4)
            (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
              :: ("qx", qx) :: env)
            (qcCallCLevel n qb st qz qx k))
          lg := rfl
  rw [hel]
  exact toBaseCom_downFrom_gate [] venv 0 _ (cLevelGate n qb st qz qx) hcell lg
    Circ.skip Gate.I rfl

/-- ★ the descending tree, peeled at the OUTSIDE: level `0` runs LAST.  ⚠ This is the recursion the
C-rounds induction will run on — `downGate_succ_outer` shifts the FAMILY, not the trip count, so
the invariant has to be stated over an arbitrary starting level. -/
theorem applyNat_cRun_succ (n qb st qz qx : Nat) (f : BasisFn) (s d : Nat) :
    Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + s)) Gate.I (d + 1)) f
      = Gate.applyNat (cLevelGate n qb st qz qx s)
          (Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + (s + 1))) Gate.I d) f)
      := by
  have hfam : (fun k => cLevelGate n qb st qz qx (k + 1 + s))
      = (fun k => cLevelGate n qb st qz qx (k + (s + 1))) := by
    funext k
    rw [show k + 1 + s = k + (s + 1) from by omega]
  rw [downGate_succ_outer (fun k => cLevelGate n qb st qz qx (k + s)) d Gate.I]
  show Gate.applyNat (cLevelGate n qb st qz qx (0 + s)) _ = _
  rw [Nat.zero_add, hfam]

/-! ## §16 WHAT THE C ROUNDS COMPUTE

★ THE INVARIANT: after the levels `s+d−1 … s` have run, EVERY MULTIPLE OF `2^s` holds `cPG`.

⚠ Three cases at the step, and only one of them is the circuit doing work:
  - `u` EVEN — the wire is a multiple of `2^(s+1)`, level `s` never targets it, and the IH has it;
  - `u = 1` — never targeted either (the loop starts at `r = 1`), and it is ALREADY `cPG` because
    the G rounds left `gSpan p g (2^s − 2^s) (2^s) = gSpan p g 0 (2^s)` there;
  - `u = 2r+1`, `r ≥ 1` — level `s`'s own cell, which is §13.

★ THE `u = 1` CASE IS WHY `qclaCLevel` CAN START ITS LOOP AT `r = 1`: the tree's leftmost wire at
every level is already finished the moment the G rounds end.  A reader who assumed the loop was
`0`-based would be looking for a gate that does not exist. -/

/-- ★ one C level touches only the ODD multiples of `2^e` strictly above `2^e` itself.

⚠ THE `≤ n` CLAUSE IS CARRIED, not dropped: the transports below need it (`hqbz`/`hqxz` are stated
for wire indices inside the register), and it is available because a cell's index is bounded by the
level's own trip count. -/
theorem cLevelGate_off (n qb st qz qx e : Nat) (f : BasisFn) (w : Nat)
    (hw : ∀ r, 1 ≤ r → 2 ^ e * (2 * r + 1) ≤ n → w ≠ qz + 2 ^ e * (2 * r + 1)) :
    Gate.applyNat (cLevelGate n qb st qz qx e) f w = f w := by
  have hfitcell : ∀ (E k : Nat), k < (n / 2 ^ E + 1) / 2 - 1 →
      2 ^ E * (2 * (1 + k) + 1) ≤ n := by
    intro E k hk
    have h1 : 2 * (1 + k) + 1 ≤ n / 2 ^ E := by
      generalize hA : n / 2 ^ E = A at hk ⊢
      omega
    have h2 : 2 ^ E * (2 * (1 + k) + 1) ≤ 2 ^ E * (n / 2 ^ E) := Nat.mul_le_mul_left _ h1
    have h3 : 2 ^ E * (n / 2 ^ E) ≤ n := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ E)
    omega
  cases e with
  | zero =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qz + 3 + 2 * k = qz + 2 ^ 0 * (2 * (1 + k) + 1) from by norm_num; ring]
      exact hw (1 + k) (by omega) (hfitcell 0 k (by simpa using hk))
  | succ t =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k
          = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by
        rw [show (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 from by ring]; ring]
      exact hw (1 + k) (by omega) (hfitcell (t + 1) k hk)

theorem cRun_off (n qb st qz qx : Nat) (f : BasisFn) (w : Nat) :
    ∀ d s, (∀ e, s ≤ e → e < s + d → ∀ r, 1 ≤ r → 2 ^ e * (2 * r + 1) ≤ n →
              w ≠ qz + 2 ^ e * (2 * r + 1)) →
      Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + s)) Gate.I d) f w
        = f w := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ D ih =>
      intro s hw
      rw [applyNat_cRun_succ n qb st qz qx f s D,
        cLevelGate_off n qb st qz qx s _ w
          (fun r hr hfit => hw s (by omega) (by omega) r hr hfit),
        ih (s + 1) (fun e h1 h2 r hr hfit => hw e (by omega) (by omega) r hr hfit)]

/-! ## §17 THE P INVERSE — the ancilla comes back to `|0⟩`

⭐⭐ **NOTHING IS RE-COMPUTED HERE.**  `qclaPRoundsInv` runs the SAME levels as `qclaPRounds`, in
the opposite order, and each level is an INVOLUTION — so the composite is the identity on `qx` by
`Rail.downGate_ascGate_cancel`, with no reference to what the levels compute.  ★ The G and C rounds
in between never touch `qx`, which is why the cancellation still applies across them.

⚠ THE LOOP CARRIES AN `if s ≠ 0`, so its cell is a `Circ.ite` and `pInvLevelGate 0` is `Gate.I`.
That is also the index shift: `qclaPLevel s` for `s = k+1` is `pLevelGate k`. -/

noncomputable def pInvLevelGate (n qb st qx : Nat) : Nat → Gate
  | 0     => Gate.I
  | k + 1 => pLevelGate n qb st qx k

theorem qclaPRoundsInv_lower (dim n lg qb st qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 7) env
        (Circ.call "qclaPRoundsInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (downGate (pInvLevelGate n qb st qx) Gate.I lg)) := by
  have hcell : ∀ k, (if GPred.eval
        (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env) []
        (GPred.nonzero (GExpr.var "s"))
      then elabAt cxGadgets [] (F + 4)
        (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env)
        (qcCallPLevel n qb st qx k)
      else Circ.skip).toBaseCom [] dim venv 0
      = some (gateCom dim (pInvLevelGate n qb st qx k)) := by
    intro k
    cases k with
    | zero => rfl
    | succ t =>
        show (elabAt cxGadgets [] (F + 4) _ (qcCallPLevel n qb st qx (t + 1))).toBaseCom
            [] dim venv 0 = _
        cases t with
        | zero =>
            rw [qclaPLevel_lower_one dim n qb st qx F _ venv,
              show pInvLevelGate n qb st qx 1 = pLevelGate n qb st qx 0 from rfl,
              show pLevelGate n qb st qx 0
                = ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
                    (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1) from rfl,
              pBase_zero, show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
        | succ T =>
            rw [show T + 1 + 1 = T + 2 from rfl,
              qclaPLevel_lower_up dim n qb st qx T F _ venv]
            rfl
  have hel : elabAt cxGadgets [] (F + 7) env
      (Circ.call "qclaPRoundsInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollDown (fun k =>
          if GPred.eval
              (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx)
                :: env) [] (GPred.nonzero (GExpr.var "s"))
          then elabAt cxGadgets [] (F + 4)
            (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env)
            (qcCallPLevel n qb st qx k)
          else Circ.skip)
          lg := rfl
  rw [hel]
  exact toBaseCom_downFrom_gate [] venv 0 _ (pInvLevelGate n qb st qx) hcell lg
    Circ.skip Gate.I rfl

/-- ★★★★★ **EACH P LEVEL IS AN INVOLUTION** — the layout fact, spent once.

⚠ Level `0`'s controls are in the `qb` band and its targets in `qx`; every level above has BOTH in
`qx`, one block apart.  Two different disjointness arguments, one conclusion. -/
theorem pLevelGate_involutive (n qb st qx : Nat) (hst : 0 < st)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (k : Nat) (f : BasisFn) :
    Gate.applyNat (pLevelGate n qb st qx k) (Gate.applyNat (pLevelGate n qb st qx k) f) = f := by
  cases k with
  | zero =>
      have hmul : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      rw [show pLevelGate n qb st qx 0
          = ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
              (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1) from rfl, pBase_zero,
        show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i hi j hj => ?_)
        (fun i hi j hj => ?_) f
      · rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
          show qx + 0 + 1 + 1 * j = qx + (1 + j) from by ring]
        exact hqbx (2 * (1 + i)) (by omega) (1 + j) (by omega)
      · rw [show qb + 3 * st + 2 * st * i = qb + st * (2 * (1 + i) + 1) from by ring,
          show qx + 0 + 1 + 1 * j = qx + (1 + j) from by ring]
        exact hqbx (2 * (1 + i) + 1) (by omega) (1 + j) (by omega)
  | succ t =>
      have hhalf : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [show t + 2 = (t + 1) + 1 from by omega, pow_succ, Nat.div_div_eq_div_mul]
      have hcell : ∀ i, i < n / 2 ^ (t + 2) - 1 → 2 * (1 + i) + 1 < n / 2 ^ (t + 1) := by
        intro i hi
        generalize hA : n / 2 ^ (t + 1) = A at hhalf ⊢
        omega
      rw [show pLevelGate n qb st qx (t + 1)
          = ccxLevel (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
              (qx + pBase n (t + 1) + 1) 1 (n / 2 ^ (t + 2) - 1) from rfl]
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i hi j hj => ?_)
        (fun i hi j hj => ?_) f
      · have h1 : pBase n t + (2 * (1 + i)) < pBase n (t + 1) + 1 :=
          pBlock_lt n t (t + 1) (2 * (1 + i)) (by omega) (by have := hcell i hi; omega)
        omega
      · have h1 : pBase n t + (2 * (1 + i) + 1) < pBase n (t + 1) + 1 :=
          pBlock_lt n t (t + 1) (2 * (1 + i) + 1) (by omega) (hcell i hi)
        omega

/-! ## §18 THE COMPOSITE, LOWERED

`qclaCarry`'s body is four calls, RIGHT-nested as `seq c₁ (seq c₂ (seq c₃ c₄))`.

⚠ **EVERY `seq` COSTS A FUEL, AND THEY ARE NOT ALL AT THE SAME DEPTH.**  At body fuel `F + 10`
the first call sits at `F + 9`, the second at `F + 8`, and the last TWO at `F + 7` — so the four
round lemmas are instantiated at four DIFFERENT `F`s to land on one common fuel.  The `+ 11` is
that plus the `call` itself. -/

noncomputable def carryGate (n lg qb st qz qx : Nat) : Gate :=
  Gate.seq (ascGate (pLevelGate n qb st qx) (lg - 1))
    (Gate.seq (ascGate (gLevelGate n qb st qz qx) lg)
      (Gate.seq (downGate (cLevelGate n qb st qz qx) Gate.I lg)
        (downGate (pInvLevelGate n qb st qx) Gate.I lg)))

theorem qclaCarry_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 11) env
        (Circ.call "qclaCarry"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (carryGate n lg qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 11) env
      (Circ.call "qclaCarry"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 9) env
            (Circ.call "qclaPRounds"
              [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 8) env
              (Circ.call "qclaGRounds"
                [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                 GExpr.lit qx]
                (MapExpr.gen (GExpr.var "#i"))))
            (Circ.seq
              (elabAt cxGadgets [] (F + 7) env
                (Circ.call "qclaCRounds"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                   GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i"))))
              (elabAt cxGadgets [] (F + 7) env
                (Circ.call "qclaPRoundsInv"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i")))))) := rfl
  rw [hel, carryGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaPRounds_lower dim n lg qb st qx (F + 3) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaGRounds_lower dim n lg qb st qz qx (F + 2) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCRounds_lower dim n lg qb st qz qx (F + 1) env venv) ?_
  exact qclaPRoundsInv_lower dim n lg qb st qx F env venv

/-- ★ the four stages, in the order the channel applies them. -/
theorem applyNat_carryGate (n lg qb st qz qx : Nat) (f : BasisFn) :
    Gate.applyNat (carryGate n lg qb st qz qx) f
      = Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I lg)
          (Gate.applyNat (downGate (cLevelGate n qb st qz qx) Gate.I lg)
            (Gate.applyNat (ascGate (gLevelGate n qb st qz qx) lg)
              (Gate.applyNat (ascGate (pLevelGate n qb st qx) (lg - 1)) f))) := rfl

/-! ## §19 THE FRAME FOR THE P INVERSE — the last obligation before the row

⚠⚠ §17 restores `qx` from the state THE P ROUNDS LEFT.  In `qclaCarry` the uncompute's actual
input is that state after the G and C rounds have run: it AGREES with it on `qb ∪ qx` (those rounds
write only `qz`) without being EQUAL to it.  Turning agreement-before into agreement-after is what
`Rail.downGate_frame` does, and `pFrame` is the relation it is instantiated at. -/

/-! ## §20 THE COMPOSITE'S ACTION — the four stages, chained

★ NOTHING NEW IS PROVED HERE.  Every band fact comes from §7/§14/§16/§19 and every "this stage
left that band alone" from the corresponding `_off`.  What the section supplies is the ORDER and
the bookkeeping that lets each stage's output be the next one's hypothesis. -/

/-- ★ the P-inverse tree leaves `qz` alone — its targets are all in `qx`. -/
theorem pInvTree_off (n qb st qx lg : Nat) (w : Nat)
    (hw : ∀ t k, k < n / 2 ^ (t + 1) - 1 → w ≠ qx + pBase n t + 1 + k) (f : BasisFn) :
    Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I lg) f w = f w :=
  downGate_off (pInvLevelGate n qb st qx) w
    (fun k h => by
      cases k with
      | zero => rfl
      | succ j => exact pLevelGate_off n qb st qx j h w (fun m hm => hw j m hm))
    lg Gate.I (fun _ => rfl) f

/-! ### §20b ⚠ ANTI-VACUITY — the WHOLE tree, end to end

★ `n = 4`, `lg = 2`, `qb = 0`, `st = 2`, `qz = 100`, `qx = 20`, `g = 1` (a carry born at position
0), and the propagate word switched between `p = 0b1110` and `p = 0b1010`.  All four stages run.

    p = 0b1110   c₄ = 1   the carry crosses all four positions
    p = 0b1010   c₄ = 0   it dies at position 2, where p₂ = 0

⚠ AND THE ANCILLA COMES BACK in both cases — which is the claim §17/§19 exist for, checked here on
a run that actually used it. -/

/-! ## §21 THE ENCODING — from three band facts to ONE function equality

⚠ §20 says what the circuit does ON the three bands.  `specTriple` wants an equality of `BasisFn`s,
i.e. at EVERY wire — so the missing half is that OFF the targets nothing moves, on either side.
Both writers build from `fun _ => false` over the same three bands, so away from them the two sides
are `false` for the same reason. -/

/-- ★ the composite touches only its own targets.

⚠⚠ THE HYPOTHESES ARE THE TARGET SETS, NOT THE BANDS, and the difference is load-bearing: wire
`qz + 0` lies IN the `qz` band and is written by NOTHING — the G levels start at `qz + 2^(e+1)` and
the C levels at `qz + 3·2^e`.  A version phrased over the band would be unusable exactly there, and
`qz + 0` is where the carry-in lives. -/
theorem carryGate_off (n lg qb st qz qx : Nat) (f : BasisFn) (w : Nat)
    (hx : ∀ t k, k < n / 2 ^ (t + 1) - 1 → w ≠ qx + pBase n t + 1 + k)
    (hzG : ∀ e k, k < n / 2 ^ (e + 1) → w ≠ qz + 2 ^ (e + 1) * (k + 1))
    (hzC : ∀ e r, 1 ≤ r → 2 ^ e * (2 * r + 1) ≤ n → w ≠ qz + 2 ^ e * (2 * r + 1)) :
    Gate.applyNat (carryGate n lg qb st qz qx) f w = f w := by
  have hfam0 : (fun k => cLevelGate n qb st qz qx (k + 0)) = cLevelGate n qb st qz qx := by
    funext k; rw [Nat.add_zero]
  rw [applyNat_carryGate, pInvTree_off n qb st qx lg w hx _, ← hfam0,
    cRun_off n qb st qz qx _ w lg 0 (fun e _ _ r hr hfit => hzC e r hr hfit),
    gRounds_off n qb st qz qx _ w lg (fun e _ k hk => hzG e k hk),
    pRounds_off n qb st qx _ w (lg - 1) (fun t _ k hk => hx t k hk)]

/-- ★ the two `qz`-target families both fit inside the band, which is what lets a band-level
    disjointness hypothesis discharge `carryGate_off`'s target-level ones. -/
theorem qz_target_fits (n : Nat) :
    (∀ e k, k < n / 2 ^ (e + 1) → 2 ^ (e + 1) * (k + 1) ≤ n) := by
  intro e k hk
  have h1 : 2 ^ (e + 1) * (k + 1) ≤ 2 ^ (e + 1) * (n / 2 ^ (e + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 ^ (e + 1) * (n / 2 ^ (e + 1)) ≤ n := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (e + 1))
  omega

/-! ## §22 WELL-TYPEDNESS — six conditions per `CCX`, three level families

⚠ `Gate.WellTyped` for a `CCX` wants THREE bounds and THREE distinctness facts, and the row has to
supply all six for every cell of every level.  ★ The distinctness of the two CONTROLS is the one a
layout argument forgets: two controls that alias make the gate something other than a `CCX`.

⚠⚠ EACH LEVEL IS UNFOLDED WITH AN EXPLICIT `show` BEFORE `ccxLevel_wellTyped` IS APPLIED.  Without
it the trip count stays a METAVARIABLE, every cell hypothesis reads `k < ?m`, and the arithmetic
side goals fail with counterexamples that look like missing facts and are not.

★ THE LEMMAS ARE PER LEVEL FAMILY, not per composite, because `qclaCarryInv` is built from the
SAME four families in different orders — inlining them would have made the inverse re-prove all of
it. -/

theorem pLevelGate_wellTyped (dim n qb st qx m : Nat) (hst : 0 < st) (h0d : 0 < dim)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hxf : ∀ w, w < n → qx + w < dim)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) :
    Gate.WellTyped dim (pLevelGate n qb st qx m) := by
  cases m with
  | zero =>
      show Gate.WellTyped dim (ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
        (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1))
      rw [pBase_zero, show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      have hk2 : 2 * (1 + k) + 1 < n := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring]
        exact hbf _ (by omega)
      · rw [show qb + 3 * st + 2 * st * k = qb + st * (2 * (1 + k) + 1) from by ring]
        exact hbf _ (by omega)
      · rw [show qx + 0 + 1 + 1 * k = qx + (1 + k) from by ring]; exact hxf _ (by omega)
      · have : st * 2 < st * 3 := (Nat.mul_lt_mul_left hst).mpr (by omega)
        omega
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
          show qx + 0 + 1 + 1 * k = qx + (1 + k) from by ring]
        exact hqbx _ (by omega) _ (by omega)
      · rw [show qb + 3 * st + 2 * st * k = qb + st * (2 * (1 + k) + 1) from by ring,
          show qx + 0 + 1 + 1 * k = qx + (1 + k) from by ring]
        exact hqbx _ (by omega) _ (by omega)
  | succ t =>
      show Gate.WellTyped dim (ccxLevel (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
        (qx + pBase n (t + 1) + 1) 1 (n / 2 ^ (t + 2) - 1))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have hbridge : n / 2 ^ (t + 1 + 1) = n / 2 ^ (t + 2) := rfl
      have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [show (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 from by ring, Nat.div_div_eq_div_mul]
      have hc : 2 * (1 + k) + 1 < n / 2 ^ (t + 1) := by
        generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
        omega
      have hb1 : pBase n t + (2 * (1 + k)) < n := pBlock_lt_n n t _ (by omega)
      have hb2 : pBase n t + (2 * (1 + k) + 1) < n := pBlock_lt_n n t _ hc
      have hb3 : pBase n (t + 1) + (1 + k) < n :=
        pBlock_lt_n n (t + 1) _ (by rw [hbridge]; omega)
      have hord : pBase n t + (2 * (1 + k) + 1) < pBase n (t + 1) + 1 :=
        pBlock_lt n t (t + 1) _ (by omega) hc
      refine ⟨?_, ?_, ?_, by omega, by omega, by omega⟩
      · rw [show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring]
        exact hxf _ hb1
      · rw [show qx + pBase n t + 3 + 2 * k
            = qx + (pBase n t + (2 * (1 + k) + 1)) from by ring]
        exact hxf _ hb2
      · rw [show qx + pBase n (t + 1) + 1 + 1 * k
            = qx + (pBase n (t + 1) + (1 + k)) from by ring]
        exact hxf _ hb3

theorem gLevelGate_wellTyped (dim n qb st qz qx m : Nat) (hst : 0 < st) (h0d : 0 < dim)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hzf : ∀ j, j ≤ n → qz + j < dim)
    (hxf : ∀ w, w < n → qx + w < dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (gLevelGate n qb st qz qx m) := by
  cases m with
  | zero =>
      show Gate.WellTyped dim (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      have hk2 : 2 * k + 2 ≤ n := by omega
      refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
      · rw [show qz + 1 + 2 * k = qz + (2 * k + 1) from by ring]; exact hzf _ (by omega)
      · rw [show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring]
        exact hbf _ (by omega)
      · rw [show qz + 2 + 2 * k = qz + (2 * k + 2) from by ring]; exact hzf _ (by omega)
      · rw [show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring,
          show qz + 1 + 2 * k = qz + (2 * k + 1) from by ring]
        exact fun he => hqbz _ (by omega) _ (by omega) he.symm
      · rw [show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring,
          show qz + 2 + 2 * k = qz + (2 * k + 2) from by ring]
        exact hqbz _ (by omega) _ (by omega)
  | succ t =>
      show Gate.WellTyped dim
        (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
          (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2)))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [hpow, Nat.div_div_eq_div_mul]
      have hfit : 2 ^ (t + 2) * (k + 1) ≤ n := qz_target_fits n (t + 1) k hk
      have hodd : 2 ^ (t + 1) * (2 * k + 1) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * k + 1) ≤ 2 ^ (t + 1) * (2 * (k + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (2 : Nat) ^ (t + 1) * (2 * (k + 1)) = 2 ^ (t + 2) * (k + 1) := by
          rw [hpow]; ring
        omega
      have hxfit : pBase n t + (2 * k + 1) < n := by
        refine pBlock_lt_n n t _ ?_
        generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
        omega
      refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
      · rw [show qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * k + 1) from by rw [hpow]; ring]
        exact hzf _ hodd
      · rw [show qx + pBase n t + 1 + 2 * k = qx + (pBase n t + (2 * k + 1)) from by ring]
        exact hxf _ hxfit
      · rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (k + 1) from by ring]
        exact hzf _ hfit
      · rw [show qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * k + 1) from by rw [hpow]; ring,
          show qx + pBase n t + 1 + 2 * k = qx + (pBase n t + (2 * k + 1)) from by ring]
        exact fun he => hqxz _ hxfit _ hodd he.symm
      · rw [show qx + pBase n t + 1 + 2 * k = qx + (pBase n t + (2 * k + 1)) from by ring,
          show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (k + 1) from by ring]
        exact hqxz _ hxfit _ hfit

theorem cLevelGate_wellTyped (dim n qb st qz qx m : Nat) (hst : 0 < st) (h0d : 0 < dim)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hzf : ∀ j, j ≤ n → qz + j < dim)
    (hxf : ∀ w, w < n → qx + w < dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (cLevelGate n qb st qz qx m) := by
  have hdml : ∀ e, 2 ^ e * (n / 2 ^ e) ≤ n := by
    intro e; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ e)
  cases m with
  | zero =>
      show Gate.WellTyped dim
        (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have hk2 : 2 * (1 + k) + 1 ≤ n := by omega
      refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
      · rw [show qz + 2 + 2 * k = qz + (2 * (1 + k)) from by ring]; exact hzf _ (by omega)
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring]
        exact hbf _ (by omega)
      · rw [show qz + 3 + 2 * k = qz + (2 * (1 + k) + 1) from by ring]; exact hzf _ (by omega)
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
          show qz + 2 + 2 * k = qz + (2 * (1 + k)) from by ring]
        exact fun he => hqbz _ (by omega) _ (by omega) he.symm
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
          show qz + 3 + 2 * k = qz + (2 * (1 + k) + 1) from by ring]
        exact hqbz _ (by omega) _ (by omega)
  | succ t =>
      show Gate.WellTyped dim
        (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
          (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hcell : 2 * (1 + k) + 1 ≤ n / 2 ^ (t + 1) := by
        generalize hA : n / 2 ^ (t + 1) = A at hk ⊢
        omega
      have hodd : 2 ^ (t + 1) * (2 * (1 + k) + 1) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * (1 + k) + 1) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
          Nat.mul_le_mul_left _ hcell
        have h2 := hdml (t + 1)
        omega
      have heven : 2 ^ (t + 2) * (1 + k) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * (1 + k)) ≤ 2 ^ (t + 1) * (2 * (1 + k) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (2 : Nat) ^ (t + 2) * (1 + k) = 2 ^ (t + 1) * (2 * (1 + k)) := by
          rw [hpow]; ring
        omega
      have hxfit : pBase n t + (2 * (1 + k)) < n := pBlock_lt_n n t _ (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (1 + k) from by ring]
        exact hzf _ heven
      · rw [show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring]
        exact hxf _ hxfit
      · rw [show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by rw [hpow]; ring]
        exact hzf _ hodd
      · rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (1 + k) from by ring,
          show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring]
        exact fun he => hqxz _ hxfit _ heven he.symm
      · omega
      · rw [show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring,
          show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by rw [hpow]; ring]
        exact hqxz _ hxfit _ hodd

/-! ## §23 THE ROW

★ `specTriple_of_basis_relabel` is the right arm: BOTH `assumes` and `ensures` are basis writers,
so neither the `.smul` phase driver nor the Σ driver applies.  It asks for two things — that the
channel RELABELS, and that the relabelled assignment matches the `ensures` cells — and §20/§21/§22
have both. -/

/-! ## §24 THE WELD AND THE WITNESS

⚠ §23 is about `carryGate`.  THE WELD is what says `carryGate` is the circuit the `.prog` actually
elaborates to — without it the row would be a true theorem about a Lean definition and not about
`CainXu2026.prog`. -/

/-! ## §25 THE G AND C LEVELS ARE INVOLUTIONS TOO

★ §17 needed this of the P levels; `qclaCarryInv` needs it of all three families, because it runs
`P ; C⁻¹ ; G⁻¹ ; P⁻¹` and every join telescopes only if each cell is self-inverse.

⚠ THE CROSS-INDEX DISJOINTNESS (`∀ i, ∀ j`) IS WHAT `ccxLevel_involutive` ASKS FOR, and it is
strictly more than §22's same-index tuples: a control of cell `i` must miss the target of cell `j`
for EVERY `j`, or the second pass would read a value the first pass moved. -/

theorem gLevelGate_involutive (n qb st qz qx : Nat) (hst : 0 < st)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (k : Nat) (f : BasisFn) :
    Gate.applyNat (gLevelGate n qb st qz qx k)
        (Gate.applyNat (gLevelGate n qb st qz qx k) f) = f := by
  have hdml : ∀ e, 2 ^ e * (n / 2 ^ e) ≤ n := by
    intro e; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ e)
  cases k with
  | zero =>
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      show Gate.applyNat (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2)) _ = _
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i _ j _ => by omega)
        (fun i hi j hj => ?_) f
      rw [show qb + st + 2 * st * i = qb + st * (2 * i + 1) from by ring,
        show qz + 2 + 2 * j = qz + (2 * j + 2) from by ring]
      exact hqbz _ (by omega) _ (by omega)
  | succ t =>
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [hpow, Nat.div_div_eq_div_mul]
      show Gate.applyNat (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
        (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2))) _ = _
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i _ j _ => ?_)
        (fun i hi j hj => ?_) f
      · -- ★ an ODD multiple of `2^(t+1)` is never an EVEN one
        intro he
        have e1 : qz + 2 ^ (t + 1) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * i + 1) := by
          rw [hpow]; ring
        have e2 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 1) * (2 * (j + 1)) := by
          rw [hpow]; ring
        rw [e1, e2] at he
        have := Nat.eq_of_mul_eq_mul_left hpos
          (by omega : 2 ^ (t + 1) * (2 * i + 1) = 2 ^ (t + 1) * (2 * (j + 1)))
        omega
      · have hxfit : pBase n t + (2 * i + 1) < n := by
          refine pBlock_lt_n n t _ ?_
          generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
          omega
        have hzfit : 2 ^ (t + 2) * (j + 1) ≤ n := qz_target_fits n (t + 1) j hj
        rw [show qx + pBase n t + 1 + 2 * i = qx + (pBase n t + (2 * i + 1)) from by ring,
          show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 2) * (j + 1) from by ring]
        exact hqxz _ hxfit _ hzfit

theorem cLevelGate_involutive (n qb st qz qx : Nat) (hst : 0 < st)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (k : Nat) (f : BasisFn) :
    Gate.applyNat (cLevelGate n qb st qz qx k)
        (Gate.applyNat (cLevelGate n qb st qz qx k) f) = f := by
  have hdml : ∀ e, 2 ^ e * (n / 2 ^ e) ≤ n := by
    intro e; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ e)
  cases k with
  | zero =>
      show Gate.applyNat (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2
        ((n + 1) / 2 - 1)) _ = _
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i _ j _ => by omega)
        (fun i hi j hj => ?_) f
      rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
        show qz + 3 + 2 * j = qz + (2 * (1 + j) + 1) from by ring]
      exact hqbz _ (by omega) _ (by omega)
  | succ t =>
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hcell : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 →
          2 * (1 + i) + 1 ≤ n / 2 ^ (t + 1) := by
        intro i hi
        generalize hA : n / 2 ^ (t + 1) = A at hi ⊢
        omega
      show Gate.applyNat (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
        (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1)) _ = _
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i _ j _ => ?_)
        (fun i hi j hj => ?_) f
      · intro he
        have e1 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * (1 + i)) := by
          rw [hpow]; ring
        have e2 : qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
            = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) := by rw [hpow]; ring
        rw [e1, e2] at he
        have := Nat.eq_of_mul_eq_mul_left hpos
          (by omega : 2 ^ (t + 1) * (2 * (1 + i)) = 2 ^ (t + 1) * (2 * (1 + j) + 1))
        omega
      · have hxfit : pBase n t + (2 * (1 + i)) < n :=
          pBlock_lt_n n t _ (by have := hcell i hi; omega)
        have hzfit : 2 ^ (t + 1) * (2 * (1 + j) + 1) ≤ n := by
          have h1 : 2 ^ (t + 1) * (2 * (1 + j) + 1) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
            Nat.mul_le_mul_left _ (hcell j hj)
          have h2 := hdml (t + 1)
          omega
        rw [show qx + pBase n t + 2 + 2 * i = qx + (pBase n t + 2 * (1 + i)) from by ring,
          show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
            = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) from by rw [hpow]; ring]
        exact hqxz _ hxfit _ hzfit

/-! ## §26 `qclaCarryInv` UNDOES `qclaCarry`

    qclaCarry     P  ; G  ; C  ; P⁻¹
    qclaCarryInv  P  ; C⁻¹; G⁻¹; P⁻¹

⭐⭐ **AND THE COMPOSITE TELESCOPES WITHOUT ANY REFERENCE TO WHAT THE LEVELS COMPUTE.**  Read the
concatenation `P G C P⁻¹ P C⁻¹ G⁻¹ P⁻¹` from the middle outwards: `P⁻¹P`, then `CC⁻¹`, then `GG⁻¹`,
then `PP⁻¹`.  Four cancellations, two in each direction — which is why `Rail` needed BOTH
`downGate_ascGate_cancel` and `ascGate_downGate_cancel`, neither of which follows from the other.

★ THE WHOLE CARRY TREE IS IRRELEVANT HERE.  A proof that re-derived `cWordPG` and then inverted it
would repeat §7–§20 backwards; this one never mentions `gSpan`. -/

noncomputable def gInvLevelGate (n qb st qz qx : Nat) : Nat → Gate
  | 0     => Gate.I
  | k + 1 => gLevelGate n qb st qz qx k

noncomputable def carryInvGate (n lg qb st qz qx : Nat) : Gate :=
  Gate.seq (ascGate (pLevelGate n qb st qx) (lg - 1))
    (Gate.seq (ascGate (cLevelGate n qb st qz qx) lg)
      (Gate.seq (downGate (gInvLevelGate n qb st qz qx) Gate.I (lg + 1))
        (downGate (pInvLevelGate n qb st qx) Gate.I lg)))

/-! ## §27 `qclaCarryInv`, LOWERED

⚠ THE TWO INVERSE ROUND LOOPS RUN THE OPPOSITE WAY FROM THEIR FORWARD TWINS, AND ONLY ONE OF THEM
CARRIES AN `if`: `qclaCRoundsInv` is `for 0 ≤ s < lg` (ASCENDING, no guard), while
`qclaGRoundsInv` is `for lg + 1 > s ≥ 0: if s ≠ 0` (DESCENDING, guarded).  So the C inverse builds
an `ascGate` and the G inverse a `downGate` over `gInvLevelGate`. -/

theorem qclaCRoundsInv_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 6) env
        (Circ.call "qclaCRoundsInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (cLevelGate n qb st qz qx) lg)) := by
  have hel : elabAt cxGadgets [] (F + 6) env
      (Circ.call "qclaCRoundsInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          elabAt cxGadgets [] (F + 4)
            (("s", 0 + k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
              :: ("qx", qx) :: env)
            (qcCallCLevel n qb st qz qx (0 + k)))
          (lg - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (cLevelGate n qb st qz qx) (fun k => ?_) _
  rw [Nat.zero_add]
  cases k with
  | zero => rw [qclaCLevel_lower_zero dim n qb st qz qx F _ venv]; rfl
  | succ t => rw [qclaCLevel_lower_up dim n qb st qz qx t F _ venv]; rfl

theorem qclaGRoundsInv_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 7) env
        (Circ.call "qclaGRoundsInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (downGate (gInvLevelGate n qb st qz qx) Gate.I (lg + 1))) := by
  have hcell : ∀ k, (if GPred.eval
        (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
          :: ("qx", qx) :: env) [] (GPred.nonzero (GExpr.var "s"))
      then elabAt cxGadgets [] (F + 4)
        (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
          :: ("qx", qx) :: env) (qcCallGLevel n qb st qz qx k)
      else Circ.skip).toBaseCom [] dim venv 0
      = some (gateCom dim (gInvLevelGate n qb st qz qx k)) := by
    intro k
    cases k with
    | zero => rfl
    | succ t =>
        show (elabAt cxGadgets [] (F + 4) _ (qcCallGLevel n qb st qz qx (t + 1))).toBaseCom
            [] dim venv 0 = _
        cases t with
        | zero => rw [qclaGLevel_lower_one dim n qb st qz qx F _ venv]; rfl
        | succ T =>
            rw [show T + 1 + 1 = T + 2 from rfl,
              qclaGLevel_lower_up dim n qb st qz qx T F _ venv]
            rfl
  have hel : elabAt cxGadgets [] (F + 7) env
      (Circ.call "qclaGRoundsInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollDown (fun k =>
          if GPred.eval
              (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
                :: ("qx", qx) :: env) [] (GPred.nonzero (GExpr.var "s"))
          then elabAt cxGadgets [] (F + 4)
            (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
              :: ("qx", qx) :: env) (qcCallGLevel n qb st qz qx k)
          else Circ.skip)
          (lg + 1) := rfl
  rw [hel]
  exact toBaseCom_downFrom_gate [] venv 0 _ (gInvLevelGate n qb st qz qx) hcell (lg + 1)
    Circ.skip Gate.I rfl

set_option maxHeartbeats 2000000 in
theorem qclaCarryInv_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 11) env
        (Circ.call "qclaCarryInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (carryInvGate n lg qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 11) env
      (Circ.call "qclaCarryInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 9) env
            (Circ.call "qclaPRounds"
              [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 8) env
              (Circ.call "qclaCRoundsInv"
                [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                 GExpr.lit qx]
                (MapExpr.gen (GExpr.var "#i"))))
            (Circ.seq
              (elabAt cxGadgets [] (F + 7) env
                (Circ.call "qclaGRoundsInv"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                   GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i"))))
              (elabAt cxGadgets [] (F + 7) env
                (Circ.call "qclaPRoundsInv"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i")))))) := rfl
  rw [hel, carryInvGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaPRounds_lower dim n lg qb st qx (F + 3) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCRoundsInv_lower dim n lg qb st qz qx (F + 2) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaGRoundsInv_lower dim n lg qb st qz qx F env venv) ?_
  exact qclaPRoundsInv_lower dim n lg qb st qx F env venv

/-! ## §28 THE INVERSE ROW

★ `qclaCarryInv`'s `assumes` IS `qclaCarry`'s `ensures` and vice versa, so this is §23 with the
two writers swapped and `carryInvGate_enc` in place of `carryGate_enc`. -/

qparmspec_def cxCarryInvReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCarryInv"

/-! ## §29 `qclaCompute`, LOWERED

    qclaInitG(n, qa, qb, st, qz)              for 0 ≤ k < n:  CCX(qa+st*k, qb+st*k, qz+k+1)
    qclaInitP(n-1, qa+st, qb+st, st)          for 0 ≤ k < n-1: CX (…+st*k, …+st*k)
    qclaCarry(n, lg, qb, st, qz, qx)

★ THE FIRST TWO ARE ALREADY `CcxLevelBasis` LEVELS — `ccxLevel qa st qb st (qz+1) 1 n` and
`cxLevel (qa+st) st (qb+st) st (n-1)` — so nothing new is unrolled here.

⚠ `qclaInitP` IS CALLED AT WIDTH `n − 1` FROM INDEX 1, which is why bit `0` of the `qb` band keeps
its input value; `CarryTreeBasis` §6's `p₀` exemption is that call site, seen from the other end. -/

theorem qclaInitG_lower_gate (dim n qa qb st qz F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaInitG"
          [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaInitG"
        [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qa + st * (0 + k))) (GExpr.lit (qb + st * (0 + k)))
            (GExpr.lit (qz + (0 + k) + 1)))
          (n - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_ccxLevel [] venv 0 _ qa st qb st (qz + 1) 1 (fun k => ?_) _
  rw [show qa + st * (0 + k) = qa + st * k from by ring,
    show qb + st * (0 + k) = qb + st * k from by ring,
    show qz + (0 + k) + 1 = qz + 1 + 1 * k from by ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qa + st * k)) (0 + (qb + st * k))
      (0 + (qz + 1 + 1 * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

theorem qclaInitP_lower_gate (dim m qa qb st F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaInitP"
          [GExpr.lit m, GExpr.lit qa, GExpr.lit qb, GExpr.lit st]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (cxLevel qa st qb st m)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaInitP"
        [GExpr.lit m, GExpr.lit qa, GExpr.lit qb, GExpr.lit st]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CX (GExpr.lit (qa + st * (0 + k))) (GExpr.lit (qb + st * (0 + k))))
          (m - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_cxLevel [] venv 0 _ qa st qb st (fun k => ?_) _
  rw [show qa + st * (0 + k) = qa + st * k from by ring,
    show qb + st * (0 + k) = qb + st * k from by ring]
  show some (Com.embedU (BaseUCom.CNOT (0 + (qa + st * k)) (0 + (qb + st * k)))) = _
  rw [Nat.zero_add, Nat.zero_add]
  rfl

/-! ## §30 WHAT `qclaCompute` COMPUTES

    stage 1  qclaInitG   z band  ⟵  `2·(u AND v)`         (targets are `qz`, controls `qa`/`qb`)
    stage 2  qclaInitP   b band  ⟵  `u XOR v` ABOVE BIT 0  (targets are `qb`, controls `qa`)
    stage 3  qclaCarry   z band  ⟵  `cWordPG(n, p, g)`

and §6's `cPG_eq_carryAtB` turns the last into the `carryWord` the block's `ensures` names.

★ THE TWO WORDS ARE NAMED HERE so the row can talk about them: `g = u &&& v` and
`p = xorN(n, u − u%2, v)`, which is the artifact's own spelling. -/

/-- ⚠ bit 0 is the only one `u − u%2` changes — which is why `qclaInitP`'s width-`n−1` call from
index 1 produces exactly this word. -/
theorem testBit_clear_low (u i : Nat) (hi : 1 ≤ i) :
    Nat.testBit (u - u % 2) i = Nat.testBit u i := by
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  subst hj
  rw [show u - u % 2 = u / 2 * 2 ^ 1 from by omega, Nat.testBit_mul_two_pow]
  simp [Nat.testBit_add_one]

/-- ★ the propagate word the two `Init` stages leave on the `qb` band. -/
def cmpP (n u v : Nat) : Nat := xorNN n (u - u % 2) v

/-- ★ …and the generate word they leave on `qz`. -/
def cmpG (u v : Nat) : Nat := u &&& v

theorem testBit_cmpG (u v i : Nat) :
    Nat.testBit (cmpG u v) i = (Nat.testBit u i && Nat.testBit v i) := by
  rw [cmpG, Nat.testBit_and]

/-- ★★ `cmpP` MEETS `cPG_eq_carryAtB`'s HYPOTHESIS — above bit 0, and unconditionally, because
`u`,`v` and `cmpP` are all below `2^n`. -/
theorem testBit_cmpP (n u v : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    ∀ i, 1 ≤ i → Nat.testBit (cmpP n u v) i = xor (Nat.testBit u i) (Nat.testBit v i) := by
  intro i hi
  by_cases hin : i < n
  · rw [cmpP, testBit_xorNN _ _ n i hin, testBit_clear_low u i hi]
  · have h1 : Nat.testBit u i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : Nat.testBit v i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    have h3 : Nat.testBit (cmpP n u v) i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (xorNN_lt n _ v) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2, h3]
    rfl

/-- ★★★★★★ **THE (p,g) CARRY OF `qclaCompute`'S TWO WORDS IS THE RIPPLE CARRY OF `u` AND `v`.** -/
theorem cPG_cmp_eq_carryAtB (n u v : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    ∀ k, cPG (cmpP n u v) (cmpG u v) k = carryAtB u v k :=
  cPG_eq_carryAtB u v _ _ (testBit_cmpG u v) (testBit_cmpP n u v hu hv)

theorem bitWord_cPG_cmp (n u v : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) (w : Nat) :
    bitWord (cPG (cmpP n u v) (cmpG u v)) w = bitWord (carryAtB u v) w := by
  congr 1
  funext k
  exact cPG_cmp_eq_carryAtB n u v hu hv k

/-! ## §32 THE VALUE CHAIN FOR `carryAt` / `carryWord`

⚠⚠ `qclaCompute`'s `ensures` names `carryWord(n,u,v)`, which is a `Σ` over `carryAt`, which is a
RECURSIVE `define` whose body calls `maj3` — three `define`s deep.  **AN UNRESOLVED `app`
EVALUATES TO `0` SILENTLY**, so without this section the row would be green about the constant
zero on the whole `qz` band.

⚠ **EACH LEVEL COSTS TWO FUELS, NOT ONE.**  `carryAt k` unfolds to a `maj3` application whose
ARGUMENTS include `carryAt (k-1)`, and an `.app` spends one fuel before its arguments are
evaluated — so the recursion descends through `maj3` as well as through itself.  The budget is
`2k + 1`, and at `k + 1` the chain would silently read a SHORTER carry. -/

theorem boolN_xor (a b : Bool) : Nat.xor (boolN a) (boolN b) = boolN (xor a b) := by
  cases a <;> cases b <;> rfl

theorem boolN_mul (a b : Bool) : boolN a * boolN b = boolN (a && b) := by
  cases a <;> cases b <;> rfl

abbrev maj3Body : SExpr :=
  SExpr.xor (.var "z")
    (SExpr.mul (SExpr.xor (.var "u") (.var "z")) (SExpr.xor (.var "v") (.var "z")))

/-- ★ `define maj3(u, v, z) = z ⊕ ((u ⊕ z) * (v ⊕ z))`. -/
theorem cx_maj3_lookup : cxDefs.find? (fun q => q.1 == "maj3")
    = some ("maj3", { params := ["u", "v", "z"], body := maj3Body }) := rfl

abbrev carryAtBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.var "cin")
    (SExpr.app "maj3"
      [SExpr.app "carryAt"
         [(SExpr.var "k").sub (.lit 1), .var "u", .var "v", .var "cin"],
       SExpr.app "bit" [.var "v", (SExpr.var "k").sub (.lit 1)],
       SExpr.app "bit" [.var "u", (SExpr.var "k").sub (.lit 1)]])

/-- ★ `define carryAt(0,…) = cin`, `carryAt(k+1,…) = maj3(carryAt(k,…), bit(v,k), bit(u,k))`. -/
theorem cx_carryAt_lookup : cxDefs.find? (fun q => q.1 == "carryAt")
    = some ("carryAt", { params := ["k", "u", "v", "cin"], body := carryAtBody }) := rfl

/-- ★ `define carryWord(n,u,v) = Σ j < n+1 . carryAt(j,u,v,0) * 2^j`. -/
theorem cx_carryWord_lookup : cxDefs.find? (fun q => q.1 == "carryWord")
    = some ("carryWord",
        { params := ["n", "u", "v"],
          body := SExpr.sum "j" ((SExpr.var "n").add (.lit 1))
            (SExpr.mul (SExpr.app "carryAt" [.var "j", .var "u", .var "v", .lit 0])
              ((SExpr.lit 2).pow (.var "j"))) }) := rfl

/-- ⚠ the unfold with the vars list WRITTEN OUT — see `carryAt_unfold` for why. -/
theorem cx_maj3_unfold (F : Nat) (c : Ctx) (A B Z : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "maj3" [A, B, Z])
      = SExpr.evalF cxDefs F
          { c with vars := [("u", SExpr.evalF cxDefs F c A),
                            ("v", SExpr.evalF cxDefs F c B),
                            ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars }
          maj3Body :=
  evalF_app_any cxDefs F c "maj3" "maj3" _ _ cx_maj3_lookup

theorem cx_maj3_value (F : Nat) (c : Ctx) (A B Z : SExpr) (a b z : Bool)
    (ha : SExpr.evalF cxDefs F c A = ((boolN a : Nat) : ℂ))
    (hb : SExpr.evalF cxDefs F c B = ((boolN b : Nat) : ℂ))
    (hz : SExpr.evalF cxDefs F c Z = ((boolN z : Nat) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "maj3" [A, B, Z])
      = ((boolN (maj3B a b z) : Nat) : ℂ) := by
  rw [cx_maj3_unfold F c A B Z]
  have hu' : SExpr.evalF cxDefs F
      { c with vars := [("u", SExpr.evalF cxDefs F c A), ("v", SExpr.evalF cxDefs F c B),
                        ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars } (SExpr.var "u")
      = ((boolN a : Nat) : ℂ) := valN_var _ _ _ _ _ (by exact ha)
  have hv' : SExpr.evalF cxDefs F
      { c with vars := [("u", SExpr.evalF cxDefs F c A), ("v", SExpr.evalF cxDefs F c B),
                        ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars } (SExpr.var "v")
      = ((boolN b : Nat) : ℂ) := valN_var _ _ _ _ _ (by exact hb)
  have hz' : SExpr.evalF cxDefs F
      { c with vars := [("u", SExpr.evalF cxDefs F c A), ("v", SExpr.evalF cxDefs F c B),
                        ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars } (SExpr.var "z")
      = ((boolN z : Nat) : ℂ) := valN_var _ _ _ _ _ (by exact hz)
  -- ⚠ OUTERMOST FIRST: `← boolN_mul` cannot fire while the head is still an `xor`.
  rw [show maj3B a b z = xor z (xor a z && xor b z) from rfl, ← boolN_xor, ← boolN_mul,
    ← boolN_xor, ← boolN_xor]
  exact valN_xor _ _ _ _ _ _ _ hz'
    (valN_mul _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hu' hz')
      (valN_xor _ _ _ _ _ _ _ hv' hz'))

/-- ⚠ THE UNFOLD WITH THE VARS LIST WRITTEN OUT.  `evalF_app_any` carries them as
`params.zip (List.map …)`, which `rw` cannot see through — the value hypotheses would be trapped
inside a mapped lambda.  `cFromPG_unfold` is the same trick. -/
theorem carryAt_unfold (F : Nat) (c : Ctx) (Ke Ue Ve Ce : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "carryAt" [Ke, Ue, Ve, Ce])
      = SExpr.evalF cxDefs F
          { c with vars := [("k", SExpr.evalF cxDefs F c Ke),
                            ("u", SExpr.evalF cxDefs F c Ue),
                            ("v", SExpr.evalF cxDefs F c Ve),
                            ("cin", SExpr.evalF cxDefs F c Ce)] ++ c.vars }
          carryAtBody :=
  evalF_app_any cxDefs F c "carryAt" "carryAt" _ _ cx_carryAt_lookup

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **`carryAt(k, u, v, 0)` IS `CarryTreeBasis.carryAtB`.**  ⚠ Fuel `2k + 1`: the
recursion descends through `maj3` as well as through itself. -/
theorem cx_carryAt_value (uv vv : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Ue Ve Ce : SExpr),
      SExpr.evalF cxDefs (F + 2 * k) c Ke = ((k : Nat) : ℂ) →
      SExpr.evalF cxDefs (F + 2 * k) c Ue = ((uv : Nat) : ℂ) →
      SExpr.evalF cxDefs (F + 2 * k) c Ve = ((vv : Nat) : ℂ) →
      SExpr.evalF cxDefs (F + 2 * k) c Ce = ((0 : Nat) : ℂ) →
      SExpr.evalF cxDefs (F + (2 * k + 1)) c (SExpr.app "carryAt" [Ke, Ue, Ve, Ce])
        = ((boolN (carryAtB uv vv k) : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Ue Ve Ce hK _ _ hC
      simp only [Nat.mul_zero, Nat.add_zero] at hK hC
      rw [show F + (2 * 0 + 1) = F + 1 from by omega, carryAt_unfold F c Ke Ue Ve Ce, hK, hC]
      set c' : Ctx := { c with vars := [("k", ((0 : Nat) : ℂ)),
                                        ("u", SExpr.evalF cxDefs F c Ue),
                                        ("v", SExpr.evalF cxDefs F c Ve),
                                        ("cin", ((0 : Nat) : ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq cxDefs F c' _ _ _ _ 0 0 (boolN (carryAtB uv vv 0))
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _
        rw [show carryAtB uv vv 0 = false from rfl, boolN]
        exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Ue Ve Ce hK hU hV hC
      rw [show F + 2 * (K + 1) = F + (2 * K + 2) from by omega] at hK hU hV hC
      rw [show F + (2 * (K + 1) + 1) = (F + (2 * K + 2)) + 1 from by omega,
        carryAt_unfold (F + (2 * K + 2)) c Ke Ue Ve Ce, hK, hU, hV, hC]
      set c' : Ctx := { c with vars := [("k", ((K + 1 : Nat) : ℂ)), ("u", ((uv : Nat) : ℂ)),
                                        ("v", ((vv : Nat) : ℂ)),
                                        ("cin", ((0 : Nat) : ℂ))] ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "k") = ((K + 1 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvu : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "u") = ((uv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvv : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "v") = ((vv : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvc : ∀ f, SExpr.evalF cxDefs f c' (SExpr.var "cin") = ((0 : Nat) : ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF cxDefs f c' (SExpr.sub (.var "k") (.lit 1))
          = ((K : Nat) : ℂ) := by
        intro f
        have h := valN_sub cxDefs f c' (.var "k") (.lit 1) (K + 1) 1 (hvk f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF cxDefs (F + (2 * K + 1)) c'
          (SExpr.app "carryAt"
            [SExpr.sub (.var "k") (.lit 1), .var "u", .var "v", .var "cin"])
          = ((boolN (carryAtB uv vv K) : Nat) : ℂ) :=
        ih F c' _ _ _ _ (hpred _) (hvu _) (hvv _) (hvc _)
      have hbv : SExpr.evalF cxDefs (F + (2 * K + 1)) c'
          (SExpr.app "bit" [.var "v", SExpr.sub (.var "k") (.lit 1)])
          = ((boolN (Nat.testBit vv K) : Nat) : ℂ) := by
        rw [show F + (2 * K + 1) = (F + 2 * K) + 1 from by omega]
        exact bit_value_gen cxDefs cx_bit_lookup (F + 2 * K) c' _ _ vv K (hvv _) (hpred _)
      have hbu : SExpr.evalF cxDefs (F + (2 * K + 1)) c'
          (SExpr.app "bit" [.var "u", SExpr.sub (.var "k") (.lit 1)])
          = ((boolN (Nat.testBit uv K) : Nat) : ℂ) := by
        rw [show F + (2 * K + 1) = (F + 2 * K) + 1 from by omega]
        exact bit_value_gen cxDefs cx_bit_lookup (F + 2 * K) c' _ _ uv K (hvu _) (hpred _)
      refine valN_iteCmp_eq cxDefs (F + (2 * K + 2)) c' _ _ _ _ (K + 1) 0
        (boolN (carryAtB uv vv (K + 1))) (hvk _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        rw [carryAtB_succ, show F + (2 * K + 2) = (F + (2 * K + 1)) + 1 from by omega]
        exact cx_maj3_value (F + (2 * K + 1)) c' _ _ _ _ _ _ hrec hbv hbu

/-- ⚠ the unfold with the vars list WRITTEN OUT. -/
theorem carryWord_unfold (F : Nat) (c : Ctx) (Ne Ue Ve : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "carryWord" [Ne, Ue, Ve])
      = SExpr.evalF cxDefs F
          { c with vars := [("n", SExpr.evalF cxDefs F c Ne),
                            ("u", SExpr.evalF cxDefs F c Ue),
                            ("v", SExpr.evalF cxDefs F c Ve)] ++ c.vars }
          (SExpr.sum "j" ((SExpr.var "n").add (.lit 1))
            (SExpr.mul (SExpr.app "carryAt" [.var "j", .var "u", .var "v", .lit 0])
              ((SExpr.lit 2).pow (.var "j")))) :=
  evalF_app_any cxDefs F c "carryWord" "carryWord" _ _ cx_carryWord_lookup

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`carryWord(n, u, v)` IS THE WORD WHOSE BIT `j` IS THE RIPPLE CARRY INTO `j`.**

⚠ FUEL `F + (2n + 2)`: the `Σ` costs one `.app`, and its body must afford `carryAt` at the LARGEST
index the binder reaches — which is `n`, at `2n + 1`. -/
theorem cx_carryWord_value (uv vv n F : Nat) (c : Ctx) (Ne Ue Ve : SExpr)
    (hN : SExpr.evalF cxDefs (F + (2 * n + 1)) c Ne = ((n : Nat) : ℂ))
    (hU : SExpr.evalF cxDefs (F + (2 * n + 1)) c Ue = ((uv : Nat) : ℂ))
    (hV : SExpr.evalF cxDefs (F + (2 * n + 1)) c Ve = ((vv : Nat) : ℂ)) :
    SExpr.evalF cxDefs (F + (2 * n + 2)) c (SExpr.app "carryWord" [Ne, Ue, Ve])
      = ((bitWord (carryAtB uv vv) (n + 1) : Nat) : ℂ) := by
  rw [show F + (2 * n + 2) = (F + (2 * n + 1)) + 1 from by omega,
    carryWord_unfold (F + (2 * n + 1)) c Ne Ue Ve, hN, hU, hV]
  set c' : Ctx := { c with vars := [("n", ((n : Nat) : ℂ)), ("u", ((uv : Nat) : ℂ)),
                                    ("v", ((vv : Nat) : ℂ))] ++ c.vars } with hc'
  have hbd : SExpr.evalF cxDefs (F + (2 * n + 1)) c' ((SExpr.var "n").add (.lit 1))
      = ((n + 1 : Nat) : ℂ) :=
    valN_add _ _ _ _ _ n 1 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
  refine Eq.trans (valN_sum cxDefs (F + (2 * n + 1)) c' "j" _ _ (n + 1)
    (fun j => boolN (carryAtB uv vv j) * 2 ^ j) hbd (fun j hj => ?_)) ?_
  · -- ★ `carryAt j` gets fuel `(F + 2n − 2j) + (2j + 1) = F + 2n + 1`, which is why the budget
    --   had to be stated as a SUM: each trip spends a different split of the same total.
    have hsplit : F + (2 * n + 1) = (F + 2 * n - 2 * j) + (2 * j + 1) := by omega
    have hfix : F + 2 * n - 2 * j + 2 * j = F + 2 * n := by omega
    refine valN_mul _ _ _ _ _ _ _ ?_
      (valN_pow _ _ _ _ _ 2 j (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
    rw [hsplit]
    refine cx_carryAt_value uv vv j (F + 2 * n - 2 * j) _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [hfix]; exact valN_var _ _ _ _ _ rfl
    · rw [hfix]; exact valN_var _ _ _ _ _ rfl
    · rw [hfix]; exact valN_var _ _ _ _ _ rfl
    · rw [hfix]; exact valN_lit _ _ _ _
  · rw [bitWord_eq_foldl]

/-! ## §34 `qclaCompute`'s ROW

★ ONLY THE **PRE** ENCODING IS NEEDED.  `specTriple_of_basis_relabel`'s first obligation compares
the `ensures` CELLS against `act c'`, and `computeGate_action` already gives `act` on all four
bands — so unlike §21 there is no second encoding to build and no `funext` over all wires. -/

qparmspec_def cxComputeReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCompute"

/-! ## §35 **THE `qclaCompute` ROW**

★ Same driver as §23.  ⚠ THE FUEL IS `F + (2n + 2)`, AND IT IS THE `carryWord` CHAIN THAT SETS IT
(§33): `xorN` would have been happy with `n + 1`.  A writer's values are all read at the SAME fuel
as its bands, so the whole row is priced by its most deeply nested `define`. -/

/-! ## §36 THE WELD AND THE WITNESS FOR `qclaCompute`

⚠ §35 is about `computeGate`.  THE WELD is what says `computeGate` is the circuit the `.prog`
actually elaborates to — without it the row would be a true theorem about a Lean definition. -/

/-! ## §37 ⚠⚠⚠ THE `requires` COLUMN WAS ONE WIRE SHORT — WHAT WAS WRONG AND WHY

`qclaInitG` writes the band `q[qz + 1, qz + n + 1)`, and for THAT band
`∀ i < n . ∀ j < n . qX + st*i ≠ qz + j + 1` is exactly right.  Four blocks whose `qz` band is one
wire WIDER — `q[qz, qz + n + 1)`, because they own the carry-IN — copied the clause verbatim, and
so never separated their operand bands from `qz + 0`.  A second copy of the same slip left
`∀ i < n . ∀ j < n . qz + i ≠ qx + j` one wire short at the TOP of the same band.

⚠⚠ THAT IS NOT A MISSING CONVENIENCE — IT MAKES THE ROW **FALSE**, NOT MERELY UNPROVABLE.  Two
bands demanding opposite bits at one wire make `Writer.proj` a PRODUCT containing
`proj w true * proj w false = 0`, so the whole projector vanishes and `satisfiesWriter` reads
`0 = ρ`.  `BasisRail.satisfiesWriter_wire_collision_forces_zero` is that argument, machine-checked
and general.  Concretely: `qb + st*0 = qz + 0` forces `p`'s bit 0 to `false` in the `assumes`
(the `|2g⟩` band is written last), while the `ensures` demands both `bit(p,0)` and
`bit(cWordPG …, 0) = false` there.

★ THE ARTIFACT IS REPAIRED: all four blocks now say `∀ j < n + 1 . … ≠ qz + j` and
`∀ i < n + 1 . qz + i ≠ qx + j`, which is the form `qclaOutOfPlace`/`qclaInPlace`
— the CALLERS — had been stating all along.  The file was inconsistent with itself.
★ NO PROVED ROW MOVES: §23/§28/§35 were always stated with the honest `∀ j ≤ n` hypotheses, so the
repair CLOSES the gap between what the rows consume and what the blocks promise rather than
changing either.

⚠ THE REMAINING GAP, NAMED: a row's hypotheses are still written by hand beside the block instead
of being DERIVED from `SpecBlock.pre`, so nothing but this section stops the two drifting again.
Deriving them needs `SProp'.holds` elimination lemmas and is a corpus-wide change, not a CainXu
one. -/

/-! ## §38 `qclaComputeInv` — THE SECOND ENCODING, AND THE COMPOSITE'S FRAME

⚠ THE INVERSE ROW IS THE ONE THAT NEEDS `computeGate_enc` (a `BasisFn` equality at EVERY wire),
where §35 needed only the CELLS: its `act` is `computeInvGate` applied to the POST encoding, and
the only cheap way to know that state is to say the forward circuit produced it.  §21 is the same
argument one band narrower. -/

/-! ## §39 `qclaComputeInv` — THE THREE STAGES REVERSED

★ `qclaCompute` runs `G ; P ; Carry`; `qclaComputeInv` runs `CarryInv ; P ; G`.  The middle two
cancel because `cxLevel`/`ccxLevel` are involutions, the outer two because §26 already showed the
carry tree telescopes — so the composite cancellation costs three rewrites and says NOTHING about
carries, exactly as §26 said nothing about them. -/

noncomputable def computeInvGate (n lg qa qb st qz qx : Nat) : Gate :=
  Gate.seq (carryInvGate n lg qb st qz qx)
    (Gate.seq (cxLevel (qa + st) st (qb + st) st (n - 1))
      (ccxLevel qa st qb st (qz + 1) 1 n))

set_option maxHeartbeats 2000000 in
theorem qclaComputeInv_lower (dim n lg qa qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 14) env
        (Circ.call "qclaComputeInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
           GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (computeInvGate n lg qa qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 14) env
      (Circ.call "qclaComputeInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
         GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 12) env
            (Circ.call "qclaCarryInv"
              [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
               GExpr.lit qx]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 11) env
              (Circ.call "qclaInitP"
                [GExpr.lit (n - 1), GExpr.lit (qa + st), GExpr.lit (qb + st), GExpr.lit st]
                (MapExpr.gen (GExpr.var "#i"))))
            (elabAt cxGadgets [] (F + 11) env
              (Circ.call "qclaInitG"
                [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
                (MapExpr.gen (GExpr.var "#i"))))) := rfl
  rw [hel, computeInvGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCarryInv_lower dim n lg qb st qz qx (F + 1) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitP_lower_gate dim (n - 1) (qa + st) (qb + st) st (F + 8) env venv) ?_
  exact qclaInitG_lower_gate dim n qa qb st qz (F + 8) env venv

qparmspec_def cxComputeInvReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaComputeInv"

/-! ## §40 **THE `qclaComputeInv` ROW** — §35 with the two writers swapped -/

/-! ## §41 `qclaOutOfPlace` — THE HEADLINE ADDER

    qclaCompute(n, lg, qa, qb, st, qz, qx)      qz ⟵ carry word, qb ⟵ propagate word
    qclaSumOut(n, qb, st, qz)                   qz ⟵ carry ⊕ propagate, on the LOW n wires
    CX(qa, qz)                                  ⚠ repairs bit 0, which `qclaInitP` never touched
    qclaInitP(n - 1, qa + st, qb + st, st)      qb ⟵ v again

⭐ **THIS IS THE ROW THE WHOLE LANE WAS FOR**: `ensures |u + v⟩`, a real addition, not a word named
after one.  §32's value chain gave `carryWord`; `CarryAddBridge` is what says that word IS the
ripple carry, and therefore that `c_j ⊕ u_j ⊕ v_j` IS `testBit (u + v) j`.

⚠ THE `CX(qa, qz)` IS NOT AN AFTERTHOUGHT.  `qclaInitP` runs from index 1, so `qb` bit 0 keeps
`v₀` and never becomes `u₀ ⊕ v₀`; this single CX is where `u₀` finally reaches the sum, and it is
the whole reason the artifact's `ensures` on `qclaCompute` says `xorN(n, u − u%2, v)`. -/

/-! ## §42 WHAT `qclaOutOfPlace` COMPUTES

⚠⚠ **THE SUM BIT IS `c ⊕ u ⊕ v` AND THE TOP BIT IS THE CARRY-OUT** — `CarryAddBridge` is where
those become `Nat.testBit (u + v)`, and it does so by meeting `Adder.carry`, which the Arithmetic
rail already tied to addition.  NO NEW ARITHMETIC HAPPENS HERE. -/

/-! ## §43 **THE `qclaOutOfPlace` ROW** — `ensures |u + v⟩`

★ THE FUEL DROPS BACK TO `F + 2`.  §35 needed `F + (2n + 2)` because its `ensures` named
`carryWord`; this one names `u + v`, which is an SExpr `add` and costs no fuel at all.  ⇒ A ROW'S
FUEL IS A PROPERTY OF ITS `ensures` TEXT, NOT OF ITS CIRCUIT — the circuit here is strictly bigger
than `qclaCompute`'s. -/

qparmspec_def cxOutOfPlaceReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaOutOfPlace"

/-! ## §44 `qclaInPlace` — EIGHT STAGES, LOWERED

    1  qclaInitG(n - 1, qa, qb, st, qz)          qz ⟵ generate word, width n-1
    2  qclaInitP(n, qa, qb, st)                  ⚠ FULL WIDTH, FROM INDEX 0 — unlike `qclaCompute`
    3  qclaCarry(n - 1, LGM, qb, st, qz, qx)     qz ⟵ the carries of (u, v)
    4  qclaSumIn(n - 1, qb + st, st, qz + 1)     qb ⟵ THE SUM.  ⭐ the answer is already here
    5  qclaNotB(n - 1, qb, st)                   ═╗
    6  qclaInitP(n - 2, qa + st, qb + st, st)     ║ …and stages 5–8 exist ONLY to clear `qz`,
    7  qclaComputeInv(n - 1, LGM, qa, qb, st, …)  ║ which they do WITHOUT `v` — see §7 of
    8  qclaNotB(n - 1, qb, st)                   ═╝ `CarryTreeBasis`.

⚠ `LGM = lg - 1 + ((n - 2^lg) - (n - 2^lg - 1))` is a NAT-SUBTRACTION IDIOM FOR AN `if`: it is
`lg - 1` when `n = 2^lg` and `lg` otherwise, which is exactly what the inner call's own
`2^lg' ≤ n-1 < 2·2^lg'` needs.  Measured at every width to 19 before any of this was written. -/

abbrev lgIn (n lg : Nat) : Nat := lg - 1 + (n - 2 ^ lg - (n - 2 ^ lg - 1))

noncomputable def inPlaceGate (n lg qa qb st qz qx : Nat) : Gate :=
  Gate.seq (ccxLevel qa st qb st (qz + 1) 1 (n - 1))
    (Gate.seq (cxLevel qa st qb st n)
      (Gate.seq (carryGate (n - 1) (lgIn n lg) qb st qz qx)
        (Gate.seq (cxLevel (qz + 1) 1 (qb + st) st (n - 1))
          (Gate.seq (xLevel qb st (n - 1))
            (Gate.seq (cxLevel (qa + st) st (qb + st) st (n - 2))
              (Gate.seq (computeInvGate (n - 1) (lgIn n lg) qa qb st qz qx)
                (xLevel qb st (n - 1))))))))

theorem qclaNotB_lower_gate (dim m qb st F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaNotB" [GExpr.lit m, GExpr.lit qb, GExpr.lit st]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (xLevel qb st m)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaNotB" [GExpr.lit m, GExpr.lit qb, GExpr.lit st]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.X (GExpr.lit (qb + st * (0 + k)))) (m - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_xLevel [] venv 0 _ qb st (fun k => ?_) m
  show some (Com.embedU (BaseUCom.X (0 + (qb + st * (0 + k))))) = _
  simp only [Nat.zero_add, xCell, gateCom]

theorem qclaSumIn_lower_gate (dim m qb st qz F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaSumIn"
          [GExpr.lit m, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (cxLevel qz 1 qb st m)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaSumIn"
        [GExpr.lit m, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CX (GExpr.lit (qz + (0 + k))) (GExpr.lit (qb + st * (0 + k)))) (m - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_cxLevel [] venv 0 _ qz 1 qb st (fun k => ?_) m
  show some (Com.embedU (BaseUCom.CNOT (0 + (qz + (0 + k))) (0 + (qb + st * (0 + k))))) = _
  simp only [Nat.zero_add, cxCell, gateCom, Nat.one_mul]

set_option maxHeartbeats 8000000 in
theorem qclaInPlace_lower (dim n lg qa qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 22) env
        (Circ.call "qclaInPlace"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
           GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (inPlaceGate n lg qa qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 22) env
      (Circ.call "qclaInPlace"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
         GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 20) env
            (Circ.call "qclaInitG"
              [GExpr.lit (n - 1), GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 19) env
              (Circ.call "qclaInitP"
                [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st]
                (MapExpr.gen (GExpr.var "#i"))))
            (Circ.seq
              (elabAt cxGadgets [] (F + 18) env
                (Circ.call "qclaCarry"
                  [GExpr.lit (n - 1), GExpr.lit (lgIn n lg), GExpr.lit qb, GExpr.lit st,
                   GExpr.lit qz, GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i"))))
              (Circ.seq
                (elabAt cxGadgets [] (F + 17) env
                  (Circ.call "qclaSumIn"
                    [GExpr.lit (n - 1), GExpr.lit (qb + st), GExpr.lit st, GExpr.lit (qz + 1)]
                    (MapExpr.gen (GExpr.var "#i"))))
                (Circ.seq
                  (elabAt cxGadgets [] (F + 16) env
                    (Circ.call "qclaNotB"
                      [GExpr.lit (n - 1), GExpr.lit qb, GExpr.lit st]
                      (MapExpr.gen (GExpr.var "#i"))))
                  (Circ.seq
                    (elabAt cxGadgets [] (F + 15) env
                      (Circ.call "qclaInitP"
                        [GExpr.lit (n - 2), GExpr.lit (qa + st), GExpr.lit (qb + st),
                         GExpr.lit st]
                        (MapExpr.gen (GExpr.var "#i"))))
                    (Circ.seq
                      (elabAt cxGadgets [] (F + 14) env
                        (Circ.call "qclaComputeInv"
                          [GExpr.lit (n - 1), GExpr.lit (lgIn n lg), GExpr.lit qa, GExpr.lit qb,
                           GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
                          (MapExpr.gen (GExpr.var "#i"))))
                      (elabAt cxGadgets [] (F + 14) env
                        (Circ.call "qclaNotB"
                          [GExpr.lit (n - 1), GExpr.lit qb, GExpr.lit st]
                          (MapExpr.gen (GExpr.var "#i")))))))))) := rfl
  rw [hel, inPlaceGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitG_lower_gate dim (n - 1) qa qb st qz (F + 17) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitP_lower_gate dim n qa qb st (F + 16) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCarry_lower dim (n - 1) (lgIn n lg) qb st qz qx (F + 7) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaSumIn_lower_gate dim (n - 1) (qb + st) st (qz + 1) (F + 14) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaNotB_lower_gate dim (n - 1) qb st (F + 13) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitP_lower_gate dim (n - 2) (qa + st) (qb + st) st (F + 12) env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (qclaComputeInv_lower dim (n - 1) (lgIn n lg) qa qb st qz qx F env venv)
    (qclaNotB_lower_gate dim (n - 1) qb st (F + 11) env venv)

/-! ## §45 THE TWO ARITHMETIC PRELIMINARIES — the width idiom, and the complemented sum

⚠ Neither is deep, and both are the kind of thing that silently goes wrong: `lgIn` is a NAT
SUBTRACTION STANDING IN FOR AN `if`, and `ipW` is where "complement the low `n-1` bits" becomes a
number. -/

/-- ★★ **`lgIn` REALLY IS THE INNER CALL'S OWN `lg`.**  The artifact writes
`lg - 1 + ((n - 2^lg) - (n - 2^lg - 1))` because the `.prog` grammar has no `if`; the term is
`lg - 1` when `n = 2^lg` and `lg` otherwise, and BOTH branches land inside `qclaCarry`'s
`2^lg' ≤ n-1 < 2·2^lg'`. -/
theorem lgIn_bounds (n lg : Nat) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    2 ^ lgIn n lg ≤ n - 1 ∧ n - 1 < 2 * 2 ^ lgIn n lg := by
  have hlg1 : 1 ≤ lg := by
    by_contra hc
    have : lg = 0 := by omega
    subst this
    simp at hhi
    omega
  have hpow : (2 : Nat) ^ lg = 2 * 2 ^ (lg - 1) := by
    conv_lhs => rw [show lg = 1 + (lg - 1) from by omega]
    rw [pow_add, pow_one]
  have hppos : 0 < (2 : Nat) ^ (lg - 1) := Nat.two_pow_pos _
  rcases Nat.eq_or_lt_of_le hlo with heq | hlt
  · -- ★ `n = 2^lg`: the idiom evaluates to `lg - 1`
    have hgi : lgIn n lg = lg - 1 := by
      rw [lgIn, show n - 2 ^ lg = 0 from by omega]
      omega
    rw [hgi]
    omega
  · -- ★ `n > 2^lg`: it evaluates to `lg`
    have hgi : lgIn n lg = lg := by
      rw [lgIn, show n - 2 ^ lg - (n - 2 ^ lg - 1) = 1 from by omega]
      omega
    rw [hgi]
    omega

/-- ★ the value stages 5–6 are heading for: the sum with its low `n - 1` bits COMPLEMENTED. -/
def ipW (n s : Nat) : Nat := s ^^^ (2 ^ (n - 1) - 1)

theorem testBit_ipW (n s i : Nat) :
    Nat.testBit (ipW n s) i = xor (Nat.testBit s i) (decide (i < n - 1)) := by
  rw [ipW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

/-! ## §46 WHAT `qclaInPlace` COMPUTES — one encoding equality, eight stages

⭐ **THE ANSWER IS ALREADY THERE AFTER STAGE 4.**  Stages 5–8 exist only to clear `qz`, and they
must do it WITHOUT `v`, which stage 4 overwrote.  §7 of `CarryTreeBasis` is why that is possible;
here it is spent, once, in `hZW`.

⚠ STAGE 7 IS THE ONLY ONE THAT CANNOT BE TRACKED BAND BY BAND.  `computeInvGate` is known only
through `computeInv_cancels`, which is an equality of WHOLE STATES — so this proof must produce a
full `BasisFn` equality (`hC`) at that point, and that is why every intermediate needs an `off`
fact and not just four band facts. -/

/-! ## §47 **THE `qclaInPlace` ROW** — `ensures |(u + v) % 2^n⟩` ON THE OPERAND BAND -/

qparmspec_def cxInPlaceReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaInPlace"

/-! ## §48 THE ADDER IS THE IDENTITY ON AN ALL-ZERO BLOCK

⭐ **THIS IS WHAT MAKES A RUNWAY LOOP TRACTABLE WITHOUT A FRAME LEMMA.**  `qclaRunwayAdd` runs the
piece adder on EVERY piece, but its row names only ONE piece's bands — and `basisOf` pads every
wire the writer does not name with `|0⟩`.  So every OTHER trip runs on a block that is entirely
zero, where the adder computes `(0 + 0) mod 2ⁿ = 0` and writes back what was already there.

★ No frame lemma, no locality argument: the other trips are literally the identity ON THIS INPUT,
which `ascGate_only_trip` then turns into "the loop IS its `p`-th trip". -/

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
