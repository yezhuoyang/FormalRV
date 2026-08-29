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
import FormalRV.Audit.CainXu2026.Semantic.QclaBands
import FormalRV.QParamSpec.Corpus.CarryTreeBasis
import FormalRV.QParamSpec.Corpus.CarryAddBridge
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
open Matrix FormalRV.BQAlgo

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

/-- the probe state: the `qb` band at stride `2` holds `p = 207`; every other wire is `0`. -/
def pProbe : BasisFn := fun w => decide (w % 2 = 0 ∧ w < 16) && Nat.testBit 207 (w / 2)

theorem pLevel_one_is_not_constant :
    Gate.applyNat (ccxLevel (0 + 2 * 2) (2 * 2) (0 + 3 * 2) (2 * 2) (20 + 1) 1 (8 / 2 - 1))
        pProbe (20 + 1 + 1 * 0) = true
      ∧ Gate.applyNat (ccxLevel (0 + 2 * 2) (2 * 2) (0 + 3 * 2) (2 * 2) (20 + 1) 1 (8 / 2 - 1))
        pProbe (20 + 1 + 1 * 1) = false
      ∧ Gate.applyNat (ccxLevel (0 + 2 * 2) (2 * 2) (0 + 3 * 2) (2 * 2) (20 + 1) 1 (8 / 2 - 1))
        pProbe (20 + 1 + 1 * 2) = true := by
  have hval : ∀ k, k < 8 / 2 - 1 →
      Gate.applyNat (ccxLevel (0 + 2 * 2) (2 * 2) (0 + 3 * 2) (2 * 2) (20 + 1) 1 (8 / 2 - 1))
          pProbe (20 + 1 + 1 * k)
        = pSpan 207 (2 ^ 1 * (1 + k)) (2 ^ 1) := by
    intro k hk
    exact pLevel_one_value 8 0 2 20 207 (by omega) pProbe
      (by decide) (by decide) (by intro i _ j _; omega) k hk (by norm_num)
  exact ⟨by rw [hval 0 (by norm_num)]; decide,
         by rw [hval 1 (by norm_num)]; decide,
         by rw [hval 2 (by norm_num)]; decide⟩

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

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **AFTER `m` P LEVELS, EVERY BLOCK BELOW `m` HOLDS ITS PROPAGATE** —
`X[t+1][r] = p[2^(t+1) r, 2^(t+1)(r+1))`, which is the invariant `qcla_levels.py` measured.

⚠ `hzero` is the ancilla's `|0⟩` over the WHOLE band, not just over level `m`'s block: the step
needs its own targets fresh, and "fresh" is a claim about the state BEFORE any level ran. -/
theorem pRounds_value (n qb st qx p : Nat) (hst : 0 < st) (f : BasisFn)
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hzero : ∀ w, w < n → f (qx + w) = false)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) :
    ∀ m t r, t < m → 1 ≤ r → r < n / 2 ^ (t + 1) →
      Gate.applyNat (ascGate (pLevelGate n qb st qx) m) f (qx + pBase n t + r)
        = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)) := by
  have hn2 : n / 2 ^ 1 = n / 2 := by norm_num
  -- ★ (A) level `M`'s targets are STILL FRESH after the `M` levels below it have run.
  have hfresh : ∀ M k, k < n / 2 ^ (M + 1) - 1 →
      Gate.applyNat (ascGate (pLevelGate n qb st qx) M) f (qx + pBase n M + 1 + k) = false := by
    intro M k hk
    rw [pRounds_off n qb st qx f _ M (fun t ht j hj => by
      have h1 : pBase n t + (1 + j) < pBase n M + 1 := pBlock_lt n t M (1 + j) ht (by omega)
      omega),
      show qx + pBase n M + 1 + k = qx + (pBase n M + (1 + k)) from by omega]
    exact hzero (pBase n M + (1 + k)) (pBlock_lt_n n M (1 + k) (by omega))
  intro m
  induction m with
  | zero => intro t r ht; omega
  | succ M ih =>
      intro t r ht hr1 hr2
      rw [applyNat_ascGate_succ]
      by_cases htM : t = M
      · -- ★ the level that has just run
        subst htM
        have hk : r - 1 < n / 2 ^ (t + 1) - 1 := by omega
        rw [show qx + pBase n t + r = qx + pBase n t + 1 + 1 * (r - 1) from by omega]
        cases t with
        | zero =>
            -- ⚠ at `M = 0` the state IS `f`: `ascGate _ 0` is `Gate.I`.
            have hdle : n / 2 ≤ n := Nat.div_le_self n 2
            rw [hn2] at hk
            rw [show pLevelGate n qb st qx 0
                = ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
                    (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1) from rfl,
              pBase_zero, hn2,
              show Gate.applyNat (ascGate (pLevelGate n qb st qx) 0) f = f from rfl,
              show qx + 0 + 1 + 1 * (r - 1) = qx + 1 + 1 * (r - 1) from by omega,
              pLevel_one_value n qb st qx p hst f hbits
                (fun j hj => by
                  rw [show qx + 1 + j = qx + (1 + j) from by omega]
                  exact hzero (1 + j) (by omega))
                (fun i hi j hj => by
                  rw [show qx + 1 + j = qx + (1 + j) from by omega]
                  exact hqbx i hi (1 + j) (by omega))
                (r - 1) hk (by omega),
              show 1 + (r - 1) = r from by omega]
        | succ T =>
            have hhalf : n / 2 ^ (T + 2) = n / 2 ^ (T + 1) / 2 := by
              rw [show T + 2 = (T + 1) + 1 from by omega, pow_succ, Nat.div_div_eq_div_mul]
            rw [show pLevelGate n qb st qx (T + 1)
                = ccxLevel (qx + pBase n T + 2) 2 (qx + pBase n T + 3) 2
                    (qx + pBase n (T + 1) + 1) 1 (n / 2 ^ (T + 2) - 1) from rfl,
              pLevel_up_value n qx p T _
                (fun q hq1 hq2 => ih T q (by omega) hq1 hq2)
                (fun j hj => hfresh (T + 1) j hj)
                (fun i hi j hj => by
                  have h1 : pBase n T + i < pBase n (T + 1) + 1 :=
                    pBlock_lt n T (T + 1) i (by omega) hi
                  omega)
                (r - 1) hk (by omega),
              show 1 + (r - 1) = r from by omega]
      · -- ★ an earlier level: the one just run does not touch it
        rw [pLevelGate_off n qb st qx M _ _ (fun k hk => by
          have h1 : pBase n t + r < pBase n M + 1 := pBlock_lt n t M r (by omega) hr2
          omega),
          ih t r (by omega) hr1 hr2]

/-! ### §7b ⚠ ANTI-VACUITY — the ROUNDS really merge

★ `n = 8`, `qb = 0`, `st = 2`, `qx = 20`, `p = 243 = 0b11110011`, two levels run.

    width-2 blocks   [2,4) = 00 → false      [4,6) = 11 → true    [6,8) = 11 → true
    width-4 block    [4,8) = 1111 → true

So ONE run of the rounds leaves `false` at level 1's first block and `true` at level 2's — the
level-2 value is the AND of the two level-1 values above it, which is exactly the merge.  ⚠ A tree
that never ran its second level, or that read the wrong child block, could not produce both.

⚠ `qx + pBase 8 1 + 1 = 20 + 4 + 1 = 25` is the wire the CONCRETE elaboration of `qclaPLevel` at
`s = 2` targets — the same `25` that appears in the `#eval` this file's §4 was read off. -/

/-- the probe state: the `qb` band at stride `2` holds `p = 243`; every other wire is `0`. -/
def pRoundsProbe : BasisFn :=
  fun w => decide (w % 2 = 0 ∧ w < 16) && Nat.testBit 243 (w / 2)

theorem pRounds_merges :
    Gate.applyNat (ascGate (pLevelGate 8 0 2 20) 2) pRoundsProbe (20 + pBase 8 0 + 1) = false
      ∧ Gate.applyNat (ascGate (pLevelGate 8 0 2 20) 2) pRoundsProbe (20 + pBase 8 0 + 2) = true
      ∧ Gate.applyNat (ascGate (pLevelGate 8 0 2 20) 2) pRoundsProbe (20 + pBase 8 0 + 3) = true
      ∧ Gate.applyNat (ascGate (pLevelGate 8 0 2 20) 2) pRoundsProbe (20 + pBase 8 1 + 1) = true
      := by
  have hv : ∀ t r, t < 2 → 1 ≤ r → r < 8 / 2 ^ (t + 1) →
      Gate.applyNat (ascGate (pLevelGate 8 0 2 20) 2) pRoundsProbe (20 + pBase 8 t + r)
        = pSpan 243 (2 ^ (t + 1) * r) (2 ^ (t + 1)) :=
    fun t r ht hr1 hr2 =>
      pRounds_value 8 0 2 20 243 (by omega) pRoundsProbe (by decide) (by decide)
        (by intro i _ w _; omega) 2 t r ht hr1 hr2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv 0 1 (by omega) (by omega) (by norm_num)]; decide
  · rw [hv 0 2 (by omega) (by omega) (by norm_num)]; decide
  · rw [hv 0 3 (by omega) (by omega) (by norm_num)]; decide
  · rw [hv 1 1 (by omega) (by omega) (by norm_num)]; decide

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

/-- the probe: `|2g⟩` on the `qz` band with `g = 1`, and `p = pv` on the `qb` band at stride 2. -/
def gProbe (pv : Nat) : BasisFn :=
  fun w => if 101 ≤ w ∧ w ≤ 108 then Nat.testBit 1 (w - 101)
           else (decide (w % 2 = 0 ∧ w < 16) && Nat.testBit pv (w / 2))

theorem gLevel_one_propagates :
    Gate.applyNat (ccxLevel (100 + 1) 2 (0 + 2) (2 * 2) (100 + 2) 2 (8 / 2)) (gProbe 2)
        (100 + 2 + 2 * 0) = true
      ∧ Gate.applyNat (ccxLevel (100 + 1) 2 (0 + 2) (2 * 2) (100 + 2) 2 (8 / 2)) (gProbe 0)
        (100 + 2 + 2 * 0) = false := by
  constructor
  · rw [gLevel_one_value 8 0 2 100 2 1 (by omega) (gProbe 2)
      (by decide) (by decide) (by intro i _ j _; omega) 0 (by norm_num)]
    decide
  · rw [gLevel_one_value 8 0 2 100 0 1 (by omega) (gProbe 0)
      (by decide) (by decide) (by intro i _ j _; omega) 0 (by norm_num)]
    decide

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

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **AFTER `m` G LEVELS, EVERY MULTIPLE OF `2^m` HOLDS ITS WIDTH-`2^m` GENERATE.**

⚠ `hxf` is the P ROUNDS' output, carried in as a hypothesis about `f`: the G levels never touch
`qx`, so what the P tree left there is still there — `gRounds_off` and `hqxz` are what say so. -/
theorem gRounds_value (n qb st qz qx p g : Nat) (hst : 0 < st) (f : BasisFn)
    (hzg : ∀ j, 1 ≤ j → j ≤ n → f (qz + j) = Nat.testBit g (j - 1))
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hxf : ∀ t r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)))
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    ∀ m u, 1 ≤ u → 2 ^ m * u ≤ n →
      Gate.applyNat (ascGate (gLevelGate n qb st qz qx) m) f (qz + 2 ^ m * u)
        = gSpan p g (2 ^ m * u - 2 ^ m) (2 ^ m) := by
  -- ★ the `qx` band survives every G level, so the P tree's output is still readable.
  have hxstill : ∀ M t r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      Gate.applyNat (ascGate (gLevelGate n qb st qz qx) M) f (qx + pBase n t + r)
        = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)) := by
    intro M t r hr1 hr2
    rw [gRounds_off n qb st qz qx f _ M (fun e _ k hk => by
      have hfit : 2 ^ (e + 1) * (k + 1) ≤ n := by
        have h1 : 2 ^ (e + 1) * (k + 1) ≤ 2 ^ (e + 1) * (n / 2 ^ (e + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 ^ (e + 1) * (n / 2 ^ (e + 1)) ≤ n := by
          rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (e + 1))
        omega
      rw [show qx + pBase n t + r = qx + (pBase n t + r) from by ring]
      exact hqxz (pBase n t + r) (pBlock_lt_n n t r hr2) (2 ^ (e + 1) * (k + 1)) hfit)]
    exact hxf t r hr1 hr2
  intro m
  induction m with
  | zero =>
      intro u hu1 hu2
      rw [show Gate.applyNat (ascGate (gLevelGate n qb st qz qx) 0) f = f from rfl,
        show (2 : Nat) ^ 0 = 1 from rfl, Nat.one_mul, hzg u hu1 (by simpa using hu2)]
      exact (gSpan_one p g (u - 1)).symm
  | succ M ih =>
      intro u hu1 hu2
      have hpos : 0 < 2 ^ (M + 1) := Nat.two_pow_pos (M + 1)
      have hle : u ≤ n / 2 ^ (M + 1) :=
        (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm] at hu2; exact hu2)
      rw [applyNat_ascGate_succ]
      cases M with
      | zero =>
          rw [show gLevelGate n qb st qz qx 0
              = ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2) from rfl,
            show Gate.applyNat (ascGate (gLevelGate n qb st qz qx) 0) f = f from rfl,
            show qz + 2 ^ (0 + 1) * u = qz + 2 + 2 * (u - 1) from by norm_num; omega,
            gLevel_one_value n qb st qz p g hst f hzg hbits hqbz (u - 1) (by
              norm_num at hle; omega),
            show u - 1 + 1 = u from by omega]
          norm_num
      | succ T =>
          have hsplit : qz + 2 ^ (T + 1 + 1) * u
              = qz + 2 ^ (T + 2) + 2 ^ (T + 2) * (u - 1) := by
            have h : (2 : Nat) ^ (T + 2) * u = 2 ^ (T + 2) + 2 ^ (T + 2) * (u - 1) := by
              conv_lhs => rw [show u = (u - 1) + 1 from by omega]
              ring
            show qz + 2 ^ (T + 2) * u = _
            omega
          rw [show gLevelGate n qb st qz qx (T + 1)
              = ccxLevel (qz + 2 ^ (T + 1)) (2 ^ (T + 2)) (qx + pBase n T + 1) 2
                  (qz + 2 ^ (T + 2)) (2 ^ (T + 2)) (n / 2 ^ (T + 2)) from rfl,
            hsplit,
            gLevel_up_value n qx qz p g T _
              (fun v hv1 hv2 => ih v hv1 hv2)
              (fun r hr1 hr2 => hxstill (T + 1) T r hr1 hr2)
              (fun r hr v hv => by
                rw [show qx + pBase n T + r = qx + (pBase n T + r) from by ring]
                exact hqxz (pBase n T + r) (pBlock_lt_n n T r hr) (2 ^ (T + 1) * v) hv)
              (u - 1) (show u - 1 < n / 2 ^ (T + 2) from by
                have h2 : u ≤ n / 2 ^ (T + 2) := hle
                omega),
            show u - 1 + 1 = u from by omega]

/-! ### §11b ⚠ ANTI-VACUITY — a carry really travels the WHOLE tree

★ `n = 4`, `qb = 0`, `st = 2`, `qz = 100`, `qx = 20`, `g = 1` (a carry born at position 0), two G
levels.  Wire `qz + 4` then holds the carry OUT of `[0, 4)`, and switching one propagate bit
switches it:

    p = 0b1110   c₁=1, c₂=1, c₃=1, c₄=1   the carry crosses all four positions
    p = 0b1010   c₁=1, c₂=1, c₃=0, c₄=0   it dies at position 2, where p₂ = 0

⚠ This is the FULL round induction, not one level: the answer at `qz + 4` is produced by level 2
reading what level 1 left at `qz + 2`, and by the P tree's block at `qx + 1`. -/

/-- the probe: `|2g⟩` with `g = 1` on `qz`, `p = pv` on `qb` at stride 2, and the P tree's one
    width-2 block already sitting at `qx + 1`. -/
def gRProbe (pv : Nat) : BasisFn := fun w =>
  if 101 ≤ w ∧ w ≤ 104 then Nat.testBit 1 (w - 101)
  else if w = 21 then pSpan pv 2 2
  else (decide (w % 2 = 0 ∧ w < 8) && Nat.testBit pv (w / 2))

theorem gRounds_carries (pv : Nat)
    (hb : ∀ i, i < 4 → gRProbe pv (0 + 2 * i) = Nat.testBit pv i)
    (hz : ∀ j, 1 ≤ j → j ≤ 4 → gRProbe pv (100 + j) = Nat.testBit 1 (j - 1))
    (hx : gRProbe pv (20 + pBase 4 0 + 1) = pSpan pv (2 ^ 1 * 1) (2 ^ 1)) :
    Gate.applyNat (ascGate (gLevelGate 4 0 2 100 20) 2) (gRProbe pv) (100 + 2 ^ 2 * 1)
      = gSpan pv 1 0 4 := by
  have hxf : ∀ t r, 1 ≤ r → r < 4 / 2 ^ (t + 1) →
      gRProbe pv (20 + pBase 4 t + r) = pSpan pv (2 ^ (t + 1) * r) (2 ^ (t + 1)) := by
    intro t r hr1 hr2
    match t with
    | 0 =>
        have hr : r = 1 := by norm_num at hr2; omega
        subst hr; exact hx
    | 1 => norm_num at hr2; omega
    | (u + 2) =>
        exfalso
        have h8 : (2 : Nat) ^ 3 ≤ 2 ^ (u + 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have : (4 : Nat) / 2 ^ (u + 2 + 1) = 0 := Nat.div_eq_of_lt (by norm_num at h8 ⊢; omega)
        omega
  have h := gRounds_value 4 0 2 100 20 pv 1 (by omega) (gRProbe pv) hz hb hxf
    (by intro i _ j _; omega) (by intro w _ j _; omega) 2 1 (by omega) (by norm_num)
  rw [h]
  norm_num

/-- ⚠⚠ **AND THE SAME TREE GIVES DIFFERENT ANSWERS TO THE TWO PROPAGATE WORDS** — unconditionally,
with every hypothesis of the general rule discharged by computation.  A tree that dropped a level,
or read the wrong child block, would agree on both. -/
theorem gRounds_carry_is_decided_by_p :
    Gate.applyNat (ascGate (gLevelGate 4 0 2 100 20) 2) (gRProbe 14) (100 + 2 ^ 2 * 1) = true
      ∧ Gate.applyNat (ascGate (gLevelGate 4 0 2 100 20) 2) (gRProbe 10) (100 + 2 ^ 2 * 1)
          = false := by
  refine ⟨?_, ?_⟩
  · rw [gRounds_carries 14 (by decide) (by decide) (by decide)]; decide
  · rw [gRounds_carries 10 (by decide) (by decide) (by decide)]; decide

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

/-- ★★★★★ **AN ODD MULTIPLE OF `2^e` IS NOT A MULTIPLE OF `2^(t+1)` WHEN `t ≥ e`.**

⚠ Stated at `t + 1` rather than at a general modulus because that is the ONLY form the G levels'
target set takes; a general `2^a ∣ 2^e u → a ≤ e` would be a bigger fact than any caller needs. -/
theorem two_pow_odd_ne (e t u v : Nat) (hu : u % 2 = 1) (het : e ≤ t) :
    2 ^ e * u ≠ 2 ^ (t + 1) * v := by
  intro he
  have hsplit : (2 : Nat) ^ (t + 1) = 2 ^ e * 2 ^ (t + 1 - e) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, Nat.mul_assoc] at he
  have hu' : u = 2 ^ (t + 1 - e) * v :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) he
  have h2 : (2 : Nat) ^ (t + 1 - e) = 2 * 2 ^ (t - e) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2, Nat.mul_assoc] at hu'
  omega

/-- ★★ **LEVELS `E …` DO NOT MOVE A WIRE THEY NEVER TARGET.**  ⚠ Stated as `E + d` rather than as
`E ≤ M` so the induction is on the NUMBER of extra levels, which is what actually recurses. -/
theorem gRounds_stable (n qb st qz qx : Nat) (f : BasisFn) (w E : Nat) :
    ∀ d, (∀ t, E ≤ t → t < E + d → ∀ k, k < n / 2 ^ (t + 1) →
            w ≠ qz + 2 ^ (t + 1) * (k + 1)) →
      Gate.applyNat (ascGate (gLevelGate n qb st qz qx) (E + d)) f w
        = Gate.applyNat (ascGate (gLevelGate n qb st qz qx) E) f w := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ D ih =>
      intro hw
      rw [show E + (D + 1) = (E + D) + 1 from by omega, applyNat_ascGate_succ,
        gLevelGate_off n qb st qz qx (E + D) _ w
          (fun k hk => hw (E + D) (by omega) (by omega) k hk),
        ih (fun t h1 h2 k hk => hw t h1 (by omega) k hk)]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **AFTER *ANY* `M ≥ e` G LEVELS, AN ODD MULTIPLE OF `2^e` HOLDS ITS WIDTH-`2^e`
GENERATE.**  This is the form the C rounds read, and the join between §11 and §13. -/
theorem gRounds_value_odd (n qb st qz qx p g : Nat) (hst : 0 < st) (f : BasisFn)
    (hzg : ∀ j, 1 ≤ j → j ≤ n → f (qz + j) = Nat.testBit g (j - 1))
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hxf : ∀ t r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)))
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    ∀ M e u, u % 2 = 1 → 1 ≤ u → e ≤ M → 2 ^ e * u ≤ n →
      Gate.applyNat (ascGate (gLevelGate n qb st qz qx) M) f (qz + 2 ^ e * u)
        = gSpan p g (2 ^ e * u - 2 ^ e) (2 ^ e) := by
  intro M e u hodd hu1 heM hfit
  obtain ⟨d, hd⟩ : ∃ d, M = e + d := ⟨M - e, by omega⟩
  subst hd
  rw [gRounds_stable n qb st qz qx f _ e d (fun t ht _ k _ he =>
    two_pow_odd_ne e t u (k + 1) hodd ht (by omega))]
  exact gRounds_value n qb st qz qx p g hst f hzg hbits hxf hqbz hqxz e u hu1 hfit

/-- ⚠⚠ **ANTI-VACUITY, AND IT IS THE CASE THE BRIDGE EXISTS FOR.**  At `e = 1`, `u = 3` the wire
`qz + 6` has valuation exactly `1`.  §11 alone says nothing about it after two levels; §14 says it
holds the WIDTH-2 generate `g[4,6)` — and at `p = 0b111000`, `g = 0b000100` that is `false` while
the width-4 generate `g[2,6)` is `true`.

⚠ THE FIRST VALUES I TRIED (`p = 14`, `g = 1`) MADE THE TWO SPANS AGREE, so the witness would have
passed while distinguishing nothing.  A carry has to be BORN inside `[2,4)` and PROPAGATE out for
the widths to disagree, which is what these values do. -/
theorem gRounds_value_odd_is_the_narrow_one :
    (2 : Nat) ^ 1 * 3 - 2 ^ 1 = 4
      ∧ gSpan 56 4 (2 ^ 1 * 3 - 2 ^ 1) (2 ^ 1) = false
      ∧ gSpan 56 4 (2 ^ 1 * 3 - 2 ^ 2) (2 ^ 2) = true := by
  refine ⟨by norm_num, by decide, by decide⟩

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

/-- ★★ a wire of valuation EXACTLY `s` is untouched by every level STRICTLY ABOVE `s`. -/
theorem cRun_off_odd (n qb st qz qx : Nat) (f : BasisFn) (s u d : Nat) (hodd : u % 2 = 1) :
    Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + (s + 1))) Gate.I d) f
        (qz + 2 ^ s * u) = f (qz + 2 ^ s * u) :=
  cRun_off n qb st qz qx f _ d (s + 1) (fun e h1 _ r _ _ he =>
    two_pow_odd_ne s (e - 1) u (2 * r + 1) hodd (by omega)
      (by rw [show e - 1 + 1 = e from by omega]; omega))

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **AFTER THE C LEVELS `s+d−1 … s`, EVERY MULTIPLE OF `2^s` HOLDS `cPG`** — the third of
the four measured invariants.

⚠ `hlg` (`n < 2·2^lg`) is the artifact's own `requires`, and it is what makes the BASE case true:
at `s = lg` the only multiple of `2^lg` in `(0, n]` is `2^lg` itself, which the G rounds already
left finished. -/
theorem cRounds_value (n qb st qz qx p g lg : Nat) (hst : 0 < st) (f : BasisFn)
    (hlg : n < 2 * 2 ^ lg)
    (hzA : ∀ e u, u % 2 = 1 → 1 ≤ u → 2 ^ e * u ≤ n →
      f (qz + 2 ^ e * u) = gSpan p g (2 ^ e * u - 2 ^ e) (2 ^ e))
    (hxf : ∀ t r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)))
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    ∀ d s, s + d = lg → ∀ u, 1 ≤ u → 2 ^ s * u ≤ n →
      Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + s)) Gate.I d) f
          (qz + 2 ^ s * u)
        = gSpan p g 0 (2 ^ s * u) := by
  intro d
  induction d with
  | zero =>
      intro s hs u hu1 hfit
      have hu : u = 1 := by
        by_contra hne
        have h2 : (2 : Nat) ^ s * 2 ≤ 2 ^ s * u := Nat.mul_le_mul_left _ (by omega)
        have : (2 : Nat) ^ s * 2 = 2 * 2 ^ lg := by rw [show s = lg from by omega]; ring
        omega
      subst hu
      show f _ = _
      rw [hzA s 1 (by norm_num) (by omega) hfit, Nat.mul_one, Nat.sub_self]
  | succ D ih =>
      intro s hs u hu1 hfit
      rw [applyNat_cRun_succ n qb st qz qx f s D]
      have hIH : ∀ v, 1 ≤ v → 2 ^ (s + 1) * v ≤ n →
          Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + (s + 1))) Gate.I D) f
              (qz + 2 ^ (s + 1) * v)
            = gSpan p g 0 (2 ^ (s + 1) * v) := ih (s + 1) (by omega)
      rcases Nat.even_or_odd u with he | ho
      · -- ⭐ CASE 1: `u` EVEN — a multiple of `2^(s+1)`, which level `s` never targets.
        obtain ⟨v, hv⟩ := he
        have hv' : u = 2 * v := by omega
        have hvpos : 1 ≤ v := by omega
        have heq : (2 : Nat) ^ s * u = 2 ^ (s + 1) * v := by rw [hv', pow_succ]; ring
        rw [heq, cLevelGate_off n qb st qz qx s _ _ (fun r hr _ he2 => by
          have hc : (2 : Nat) ^ s * (2 * v) = 2 ^ s * (2 * r + 1) := by
            have : (2 : Nat) ^ (s + 1) * v = 2 ^ s * (2 * v) := by rw [pow_succ]; ring
            omega
          have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) hc
          omega), hIH v hvpos (by omega)]
      · have hoddm : u % 2 = 1 := Nat.odd_iff.mp ho
        rcases Nat.lt_or_ge u 3 with hlt | hge
        · -- ⭐ CASE 2: `u = 1` — the leftmost wire, never targeted, already `cPG`.
          have hu : u = 1 := by omega
          subst hu
          rw [cLevelGate_off n qb st qz qx s _ _ (fun r hr _ he2 => by
            have hc : (2 : Nat) ^ s * 1 = 2 ^ s * (2 * r + 1) := by omega
            have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) hc
            omega),
            cRun_off_odd n qb st qz qx f s 1 D (by norm_num),
            hzA s 1 (by norm_num) (by omega) hfit, Nat.mul_one, Nat.sub_self]
        · -- ⭐ CASE 3: `u = 2(1+q)+1` — level `s`'s own cell `q`, i.e. §13.
          obtain ⟨q, hq⟩ : ∃ q, u = 2 * (1 + q) + 1 := ⟨(u - 3) / 2, by omega⟩
          subst hq
          -- ★ the three reads, transported through the levels already run
          have hzOdd : ∀ w, 1 ≤ w → 2 ^ s * (2 * w + 1) ≤ n →
              Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + (s + 1)))
                  Gate.I D) f (qz + 2 ^ s * (2 * w + 1))
                = gSpan p g (2 ^ s * (2 * w + 1) - 2 ^ s) (2 ^ s) := by
            intro w _ hw
            rw [cRun_off_odd n qb st qz qx f s (2 * w + 1) D (by omega)]
            exact hzA s (2 * w + 1) (by omega) (by omega) hw
          have hqbT : ∀ i, i < n →
              Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + (s + 1)))
                  Gate.I D) f (qb + st * i) = Nat.testBit p i := by
            intro i hi
            rw [cRun_off n qb st qz qx f _ D (s + 1)
              (fun e _ _ w _ hw => hqbz i hi (2 ^ e * (2 * w + 1)) hw)]
            exact hbits i hi
          have hqxT : ∀ e w, 1 ≤ w → w < n / 2 ^ (e + 1) →
              Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + (s + 1)))
                  Gate.I D) f (qx + pBase n e + w)
                = pSpan p (2 ^ (e + 1) * w) (2 ^ (e + 1)) := by
            intro e w hw1 hw2
            rw [cRun_off n qb st qz qx f _ D (s + 1) (fun a _ _ b _ hb => by
              rw [show qx + pBase n e + w = qx + (pBase n e + w) from by ring]
              exact hqxz (pBase n e + w) (pBlock_lt_n n e w hw2) (2 ^ a * (2 * b + 1)) hb)]
            exact hxf e w hw1 hw2
          cases s with
          | zero =>
              rw [show qz + 2 ^ 0 * (2 * (1 + q) + 1) = qz + 3 + 2 * q from by norm_num; ring,
                show cLevelGate n qb st qz qx 0
                  = ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2
                      ((n + 1) / 2 - 1) from rfl,
                cLevel_zero_value n qb st qz p g hst _
                  (fun w hw1 hw2 => by
                    have h := hzOdd w hw1 (by simpa using hw2); simpa using h)
                  (fun w hw1 hw2 => by
                    have h := hIH w hw1 (by simpa using hw2); simpa using h)
                  hqbT hqbz q (by
                    have h : 2 * (1 + q) + 1 ≤ n := by simpa using hfit
                    omega)]
          | succ t =>
              have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
              have hcellk : q < (n / 2 ^ (t + 1) + 1) / 2 - 1 := by
                have h1 : 2 * (1 + q) + 1 ≤ n / 2 ^ (t + 1) :=
                  (Nat.le_div_iff_mul_le (Nat.two_pow_pos (t + 1))).mpr (by
                    rw [Nat.mul_comm] at hfit; exact hfit)
                generalize hA : n / 2 ^ (t + 1) = A at h1 ⊢
                omega
              rw [show qz + 2 ^ (t + 1) * (2 * (1 + q) + 1)
                  = qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * q from by rw [hpow]; ring,
                show cLevelGate n qb st qz qx (t + 1)
                  = ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
                      (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2))
                      ((n / 2 ^ (t + 1) + 1) / 2 - 1) from rfl,
                cLevel_up_value n qx qz p g t _
                  (fun w hw1 hw2 => by
                    rw [hzOdd w hw1 hw2]
                    congr 1
                    rw [hpow]
                    have : (2 : Nat) ^ (t + 1) * (2 * w + 1)
                        = 2 ^ (t + 1) * 2 * w + 2 ^ (t + 1) := by ring
                    omega)
                  (fun w hw1 hw2 => hIH w hw1 hw2)
                  (fun w hw1 hw2 => hqxT t w hw1 hw2)
                  (fun w hw j hj => by
                    rw [show qx + pBase n t + w = qx + (pBase n t + w) from by ring]
                    exact hqxz (pBase n t + w) (pBlock_lt_n n t w hw) j hj)
                  q hcellk]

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

/-- ★ the `if s ≠ 0` cell contributes nothing, so the inverse IS the P-rounds family reversed. -/
theorem applyNat_pInv_eq (n qb st qx lg : Nat) (f : BasisFn) :
    Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I (lg + 1)) f
      = Gate.applyNat (downGate (pLevelGate n qb st qx) Gate.I lg) f := by
  have hfam : (fun k => pInvLevelGate n qb st qx (k + 1)) = pLevelGate n qb st qx := by
    funext k; rfl
  rw [downGate_succ_outer (pInvLevelGate n qb st qx) lg Gate.I, hfam]
  rfl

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

/-- ★★★★★★ **THE ANCILLA COMES BACK TO WHATEVER IT WAS** — the fourth measured invariant, and the
one that needs no arithmetic at all: compute, then uncompute. -/
theorem pInv_restores (n qb st qx lg : Nat) (hst : 0 < st)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) (f : BasisFn) :
    Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I (lg + 1))
        (Gate.applyNat (ascGate (pLevelGate n qb st qx) lg) f) = f := by
  rw [applyNat_pInv_eq n qb st qx lg]
  exact downGate_ascGate_cancel (pLevelGate n qb st qx)
    (fun k h => pLevelGate_involutive n qb st qx hst hqbx k h) lg f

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

/-- the two bands the P tree reads and writes — and NOTHING else is asserted about the states. -/
def pFrame (n qb st qx : Nat) (f g : BasisFn) : Prop :=
  (∀ i, i < n → f (qb + st * i) = g (qb + st * i)) ∧ (∀ w, w < n → f (qx + w) = g (qx + w))

theorem pLevelGate_frame (n qb st qx : Nat) (hst : 0 < st)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (k : Nat) (f g : BasisFn) (h : pFrame n qb st qx f g) :
    pFrame n qb st qx (Gate.applyNat (pLevelGate n qb st qx k) f)
      (Gate.applyNat (pLevelGate n qb st qx k) g) := by
  obtain ⟨hb, hx⟩ := h
  cases k with
  | zero =>
      have hmul : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      rw [show pLevelGate n qb st qx 0
          = ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
              (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1) from rfl, pBase_zero,
        show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
      have hct : ∀ i, i < n / 2 - 1 → ∀ j, j < n / 2 - 1 →
          qb + 2 * st + 2 * st * i ≠ qx + 0 + 1 + 1 * j := by
        intro i hi j hj
        rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
          show qx + 0 + 1 + 1 * j = qx + (1 + j) from by ring]
        exact hqbx (2 * (1 + i)) (by omega) (1 + j) (by omega)
      have hdt : ∀ i, i < n / 2 - 1 → ∀ j, j < n / 2 - 1 →
          qb + 3 * st + 2 * st * i ≠ qx + 0 + 1 + 1 * j := by
        intro i hi j hj
        rw [show qb + 3 * st + 2 * st * i = qb + st * (2 * (1 + i) + 1) from by ring,
          show qx + 0 + 1 + 1 * j = qx + (1 + j) from by ring]
        exact hqbx (2 * (1 + i) + 1) (by omega) (1 + j) (by omega)
      have hc : ∀ i, i < n / 2 - 1 → f (qb + 2 * st + 2 * st * i)
          = g (qb + 2 * st + 2 * st * i) := by
        intro i hi
        rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring]
        exact hb (2 * (1 + i)) (by omega)
      have hd : ∀ i, i < n / 2 - 1 → f (qb + 3 * st + 2 * st * i)
          = g (qb + 3 * st + 2 * st * i) := by
        intro i hi
        rw [show qb + 3 * st + 2 * st * i = qb + st * (2 * (1 + i) + 1) from by ring]
        exact hb (2 * (1 + i) + 1) (by omega)
      exact ⟨fun i hi => ccxLevel_frame _ _ _ _ _ _ (by omega) _ hct hdt f g hc hd _ (hb i hi),
             fun w hw => ccxLevel_frame _ _ _ _ _ _ (by omega) _ hct hdt f g hc hd _ (hx w hw)⟩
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
      have hct : ∀ i, i < n / 2 ^ (t + 2) - 1 → ∀ j, j < n / 2 ^ (t + 2) - 1 →
          qx + pBase n t + 2 + 2 * i ≠ qx + pBase n (t + 1) + 1 + 1 * j := by
        intro i hi j _
        have h1 : pBase n t + (2 * (1 + i)) < pBase n (t + 1) + 1 :=
          pBlock_lt n t (t + 1) (2 * (1 + i)) (by omega) (by have := hcell i hi; omega)
        omega
      have hdt : ∀ i, i < n / 2 ^ (t + 2) - 1 → ∀ j, j < n / 2 ^ (t + 2) - 1 →
          qx + pBase n t + 3 + 2 * i ≠ qx + pBase n (t + 1) + 1 + 1 * j := by
        intro i hi j _
        have h1 : pBase n t + (2 * (1 + i) + 1) < pBase n (t + 1) + 1 :=
          pBlock_lt n t (t + 1) (2 * (1 + i) + 1) (by omega) (hcell i hi)
        omega
      have hc : ∀ i, i < n / 2 ^ (t + 2) - 1 → f (qx + pBase n t + 2 + 2 * i)
          = g (qx + pBase n t + 2 + 2 * i) := by
        intro i hi
        rw [show qx + pBase n t + 2 + 2 * i = qx + (pBase n t + 2 * (1 + i)) from by ring]
        exact hx _ (pBlock_lt_n n t (2 * (1 + i)) (by have := hcell i hi; omega))
      have hd : ∀ i, i < n / 2 ^ (t + 2) - 1 → f (qx + pBase n t + 3 + 2 * i)
          = g (qx + pBase n t + 3 + 2 * i) := by
        intro i hi
        rw [show qx + pBase n t + 3 + 2 * i = qx + (pBase n t + (2 * (1 + i) + 1)) from by ring]
        exact hx _ (pBlock_lt_n n t (2 * (1 + i) + 1) (hcell i hi))
      exact ⟨fun i hi => ccxLevel_frame _ _ _ _ _ _ (by omega) _ hct hdt f g hc hd _ (hb i hi),
             fun w hw => ccxLevel_frame _ _ _ _ _ _ (by omega) _ hct hdt f g hc hd _ (hx w hw)⟩

/-- ★★★★★ **THE WHOLE P-INVERSE TREE CARRIES THE FRAME.** -/
theorem pInvTree_frame (n qb st qx : Nat) (hst : 0 < st)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) (lg : Nat) (f g : BasisFn)
    (h : pFrame n qb st qx f g) :
    pFrame n qb st qx
      (Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I lg) f)
      (Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I lg) g) :=
  downGate_frame (P := pFrame n qb st qx) (pInvLevelGate n qb st qx)
    (fun k a b hab => by
      cases k with
      | zero => exact hab
      | succ j => exact pLevelGate_frame n qb st qx hst hqbx j a b hab)
    lg Gate.I (fun _ _ hab => hab) f g h

/-- ★★★★★★ **THE ANCILLA COMES BACK, ACROSS THE ROUNDS IN BETWEEN.**  This is §17 with the frame
applied: the uncompute's input need only AGREE with the forward pass's output on `qb ∪ qx`. -/
theorem pInv_restores_framed (n qb st qx lg : Nat) (hst : 0 < st)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) (f h : BasisFn)
    (hagree : pFrame n qb st qx h (Gate.applyNat (ascGate (pLevelGate n qb st qx) lg) f)) :
    ∀ w, w < n →
      Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I (lg + 1)) h (qx + w)
        = f (qx + w) := by
  intro w hw
  have hfr := pInvTree_frame n qb st qx hst hqbx (lg + 1) h
    (Gate.applyNat (ascGate (pLevelGate n qb st qx) lg) f) hagree
  rw [hfr.2 w hw, pInv_restores n qb st qx lg hst hqbx f]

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

/-- ★ above `lg` the ancilla blocks are EMPTY, which is what lets §7's bounded conclusion serve as
§11's unbounded hypothesis.  ⚠ `n < 2·2^lg` is doing the work: it forces `n / 2^lg = 1`. -/
theorem pBlock_empty_high (n lg t : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (ht : lg ≤ t + 1) : n / 2 ^ (t + 1) ≤ 1 := by
  have h1 : (2 : Nat) ^ lg ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) ht
  have h2 : n / 2 ^ (t + 1) ≤ n / 2 ^ lg :=
    Nat.div_le_div_left h1 (Nat.two_pow_pos lg)
  have h3 : n / 2 ^ lg < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lg)]
    omega
  omega

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **WHAT `qclaCarry` DOES TO A BASIS STATE** — the three bands, after all four stages. -/
theorem carryGate_action (n lg qb st qz qx p g : Nat)
    (hst : 0 < st) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (f0 : BasisFn)
    (hb0 : ∀ i, i < n → f0 (qb + st * i) = Nat.testBit p i)
    (hz0 : ∀ j, 1 ≤ j → j ≤ n → f0 (qz + j) = Nat.testBit g (j - 1))
    (hx0 : ∀ w, w < n → f0 (qx + w) = false)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    (∀ i, i < n →
        Gate.applyNat (carryGate n lg qb st qz qx) f0 (qb + st * i) = Nat.testBit p i)
      ∧ (∀ j, 1 ≤ j → j ≤ n →
        Gate.applyNat (carryGate n lg qb st qz qx) f0 (qz + j) = cPG p g j)
      ∧ (∀ w, w < n →
        Gate.applyNat (carryGate n lg qb st qz qx) f0 (qx + w) = false) := by
  -- ★ the ancilla-block fit, used by every `_off` below
  have hblkfit : ∀ t k, k < n / 2 ^ (t + 1) - 1 → pBase n t + 1 + k < n := by
    intro t k hk
    have := pBlock_lt_n n t (1 + k) (by omega)
    omega
  set f1 : BasisFn := Gate.applyNat (ascGate (pLevelGate n qb st qx) (lg - 1)) f0 with hf1
  set f2 : BasisFn := Gate.applyNat (ascGate (gLevelGate n qb st qz qx) lg) f1 with hf2
  set f3 : BasisFn := Gate.applyNat (downGate (cLevelGate n qb st qz qx) Gate.I lg) f2 with hf3
  -- ═══ STAGE 1: the P rounds ═══
  have h1b : ∀ i, i < n → f1 (qb + st * i) = Nat.testBit p i := by
    intro i hi
    rw [hf1, pRounds_off n qb st qx f0 _ (lg - 1) (fun t _ k hk => by
      rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
      exact hqbx i hi (pBase n t + 1 + k) (hblkfit t k hk))]
    exact hb0 i hi
  have h1z : ∀ j, j ≤ n → f1 (qz + j) = f0 (qz + j) := by
    intro j hj
    rw [hf1, pRounds_off n qb st qx f0 _ (lg - 1) (fun t _ k hk => by
      rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
      exact (hqxz (pBase n t + 1 + k) (hblkfit t k hk) j hj).symm)]
  have h1x : ∀ t r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f1 (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)) := by
    intro t r hr1 hr2
    have htlt : t < lg - 1 := by
      by_contra hc
      have := pBlock_empty_high n lg t hlo hhi (by omega)
      omega
    exact pRounds_value n qb st qx p hst f0 hb0 hx0 hqbx (lg - 1) t r htlt hr1 hr2
  -- ═══ STAGE 2: the G rounds ═══
  have h2b : ∀ i, i < n → f2 (qb + st * i) = Nat.testBit p i := by
    intro i hi
    rw [hf2, gRounds_off n qb st qz qx f1 _ lg (fun e _ k hk => by
      have hfit : 2 ^ (e + 1) * (k + 1) ≤ n := by
        have h1 : 2 ^ (e + 1) * (k + 1) ≤ 2 ^ (e + 1) * (n / 2 ^ (e + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 ^ (e + 1) * (n / 2 ^ (e + 1)) ≤ n := by
          rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (e + 1))
        omega
      exact hqbz i hi (2 ^ (e + 1) * (k + 1)) hfit)]
    exact h1b i hi
  have h2x : ∀ w, w < n → f2 (qx + w) = f1 (qx + w) := by
    intro w hw
    rw [hf2, gRounds_off n qb st qz qx f1 _ lg (fun e _ k hk => by
      have hfit : 2 ^ (e + 1) * (k + 1) ≤ n := by
        have h1 : 2 ^ (e + 1) * (k + 1) ≤ 2 ^ (e + 1) * (n / 2 ^ (e + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 ^ (e + 1) * (n / 2 ^ (e + 1)) ≤ n := by
          rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (e + 1))
        omega
      exact hqxz w hw (2 ^ (e + 1) * (k + 1)) hfit)]
  have h2A : ∀ e u, u % 2 = 1 → 1 ≤ u → 2 ^ e * u ≤ n →
      f2 (qz + 2 ^ e * u) = gSpan p g (2 ^ e * u - 2 ^ e) (2 ^ e) := by
    intro e u hodd hu1 hfit
    have hele : e ≤ lg := by
      by_contra hc
      have h1 : (2 : Nat) ^ (lg + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (2 : Nat) ^ e * 1 ≤ 2 ^ e * u := Nat.mul_le_mul_left _ hu1
      have h3 : (2 : Nat) ^ (lg + 1) = 2 * 2 ^ lg := by ring
      omega
    rw [hf2]
    exact gRounds_value_odd n qb st qz qx p g hst f1
      (fun j hj1 hj2 => by rw [h1z j hj2]; exact hz0 j hj1 hj2) h1b h1x hqbz hqxz
      lg e u hodd hu1 hele hfit
  -- ═══ STAGE 3: the C rounds ═══
  -- ⚠ `cRun_off` speaks of the SHIFTED family; at `s = 0` that is not syntactically the bare one.
  have hfam0 : (fun k => cLevelGate n qb st qz qx (k + 0)) = cLevelGate n qb st qz qx := by
    funext k; rw [Nat.add_zero]
  have h3b : ∀ i, i < n → f3 (qb + st * i) = Nat.testBit p i := by
    intro i hi
    rw [hf3, ← hfam0, cRun_off n qb st qz qx f2 _ lg 0 (fun e _ _ r _ hr => hqbz i hi _ hr)]
    exact h2b i hi
  have h3x : ∀ w, w < n → f3 (qx + w) = f2 (qx + w) := by
    intro w hw
    rw [hf3, ← hfam0, cRun_off n qb st qz qx f2 _ lg 0 (fun e _ _ r _ hr => hqxz w hw _ hr)]
  have h3z : ∀ j, 1 ≤ j → j ≤ n → f3 (qz + j) = cPG p g j := by
    intro j hj1 hj2
    have h := cRounds_value n qb st qz qx p g lg hst f2 hhi h2A
      (fun t r hr1 hr2 => by
        rw [show qx + pBase n t + r = qx + (pBase n t + r) from by ring,
          h2x _ (pBlock_lt_n n t r hr2),
          show qx + (pBase n t + r) = qx + pBase n t + r from by ring]
        exact h1x t r hr1 hr2)
      h2b hqbz hqxz lg 0 (by omega) j hj1 (by simpa using hj2)
    simpa using h
  -- ═══ STAGE 4: the P inverse ═══
  refine ⟨fun i hi => ?_, fun j hj1 hj2 => ?_, fun w hw => ?_⟩
  · rw [applyNat_carryGate, ← hf1, ← hf2, ← hf3,
      pInvTree_off n qb st qx lg _ (fun t k hk => by
        rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
        exact hqbx i hi (pBase n t + 1 + k) (hblkfit t k hk)) f3]
    exact h3b i hi
  · rw [applyNat_carryGate, ← hf1, ← hf2, ← hf3,
      pInvTree_off n qb st qx lg _ (fun t k hk => by
        rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
        exact (hqxz (pBase n t + 1 + k) (hblkfit t k hk) j hj2).symm) f3]
    exact h3z j hj1 hj2
  · -- ⭐ the ancilla: §19, with the frame supplied by "G and C wrote only `qz`"
    rcases Nat.eq_zero_or_pos lg with hlg0 | hlgp
    · -- at `lg = 0` both P trees are empty and the ancilla was never touched
      subst hlg0
      rw [applyNat_carryGate, ← hf1, ← hf2, ← hf3,
        show Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I 0) f3 = f3 from rfl,
        h3x w hw, h2x w hw, hf1,
        show Gate.applyNat (ascGate (pLevelGate n qb st qx) (0 - 1)) f0 = f0 from rfl]
      exact hx0 w hw
    · have hfr : pFrame n qb st qx f3 f1 := by
        refine ⟨fun i hi => ?_, fun v hv => ?_⟩
        · rw [h3b i hi, h1b i hi]
        · rw [h3x v hv, h2x v hv]
      rw [applyNat_carryGate, ← hf1, ← hf2, ← hf3, show lg = lg - 1 + 1 from by omega]
      exact (pInv_restores_framed n qb st qx (lg - 1) hst hqbx f0 f3 (hf1 ▸ hfr) w hw).trans
        (hx0 w hw)

/-! ### §20b ⚠ ANTI-VACUITY — the WHOLE tree, end to end

★ `n = 4`, `lg = 2`, `qb = 0`, `st = 2`, `qz = 100`, `qx = 20`, `g = 1` (a carry born at position
0), and the propagate word switched between `p = 0b1110` and `p = 0b1010`.  All four stages run.

    p = 0b1110   c₄ = 1   the carry crosses all four positions
    p = 0b1010   c₄ = 0   it dies at position 2, where p₂ = 0

⚠ AND THE ANCILLA COMES BACK in both cases — which is the claim §17/§19 exist for, checked here on
a run that actually used it. -/

/-- the probe: `|2g⟩` on `qz`, `p` on `qb` at stride 2, `|0⟩` on `qx`. -/
def ccProbe (pv gv : Nat) : BasisFn := fun w =>
  if 101 ≤ w ∧ w ≤ 104 then Nat.testBit gv (w - 101)
  else if 20 ≤ w ∧ w ≤ 23 then false
  else (decide (w % 2 = 0 ∧ w < 8) && Nat.testBit pv (w / 2))

theorem carryGate_action_end_to_end :
    Gate.applyNat (carryGate 4 2 0 2 100 20) (ccProbe 14 1) (100 + 4) = true
      ∧ Gate.applyNat (carryGate 4 2 0 2 100 20) (ccProbe 10 1) (100 + 4) = false
      ∧ Gate.applyNat (carryGate 4 2 0 2 100 20) (ccProbe 14 1) (20 + 0) = false
      ∧ Gate.applyNat (carryGate 4 2 0 2 100 20) (ccProbe 14 1) (0 + 2 * 1)
          = Nat.testBit 14 1 := by
  have act14 := carryGate_action 4 2 0 2 100 20 14 1 (by omega) (by norm_num) (by norm_num)
    (ccProbe 14 1) (by decide) (by decide) (by decide)
    (by intro i _ j _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
  have act10 := carryGate_action 4 2 0 2 100 20 10 1 (by omega) (by norm_num) (by norm_num)
    (ccProbe 10 1) (by decide) (by decide) (by decide)
    (by intro i _ j _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [act14.2.1 4 (by omega) (by omega)]; decide
  · rw [act10.2.1 4 (by omega) (by omega)]; decide
  · exact act14.2.2 0 (by omega)
  · exact act14.1 1 (by omega)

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

/-- what `basisOf` makes of `qcPre` / `qcPost` — the two differ only in the `qz` band's VALUE. -/
def qcEnc (n qb st qz qx pv zv : Nat) : BasisFn :=
  (strideWires qx 1 n).foldl (fun h w => setAt h w false)
    (writeBits (strideWires qz 1 (n + 1)) zv
      (writeBits (strideWires qb st n) pv (fun _ => false)))

theorem qcEnc_qx (n qb st qz qx pv zv v : Nat) (hv : v < n) :
    qcEnc n qb st qz qx pv zv (qx + v) = false := by
  refine foldl_setAtBit_mem false _ _ _ ?_
  simp only [strideWires, List.mem_map, List.mem_range]
  exact ⟨v, hv, by omega⟩

theorem qcEnc_qz (n qb st qz qx pv zv j : Nat) (hj : j ≤ n)
    (hqxz : ∀ w, w < n → ∀ i, i ≤ n → qx + w ≠ qz + i) :
    qcEnc n qb st qz qx pv zv (qz + j) = Nat.testBit zv j := by
  rw [qcEnc, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨v, hv, he⟩ := hmem
      exact hqxz v hv j hj (by omega)),
    show qz + j = qz + 1 * j from by ring,
    writeBits_stride_at qz 1 zv (by omega) (n + 1) _ j (by omega)]

theorem qcEnc_qb (n qb st qz qx pv zv i : Nat) (hst : 0 < st) (hi : i < n)
    (hqbz : ∀ a, a < n → ∀ b, b ≤ n → qb + st * a ≠ qz + b)
    (hqbx : ∀ a, a < n → ∀ w, w < n → qb + st * a ≠ qx + w) :
    qcEnc n qb st qz qx pv zv (qb + st * i) = Nat.testBit pv i := by
  rw [qcEnc, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨v, hv, he⟩ := hmem
      exact hqbx i hi v hv (by omega)),
    writeBits_stride_off qz 1 zv (n + 1) _ (qb + st * i)
      (fun b hb he => hqbz i hi b (by omega) (by omega)),
    writeBits_stride_at qb st pv hst n _ i hi]

/-- ★ off all three bands the encoding is `false`, whatever the values are — which is why the two
    encodings agree there. -/
theorem qcEnc_off (n qb st qz qx pv zv w : Nat)
    (hb : ∀ i, i < n → w ≠ qb + st * i)
    (hz : ∀ j, j ≤ n → w ≠ qz + j)
    (hx : ∀ v, v < n → w ≠ qx + v) :
    qcEnc n qb st qz qx pv zv w = false := by
  rw [qcEnc, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨v, hv, he⟩ := hmem
      exact hx v hv (by omega)),
    writeBits_stride_off qz 1 zv (n + 1) _ w (fun j hj he => hz j (by omega) (by omega)),
    writeBits_stride_off qb st pv n _ w (fun i hi he => hb i hi he)]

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

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE CIRCUIT TAKES ONE ENCODING TO THE OTHER** — at EVERY wire, which is what
`specTriple` asks and what §20's three band facts do not yet say.

⚠ FOUR CASES, AND TWO OF THEM ARE ONLY THERE BECAUSE `BasisFn` IS TOTAL: the carry-in wire
`qz + 0`, which lies in the band but is written by nothing, and a wire in no band at all. -/
theorem carryGate_enc (n lg qb st qz qx pv gv : Nat)
    (hst : 0 < st) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.applyNat (carryGate n lg qb st qz qx) (qcEnc n qb st qz qx pv (2 * gv))
      = qcEnc n qb st qz qx pv (bitWord (cPG pv gv) (n + 1)) := by
  have hz2g : ∀ j, 1 ≤ j → Nat.testBit (2 * gv) j = Nat.testBit gv (j - 1) := by
    intro j hj1
    rw [show 2 * gv = gv * 2 ^ 1 from by ring, Nat.testBit_mul_two_pow]
    simp [hj1]
  have hact := carryGate_action n lg qb st qz qx pv gv hst hlo hhi
    (qcEnc n qb st qz qx pv (2 * gv))
    (fun i hi => qcEnc_qb n qb st qz qx pv (2 * gv) i hst hi hqbz hqbx)
    (fun j hj1 hj2 => by
      rw [qcEnc_qz n qb st qz qx pv (2 * gv) j hj2 hqxz]; exact hz2g j hj1)
    (fun v hv => qcEnc_qx n qb st qz qx pv (2 * gv) v hv)
    hqbz hqbx hqxz
  -- ★ the two `qz`-target families are positive and fit, which is all `carryGate_off` needs of
  --   a wire that is not one of them.
  have hGpos : ∀ e k, 0 < 2 ^ (e + 1) * (k + 1) := by
    intro e k; positivity
  have hCpos : ∀ e r, 0 < 2 ^ e * (2 * r + 1) := by
    intro e r; positivity
  funext w
  by_cases hxc : ∃ v, v < n ∧ w = qx + v
  · obtain ⟨v, hv, rfl⟩ := hxc
    rw [hact.2.2 v hv, qcEnc_qx n qb st qz qx pv _ v hv]
  by_cases hzc : ∃ j, j ≤ n ∧ w = qz + j
  · obtain ⟨j, hj, rfl⟩ := hzc
    rw [qcEnc_qz n qb st qz qx pv _ j hj hqxz,
      testBit_bitWord (cPG pv gv) (n + 1) j (by omega)]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · -- ⚠ `qz + 0` is the carry-IN: in the band, written by nothing, and `cPG _ _ 0` is `false`.
      subst hj0
      rw [carryGate_off n lg qb st qz qx _ _
          (fun t k hk => by
            rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
            exact (hqxz (pBase n t + 1 + k)
              (by have := pBlock_lt_n n t (1 + k) (by omega); omega) 0 (by omega)).symm)
          (fun e k _ => by have := hGpos e k; omega)
          (fun e r _ _ => by have := hCpos e r; omega),
        qcEnc_qz n qb st qz qx pv (2 * gv) 0 (by omega) hqxz, cPG_zero]
      simp
    · rw [hact.2.1 j hj0 hj]
  by_cases hbc : ∃ i, i < n ∧ w = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := hbc
    rw [hact.1 i hi, qcEnc_qb n qb st qz qx pv _ i hst hi hqbz hqbx]
  · -- ★ no band at all: both sides `false`, and the circuit never touches the wire
    simp only [not_exists, not_and] at hxc hzc hbc
    rw [carryGate_off n lg qb st qz qx _ w
        (fun t k hk => by
          rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
          exact hxc (pBase n t + 1 + k)
            (by have := pBlock_lt_n n t (1 + k) (by omega); omega))
        (fun e k hk => hzc _ (qz_target_fits n e k hk))
        (fun e r _ hfit => hzc _ hfit),
      qcEnc_off n qb st qz qx pv (2 * gv) w hbc hzc hxc,
      qcEnc_off n qb st qz qx pv _ w hbc hzc hxc]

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

theorem carryGate_wellTyped (dim n lg qb st qz qx : Nat) (hst : 0 < st) (h0n : 0 < n)
    (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim) (hxd : qx + n ≤ dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (carryGate n lg qb st qz qx) := by
  have h0d : 0 < dim := by omega
  have hbf : ∀ i, i < n → qb + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have hzf : ∀ j, j ≤ n → qz + j < dim := by intro j hj; omega
  have hxf : ∀ w, w < n → qx + w < dim := by intro w hw; omega
  exact ⟨ascGate_wellTyped _ h0d _
      (fun m _ => pLevelGate_wellTyped dim n qb st qx m hst h0d hbf hxf hqbx),
    ascGate_wellTyped _ h0d _
      (fun m _ => gLevelGate_wellTyped dim n qb st qz qx m hst h0d hbf hzf hxf hqbz hqxz),
    downGate_wellTyped _ _ Gate.I h0d
      (fun m _ => cLevelGate_wellTyped dim n qb st qz qx m hst h0d hbf hzf hxf hqbz hqxz),
    downGate_wellTyped _ _ Gate.I h0d (fun m _ => by
      cases m with
      | zero => exact h0d
      | succ j => exact pLevelGate_wellTyped dim n qb st qx j hst h0d hbf hxf hqbx)⟩

/-! ## §23 THE ROW

★ `specTriple_of_basis_relabel` is the right arm: BOTH `assumes` and `ensures` are basis writers,
so neither the `.smul` phase driver nor the Σ driver applies.  It asks for two things — that the
channel RELABELS, and that the relabelled assignment matches the `ensures` cells — and §20/§21/§22
have both. -/

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaCarry` MEETS ITS SPEC.**

⚠ `hlo`/`hhi` (`2^lg ≤ n < 2·2^lg`) and the three band separations are the block's OWN `requires`.
⚠⚠ ITS `∀ i < n-1 . bit(p,i+1)*bit(g,i+1) = 0` CLAUSE IS **NOT** ASSUMED — the header records why:
`cFromPG` is the `⊕` recurrence, which agrees with the `CCX` on every input, so the row proved here
is STRONGER than the block asks. -/
theorem qclaCarry_correct (F : Nat) (c : Ctx) (dim n lg qb st qz qx : Nat)
    (hst : 0 < st) (h0n : 0 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim) (hxd : qx + n ≤ dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    specTriple cxCarryReq cxDefs (F + (n + 2)) c dim
      (gateCom dim (carryGate n lg qb st qz qx)) := by
  have hwt := carryGate_wellTyped dim n lg qb st qz qx hst h0n hbd hzd hxd hqbz hqbx hqxz
  refine specTriple_of_basis_relabel cxCarryReq cxDefs (F + (n + 2)) c dim _ qcPre qcPost
    (fun c' => Gate.applyNat (carryGate n lg qb st qz qx)
      (basisOf cxDefs (F + (n + 2)) c' qcPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [qc_binders]
  intro jp _ jg _
  set cc : Ctx := (c.withVar "p" ((jp : Nat) : ℂ)).withVar "g" ((jg : Nat) : ℂ) with hcc
  -- ★ the value chain, all through `lookupVar`
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have hbb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqb]; rfl)
  have hss : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hstv]; rfl)
  have hzz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqzv]; rfl)
  have hxx : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qx") = ((qx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqxv]; rfl)
  have hpp : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "p") = ((jp : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hgg : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "g") = ((jg : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  -- ★ the three bands
  have hwb : Band.wires cxDefs (F + (n + 2)) cc qcPBand = strideWires qb st n := by
    rw [qcPBand, wires_strided_q cxDefs (F + (n + 2)) cc _ _ _ qb (qb + st * n) st
      (hbb _) (valN_add _ _ _ _ _ qb (st * n) (hbb _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qb + st * n - qb + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwz : Band.wires cxDefs (F + (n + 2)) cc qcZBand = strideWires qz 1 (n + 1) := by
    rw [qcZBand, wires_range_q cxDefs (F + (n + 2)) cc _ _ qz (qz + n + 1)
      (hzz _) (valN_add _ _ _ _ _ (qz + n) 1
        (valN_add _ _ _ _ _ qz n (hzz _) (hnn _)) (valN_lit _ _ _ _))]
    congr 1; omega
  have hwx : Band.wires cxDefs (F + (n + 2)) cc qcXBand = strideWires qx 1 n := by
    rw [qcXBand, wires_range_q cxDefs (F + (n + 2)) cc _ _ qx (qx + n)
      (hxx _) (valN_add _ _ _ _ _ qx n (hxx _) (hnn _))]
    congr 1; omega
  -- ★ the two written values
  have h2g : toN (SExpr.evalF cxDefs (F + (n + 2)) cc ((SExpr.lit 2).mul (.var "g")))
      = 2 * jg := valN_toN (valN_mul _ _ _ _ _ 2 jg (valN_lit _ _ _ _) (hgg _))
  have hW : toN (SExpr.evalF cxDefs (F + (n + 2)) cc
      (SExpr.app "cWordPG" [.var "n", .var "p", .var "g"]))
      = bitWord (cPG jp jg) (n + 1) :=
    valN_toN (cx_cWordPG_value jp jg n F cc _ _ _ (hnn _) (hpp _) (hgg _))
  -- ★ the encoded input
  have hpre : basisOf cxDefs (F + (n + 2)) cc qcPre (fun _ => false)
      = qcEnc n qb st qz qx jp (2 * jg) := by
    simp only [basisOf, qcPre, hwb, hwz, hwx, valN_toN (hpp _), h2g, qcEnc]
  have hact : Gate.applyNat (carryGate n lg qb st qz qx)
      (basisOf cxDefs (F + (n + 2)) cc qcPre (fun _ => false))
      = qcEnc n qb st qz qx jp (bitWord (cPG jp jg) (n + 1)) := by
    rw [hpre]
    exact carryGate_enc n lg qb st qz qx jp jg hst hlo hhi hqbz hqbx hqxz
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, qcPost, hwb, hwz, hwx, valN_toN (hpp _), hW,
      List.mem_append] at hq
    dsimp only
    rw [hact]
    rcases hq with (hq | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n r.2 dim hst hlt hbd, ?_⟩
      rw [hval]
      exact qcEnc_qb n qb st qz qx jp _ r.2 hst hlt hqbz hqbx
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qz 1 (n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qz + 1 * r.2 = qz + r.2 from by ring]
      exact qcEnc_qz n qb st qz qx jp _ r.2 (by omega) hqxz
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qx 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qx + 1 * r.2 = qx + r.2 from by ring]
      exact qcEnc_qx n qb st qz qx jp _ r.2 hlt
  · dsimp only
    exact c_eval_gateCom (carryGate n lg qb st qz qx) hwt _

/-! ## §24 THE WELD AND THE WITNESS

⚠ §23 is about `carryGate`.  THE WELD is what says `carryGate` is the circuit the `.prog` actually
elaborates to — without it the row would be a true theorem about a Lean definition and not about
`80_CainXu2026.prog`. -/

theorem qclaCarry_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim n lg qb st qz qx : Nat) (env venv : VarEnv)
    (hst : 0 < st) (h0n : 0 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim) (hxd : qx + n ≤ dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 11) env
          (Circ.call "qclaCarry"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxCarryReq cxDefs (F + (n + 2)) c dim C :=
  ⟨gateCom dim (carryGate n lg qb st qz qx),
   qclaCarry_lower dim n lg qb st qz qx G env venv,
   qclaCarry_correct F c dim n lg qb st qz qx hst h0n hlo hhi hbd hzd hxd
     hqbz hqbx hqxz hn hqb hstv hqzv hqxv⟩

/-- the witness context: `n = 4`, `lg = 2`, `qb = 0`, `st = 2`, `qz = 100`, `qx = 20`. -/
noncomputable def qcCtx : Ctx :=
  { vars := [("n", ((4 : Nat) : ℂ)), ("qb", ((0 : Nat) : ℂ)), ("st", ((2 : Nat) : ℂ)),
             ("qz", ((100 : Nat) : ℂ)), ("qx", ((20 : Nat) : ℂ))] }

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  ★ `n = 4` and `lg = 2`, NOT the smallest case: at `n = 1`
every round loop is empty and the row would be about the identity.  At `n = 4` the P rounds run one
level, the G rounds two, and the C rounds two — every tree in the gadget is exercised, and
`carryGate_action_end_to_end` already checked that this instance really propagates a carry. -/
theorem qclaCarry_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 110,
      (elabAt cxGadgets [] (G + 11) []
          (Circ.call "qclaCarry"
            [GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 2, GExpr.lit 100, GExpr.lit 20]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 110 [] 0 = some C
        ∧ specTriple cxCarryReq cxDefs (F + (4 + 2)) qcCtx 110 C :=
  qclaCarry_spec_is_about_the_parsed_call F G qcCtx 110 4 2 0 2 100 20 [] []
    (by omega) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    (by intro i _ j _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
    rfl rfl rfl rfl rfl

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

theorem applyNat_carryInvGate (n lg qb st qz qx : Nat) (f : BasisFn) :
    Gate.applyNat (carryInvGate n lg qb st qz qx) f
      = Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I lg)
          (Gate.applyNat (downGate (gInvLevelGate n qb st qz qx) Gate.I (lg + 1))
            (Gate.applyNat (ascGate (cLevelGate n qb st qz qx) lg)
              (Gate.applyNat (ascGate (pLevelGate n qb st qx) (lg - 1)) f))) := rfl

/-- ★ the `if s ≠ 0` cell contributes nothing, so the G inverse IS the G family reversed. -/
theorem applyNat_gInv_eq (n qb st qz qx lg : Nat) (f : BasisFn) :
    Gate.applyNat (downGate (gInvLevelGate n qb st qz qx) Gate.I (lg + 1)) f
      = Gate.applyNat (downGate (gLevelGate n qb st qz qx) Gate.I lg) f := by
  have hfam : (fun k => gInvLevelGate n qb st qz qx (k + 1)) = gLevelGate n qb st qz qx := by
    funext k; rfl
  rw [downGate_succ_outer (gInvLevelGate n qb st qz qx) lg Gate.I, hfam]
  rfl

/-- ★ …and the P inverse is the P family reversed, at ANY `lg` (including `0`, where both are
    empty). -/
theorem applyNat_pInv_eq' (n qb st qx lg : Nat) (f : BasisFn) :
    Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I lg) f
      = Gate.applyNat (downGate (pLevelGate n qb st qx) Gate.I (lg - 1)) f := by
  cases lg with
  | zero => rfl
  | succ m => exact applyNat_pInv_eq n qb st qx m f

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **`qclaCarryInv` UNDOES `qclaCarry`, ON EVERY STATE.**  Four cancellations, and not one
line about carries. -/
theorem carryInv_cancels (n lg qb st qz qx : Nat) (hst : 0 < st)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) (f : BasisFn) :
    Gate.applyNat (carryInvGate n lg qb st qz qx)
        (Gate.applyNat (carryGate n lg qb st qz qx) f) = f := by
  have hPinv := fun k h => pLevelGate_involutive n qb st qx hst hqbx k h
  have hGinv := fun k h => gLevelGate_involutive n qb st qz qx hst hqbz hqxz k h
  have hCinv := fun k h => cLevelGate_involutive n qb st qz qx hst hqbz hqxz k h
  rw [applyNat_carryGate, applyNat_carryInvGate,
    applyNat_pInv_eq' n qb st qx lg _, applyNat_pInv_eq' n qb st qx lg _,
    applyNat_gInv_eq n qb st qz qx lg _,
    -- ★ innermost: `P` undoes `P⁻¹`
    ascGate_downGate_cancel (pLevelGate n qb st qx) hPinv (lg - 1) _,
    -- ★ then `C⁻¹` undoes `C`
    ascGate_downGate_cancel (cLevelGate n qb st qz qx) hCinv lg _,
    -- ★ then `G⁻¹` undoes `G`
    downGate_ascGate_cancel (gLevelGate n qb st qz qx) hGinv lg _,
    -- ★ and finally `P⁻¹` undoes `P`
    downGate_ascGate_cancel (pLevelGate n qb st qx) hPinv (lg - 1) _]

/-- ★★★★★ **THE ROW'S CONTENT, FOR FREE.**  `qclaCarryInv`'s `assumes` is `qclaCarry`'s `ensures`
and vice versa, so §21 and §26 together already say what it does to the encoded state. -/
theorem carryInvGate_enc (n lg qb st qz qx pv gv : Nat)
    (hst : 0 < st) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.applyNat (carryInvGate n lg qb st qz qx)
        (qcEnc n qb st qz qx pv (bitWord (cPG pv gv) (n + 1)))
      = qcEnc n qb st qz qx pv (2 * gv) := by
  rw [← carryGate_enc n lg qb st qz qx pv gv hst hlo hhi hqbz hqbx hqxz]
  exact carryInv_cancels n lg qb st qz qx hst hqbx hqbz hqxz _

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

/-- ★ and the INVERSE, from the same three families — four lines, because §22 is per family. -/
theorem carryInvGate_wellTyped (dim n lg qb st qz qx : Nat) (hst : 0 < st) (h0n : 0 < n)
    (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim) (hxd : qx + n ≤ dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (carryInvGate n lg qb st qz qx) := by
  have h0d : 0 < dim := by omega
  have hbf : ∀ i, i < n → qb + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have hzf : ∀ j, j ≤ n → qz + j < dim := by intro j hj; omega
  have hxf : ∀ w, w < n → qx + w < dim := by intro w hw; omega
  exact ⟨ascGate_wellTyped _ h0d _
      (fun m _ => pLevelGate_wellTyped dim n qb st qx m hst h0d hbf hxf hqbx),
    ascGate_wellTyped _ h0d _
      (fun m _ => cLevelGate_wellTyped dim n qb st qz qx m hst h0d hbf hzf hxf hqbz hqxz),
    downGate_wellTyped _ _ Gate.I h0d (fun m _ => by
      cases m with
      | zero => exact h0d
      | succ j =>
          exact gLevelGate_wellTyped dim n qb st qz qx j hst h0d hbf hzf hxf hqbz hqxz),
    downGate_wellTyped _ _ Gate.I h0d (fun m _ => by
      cases m with
      | zero => exact h0d
      | succ j => exact pLevelGate_wellTyped dim n qb st qx j hst h0d hbf hxf hqbx)⟩

/-! ## §28 THE INVERSE ROW

★ `qclaCarryInv`'s `assumes` IS `qclaCarry`'s `ensures` and vice versa, so this is §23 with the
two writers swapped and `carryInvGate_enc` in place of `carryGate_enc`. -/

qparmspec_def cxCarryInvReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaCarryInv"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxCarryInvReq_is_a_full_triple :
    (cxCarryInvReq.assumes.isSome && cxCarryInvReq.ensures.isSome) = true := rfl

/-- ★★ **THE TWO BLOCKS REALLY ARE EACH OTHER'S CONVERSE**, as parsed — not as read. -/
theorem qcInv_swaps : cxCarryInvReq.assumes = cxCarryReq.ensures
    ∧ cxCarryInvReq.ensures = cxCarryReq.assumes
    ∧ cxCarryInvReq.binders = cxCarryReq.binders := ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaCarryInv` MEETS ITS SPEC** — the lane's second and last leaf. -/
theorem qclaCarryInv_correct (F : Nat) (c : Ctx) (dim n lg qb st qz qx : Nat)
    (hst : 0 < st) (h0n : 0 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim) (hxd : qx + n ≤ dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    specTriple cxCarryInvReq cxDefs (F + (n + 2)) c dim
      (gateCom dim (carryInvGate n lg qb st qz qx)) := by
  have hwt := carryInvGate_wellTyped dim n lg qb st qz qx hst h0n hbd hzd hxd hqbz hqbx hqxz
  refine specTriple_of_basis_relabel cxCarryInvReq cxDefs (F + (n + 2)) c dim _ qcPost qcPre
    (fun c' => Gate.applyNat (carryInvGate n lg qb st qz qx)
      (basisOf cxDefs (F + (n + 2)) c' qcPost (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [show cxCarryInvReq.binders = cxCarryReq.binders from rfl, qc_binders]
  intro jp _ jg _
  set cc : Ctx := (c.withVar "p" ((jp : Nat) : ℂ)).withVar "g" ((jg : Nat) : ℂ) with hcc
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have hbb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqb]; rfl)
  have hss : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hstv]; rfl)
  have hzz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqzv]; rfl)
  have hxx : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qx") = ((qx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqxv]; rfl)
  have hpp : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "p") = ((jp : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hgg : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "g") = ((jg : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hwb : Band.wires cxDefs (F + (n + 2)) cc qcPBand = strideWires qb st n := by
    rw [qcPBand, wires_strided_q cxDefs (F + (n + 2)) cc _ _ _ qb (qb + st * n) st
      (hbb _) (valN_add _ _ _ _ _ qb (st * n) (hbb _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qb + st * n - qb + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwz : Band.wires cxDefs (F + (n + 2)) cc qcZBand = strideWires qz 1 (n + 1) := by
    rw [qcZBand, wires_range_q cxDefs (F + (n + 2)) cc _ _ qz (qz + n + 1)
      (hzz _) (valN_add _ _ _ _ _ (qz + n) 1
        (valN_add _ _ _ _ _ qz n (hzz _) (hnn _)) (valN_lit _ _ _ _))]
    congr 1; omega
  have hwx : Band.wires cxDefs (F + (n + 2)) cc qcXBand = strideWires qx 1 n := by
    rw [qcXBand, wires_range_q cxDefs (F + (n + 2)) cc _ _ qx (qx + n)
      (hxx _) (valN_add _ _ _ _ _ qx n (hxx _) (hnn _))]
    congr 1; omega
  have h2g : toN (SExpr.evalF cxDefs (F + (n + 2)) cc ((SExpr.lit 2).mul (.var "g")))
      = 2 * jg := valN_toN (valN_mul _ _ _ _ _ 2 jg (valN_lit _ _ _ _) (hgg _))
  have hW : toN (SExpr.evalF cxDefs (F + (n + 2)) cc
      (SExpr.app "cWordPG" [.var "n", .var "p", .var "g"]))
      = bitWord (cPG jp jg) (n + 1) :=
    valN_toN (cx_cWordPG_value jp jg n F cc _ _ _ (hnn _) (hpp _) (hgg _))
  have hpre : basisOf cxDefs (F + (n + 2)) cc qcPost (fun _ => false)
      = qcEnc n qb st qz qx jp (bitWord (cPG jp jg) (n + 1)) := by
    simp only [basisOf, qcPost, hwb, hwz, hwx, valN_toN (hpp _), hW, qcEnc]
  have hact : Gate.applyNat (carryInvGate n lg qb st qz qx)
      (basisOf cxDefs (F + (n + 2)) cc qcPost (fun _ => false))
      = qcEnc n qb st qz qx jp (2 * jg) := by
    rw [hpre]
    exact carryInvGate_enc n lg qb st qz qx jp jg hst hlo hhi hqbz hqbx hqxz
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, qcPre, hwb, hwz, hwx, valN_toN (hpp _), h2g,
      List.mem_append] at hq
    dsimp only
    rw [hact]
    rcases hq with (hq | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n r.2 dim hst hlt hbd, ?_⟩
      rw [hval]
      exact qcEnc_qb n qb st qz qx jp _ r.2 hst hlt hqbz hqbx
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qz 1 (n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qz + 1 * r.2 = qz + r.2 from by ring]
      exact qcEnc_qz n qb st qz qx jp _ r.2 (by omega) hqxz
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qx 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qx + 1 * r.2 = qx + r.2 from by ring]
      exact qcEnc_qx n qb st qz qx jp _ r.2 hlt
  · dsimp only
    exact c_eval_gateCom (carryInvGate n lg qb st qz qx) hwt _

/-- ★ THE WELD for the inverse. -/
theorem qclaCarryInv_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim n lg qb st qz qx : Nat) (env venv : VarEnv)
    (hst : 0 < st) (h0n : 0 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim) (hxd : qx + n ≤ dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 11) env
          (Circ.call "qclaCarryInv"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxCarryInvReq cxDefs (F + (n + 2)) c dim C :=
  ⟨gateCom dim (carryInvGate n lg qb st qz qx),
   qclaCarryInv_lower dim n lg qb st qz qx G env venv,
   qclaCarryInv_correct F c dim n lg qb st qz qx hst h0n hlo hhi hbd hzd hxd
     hqbz hqbx hqxz hn hqb hstv hqzv hqxv⟩

/-- ⚠⚠ THE ANTI-VACUITY WITNESS, at the same `n = 4`, `lg = 2` instance §24 uses. -/
theorem qclaCarryInv_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 110,
      (elabAt cxGadgets [] (G + 11) []
          (Circ.call "qclaCarryInv"
            [GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 2, GExpr.lit 100, GExpr.lit 20]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 110 [] 0 = some C
        ∧ specTriple cxCarryInvReq cxDefs (F + (4 + 2)) qcCtx 110 C :=
  qclaCarryInv_spec_is_about_the_parsed_call F G qcCtx 110 4 2 0 2 100 20 [] []
    (by omega) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    (by intro i _ j _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
    rfl rfl rfl rfl rfl

/-! ## §29 `qclaCompute`, LOWERED

    qclaInitG(n, qa, qb, st, qz)              for 0 ≤ k < n:  CCX(qa+st*k, qb+st*k, qz+k+1)
    qclaInitP(n-1, qa+st, qb+st, st)          for 0 ≤ k < n-1: CX (…+st*k, …+st*k)
    qclaCarry(n, lg, qb, st, qz, qx)

★ THE FIRST TWO ARE ALREADY `CcxLevelBasis` LEVELS — `ccxLevel qa st qb st (qz+1) 1 n` and
`cxLevel (qa+st) st (qb+st) st (n-1)` — so nothing new is unrolled here.

⚠ `qclaInitP` IS CALLED AT WIDTH `n − 1` FROM INDEX 1, which is why bit `0` of the `qb` band keeps
its input value; `CarryTreeBasis` §6's `p₀` exemption is that call site, seen from the other end. -/

noncomputable def computeGate (n lg qa qb st qz qx : Nat) : Gate :=
  Gate.seq (ccxLevel qa st qb st (qz + 1) 1 n)
    (Gate.seq (cxLevel (qa + st) st (qb + st) st (n - 1))
      (carryGate n lg qb st qz qx))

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

set_option maxHeartbeats 2000000 in
theorem qclaCompute_lower (dim n lg qa qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 14) env
        (Circ.call "qclaCompute"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
           GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (computeGate n lg qa qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 14) env
      (Circ.call "qclaCompute"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
         GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 12) env
            (Circ.call "qclaInitG"
              [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 11) env
              (Circ.call "qclaInitP"
                [GExpr.lit (n - 1), GExpr.lit (qa + st), GExpr.lit (qb + st), GExpr.lit st]
                (MapExpr.gen (GExpr.var "#i"))))
            (elabAt cxGadgets [] (F + 11) env
              (Circ.call "qclaCarry"
                [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                 GExpr.lit qx]
                (MapExpr.gen (GExpr.var "#i"))))) := rfl
  rw [hel, computeGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitG_lower_gate dim n qa qb st qz (F + 9) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaInitP_lower_gate dim (n - 1) (qa + st) (qb + st) st (F + 8) env venv) ?_
  exact qclaCarry_lower dim n lg qb st qz qx F env venv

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

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **WHAT `qclaCompute` DOES TO A BASIS STATE.**

⚠ `qb` KEEPS BIT 0: `qclaInitP` runs from index 1, so wire `qb` is not a target of any stage and
still holds `v₀`.  That is `cmpP`'s bit 0 by construction, and §6 is why the carry does not care. -/
theorem computeGate_action (n lg qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (f0 : BasisFn)
    (ha0 : ∀ i, i < n → f0 (qa + st * i) = Nat.testBit u i)
    (hb0 : ∀ i, i < n → f0 (qb + st * i) = Nat.testBit v i)
    (hz0 : ∀ j, j ≤ n → f0 (qz + j) = false)
    (hx0 : ∀ w, w < n → f0 (qx + w) = false) :
    (∀ i, i < n →
        Gate.applyNat (computeGate n lg qa qb st qz qx) f0 (qa + st * i) = Nat.testBit u i)
      ∧ (∀ i, i < n → Gate.applyNat (computeGate n lg qa qb st qz qx) f0 (qb + st * i)
          = Nat.testBit (cmpP n u v) i)
      ∧ (∀ j, j ≤ n → Gate.applyNat (computeGate n lg qa qb st qz qx) f0 (qz + j)
          = carryAtB u v j)
      ∧ (∀ w, w < n →
          Gate.applyNat (computeGate n lg qa qb st qz qx) f0 (qx + w) = false) := by
  have hblkfit : ∀ t k, k < n / 2 ^ (t + 1) - 1 → pBase n t + 1 + k < n := by
    intro t k hk
    have := pBlock_lt_n n t (1 + k) (by omega)
    omega
  have hGpos : ∀ e k, 0 < 2 ^ (e + 1) * (k + 1) := by intro e k; positivity
  have hCpos : ∀ e r, 0 < 2 ^ e * (2 * r + 1) := by intro e r; positivity
  set f1 : BasisFn := Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 n) f0 with hf1
  set f2 : BasisFn := Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 1)) f1 with hf2
  -- ═══ STAGE 1: `qclaInitG` writes the GENERATE word into `qz` ═══
  have hIGct : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + 1 + 1 * j := by
    intro i hi j hj
    rw [show qz + 1 + 1 * j = qz + (1 + j) from by ring]
    exact haz i hi (1 + j) (by omega)
  have hIGdt : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + 1 + 1 * j := by
    intro i hi j hj
    rw [show qz + 1 + 1 * j = qz + (1 + j) from by ring]
    exact hbz i hi (1 + j) (by omega)
  have h1a : ∀ i, i < n → f1 (qa + st * i) = Nat.testBit u i := by
    intro i hi
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ n (fun k hk => hIGct i hi k hk)]
    exact ha0 i hi
  have h1b : ∀ i, i < n → f1 (qb + st * i) = Nat.testBit v i := by
    intro i hi
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ n (fun k hk => hIGdt i hi k hk)]
    exact hb0 i hi
  have h1x : ∀ w, w < n → f1 (qx + w) = false := by
    intro w hw
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ n (fun k hk => by
      rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]
      exact (hzx w hw (1 + k) (by omega)))]
    exact hx0 w hw
  have h1z : ∀ j, 1 ≤ j → j ≤ n →
      f1 (qz + j) = Nat.testBit (cmpG u v) (j - 1) := by
    intro j hj1 hj2
    rw [hf1, show qz + j = qz + 1 + 1 * (j - 1) from by omega,
      ccxLevel_at qa st qb st (qz + 1) 1 (by omega) f0 n hIGct hIGdt (j - 1) (by omega),
      show qz + 1 + 1 * (j - 1) = qz + j from by omega, hz0 j hj2, Bool.false_xor,
      ha0 (j - 1) (by omega), hb0 (j - 1) (by omega), testBit_cmpG]
  have h1z0 : f1 (qz + 0) = false := by
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ n (fun k _ => by omega)]
    exact hz0 0 (by omega)
  -- ═══ STAGE 2: `qclaInitP` writes the PROPAGATE word into `qb`, above bit 0 ═══
  have hIPct : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qa + st + st * i ≠ qb + st + st * j := by
    intro i hi j hj
    rw [show qa + st + st * i = qa + st * (1 + i) from by ring,
      show qb + st + st * j = qb + st * (1 + j) from by ring]
    exact hab (1 + i) (by omega) (1 + j) (by omega)
  have h2a : ∀ i, i < n → f2 (qa + st * i) = Nat.testBit u i := by
    intro i hi
    rw [hf2, cxLevel_off _ _ _ _ f1 _ (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring,
        show qa + st * i = qa + st * i from rfl]
      exact hab i hi (1 + k) (by omega))]
    exact h1a i hi
  have h2z : ∀ j, j ≤ n → f2 (qz + j) = f1 (qz + j) := by
    intro j hj
    rw [hf2, cxLevel_off _ _ _ _ f1 _ (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbz (1 + k) (by omega) j hj).symm)]
  have h2x : ∀ w, w < n → f2 (qx + w) = false := by
    intro w hw
    rw [hf2, cxLevel_off _ _ _ _ f1 _ (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbx (1 + k) (by omega) w hw).symm)]
    exact h1x w hw
  have h2b : ∀ i, i < n → f2 (qb + st * i) = Nat.testBit (cmpP n u v) i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · -- ⚠ wire `qb` is NOT a target: the loop starts at index 1, so it keeps `v₀`.
      subst hi0
      rw [hf2, cxLevel_off _ _ _ _ f1 _ (n - 1) (fun k _ => by
          have : st * 0 = 0 := by ring
          omega),
        h1b 0 (by omega), cmpP, testBit_xorNN _ _ n 0 (by omega),
        show Nat.testBit (u - u % 2) 0 = false from by
          rw [show u - u % 2 = u / 2 * 2 ^ 1 from by omega, Nat.testBit_mul_two_pow]
          simp]
      exact (Bool.false_xor _).symm
    · rw [hf2, show qb + st * i = qb + st + st * (i - 1) from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        cxLevel_at (qa + st) st (qb + st) st hst f1 (n - 1) hIPct (i - 1) (by omega),
        show qb + st + st * (i - 1) = qb + st * i from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        show qa + st + st * (i - 1) = qa + st * i from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        h1b i hi, h1a i hi, testBit_cmpP n u v hu hv i hi0]
      cases Nat.testBit u i <;> cases Nat.testBit v i <;> rfl
  -- ═══ STAGE 3: the carry tree ═══
  have hcarry := carryGate_action n lg qb st qz qx (cmpP n u v) (cmpG u v) hst hlo hhi f2
    h2b (fun j hj1 hj2 => by rw [h2z j hj2]; exact h1z j hj1 hj2) h2x hbz hbx hzx
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, fun w hw => ?_⟩
  · show Gate.applyNat (carryGate n lg qb st qz qx) f2 (qa + st * i) = _
    rw [carryGate_off n lg qb st qz qx f2 _
      (fun t k hk => by
        rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
        exact hax i hi (pBase n t + 1 + k) (hblkfit t k hk))
      (fun e k hk => haz i hi _ (qz_target_fits n e k hk))
      (fun e r _ hfit => haz i hi _ hfit)]
    exact h2a i hi
  · exact hcarry.1 i hi
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      show Gate.applyNat (carryGate n lg qb st qz qx) f2 (qz + 0) = _
      rw [carryGate_off n lg qb st qz qx f2 _
        (fun t k hk => by
          rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
          exact (hzx (pBase n t + 1 + k) (hblkfit t k hk) 0 (by omega)).symm)
        (fun e k _ => by have := hGpos e k; omega)
        (fun e r _ _ => by have := hCpos e r; omega),
        h2z 0 (by omega), h1z0]
      rfl
    · show Gate.applyNat (carryGate n lg qb st qz qx) f2 (qz + j) = _
      rw [hcarry.2.1 j hj0 hj, cPG_cmp_eq_carryAtB n u v hu hv j]
  · exact hcarry.2.2 w hw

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

/-- ⚠⚠ ANTI-VACUITY: the chain COMPUTES, and at a carry that really propagates.  With
`u = 0b11`, `v = 0b01` the carry crosses to position 2, so `carryWord(2, 3, 1) = 0b110 = 6`. -/
theorem cx_carryWord_is_not_zero : bitWord (carryAtB 3 1) 3 = 6 := by decide


/-! ## §34 `qclaCompute`'s ROW

★ ONLY THE **PRE** ENCODING IS NEEDED.  `specTriple_of_basis_relabel`'s first obligation compares
the `ensures` CELLS against `act c'`, and `computeGate_action` already gives `act` on all four
bands — so unlike §21 there is no second encoding to build and no `funext` over all wires. -/

def qcABand : Band :=
  .strided .q (.var "qa") ((SExpr.var "qa").add ((SExpr.var "st").mul (.var "n"))) (.var "st")

def cmpPre : Writer :=
  .tensor (.tensor (.tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand))
    (.ketConst false qcZBand)) (.ketConst false qcXBand)

def cmpPost : Writer :=
  .tensor (.tensor (.tensor (.ketE (.var "u") qcABand)
      (.ketE (SExpr.app "xorN"
        [.var "n", (SExpr.var "u").sub ((SExpr.var "u").mod (.lit 2)), .var "v"]) qcPBand))
    (.ketE (SExpr.app "carryWord" [.var "n", .var "u", .var "v"]) qcZBand))
    (.ketConst false qcXBand)

qparmspec_def cxComputeReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaCompute"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxComputeReq_is_a_full_triple :
    (cxComputeReq.assumes.isSome && cxComputeReq.ensures.isSome) = true := rfl

theorem cmp_binders : cxComputeReq.binders
    = [("u", some ((SExpr.lit 2).pow (.var "n"))),
       ("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem cmp_assumes : cxComputeReq.assumes = some { ket := .w cmpPre } := rfl

theorem cmp_ensures : cxComputeReq.ensures = some { ket := .w cmpPost } := rfl

/-- what `basisOf` makes of `cmpPre`. -/
def cmpEnc0 (n qa qb st qz qx uv vv : Nat) (B : BasisFn := fun _ => false) : BasisFn :=
  (strideWires qx 1 n).foldl (fun h w => setAt h w false)
    ((strideWires qz 1 (n + 1)).foldl (fun h w => setAt h w false)
      (writeBits (strideWires qb st n) vv
        (writeBits (strideWires qa st n) uv B)))

theorem cmpEnc0_qx {B : BasisFn} (n qa qb st qz qx uv vv w : Nat) (hw : w < n) :
    cmpEnc0 n qa qb st qz qx uv vv B (qx + w) = false := by
  refine foldl_setAtBit_mem false _ _ _ ?_
  simp only [strideWires, List.mem_map, List.mem_range]
  exact ⟨w, hw, by omega⟩

theorem cmpEnc0_qz {B : BasisFn} (n qa qb st qz qx uv vv j : Nat) (hj : j ≤ n)
    (hzx : ∀ w, w < n → ∀ i, i ≤ n → qx + w ≠ qz + i) :
    cmpEnc0 n qa qb st qz qx uv vv B (qz + j) = false := by
  rw [cmpEnc0, foldl_setAtBit_notMem false _ _ _ (by
    intro hmem
    simp only [strideWires, List.mem_map, List.mem_range] at hmem
    obtain ⟨w, hw, he⟩ := hmem
    exact hzx w hw j hj (by omega))]
  refine foldl_setAtBit_mem false _ _ _ ?_
  simp only [strideWires, List.mem_map, List.mem_range]
  exact ⟨j, by omega, by omega⟩

theorem cmpEnc0_qb {B : BasisFn} (n qa qb st qz qx uv vv i : Nat) (hst : 0 < st) (hi : i < n)
    (hbz : ∀ a, a < n → ∀ b, b ≤ n → qb + st * a ≠ qz + b)
    (hbx : ∀ a, a < n → ∀ w, w < n → qb + st * a ≠ qx + w) :
    cmpEnc0 n qa qb st qz qx uv vv B (qb + st * i) = Nat.testBit vv i := by
  rw [cmpEnc0, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨w, hw, he⟩ := hmem
      exact hbx i hi w hw (by omega)),
    foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, he⟩ := hmem
      exact hbz i hi j (by omega) (by omega)),
    writeBits_stride_at qb st vv hst n _ i hi]

theorem cmpEnc0_qa {B : BasisFn} (n qa qb st qz qx uv vv i : Nat) (hst : 0 < st) (hi : i < n)
    (hab : ∀ a, a < n → ∀ b, b < n → qa + st * a ≠ qb + st * b)
    (haz : ∀ a, a < n → ∀ b, b ≤ n → qa + st * a ≠ qz + b)
    (hax : ∀ a, a < n → ∀ w, w < n → qa + st * a ≠ qx + w) :
    cmpEnc0 n qa qb st qz qx uv vv B (qa + st * i) = Nat.testBit uv i := by
  rw [cmpEnc0, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨w, hw, he⟩ := hmem
      exact hax i hi w hw (by omega)),
    foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, he⟩ := hmem
      exact haz i hi j (by omega) (by omega)),
    writeBits_stride_off qb st vv n _ (qa + st * i)
      (fun b hb he => hab i hi b hb he),
    writeBits_stride_at qa st uv hst n _ i hi]

theorem computeGate_wellTyped (dim n lg qa qb st qz qx : Nat) (hst : 0 < st) (h1n : 1 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (computeGate n lg qa qb st qz qx) := by
  have h0d : 0 < dim := by omega
  have haf : ∀ i, i < n → qa + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have hbf : ∀ i, i < n → qb + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have hzf : ∀ j, j ≤ n → qz + j < dim := by intro j hj; omega
  refine ⟨?_, ?_, carryGate_wellTyped dim n lg qb st qz qx hst (by omega) hbd hzd hxd
    hbz hbx hzx⟩
  · refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
    refine ⟨haf k hk, hbf k hk, ?_, hab k hk k hk, ?_, ?_⟩
    · rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]; exact hzf _ (by omega)
    · rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]; exact haz k hk (1 + k) (by omega)
    · rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]; exact hbz k hk (1 + k) (by omega)
  · refine cxLevel_wellTyped dim _ _ _ _ h0d _ (fun k hk => ?_)
    refine ⟨?_, ?_, ?_⟩
    · rw [show qa + st + st * k = qa + st * (1 + k) from by ring]; exact haf _ (by omega)
    · rw [show qb + st + st * k = qb + st * (1 + k) from by ring]; exact hbf _ (by omega)
    · rw [show qa + st + st * k = qa + st * (1 + k) from by ring,
        show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact hab _ (by omega) _ (by omega)


/-! ## §35 **THE `qclaCompute` ROW**

★ Same driver as §23.  ⚠ THE FUEL IS `F + (2n + 2)`, AND IT IS THE `carryWord` CHAIN THAT SETS IT
(§33): `xorN` would have been happy with `n + 1`.  A writer's values are all read at the SAME fuel
as its bands, so the whole row is priced by its most deeply nested `define`. -/

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaCompute` MEETS ITS SPEC.**

⚠ `qb`'s bit 0 is `v₀`, not `u₀ ⊕ v₀` — the artifact's `xorN(n, u − u%2, v)`, i.e. `u` with bit 0
CLEARED.  §30's `testBit_cmpP` is where that is discharged, and §6's `cPG_eq_carryAtB` is why the
carry does not care.
⚠⚠ THE `qz + 0` SEPARATIONS (`haz`/`hbz`/`hzx` AT `j = 0`) ARE **STRONGER THAN THE BLOCK'S OWN
`requires`**, which says `≠ qz + j + 1` for `j < n` and so never mentions the carry-in wire.  They
are not decoration: if `qa + st*i = qz + 0` then the `assumes` writer's LAST write to that wire is
the `|0⟩` band, forcing `u`'s bit `i` to `false`, while the `ensures` demands both `bit(u,i)` and
`carryAt 0 = false` there. -/
theorem qclaCompute_correct (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    specTriple cxComputeReq cxDefs (F + (2 * n + 2)) c dim
      (gateCom dim (computeGate n lg qa qb st qz qx)) := by
  have hwt := computeGate_wellTyped dim n lg qa qb st qz qx hst h1n had hbd hzd hxd
    hab haz hbz hbx hzx
  refine specTriple_of_basis_relabel cxComputeReq cxDefs (F + (2 * n + 2)) c dim _ cmpPre cmpPost
    (fun c' => Gate.applyNat (computeGate n lg qa qb st qz qx)
      (basisOf cxDefs (F + (2 * n + 2)) c' cmpPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [cmp_binders]
  intro ju hju jv hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  -- ★ the value chain, all through `lookupVar`
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have haa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqa]; rfl)
  have hbb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqb]; rfl)
  have hss : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hstv]; rfl)
  have hzz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqzv]; rfl)
  have hxx : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qx") = ((qx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqxv]; rfl)
  have huu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hvv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  -- ★ the binder bounds, as Nat facts
  have hu2 : ju < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + (2 * n + 2)) c _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hn))] at hju
    exact hju
  have hv2 : jv < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + (2 * n + 2)) _ _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjv
    exact hjv
  -- ★ the four bands
  have hwa : Band.wires cxDefs (F + (2 * n + 2)) cc qcABand = strideWires qa st n := by
    rw [qcABand, wires_strided_q cxDefs (F + (2 * n + 2)) cc _ _ _ qa (qa + st * n) st
      (haa _) (valN_add _ _ _ _ _ qa (st * n) (haa _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qa + st * n - qa + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwb : Band.wires cxDefs (F + (2 * n + 2)) cc qcPBand = strideWires qb st n := by
    rw [qcPBand, wires_strided_q cxDefs (F + (2 * n + 2)) cc _ _ _ qb (qb + st * n) st
      (hbb _) (valN_add _ _ _ _ _ qb (st * n) (hbb _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qb + st * n - qb + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwz : Band.wires cxDefs (F + (2 * n + 2)) cc qcZBand = strideWires qz 1 (n + 1) := by
    rw [qcZBand, wires_range_q cxDefs (F + (2 * n + 2)) cc _ _ qz (qz + n + 1)
      (hzz _) (valN_add _ _ _ _ _ (qz + n) 1
        (valN_add _ _ _ _ _ qz n (hzz _) (hnn _)) (valN_lit _ _ _ _))]
    congr 1; omega
  have hwx : Band.wires cxDefs (F + (2 * n + 2)) cc qcXBand = strideWires qx 1 n := by
    rw [qcXBand, wires_range_q cxDefs (F + (2 * n + 2)) cc _ _ qx (qx + n)
      (hxx _) (valN_add _ _ _ _ _ qx n (hxx _) (hnn _))]
    congr 1; omega
  -- ★ the two written values — ⚠ the `xorN` argument is `u` with bit 0 CLEARED
  have hclr : ∀ f, SExpr.evalF cxDefs f cc ((SExpr.var "u").sub ((SExpr.var "u").mod (.lit 2)))
      = ((ju - ju % 2 : Nat) : ℂ) := fun f =>
    valN_sub _ _ _ _ _ ju (ju % 2) (huu f)
      (valN_mod _ _ _ _ _ ju 2 (huu f) (valN_lit _ _ _ _) (by omega)) (by omega)
  have hXor : toN (SExpr.evalF cxDefs (F + (2 * n + 2)) cc
      (SExpr.app "xorN"
        [.var "n", (SExpr.var "u").sub ((SExpr.var "u").mod (.lit 2)), .var "v"]))
      = cmpP n ju jv := by
    refine valN_toN ?_
    rw [show F + (2 * n + 2) = (F + n + 1) + (n + 1) from by omega]
    exact xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup (ju - ju % 2) jv n (F + n + 1)
      cc _ _ _ hnn hclr hvv
  have hCW : toN (SExpr.evalF cxDefs (F + (2 * n + 2)) cc
      (SExpr.app "carryWord" [.var "n", .var "u", .var "v"]))
      = bitWord (carryAtB ju jv) (n + 1) :=
    valN_toN (cx_carryWord_value ju jv n F cc _ _ _ (hnn _) (huu _) (hvv _))
  -- ★ the encoded input, and what the circuit makes of it
  have hpre : basisOf cxDefs (F + (2 * n + 2)) cc cmpPre (fun _ => false)
      = cmpEnc0 n qa qb st qz qx ju jv := by
    simp only [basisOf, cmpPre, hwa, hwb, hwz, hwx, valN_toN (huu _), valN_toN (hvv _), cmpEnc0]
  have hact := computeGate_action n lg qa qb st qz qx ju jv hst h1n hlo hhi hu2 hv2
    hab haz hbz hax hbx hzx (cmpEnc0 n qa qb st qz qx ju jv)
    (fun i hi => cmpEnc0_qa n qa qb st qz qx ju jv i hst hi hab haz hax)
    (fun i hi => cmpEnc0_qb n qa qb st qz qx ju jv i hst hi hbz hbx)
    (fun j hj => cmpEnc0_qz n qa qb st qz qx ju jv j hj hzx)
    (fun w hw => cmpEnc0_qx n qa qb st qz qx ju jv w hw)
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, cmpPost, hwa, hwb, hwz, hwx, valN_toN (huu _), hXor, hCW,
      List.mem_append] at hq
    dsimp only
    rw [hpre]
    rcases hq with ((hq | hq) | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qa st n r.2 dim hst hlt had, ?_⟩
      rw [hval]; exact hact.1 r.2 hlt
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n r.2 dim hst hlt hbd, ?_⟩
      rw [hval]; exact hact.2.1 r.2 hlt
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qz 1 (n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qz + 1 * r.2 = qz + r.2 from by ring,
        hact.2.2.1 r.2 (by omega), testBit_bitWord _ (n + 1) r.2 hlt]
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qx 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qx + 1 * r.2 = qx + r.2 from by ring]
      exact hact.2.2.2 r.2 hlt
  · dsimp only
    exact c_eval_gateCom (computeGate n lg qa qb st qz qx) hwt _


/-! ## §36 THE WELD AND THE WITNESS FOR `qclaCompute`

⚠ §35 is about `computeGate`.  THE WELD is what says `computeGate` is the circuit the `.prog`
actually elaborates to — without it the row would be a true theorem about a Lean definition. -/

theorem qclaCompute_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim n lg qa qb st qz qx : Nat) (env venv : VarEnv)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 14) env
          (Circ.call "qclaCompute"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
             GExpr.lit qx]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxComputeReq cxDefs (F + (2 * n + 2)) c dim C :=
  ⟨gateCom dim (computeGate n lg qa qb st qz qx),
   qclaCompute_lower dim n lg qa qb st qz qx G env venv,
   qclaCompute_correct F c dim n lg qa qb st qz qx hst h1n hlo hhi had hbd hzd hxd
     hab haz hbz hax hbx hzx hn hqa hqb hstv hqzv hqxv⟩

/-- the witness context: `n = 4`, `lg = 2`, `qa = 0`, `qb = 1`, `st = 2`, `qz = 100`, `qx = 20`.
★ THE TWO OPERAND BANDS INTERLEAVE (`qa` even, `qb` odd), which is the layout the paper's
`st = 2` is FOR — a witness at `st = 1` with disjoint blocks would exercise a different gadget. -/
noncomputable def cmpCtx : Ctx :=
  { vars := [("n", ((4 : Nat) : ℂ)), ("qa", ((0 : Nat) : ℂ)), ("qb", ((1 : Nat) : ℂ)),
             ("st", ((2 : Nat) : ℂ)), ("qz", ((100 : Nat) : ℂ)), ("qx", ((20 : Nat) : ℂ))] }

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `n = 4`, so both stages of the prefix run at full width and
the carry tree has two G rounds and two C rounds. -/
theorem qclaCompute_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 110,
      (elabAt cxGadgets [] (G + 14) []
          (Circ.call "qclaCompute"
            [GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 1, GExpr.lit 2, GExpr.lit 100,
             GExpr.lit 20]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 110 [] 0 = some C
        ∧ specTriple cxComputeReq cxDefs (F + (2 * 4 + 2)) cmpCtx 110 C :=
  qclaCompute_spec_is_about_the_parsed_call F G cmpCtx 110 4 2 0 1 2 100 20 [] []
    (by omega) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega)
    (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
    (by intro i _ w _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
    rfl rfl rfl rfl rfl rfl

/-- ⚠⚠ ANTI-VACUITY, AT THE WITNESS'S OWN `n`: the row is not about the identity.  With
`u = 0b0111`, `v = 0b0001` the carry is born at position 0 and PROPAGATES through three levels of
the tree, so `qz` ends `0b01110` — and `qb` ends `0b0111`, which is NOT `u ⊕ v = 0b0110`, because
bit 0 keeps `v₀`. -/
theorem qclaCompute_witness_really_propagates :
    bitWord (carryAtB 7 1) 5 = 14 ∧ cmpP 4 7 1 = 7 := by
  constructor
  · decide
  · rfl


/-! ## §37 ⚠⚠⚠ THE `requires` COLUMN WAS ONE WIRE SHORT — WHAT WAS WRONG AND WHY

`qclaInitG` writes the band `q[qz + 1, qz + n + 1)`, and for THAT band
`∀ i < n . ∀ j < n . qX + st*i ≠ qz + j + 1` is exactly right.  Four blocks whose `qz` band is one
wire WIDER — `q[qz, qz + n + 1)`, because they own the carry-IN — copied the clause verbatim, and
so never separated their operand bands from `qz + 0`.  A second copy of the same slip left
`∀ i < n . ∀ j < n . qz + i ≠ qx + j` one wire short at the TOP of the same band.

⚠⚠ THAT IS NOT A MISSING CONVENIENCE — IT MAKES THE ROW **FALSE**, NOT MERELY UNPROVABLE.  Two
bands demanding opposite bits at one wire make `Writer.proj` a PRODUCT containing
`proj w true * proj w false = 0`, so the whole projector vanishes and `satisfiesWriter` reads
`0 = ρ`.  `CorpusRail.satisfiesWriter_wire_collision_forces_zero` is that argument, machine-checked
and general.  Concretely: `qb + st*0 = qz + 0` forces `p`'s bit 0 to `false` in the `assumes`
(the `|2g⟩` band is written last), while the `ensures` demands both `bit(p,0)` and
`bit(cWordPG …, 0) = false` there.

★ THE ARTIFACT IS REPAIRED: all four blocks now say `∀ j < n + 1 . … ≠ qz + j` and
`∀ i < n + 1 . qz + i ≠ qx + j`, which is the form `qclaOutOfPlace`/`qclaInPlace`/`qclaCtrlInPlace`
— the CALLERS — had been stating all along.  The file was inconsistent with itself.
★ NO PROVED ROW MOVES: §23/§28/§35 were always stated with the honest `∀ j ≤ n` hypotheses, so the
repair CLOSES the gap between what the rows consume and what the blocks promise rather than
changing either.

⚠ THE REMAINING GAP, NAMED: a row's hypotheses are still written by hand beside the block instead
of being DERIVED from `SpecBlock.pre`, so nothing but this section stops the two drifting again.
Deriving them needs `SProp'.holds` elimination lemmas and is a corpus-wide change, not a CainXu
one. -/

/-- ⚠⚠ **THE OLD `requires` REALLY DID ADMIT A COLLIDING CONFIGURATION** — this is the refutation,
not a worry about one.  At `n = 2, lg = 1, qb = 0, st = 5, qz = 0, qx = 10, dim = 20, p = 1, g = 0`
every clause of `qclaCarry`'s former precondition holds AND `qb + st*0 = qz + 0`; the repaired
clause is the one that rejects it. -/
theorem cx_old_requires_admitted_a_carry_in_collision :
    -- every clause of the FORMER `requires`, at that instance …
    ((0 < 2 ∧ 0 < 5) ∧ (2 ^ 1 ≤ 2 ∧ 2 < 2 * 2 ^ 1)
      ∧ (∀ i < 2 - 1, ((1 >>> (i + 1)) % 2) * ((0 >>> (i + 1)) % 2) = 0)
      ∧ (∀ i < 2, ∀ j < 2, 0 + 5 * i ≠ 0 + j + 1)
      ∧ (∀ i < 2, ∀ j < 2, 0 + 5 * i ≠ 10 + j)
      ∧ (∀ i < 2, ∀ j < 2, 0 + i ≠ 10 + j)
      ∧ (0 + 5 * 2 ≤ 20 ∧ 0 + 2 + 1 ≤ 20 ∧ 10 + 2 ≤ 20))
    -- … and yet the `p` band's wire 0 IS the carry-in wire …
    ∧ 0 + 5 * 0 = 0 + 0
    -- … which the REPAIRED clause rejects.
    ∧ ¬ (∀ i < 2, ∀ j < 2 + 1, 0 + 5 * i ≠ 0 + j) := by
  decide


/-! ## §38 `qclaComputeInv` — THE SECOND ENCODING, AND THE COMPOSITE'S FRAME

⚠ THE INVERSE ROW IS THE ONE THAT NEEDS `computeGate_enc` (a `BasisFn` equality at EVERY wire),
where §35 needed only the CELLS: its `act` is `computeInvGate` applied to the POST encoding, and
the only cheap way to know that state is to say the forward circuit produced it.  §21 is the same
argument one band narrower. -/

/-- what `basisOf` makes of `cmpPost`. -/
def cmpEnc1 (n qa qb st qz qx uv pv zv : Nat) (B : BasisFn := fun _ => false) : BasisFn :=
  (strideWires qx 1 n).foldl (fun h w => setAt h w false)
    (writeBits (strideWires qz 1 (n + 1)) zv
      (writeBits (strideWires qb st n) pv
        (writeBits (strideWires qa st n) uv B)))

theorem cmpEnc1_qx {B : BasisFn} (n qa qb st qz qx uv pv zv w : Nat) (hw : w < n) :
    cmpEnc1 n qa qb st qz qx uv pv zv B (qx + w) = false := by
  refine foldl_setAtBit_mem false _ _ _ ?_
  simp only [strideWires, List.mem_map, List.mem_range]
  exact ⟨w, hw, by omega⟩

theorem cmpEnc1_qz {B : BasisFn} (n qa qb st qz qx uv pv zv j : Nat) (hj : j ≤ n)
    (hzx : ∀ w, w < n → ∀ i, i ≤ n → qx + w ≠ qz + i) :
    cmpEnc1 n qa qb st qz qx uv pv zv B (qz + j) = Nat.testBit zv j := by
  rw [cmpEnc1, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨w, hw, he⟩ := hmem
      exact hzx w hw j hj (by omega)),
    show qz + j = qz + 1 * j from by ring,
    writeBits_stride_at qz 1 zv (by omega) (n + 1) _ j (by omega)]

theorem cmpEnc1_qb {B : BasisFn} (n qa qb st qz qx uv pv zv i : Nat) (hst : 0 < st) (hi : i < n)
    (hbz : ∀ a, a < n → ∀ b, b ≤ n → qb + st * a ≠ qz + b)
    (hbx : ∀ a, a < n → ∀ w, w < n → qb + st * a ≠ qx + w) :
    cmpEnc1 n qa qb st qz qx uv pv zv B (qb + st * i) = Nat.testBit pv i := by
  rw [cmpEnc1, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨w, hw, he⟩ := hmem
      exact hbx i hi w hw (by omega)),
    writeBits_stride_off qz 1 zv (n + 1) _ (qb + st * i)
      (fun b hb he => hbz i hi b (by omega) (by omega)),
    writeBits_stride_at qb st pv hst n _ i hi]

theorem cmpEnc1_qa {B : BasisFn} (n qa qb st qz qx uv pv zv i : Nat) (hst : 0 < st) (hi : i < n)
    (hab : ∀ a, a < n → ∀ b, b < n → qa + st * a ≠ qb + st * b)
    (haz : ∀ a, a < n → ∀ b, b ≤ n → qa + st * a ≠ qz + b)
    (hax : ∀ a, a < n → ∀ w, w < n → qa + st * a ≠ qx + w) :
    cmpEnc1 n qa qb st qz qx uv pv zv B (qa + st * i) = Nat.testBit uv i := by
  rw [cmpEnc1, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨w, hw, he⟩ := hmem
      exact hax i hi w hw (by omega)),
    writeBits_stride_off qz 1 zv (n + 1) _ (qa + st * i)
      (fun b hb he => haz i hi b (by omega) (by omega)),
    writeBits_stride_off qb st pv n _ (qa + st * i)
      (fun b hb he => hab i hi b hb he),
    writeBits_stride_at qa st uv hst n _ i hi]

/-- ★ off all four bands both encodings are `false`, whatever the values are. -/
theorem cmpEnc1_off {B : BasisFn} (n qa qb st qz qx uv pv zv w : Nat)
    (ha : ∀ i, i < n → w ≠ qa + st * i)
    (hb : ∀ i, i < n → w ≠ qb + st * i)
    (hz : ∀ j, j ≤ n → w ≠ qz + j)
    (hx : ∀ v, v < n → w ≠ qx + v) :
    cmpEnc1 n qa qb st qz qx uv pv zv B w = B w := by
  rw [cmpEnc1, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨v, hv, he⟩ := hmem
      exact hx v hv (by omega)),
    writeBits_stride_off qz 1 zv (n + 1) _ w (fun j hj he => hz j (by omega) (by omega)),
    writeBits_stride_off qb st pv n _ w (fun i hi he => hb i hi he),
    writeBits_stride_off qa st uv n _ w (fun i hi he => ha i hi he)]

theorem cmpEnc0_off {B : BasisFn} (n qa qb st qz qx uv vv w : Nat)
    (ha : ∀ i, i < n → w ≠ qa + st * i)
    (hb : ∀ i, i < n → w ≠ qb + st * i)
    (hz : ∀ j, j ≤ n → w ≠ qz + j)
    (hx : ∀ v, v < n → w ≠ qx + v) :
    cmpEnc0 n qa qb st qz qx uv vv B w = B w := by
  rw [cmpEnc0, foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨v, hv, he⟩ := hmem
      exact hx v hv (by omega)),
    foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, he⟩ := hmem
      exact hz j (by omega) (by omega)),
    writeBits_stride_off qb st vv n _ w (fun i hi he => hb i hi he),
    writeBits_stride_off qa st uv n _ w (fun i hi he => ha i hi he)]

/-- ★ the composite touches only its own targets — the `qz` band above the carry-in, the `qb` band
above bit 0, and the `qx` scratch.  ⚠ `qa` IS NEVER A TARGET: it is all controls. -/
theorem computeGate_off (n lg qa qb st qz qx : Nat) (f : BasisFn) (w : Nat)
    (hz : ∀ j, 1 ≤ j → j ≤ n → w ≠ qz + j)
    (hb : ∀ i, 1 ≤ i → i < n → w ≠ qb + st * i)
    (hx : ∀ v, v < n → w ≠ qx + v) :
    Gate.applyNat (computeGate n lg qa qb st qz qx) f w = f w := by
  have hGpos : ∀ e k, 0 < 2 ^ (e + 1) * (k + 1) := by intro e k; positivity
  have hCpos : ∀ e r, 0 < 2 ^ e * (2 * r + 1) := by intro e r; positivity
  show Gate.applyNat (carryGate n lg qb st qz qx)
      (Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 1))
        (Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 n) f)) w = f w
  rw [carryGate_off n lg qb st qz qx _ w
      (fun t k hk => by
        rw [show qx + pBase n t + 1 + k = qx + (pBase n t + 1 + k) from by ring]
        exact hx (pBase n t + 1 + k)
          (by have := pBlock_lt_n n t (1 + k) (by omega); omega))
      (fun e k hk => hz _ (by have := hGpos e k; omega) (qz_target_fits n e k hk))
      (fun e r _ hfit => hz _ (by have := hCpos e r; omega) hfit),
    cxLevel_off (qa + st) st (qb + st) st _ w (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact hb (1 + k) (by omega) (by omega)),
    ccxLevel_off qa st qb st (qz + 1) 1 f w n (fun k hk => by
      rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]
      exact hz (1 + k) (by omega) (by omega))]

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE CIRCUIT TAKES ONE ENCODING TO THE OTHER**, at every wire.  ⚠ FIVE CASES now, not
four: `qa` joins the three bands of §21, and it is the one band the circuit only READS. -/
theorem computeGate_enc {B : BasisFn} (n lg qa qb st qz qx uv vv : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hu : uv < 2 ^ n) (hv : vv < 2 ^ n)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.applyNat (computeGate n lg qa qb st qz qx) (cmpEnc0 n qa qb st qz qx uv vv B)
      = cmpEnc1 n qa qb st qz qx uv (cmpP n uv vv) (bitWord (carryAtB uv vv) (n + 1)) B := by
  have hact := computeGate_action n lg qa qb st qz qx uv vv hst h1n hlo hhi hu hv
    hab haz hbz hax hbx hzx (cmpEnc0 n qa qb st qz qx uv vv B)
    (fun i hi => cmpEnc0_qa n qa qb st qz qx uv vv i hst hi hab haz hax)
    (fun i hi => cmpEnc0_qb n qa qb st qz qx uv vv i hst hi hbz hbx)
    (fun j hj => cmpEnc0_qz n qa qb st qz qx uv vv j hj hzx)
    (fun w hw => cmpEnc0_qx n qa qb st qz qx uv vv w hw)
  funext w
  by_cases hxc : ∃ v, v < n ∧ w = qx + v
  · obtain ⟨v, hv', rfl⟩ := hxc
    rw [hact.2.2.2 v hv', cmpEnc1_qx n qa qb st qz qx uv _ _ v hv']
  by_cases hzc : ∃ j, j ≤ n ∧ w = qz + j
  · obtain ⟨j, hj, rfl⟩ := hzc
    rw [hact.2.2.1 j hj, cmpEnc1_qz n qa qb st qz qx uv _ _ j hj hzx,
      testBit_bitWord (carryAtB uv vv) (n + 1) j (by omega)]
  by_cases hbc : ∃ i, i < n ∧ w = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := hbc
    rw [hact.2.1 i hi, cmpEnc1_qb n qa qb st qz qx uv _ _ i hst hi hbz hbx]
  by_cases hac : ∃ i, i < n ∧ w = qa + st * i
  · obtain ⟨i, hi, rfl⟩ := hac
    rw [hact.1 i hi, cmpEnc1_qa n qa qb st qz qx uv _ _ i hst hi hab haz hax]
  · -- ★ no band at all: the circuit never touches the wire and both encodings are `false`.
    simp only [not_exists, not_and] at hxc hzc hbc hac
    rw [computeGate_off n lg qa qb st qz qx _ w
        (fun j _ hj2 => hzc j hj2)
        (fun i _ hi => hbc i hi)
        (fun v hv' => hxc v hv'),
      cmpEnc0_off n qa qb st qz qx uv vv w (fun i hi => hac i hi) (fun i hi => hbc i hi)
        (fun j hj => hzc j hj) (fun v hv' => hxc v hv'),
      cmpEnc1_off n qa qb st qz qx uv _ _ w (fun i hi => hac i hi) (fun i hi => hbc i hi)
        (fun j hj => hzc j hj) (fun v hv' => hxc v hv')]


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
/-- ★★★★★★ **`qclaComputeInv` UNDOES `qclaCompute`, ON EVERY STATE.** -/
theorem computeInv_cancels (n lg qa qb st qz qx : Nat) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) (f : BasisFn) :
    Gate.applyNat (computeInvGate n lg qa qb st qz qx)
        (Gate.applyNat (computeGate n lg qa qb st qz qx) f) = f := by
  show Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 n)
      (Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 1))
        (Gate.applyNat (carryInvGate n lg qb st qz qx)
          (Gate.applyNat (carryGate n lg qb st qz qx)
            (Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 1))
              (Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 n) f))))) = f
  rw [carryInv_cancels n lg qb st qz qx hst hbx hbz hzx _,
    cxLevel_involutive (qa + st) st (qb + st) st hst (n - 1) (fun i hi j hj => by
      rw [show qa + st + st * i = qa + st * (1 + i) from by ring,
        show qb + st + st * j = qb + st * (1 + j) from by ring]
      exact hab (1 + i) (by omega) (1 + j) (by omega)) _,
    ccxLevel_involutive qa st qb st (qz + 1) 1 (by omega) n
      (fun i hi j hj => by
        rw [show qz + 1 + 1 * j = qz + (1 + j) from by ring]
        exact haz i hi (1 + j) (by omega))
      (fun i hi j hj => by
        rw [show qz + 1 + 1 * j = qz + (1 + j) from by ring]
        exact hbz i hi (1 + j) (by omega)) f]

/-- ★★★★★ **THE INVERSE ROW'S CONTENT, FOR FREE** — §38 and the cancellation, nothing else. -/
theorem computeInvGate_enc {B : BasisFn} (n lg qa qb st qz qx uv vv : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hu : uv < 2 ^ n) (hv : vv < 2 ^ n)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.applyNat (computeInvGate n lg qa qb st qz qx)
        (cmpEnc1 n qa qb st qz qx uv (cmpP n uv vv) (bitWord (carryAtB uv vv) (n + 1)) B)
      = cmpEnc0 n qa qb st qz qx uv vv B := by
  rw [← computeGate_enc n lg qa qb st qz qx uv vv hst h1n hlo hhi hu hv
    hab haz hbz hax hbx hzx]
  exact computeInv_cancels n lg qa qb st qz qx hst hab haz hbz hbx hzx _

theorem computeInvGate_wellTyped (dim n lg qa qb st qz qx : Nat) (hst : 0 < st) (h1n : 1 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (computeInvGate n lg qa qb st qz qx) := by
  have hwt := computeGate_wellTyped dim n lg qa qb st qz qx hst h1n had hbd hzd hxd
    hab haz hbz hbx hzx
  exact ⟨carryInvGate_wellTyped dim n lg qb st qz qx hst (by omega) hbd hzd hxd hbz hbx hzx,
    hwt.2.1, hwt.1⟩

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

qparmspec_def cxComputeInvReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaComputeInv"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxComputeInvReq_is_a_full_triple :
    (cxComputeInvReq.assumes.isSome && cxComputeInvReq.ensures.isSome) = true := rfl

/-- ⭐ THE TWO BLOCKS NAME THE SAME TWO WRITERS, SWAPPED — machine-checked, not asserted. -/
theorem cmpInv_binders : cxComputeInvReq.binders = cxComputeReq.binders := rfl

theorem cmpInv_assumes : cxComputeInvReq.assumes = some { ket := .w cmpPost } := rfl

theorem cmpInv_ensures : cxComputeInvReq.ensures = some { ket := .w cmpPre } := rfl


/-! ## §40 **THE `qclaComputeInv` ROW** — §35 with the two writers swapped -/

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaComputeInv` MEETS ITS SPEC.**

★ Its `assumes` IS `qclaCompute`'s `ensures` and vice versa (`cmpInv_assumes`/`cmpInv_ensures` pin
that against the parse), so §38's encoding equality and §39's cancellation are the whole content. -/
theorem qclaComputeInv_correct (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    specTriple cxComputeInvReq cxDefs (F + (2 * n + 2)) c dim
      (gateCom dim (computeInvGate n lg qa qb st qz qx)) := by
  have hwt := computeInvGate_wellTyped dim n lg qa qb st qz qx hst h1n had hbd hzd hxd
    hab haz hbz hbx hzx
  refine specTriple_of_basis_relabel cxComputeInvReq cxDefs (F + (2 * n + 2)) c dim _
    cmpPost cmpPre
    (fun c' => Gate.applyNat (computeInvGate n lg qa qb st qz qx)
      (basisOf cxDefs (F + (2 * n + 2)) c' cmpPost (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [cmpInv_binders, cmp_binders]
  intro ju hju jv hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have haa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqa]; rfl)
  have hbb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqb]; rfl)
  have hss : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hstv]; rfl)
  have hzz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqzv]; rfl)
  have hxx : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qx") = ((qx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqxv]; rfl)
  have huu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hvv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hu2 : ju < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + (2 * n + 2)) c _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hn))] at hju
    exact hju
  have hv2 : jv < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + (2 * n + 2)) _ _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjv
    exact hjv
  have hwa : Band.wires cxDefs (F + (2 * n + 2)) cc qcABand = strideWires qa st n := by
    rw [qcABand, wires_strided_q cxDefs (F + (2 * n + 2)) cc _ _ _ qa (qa + st * n) st
      (haa _) (valN_add _ _ _ _ _ qa (st * n) (haa _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qa + st * n - qa + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwb : Band.wires cxDefs (F + (2 * n + 2)) cc qcPBand = strideWires qb st n := by
    rw [qcPBand, wires_strided_q cxDefs (F + (2 * n + 2)) cc _ _ _ qb (qb + st * n) st
      (hbb _) (valN_add _ _ _ _ _ qb (st * n) (hbb _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qb + st * n - qb + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwz : Band.wires cxDefs (F + (2 * n + 2)) cc qcZBand = strideWires qz 1 (n + 1) := by
    rw [qcZBand, wires_range_q cxDefs (F + (2 * n + 2)) cc _ _ qz (qz + n + 1)
      (hzz _) (valN_add _ _ _ _ _ (qz + n) 1
        (valN_add _ _ _ _ _ qz n (hzz _) (hnn _)) (valN_lit _ _ _ _))]
    congr 1; omega
  have hwx : Band.wires cxDefs (F + (2 * n + 2)) cc qcXBand = strideWires qx 1 n := by
    rw [qcXBand, wires_range_q cxDefs (F + (2 * n + 2)) cc _ _ qx (qx + n)
      (hxx _) (valN_add _ _ _ _ _ qx n (hxx _) (hnn _))]
    congr 1; omega
  have hclr : ∀ f, SExpr.evalF cxDefs f cc ((SExpr.var "u").sub ((SExpr.var "u").mod (.lit 2)))
      = ((ju - ju % 2 : Nat) : ℂ) := fun f =>
    valN_sub _ _ _ _ _ ju (ju % 2) (huu f)
      (valN_mod _ _ _ _ _ ju 2 (huu f) (valN_lit _ _ _ _) (by omega)) (by omega)
  have hXor : toN (SExpr.evalF cxDefs (F + (2 * n + 2)) cc
      (SExpr.app "xorN"
        [.var "n", (SExpr.var "u").sub ((SExpr.var "u").mod (.lit 2)), .var "v"]))
      = cmpP n ju jv := by
    refine valN_toN ?_
    rw [show F + (2 * n + 2) = (F + n + 1) + (n + 1) from by omega]
    exact xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup (ju - ju % 2) jv n (F + n + 1)
      cc _ _ _ hnn hclr hvv
  have hCW : toN (SExpr.evalF cxDefs (F + (2 * n + 2)) cc
      (SExpr.app "carryWord" [.var "n", .var "u", .var "v"]))
      = bitWord (carryAtB ju jv) (n + 1) :=
    valN_toN (cx_carryWord_value ju jv n F cc _ _ _ (hnn _) (huu _) (hvv _))
  -- ★ the encoded input is the FORWARD row's output, and the circuit sends it back
  have hpre : basisOf cxDefs (F + (2 * n + 2)) cc cmpPost (fun _ => false)
      = cmpEnc1 n qa qb st qz qx ju (cmpP n ju jv)
          (bitWord (carryAtB ju jv) (n + 1)) := by
    simp only [basisOf, cmpPost, hwa, hwb, hwz, hwx, valN_toN (huu _), hXor, hCW, cmpEnc1]
  have hact : Gate.applyNat (computeInvGate n lg qa qb st qz qx)
      (basisOf cxDefs (F + (2 * n + 2)) cc cmpPost (fun _ => false))
      = cmpEnc0 n qa qb st qz qx ju jv := by
    rw [hpre]
    exact computeInvGate_enc n lg qa qb st qz qx ju jv hst h1n hlo hhi hu2 hv2
      hab haz hbz hax hbx hzx
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, cmpPre, hwa, hwb, hwz, hwx, valN_toN (huu _), valN_toN (hvv _),
      List.mem_append] at hq
    dsimp only
    rw [hact]
    rcases hq with ((hq | hq) | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qa st n r.2 dim hst hlt had, ?_⟩
      rw [hval]
      exact cmpEnc0_qa n qa qb st qz qx ju jv r.2 hst hlt hab haz hax
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n r.2 dim hst hlt hbd, ?_⟩
      rw [hval]
      exact cmpEnc0_qb n qa qb st qz qx ju jv r.2 hst hlt hbz hbx
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qz 1 (n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qz + 1 * r.2 = qz + r.2 from by ring]
      exact cmpEnc0_qz n qa qb st qz qx ju jv r.2 (by omega) hzx
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qx 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qx + 1 * r.2 = qx + r.2 from by ring]
      exact cmpEnc0_qx n qa qb st qz qx ju jv r.2 hlt
  · dsimp only
    exact c_eval_gateCom (computeInvGate n lg qa qb st qz qx) hwt _

theorem qclaComputeInv_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim n lg qa qb st qz qx : Nat) (env venv : VarEnv)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 14) env
          (Circ.call "qclaComputeInv"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
             GExpr.lit qx]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxComputeInvReq cxDefs (F + (2 * n + 2)) c dim C :=
  ⟨gateCom dim (computeInvGate n lg qa qb st qz qx),
   qclaComputeInv_lower dim n lg qa qb st qz qx G env venv,
   qclaComputeInv_correct F c dim n lg qa qb st qz qx hst h1n hlo hhi had hbd hzd hxd
     hab haz hbz hax hbx hzx hn hqa hqb hstv hqzv hqxv⟩

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at the same interleaved layout as §36. -/
theorem qclaComputeInv_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 110,
      (elabAt cxGadgets [] (G + 14) []
          (Circ.call "qclaComputeInv"
            [GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 1, GExpr.lit 2, GExpr.lit 100,
             GExpr.lit 20]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 110 [] 0 = some C
        ∧ specTriple cxComputeInvReq cxDefs (F + (2 * 4 + 2)) cmpCtx 110 C :=
  qclaComputeInv_spec_is_about_the_parsed_call F G cmpCtx 110 4 2 0 1 2 100 20 [] []
    (by omega) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega)
    (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
    (by intro i _ w _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
    rfl rfl rfl rfl rfl rfl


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

noncomputable def outOfPlaceGate (n lg qa qb st qz qx : Nat) : Gate :=
  Gate.seq (computeGate n lg qa qb st qz qx)
    (Gate.seq (cxLevel qb st qz 1 n)
      (Gate.seq (Gate.CX qa qz)
        (cxLevel (qa + st) st (qb + st) st (n - 1))))

theorem qclaSumOut_lower_gate (dim m qb st qz F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "qclaSumOut"
          [GExpr.lit m, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (cxLevel qb st qz 1 m)) := by
  have hel : elabAt cxGadgets [] (F + 3) env
      (Circ.call "qclaSumOut"
        [GExpr.lit m, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CX (GExpr.lit (qb + st * (0 + k))) (GExpr.lit (qz + (0 + k)))) (m - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (cxCell qb st qz 1) (fun k => ?_) m
  show some (Com.embedU (BaseUCom.CNOT (0 + (qb + st * (0 + k))) (0 + (qz + (0 + k))))) = _
  simp only [Nat.zero_add, cxCell, gateCom, Nat.one_mul]

set_option maxHeartbeats 4000000 in
theorem qclaOutOfPlace_lower (dim n lg qa qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 16) env
        (Circ.call "qclaOutOfPlace"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
           GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (outOfPlaceGate n lg qa qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 16) env
      (Circ.call "qclaOutOfPlace"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
         GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 14) env
            (Circ.call "qclaCompute"
              [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st,
               GExpr.lit qz, GExpr.lit qx]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 13) env
              (Circ.call "qclaSumOut"
                [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
                (MapExpr.gen (GExpr.var "#i"))))
            (Circ.seq
              (Circ.CX (GExpr.lit qa) (GExpr.lit qz))
              (elabAt cxGadgets [] (F + 12) env
                (Circ.call "qclaInitP"
                  [GExpr.lit (n - 1), GExpr.lit (qa + st), GExpr.lit (qb + st), GExpr.lit st]
                  (MapExpr.gen (GExpr.var "#i")))))) := rfl
  rw [hel, outOfPlaceGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCompute_lower dim n lg qa qb st qz qx F env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaSumOut_lower_gate dim n qb st qz (F + 10) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ ?_
    (qclaInitP_lower_gate dim (n - 1) (qa + st) (qb + st) st (F + 9) env venv)
  show some (Com.embedU (BaseUCom.CNOT (0 + qa) (0 + qz))) = _
  simp only [Nat.zero_add, gateCom]

theorem outOfPlaceGate_wellTyped (dim n lg qa qb st qz qx : Nat) (hst : 0 < st) (h1n : 1 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (outOfPlaceGate n lg qa qb st qz qx) := by
  have hcw := computeGate_wellTyped dim n lg qa qb st qz qx hst h1n had hbd hzd hxd
    hab haz hbz hbx hzx
  have haf : ∀ i, i < n → qa + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have hbf : ∀ i, i < n → qb + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  refine ⟨hcw, ?_, ?_, ?_⟩
  · refine cxLevel_wellTyped dim _ _ _ _ (by omega) _ (fun k hk => ?_)
    exact ⟨hbf k hk, by omega, by
      rw [show qz + 1 * k = qz + k from by ring]; exact hbz k hk k (by omega)⟩
  · exact ⟨by have := haf 0 (by omega); omega, by omega, by
      have := haz 0 (by omega) 0 (by omega); omega⟩
  · refine cxLevel_wellTyped dim _ _ _ _ (by omega) _ (fun k hk => ?_)
    refine ⟨?_, ?_, ?_⟩
    · rw [show qa + st + st * k = qa + st * (1 + k) from by ring]; exact haf _ (by omega)
    · rw [show qb + st + st * k = qb + st * (1 + k) from by ring]; exact hbf _ (by omega)
    · rw [show qa + st + st * k = qa + st * (1 + k) from by ring,
        show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact hab _ (by omega) _ (by omega)


/-! ## §42 WHAT `qclaOutOfPlace` COMPUTES

⚠⚠ **THE SUM BIT IS `c ⊕ u ⊕ v` AND THE TOP BIT IS THE CARRY-OUT** — `CarryAddBridge` is where
those become `Nat.testBit (u + v)`, and it does so by meeting `Adder.carry`, which the Arithmetic
rail already tied to addition.  NO NEW ARITHMETIC HAPPENS HERE. -/

set_option maxHeartbeats 8000000 in
theorem outOfPlaceGate_action (n lg qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (f0 : BasisFn)
    (ha0 : ∀ i, i < n → f0 (qa + st * i) = Nat.testBit u i)
    (hb0 : ∀ i, i < n → f0 (qb + st * i) = Nat.testBit v i)
    (hz0 : ∀ j, j ≤ n → f0 (qz + j) = false)
    (hx0 : ∀ w, w < n → f0 (qx + w) = false) :
    (∀ i, i < n →
        Gate.applyNat (outOfPlaceGate n lg qa qb st qz qx) f0 (qa + st * i) = Nat.testBit u i)
      ∧ (∀ i, i < n → Gate.applyNat (outOfPlaceGate n lg qa qb st qz qx) f0 (qb + st * i)
          = Nat.testBit v i)
      ∧ (∀ j, j ≤ n → Gate.applyNat (outOfPlaceGate n lg qa qb st qz qx) f0 (qz + j)
          = Nat.testBit (u + v) j)
      ∧ (∀ w, w < n →
          Gate.applyNat (outOfPlaceGate n lg qa qb st qz qx) f0 (qx + w) = false) := by
  have hc := computeGate_action n lg qa qb st qz qx u v hst h1n hlo hhi hu hv
    hab haz hbz hax hbx hzx f0 ha0 hb0 hz0 hx0
  set g1 : BasisFn := Gate.applyNat (computeGate n lg qa qb st qz qx) f0 with hg1
  set g2 : BasisFn := Gate.applyNat (cxLevel qb st qz 1 n) g1 with hg2
  set g3 : BasisFn := Gate.applyNat (Gate.CX qa qz) g2 with hg3
  -- ═══ STAGE 2: `qclaSumOut` xors the propagate word into the LOW `n` carry wires ═══
  have hct2 : ∀ i, i < n → ∀ k, k < n → qb + st * i ≠ qz + 1 * k := by
    intro i hi k hk
    rw [show qz + 1 * k = qz + k from by ring]
    exact hbz i hi k (by omega)
  have h2a : ∀ i, i < n → g2 (qa + st * i) = Nat.testBit u i := by
    intro i hi
    rw [hg2, cxLevel_off qb st qz 1 g1 _ n (fun k hk => by
      rw [show qz + 1 * k = qz + k from by ring]; exact haz i hi k (by omega))]
    exact hc.1 i hi
  have h2b : ∀ i, i < n → g2 (qb + st * i) = Nat.testBit (cmpP n u v) i := by
    intro i hi
    rw [hg2, cxLevel_off qb st qz 1 g1 _ n (fun k hk => by
      rw [show qz + 1 * k = qz + k from by ring]; exact hbz i hi k (by omega))]
    exact hc.2.1 i hi
  have h2x : ∀ w, w < n → g2 (qx + w) = false := by
    intro w hw
    rw [hg2, cxLevel_off qb st qz 1 g1 _ n (fun k hk => by
      rw [show qz + 1 * k = qz + k from by ring]; exact hzx w hw k (by omega))]
    exact hc.2.2.2 w hw
  have h2z : ∀ j, j < n →
      g2 (qz + j) = xor (carryAtB u v j) (Nat.testBit (cmpP n u v) j) := by
    intro j hj
    rw [hg2, show qz + j = qz + 1 * j from by ring,
      cxLevel_at qb st qz 1 (by omega) g1 n hct2 j hj,
      show qz + 1 * j = qz + j from by ring,
      hc.2.2.1 j (by omega), hc.2.1 j hj]
  have h2zn : g2 (qz + n) = carryAtB u v n := by
    rw [hg2, cxLevel_off qb st qz 1 g1 _ n (fun k hk => by
      rw [show qz + 1 * k = qz + k from by ring]; omega)]
    exact hc.2.2.1 n (by omega)
  -- ═══ STAGE 3: the lone `CX(qa, qz)`, which is where `u₀` reaches the sum ═══
  have h3off : ∀ w, w ≠ qz → g3 w = g2 w := by
    intro w hw
    rw [hg3]
    show update g2 qz (xor (g2 qz) (g2 qa)) w = _
    exact update_neq _ _ _ _ hw
  have h3z0 : g3 (qz + 0) = Nat.testBit (u + v) 0 := by
    rw [hg3, Nat.add_zero]
    show update g2 qz (xor (g2 qz) (g2 qa)) qz = _
    rw [update_eq, show qz = qz + 0 from by omega, h2z 0 (by omega),
      show (qa : Nat) = qa + st * 0 from by ring, h2a 0 (by omega),
      testBit_add_eq_carry_xor u v 0]
    -- ⚠ `cmpP`'s bit 0 IS `v₀` — the CX is exactly the missing `u₀`.
    rw [show Nat.testBit (cmpP n u v) 0 = Nat.testBit v 0 from by
      rw [cmpP, testBit_xorNN _ _ n 0 (by omega),
        show Nat.testBit (u - u % 2) 0 = false from by
          rw [show u - u % 2 = u / 2 * 2 ^ 1 from by omega, Nat.testBit_mul_two_pow]
          simp]
      simp]
    cases Nat.testBit u 0 <;> cases Nat.testBit v 0 <;> rfl
  -- ═══ STAGE 4: `qclaInitP` again, which restores `qb` to `v` ═══
  have hct4 : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qa + st + st * i ≠ qb + st + st * j := by
    intro i hi j hj
    rw [show qa + st + st * i = qa + st * (1 + i) from by ring,
      show qb + st + st * j = qb + st * (1 + j) from by ring]
    exact hab (1 + i) (by omega) (1 + j) (by omega)
  have hfin : Gate.applyNat (outOfPlaceGate n lg qa qb st qz qx) f0
      = Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 1)) g3 := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, fun w hw => ?_⟩
  · rw [hfin, cxLevel_off (qa + st) st (qb + st) st g3 _ (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact hab i hi (1 + k) (by omega)),
      h3off _ (by have := haz i hi 0 (by omega); omega)]
    exact h2a i hi
  · rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · -- ⚠ wire `qb` is NOT a target: the loop starts at index 1, so it still holds `cmpP`'s bit 0,
      --   which IS `v₀`.
      subst hi0
      rw [hfin, cxLevel_off (qa + st) st (qb + st) st g3 _ (n - 1) (fun k _ => by
          have : st * 0 = 0 := by ring
          omega),
        h3off _ (by have := hbz 0 (by omega) 0 (by omega); simp at this ⊢; omega),
        h2b 0 (by omega), cmpP, testBit_xorNN _ _ n 0 (by omega),
        show Nat.testBit (u - u % 2) 0 = false from by
          rw [show u - u % 2 = u / 2 * 2 ^ 1 from by omega, Nat.testBit_mul_two_pow]
          simp]
      simp
    · rw [hfin, show qb + st * i = qb + st + st * (i - 1) from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        cxLevel_at (qa + st) st (qb + st) st hst g3 (n - 1) hct4 (i - 1) (by omega),
        show qb + st + st * (i - 1) = qb + st * i from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        show qa + st + st * (i - 1) = qa + st * i from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        h3off _ (by have := hbz i hi 0 (by omega); omega),
        h3off _ (by have := haz i hi 0 (by omega); omega),
        h2b i hi, h2a i hi, testBit_cmpP n u v hu hv i hi0]
      cases Nat.testBit u i <;> cases Nat.testBit v i <;> rfl
  · have hzoff : ∀ k, k < n - 1 → qz + j ≠ qb + st + st * k := by
      intro k hk
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbz (1 + k) (by omega) j hj).symm
    rw [hfin, cxLevel_off (qa + st) st (qb + st) st g3 _ (n - 1) hzoff]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; exact h3z0
    · rw [h3off _ (by omega)]
      rcases Nat.lt_or_ge j n with hjn | hjn
      · rw [h2z j hjn, testBit_add_eq_carry_xor u v j, testBit_cmpP n u v hu hv j hj0]
        cases carryAtB u v j <;> cases Nat.testBit u j <;> cases Nat.testBit v j <;> rfl
      · rw [show j = n from by omega, h2zn, testBit_add_top u v n hu hv]
  · rw [hfin, cxLevel_off (qa + st) st (qb + st) st g3 _ (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbx (1 + k) (by omega) w hw).symm),
      h3off _ (by have := hzx w hw 0 (by omega); omega)]
    exact h2x w hw


/-! ## §43 **THE `qclaOutOfPlace` ROW** — `ensures |u + v⟩`

★ THE FUEL DROPS BACK TO `F + 2`.  §35 needed `F + (2n + 2)` because its `ensures` named
`carryWord`; this one names `u + v`, which is an SExpr `add` and costs no fuel at all.  ⇒ A ROW'S
FUEL IS A PROPERTY OF ITS `ensures` TEXT, NOT OF ITS CIRCUIT — the circuit here is strictly bigger
than `qclaCompute`'s. -/

def oopPost : Writer :=
  .tensor (.tensor (.tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand))
    (.ketE ((SExpr.var "u").add (.var "v")) qcZBand)) (.ketConst false qcXBand)

qparmspec_def cxOutOfPlaceReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaOutOfPlace"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxOutOfPlaceReq_is_a_full_triple :
    (cxOutOfPlaceReq.assumes.isSome && cxOutOfPlaceReq.ensures.isSome) = true := rfl

/-- ⭐ its `assumes` IS `qclaCompute`'s, byte for byte — machine-checked, not asserted. -/
theorem oop_assumes : cxOutOfPlaceReq.assumes = some { ket := .w cmpPre } := rfl

theorem oop_ensures : cxOutOfPlaceReq.ensures = some { ket := .w oopPost } := rfl

theorem oop_binders : cxOutOfPlaceReq.binders = cxComputeReq.binders := rfl

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaOutOfPlace` MEETS ITS SPEC — IT REALLY ADDS.**

⭐ This is the row the whole QCLA lane was for: Draper's carry-lookahead adder, as parsed from the
artifact, carrying `|u⟩|v⟩|0⟩|0⟩` to `|u⟩|v⟩|u + v⟩|0⟩` at every `n`, `st` and layout the block's
`requires` allows. -/
theorem qclaOutOfPlace_correct (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    specTriple cxOutOfPlaceReq cxDefs (F + 2) c dim
      (gateCom dim (outOfPlaceGate n lg qa qb st qz qx)) := by
  have hwt := outOfPlaceGate_wellTyped dim n lg qa qb st qz qx hst h1n had hbd hzd hxd
    hab haz hbz hbx hzx
  refine specTriple_of_basis_relabel cxOutOfPlaceReq cxDefs (F + 2) c dim _ cmpPre oopPost
    (fun c' => Gate.applyNat (outOfPlaceGate n lg qa qb st qz qx)
      (basisOf cxDefs (F + 2) c' cmpPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [oop_binders, cmp_binders]
  intro ju hju jv hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have haa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqa]; rfl)
  have hbb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqb]; rfl)
  have hss : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hstv]; rfl)
  have hzz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqzv]; rfl)
  have hxx : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qx") = ((qx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqxv]; rfl)
  have huu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hvv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hu2 : ju < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) c _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hn))] at hju
    exact hju
  have hv2 : jv < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjv
    exact hjv
  have hwa : Band.wires cxDefs (F + 2) cc qcABand = strideWires qa st n := by
    rw [qcABand, wires_strided_q cxDefs (F + 2) cc _ _ _ qa (qa + st * n) st
      (haa _) (valN_add _ _ _ _ _ qa (st * n) (haa _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qa + st * n - qa + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwb : Band.wires cxDefs (F + 2) cc qcPBand = strideWires qb st n := by
    rw [qcPBand, wires_strided_q cxDefs (F + 2) cc _ _ _ qb (qb + st * n) st
      (hbb _) (valN_add _ _ _ _ _ qb (st * n) (hbb _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qb + st * n - qb + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwz : Band.wires cxDefs (F + 2) cc qcZBand = strideWires qz 1 (n + 1) := by
    rw [qcZBand, wires_range_q cxDefs (F + 2) cc _ _ qz (qz + n + 1)
      (hzz _) (valN_add _ _ _ _ _ (qz + n) 1
        (valN_add _ _ _ _ _ qz n (hzz _) (hnn _)) (valN_lit _ _ _ _))]
    congr 1; omega
  have hwx : Band.wires cxDefs (F + 2) cc qcXBand = strideWires qx 1 n := by
    rw [qcXBand, wires_range_q cxDefs (F + 2) cc _ _ qx (qx + n)
      (hxx _) (valN_add _ _ _ _ _ qx n (hxx _) (hnn _))]
    congr 1; omega
  -- ★ the written value is an `add`, and an `add` costs no fuel
  have hSum : toN (SExpr.evalF cxDefs (F + 2) cc ((SExpr.var "u").add (.var "v")))
      = ju + jv := valN_toN (valN_add _ _ _ _ _ ju jv (huu _) (hvv _))
  have hpre : basisOf cxDefs (F + 2) cc cmpPre (fun _ => false)
      = cmpEnc0 n qa qb st qz qx ju jv := by
    simp only [basisOf, cmpPre, hwa, hwb, hwz, hwx, valN_toN (huu _), valN_toN (hvv _), cmpEnc0]
  have hact := outOfPlaceGate_action n lg qa qb st qz qx ju jv hst h1n hlo hhi hu2 hv2
    hab haz hbz hax hbx hzx (cmpEnc0 n qa qb st qz qx ju jv)
    (fun i hi => cmpEnc0_qa n qa qb st qz qx ju jv i hst hi hab haz hax)
    (fun i hi => cmpEnc0_qb n qa qb st qz qx ju jv i hst hi hbz hbx)
    (fun j hj => cmpEnc0_qz n qa qb st qz qx ju jv j hj hzx)
    (fun w hw => cmpEnc0_qx n qa qb st qz qx ju jv w hw)
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, oopPost, hwa, hwb, hwz, hwx, valN_toN (huu _), valN_toN (hvv _),
      hSum, List.mem_append] at hq
    dsimp only
    rw [hpre]
    rcases hq with ((hq | hq) | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qa st n r.2 dim hst hlt had, ?_⟩
      rw [hval]; exact hact.1 r.2 hlt
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n r.2 dim hst hlt hbd, ?_⟩
      rw [hval]; exact hact.2.1 r.2 hlt
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qz 1 (n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qz + 1 * r.2 = qz + r.2 from by ring]
      exact hact.2.2.1 r.2 (by omega)
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qx 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qx + 1 * r.2 = qx + r.2 from by ring]
      exact hact.2.2.2 r.2 hlt
  · dsimp only
    exact c_eval_gateCom (outOfPlaceGate n lg qa qb st qz qx) hwt _

theorem qclaOutOfPlace_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim n lg qa qb st qz qx : Nat) (env venv : VarEnv)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 16) env
          (Circ.call "qclaOutOfPlace"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
             GExpr.lit qx]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxOutOfPlaceReq cxDefs (F + 2) c dim C :=
  ⟨gateCom dim (outOfPlaceGate n lg qa qb st qz qx),
   qclaOutOfPlace_lower dim n lg qa qb st qz qx G env venv,
   qclaOutOfPlace_correct F c dim n lg qa qb st qz qx hst h1n hlo hhi had hbd hzd hxd
     hab haz hbz hax hbx hzx hn hqa hqb hstv hqzv hqxv⟩

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at the paper's interleaved layout. -/
theorem qclaOutOfPlace_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 110,
      (elabAt cxGadgets [] (G + 16) []
          (Circ.call "qclaOutOfPlace"
            [GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 1, GExpr.lit 2, GExpr.lit 100,
             GExpr.lit 20]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 110 [] 0 = some C
        ∧ specTriple cxOutOfPlaceReq cxDefs (F + 2) cmpCtx 110 C :=
  qclaOutOfPlace_spec_is_about_the_parsed_call F G cmpCtx 110 4 2 0 1 2 100 20 [] []
    (by omega) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega)
    (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
    (by intro i _ w _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
    rfl rfl rfl rfl rfl rfl

/-- ⚠⚠ ANTI-VACUITY, AT THE WITNESS'S OWN `n = 4`: the target band really holds the SUM, and at an
input whose carry crosses three positions.  `0b0111 + 0b0001 = 0b01000` — the top wire of the
`n + 1`-wide band is the carry-out, and it is SET. -/
theorem qclaOutOfPlace_witness_really_adds :
    (∀ j, j ≤ 4 → Nat.testBit (7 + 1) j = Nat.testBit 8 j) ∧ Nat.testBit (7 + 1) 3 = true := by
  refine ⟨fun j _ => rfl, by decide⟩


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

/-- ★ …and complementing twice is the identity, which is stage 8. -/
theorem testBit_ipW_ipW (n s i : Nat) :
    xor (Nat.testBit (ipW n s) i) (decide (i < n - 1)) = Nat.testBit s i := by
  rw [testBit_ipW]
  cases Nat.testBit s i <;> cases (decide (i < n - 1) : Bool) <;> rfl

/-- ⚠⚠ ANTI-VACUITY: `ipW` really flips, and really stops at `n - 1`.
`n = 4`, `s = 0b1010` ⇒ `ipW = 0b1101`: bits 0,1,2 flipped, bit 3 kept. -/
theorem ipW_is_not_the_identity : ipW 4 10 = 13 := by decide


/-! ## §46 WHAT `qclaInPlace` COMPUTES — one encoding equality, eight stages

⭐ **THE ANSWER IS ALREADY THERE AFTER STAGE 4.**  Stages 5–8 exist only to clear `qz`, and they
must do it WITHOUT `v`, which stage 4 overwrote.  §7 of `CarryTreeBasis` is why that is possible;
here it is spent, once, in `hZW`.

⚠ STAGE 7 IS THE ONLY ONE THAT CANNOT BE TRACKED BAND BY BAND.  `computeInvGate` is known only
through `computeInv_cancels`, which is an equality of WHOLE STATES — so this proof must produce a
full `BasisFn` equality (`hC`) at that point, and that is why every intermediate needs an `off`
fact and not just four band facts. -/

set_option maxHeartbeats 16000000 in
theorem inPlaceGate_action {B : BasisFn} (n lg qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.applyNat (inPlaceGate n lg qa qb st qz qx) (cmpEnc0 n qa qb st qz qx u v B)
      = cmpEnc1 n qa qb st qz qx u ((u + v) % 2 ^ n) 0 B := by
  obtain ⟨hlo', hhi'⟩ := lgIn_bounds n lg h2n hlo hhi
  set L : Nat := lgIn n lg with hL
  set s : Nat := (u + v) % 2 ^ n with hs
  set W : Nat := ipW n s with hW
  -- ★ the bits of `s` and of `W`, once
  have hsbit : ∀ i, i < n → Nat.testBit s i
      = xor (xor (carryAtB u v i) (Nat.testBit u i)) (Nat.testBit v i) := by
    intro i hi
    rw [hs, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    exact testBit_add_eq_carry_xor u v i
  have hWbit : ∀ i, i < n - 1 → Nat.testBit W i = !(Nat.testBit s i) := by
    intro i hi
    rw [hW, testBit_ipW]
    simp only [hi, decide_true]
    cases Nat.testBit s i <;> rfl
  -- ★★ THE TRICK, SPENT HERE: the carry of `(u, W)` IS the carry of `(u, v)` below `n - 1`.
  have hZW : ∀ j, j ≤ n - 1 → carryAtB u W j = carryAtB u v j :=
    carryAtB_congr_of_compl_sum u v W (n - 1) (fun i hi => by
      rw [hWbit i hi, hsbit i (by omega)])
  set f0 : BasisFn := cmpEnc0 n qa qb st qz qx u v B with hf0
  have h0a : ∀ i, i < n → f0 (qa + st * i) = Nat.testBit u i :=
    fun i hi => cmpEnc0_qa n qa qb st qz qx u v i hst hi hab haz hax
  have h0b : ∀ i, i < n → f0 (qb + st * i) = Nat.testBit v i :=
    fun i hi => cmpEnc0_qb n qa qb st qz qx u v i hst hi hbz hbx
  have h0z : ∀ j, j ≤ n → f0 (qz + j) = false :=
    fun j hj => cmpEnc0_qz n qa qb st qz qx u v j hj hzx
  have h0x : ∀ w, w < n → f0 (qx + w) = false :=
    fun w hw => cmpEnc0_qx n qa qb st qz qx u v w hw
  -- ═══ STAGE 1: `qclaInitG(n-1)` — the generate word ═══
  set f1 : BasisFn := Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 (n - 1)) f0 with hf1
  have hIGct : ∀ i, i < n → ∀ j, j < n - 1 → qa + st * i ≠ qz + 1 + 1 * j := by
    intro i hi j hj
    rw [show qz + 1 + 1 * j = qz + (1 + j) from by ring]
    exact haz i hi (1 + j) (by omega)
  have hIGdt : ∀ i, i < n → ∀ j, j < n - 1 → qb + st * i ≠ qz + 1 + 1 * j := by
    intro i hi j hj
    rw [show qz + 1 + 1 * j = qz + (1 + j) from by ring]
    exact hbz i hi (1 + j) (by omega)
  have h1a : ∀ i, i < n → f1 (qa + st * i) = Nat.testBit u i := fun i hi => by
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ (n - 1) (fun k hk => hIGct i hi k hk)]
    exact h0a i hi
  have h1b : ∀ i, i < n → f1 (qb + st * i) = Nat.testBit v i := fun i hi => by
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ (n - 1) (fun k hk => hIGdt i hi k hk)]
    exact h0b i hi
  have h1x : ∀ w, w < n → f1 (qx + w) = false := fun w hw => by
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ (n - 1) (fun k hk => by
      rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]
      exact hzx w hw (1 + k) (by omega))]
    exact h0x w hw
  have h1z : ∀ j, 1 ≤ j → j ≤ n - 1 →
      f1 (qz + j) = (Nat.testBit u (j - 1) && Nat.testBit v (j - 1)) := by
    intro j hj1 hj2
    rw [hf1, show qz + j = qz + 1 + 1 * (j - 1) from by omega,
      ccxLevel_at qa st qb st (qz + 1) 1 (by omega) f0 (n - 1)
        (fun i hi k hk => hIGct i (by omega) k hk)
        (fun i hi k hk => hIGdt i (by omega) k hk) (j - 1) (by omega),
      show qz + 1 + 1 * (j - 1) = qz + j from by omega, h0z j (by omega), Bool.false_xor,
      h0a (j - 1) (by omega), h0b (j - 1) (by omega)]
  have h1z0 : f1 (qz + 0) = false := by
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ (n - 1) (fun k _ => by omega)]
    exact h0z 0 (by omega)
  have h1zn : f1 (qz + n) = false := by
    rw [hf1, ccxLevel_off _ _ _ _ _ _ f0 _ (n - 1) (fun k hk => by omega)]
    exact h0z n (by omega)
  -- ═══ STAGE 2: `qclaInitP(n)` — FULL WIDTH, FROM INDEX 0 ═══
  set f2 : BasisFn := Gate.applyNat (cxLevel qa st qb st n) f1 with hf2
  have h2a : ∀ i, i < n → f2 (qa + st * i) = Nat.testBit u i := fun i hi => by
    rw [hf2, cxLevel_off qa st qb st f1 _ n (fun k hk => hab i hi k hk)]
    exact h1a i hi
  have h2z : ∀ j, j ≤ n → f2 (qz + j) = f1 (qz + j) := fun j hj => by
    rw [hf2, cxLevel_off qa st qb st f1 _ n (fun k hk => (hbz k hk j hj).symm)]
  have h2x : ∀ w, w < n → f2 (qx + w) = false := fun w hw => by
    rw [hf2, cxLevel_off qa st qb st f1 _ n (fun k hk => (hbx k hk w hw).symm)]
    exact h1x w hw
  have h2b : ∀ i, i < n → f2 (qb + st * i) = xor (Nat.testBit v i) (Nat.testBit u i) :=
    fun i hi => by
      rw [hf2, cxLevel_at qa st qb st hst f1 n hab i hi, h1b i hi, h1a i hi]
  -- ═══ STAGE 3: the carry tree, at width `n - 1` ═══
  set P : Nat := bitWord (fun i => xor (Nat.testBit v i) (Nat.testBit u i)) (n - 1) with hP
  set G : Nat := bitWord (fun i => Nat.testBit u i && Nat.testBit v i) (n - 1) with hG
  set f3 : BasisFn := Gate.applyNat (carryGate (n - 1) L qb st qz qx) f2 with hf3
  have hcarry := carryGate_action (n - 1) L qb st qz qx P G hst hlo' hhi' f2
    (fun i hi => by rw [h2b i (by omega), hP, testBit_bitWord _ (n - 1) i hi])
    (fun j hj1 hj2 => by
      rw [h2z j (by omega), h1z j hj1 hj2, hG, testBit_bitWord _ (n - 1) (j - 1) (by omega)])
    (fun w hw => h2x w (by omega))
    (fun i hi j hj => hbz i (by omega) j (by omega))
    (fun i hi w hw => hbx i (by omega) w (by omega))
    (fun w hw j hj => hzx w (by omega) j (by omega))
  -- ★ the two `qz` target families of the INNER tree fit inside `1 .. n-1`
  have hGpos : ∀ e k, 0 < 2 ^ (e + 1) * (k + 1) := by intro e k; positivity
  have hCpos : ∀ e r, 0 < 2 ^ e * (2 * r + 1) := by intro e r; positivity
  have hblkfit : ∀ t k, k < (n - 1) / 2 ^ (t + 1) - 1 → pBase (n - 1) t + 1 + k < n - 1 := by
    intro t k hk
    have := pBlock_lt_n (n - 1) t (1 + k) (by omega)
    omega
  have h3off : ∀ w, (∀ j, 1 ≤ j → j ≤ n - 1 → w ≠ qz + j) → (∀ y, y < n - 1 → w ≠ qx + y) →
      f3 w = f2 w := by
    intro w hz hx
    rw [hf3, carryGate_off (n - 1) L qb st qz qx f2 w
      (fun t k hk => by
        rw [show qx + pBase (n - 1) t + 1 + k = qx + (pBase (n - 1) t + 1 + k) from by ring]
        exact hx _ (hblkfit t k hk))
      (fun e k hk => hz _ (by have := hGpos e k; omega) (qz_target_fits (n - 1) e k hk))
      (fun e r _ hfit => hz _ (by have := hCpos e r; omega) hfit)]
  have h3a : ∀ i, i < n → f3 (qa + st * i) = Nat.testBit u i := fun i hi => by
    rw [h3off _ (fun j _ hj => haz i hi j (by omega)) (fun y hy => hax i hi y (by omega))]
    exact h2a i hi
  have h3b : ∀ i, i < n → f3 (qb + st * i) = xor (Nat.testBit v i) (Nat.testBit u i) :=
    fun i hi => by
      rw [h3off _ (fun j _ hj => hbz i hi j (by omega)) (fun y hy => hbx i hi y (by omega))]
      exact h2b i hi
  have h3x : ∀ w, w < n → f3 (qx + w) = false := fun w hw => by
    rcases Nat.lt_or_ge w (n - 1) with hw' | hw'
    · rw [hf3]; exact hcarry.2.2 w hw'
    · rw [h3off _ (fun j _ hj => (hzx w hw j (by omega))) (fun y hy => by
        intro he; omega)]
      exact h2x w hw
  have h3z : ∀ j, 1 ≤ j → j ≤ n - 1 → f3 (qz + j) = carryAtB u v j := by
    intro j hj1 hj2
    rw [hf3, hcarry.2.1 j hj1 hj2]
    refine cPG_eq_carryAtB_below u v P G (n - 1) (fun i hi => by
        rw [hG, testBit_bitWord _ (n - 1) i hi])
      (fun i _ hi => by
        rw [hP, testBit_bitWord _ (n - 1) i hi]; exact Bool.xor_comm _ _) j (by omega)
  have h3z0 : f3 (qz + 0) = false := by
    rw [h3off _ (fun j hj1 _ => by omega) (fun y hy => (hzx y (by omega) 0 (by omega)).symm),
      h2z 0 (by omega), h1z0]
  have h3zn : f3 (qz + n) = false := by
    rw [h3off _ (fun j _ hj => by omega) (fun y hy => (hzx y (by omega) n (by omega)).symm),
      h2z n (by omega), h1zn]
  -- ═══ STAGE 4: `qclaSumIn` — THE SUM LANDS ON `qb` ═══
  set f4 : BasisFn := Gate.applyNat (cxLevel (qz + 1) 1 (qb + st) st (n - 1)) f3 with hf4
  have hSIct : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qz + 1 + 1 * i ≠ qb + st + st * j := by
    intro i hi j hj
    rw [show qz + 1 + 1 * i = qz + (1 + i) from by ring,
      show qb + st + st * j = qb + st * (1 + j) from by ring]
    exact (hbz (1 + j) (by omega) (1 + i) (by omega)).symm
  have h4a : ∀ i, i < n → f4 (qa + st * i) = Nat.testBit u i := fun i hi => by
    rw [hf4, cxLevel_off _ _ _ _ f3 _ (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact hab i hi (1 + k) (by omega))]
    exact h3a i hi
  have h4z : ∀ j, j ≤ n → f4 (qz + j) = f3 (qz + j) := fun j hj => by
    rw [hf4, cxLevel_off _ _ _ _ f3 _ (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbz (1 + k) (by omega) j hj).symm)]
  have h4x : ∀ w, w < n → f4 (qx + w) = false := fun w hw => by
    rw [hf4, cxLevel_off _ _ _ _ f3 _ (n - 1) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbx (1 + k) (by omega) w hw).symm)]
    exact h3x w hw
  have h4b : ∀ i, i < n → f4 (qb + st * i) = Nat.testBit s i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [hf4, cxLevel_off _ _ _ _ f3 _ (n - 1) (fun k _ => by
          have : st * 0 = 0 := by ring
          omega),
        h3b 0 (by omega), hsbit 0 (by omega)]
      rw [show carryAtB u v 0 = false from rfl]
      cases Nat.testBit u 0 <;> cases Nat.testBit v 0 <;> rfl
    · rw [hf4, show qb + st * i = qb + st + st * (i - 1) from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        cxLevel_at (qz + 1) 1 (qb + st) st hst f3 (n - 1) hSIct (i - 1) (by omega),
        show qb + st + st * (i - 1) = qb + st * i from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        show qz + 1 + 1 * (i - 1) = qz + i from by omega,
        h3b i hi, h3z i (by omega) (by omega), hsbit i hi]
      cases carryAtB u v i <;> cases Nat.testBit u i <;> cases Nat.testBit v i <;> rfl
  -- ═══ STAGES 5 and 6: complement, then re-xor `u` — `qb` becomes `W` and then `W ⊕ u` ═══
  set f5 : BasisFn := Gate.applyNat (xLevel qb st (n - 1)) f4 with hf5
  have h5a : ∀ i, i < n → f5 (qa + st * i) = Nat.testBit u i := fun i hi => by
    rw [hf5, xLevel_off qb st f4 _ (n - 1) (fun k hk => hab i hi k (by omega))]
    exact h4a i hi
  have h5z : ∀ j, j ≤ n → f5 (qz + j) = f4 (qz + j) := fun j hj => by
    rw [hf5, xLevel_off qb st f4 _ (n - 1) (fun k hk => (hbz k (by omega) j hj).symm)]
  have h5x : ∀ w, w < n → f5 (qx + w) = false := fun w hw => by
    rw [hf5, xLevel_off qb st f4 _ (n - 1) (fun k hk => (hbx k (by omega) w hw).symm)]
    exact h4x w hw
  have h5b : ∀ i, i < n → f5 (qb + st * i) = Nat.testBit W i := by
    intro i hi
    rcases Nat.lt_or_ge i (n - 1) with hi' | hi'
    · rw [hf5, xLevel_at qb st hst f4 (n - 1) i hi', h4b i hi, hWbit i hi']
    · rw [hf5, xLevel_off qb st f4 _ (n - 1) (fun k hk => by
        intro he
        have : i = k := Nat.eq_of_mul_eq_mul_left hst (by omega)
        omega), h4b i hi, hW, testBit_ipW]
      simp only [show ¬ (i < n - 1) from by omega, decide_false, Bool.xor_false]
  set f6 : BasisFn := Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 2)) f5 with hf6
  have hIP2 : ∀ i, i < n - 2 → ∀ j, j < n - 2 → qa + st + st * i ≠ qb + st + st * j := by
    intro i hi j hj
    rw [show qa + st + st * i = qa + st * (1 + i) from by ring,
      show qb + st + st * j = qb + st * (1 + j) from by ring]
    exact hab (1 + i) (by omega) (1 + j) (by omega)
  have h6a : ∀ i, i < n → f6 (qa + st * i) = Nat.testBit u i := fun i hi => by
    rw [hf6, cxLevel_off _ _ _ _ f5 _ (n - 2) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact hab i hi (1 + k) (by omega))]
    exact h5a i hi
  have h6z : ∀ j, j ≤ n → f6 (qz + j) = f5 (qz + j) := fun j hj => by
    rw [hf6, cxLevel_off _ _ _ _ f5 _ (n - 2) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbz (1 + k) (by omega) j hj).symm)]
  have h6x : ∀ w, w < n → f6 (qx + w) = false := fun w hw => by
    rw [hf6, cxLevel_off _ _ _ _ f5 _ (n - 2) (fun k hk => by
      rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbx (1 + k) (by omega) w hw).symm)]
    exact h5x w hw
  have h6b : ∀ i, i < n → f6 (qb + st * i)
      = (if 1 ≤ i ∧ i < n - 1 then xor (Nat.testBit W i) (Nat.testBit u i)
         else Nat.testBit W i) := by
    intro i hi
    by_cases hcase : 1 ≤ i ∧ i < n - 1
    · obtain ⟨hi1, hi2⟩ := hcase
      rw [if_pos ⟨hi1, hi2⟩, hf6, show qb + st * i = qb + st + st * (i - 1) from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        cxLevel_at (qa + st) st (qb + st) st hst f5 (n - 2) hIP2 (i - 1) (by omega),
        show qb + st + st * (i - 1) = qb + st * i from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        show qa + st + st * (i - 1) = qa + st * i from by
          rw [show st * i = st * (1 + (i - 1)) from by congr 1; omega]; ring,
        h5b i hi, h5a i hi]
    · rw [if_neg hcase, hf6, cxLevel_off _ _ _ _ f5 _ (n - 2) (fun k hk => by
        rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
        intro he
        have : i = 1 + k := Nat.eq_of_mul_eq_mul_left hst (by omega)
        omega)]
      exact h5b i hi
  -- ★ …and OFF all four bands nothing has moved, which stage 7 needs
  have h6off : ∀ w, (∀ i, i < n → w ≠ qa + st * i) → (∀ i, i < n → w ≠ qb + st * i) →
      (∀ j, j ≤ n → w ≠ qz + j) → (∀ y, y < n → w ≠ qx + y) → f6 w = B w := by
    intro w ha hb hz hx
    rw [hf6, cxLevel_off _ _ _ _ f5 _ (n - 2) (fun k hk => by
        rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
        exact hb (1 + k) (by omega)),
      hf5, xLevel_off qb st f4 _ (n - 1) (fun k hk => hb k (by omega)),
      hf4, cxLevel_off _ _ _ _ f3 _ (n - 1) (fun k hk => by
        rw [show qb + st + st * k = qb + st * (1 + k) from by ring]
        exact hb (1 + k) (by omega)),
      h3off _ (fun j _ hj => hz j (by omega)) (fun y hy => hx y (by omega)),
      hf2, cxLevel_off qa st qb st f1 _ n (fun k hk => hb k hk),
      hf1, ccxLevel_off _ _ _ _ _ _ f0 _ (n - 1) (fun k hk => by
        rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]
        exact hz (1 + k) (by omega)), hf0]
    exact cmpEnc0_off n qa qb st qz qx u v w ha hb hz hx
  have h6zv : ∀ j, j ≤ n - 1 → f6 (qz + j) = carryAtB u v j := by
    intro j hj
    rw [h6z j (by omega), h5z j (by omega), h4z j (by omega)]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; rw [h3z0]; rfl
    · exact h3z j h0 hj
  have h6zn : f6 (qz + n) = false := by
    rw [h6z n le_rfl, h5z n le_rfl, h4z n le_rfl, h3zn]
  -- ═══ STAGE 7: `qclaComputeInv(n-1)` ═══
  -- ⚠ THE OPERANDS MUST BE MASKED.  `computeGate_action` wants both below `2^(n-1)`, and `u` is
  --   only below `2^n` — so the width-`n-1` stage sees `u % 2^(n-1)`, which agrees with `u` on
  --   every bit it reads.
  set u2 : Nat := u % 2 ^ (n - 1) with hu2
  set W2 : Nat := W % 2 ^ (n - 1) with hW2
  set h7 : BasisFn := cmpEnc1 n qa qb st qz qx u W 0 B with hh7
  have hu2b : ∀ i, i < n - 1 → Nat.testBit u2 i = Nat.testBit u i := by
    intro i hi; rw [hu2, Nat.testBit_mod_two_pow]; simp [hi]
  have hW2b : ∀ i, i < n - 1 → Nat.testBit W2 i = Nat.testBit W i := by
    intro i hi; rw [hW2, Nat.testBit_mod_two_pow]; simp [hi]
  have hact7 := computeGate_action (n - 1) L qa qb st qz qx u2 W2 hst (by omega) hlo' hhi'
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
    (fun i hi j hj => hab i (by omega) j (by omega))
    (fun i hi j hj => haz i (by omega) j (by omega))
    (fun i hi j hj => hbz i (by omega) j (by omega))
    (fun i hi y hy => hax i (by omega) y (by omega))
    (fun i hi y hy => hbx i (by omega) y (by omega))
    (fun y hy j hj => hzx y (by omega) j (by omega))
    h7
    (fun i hi => by
      rw [hh7, cmpEnc1_qa n qa qb st qz qx u W 0 i hst (by omega) hab haz hax, hu2b i hi])
    (fun i hi => by
      rw [hh7, cmpEnc1_qb n qa qb st qz qx u W 0 i hst (by omega) hbz hbx, hW2b i hi])
    (fun j hj => by
      rw [hh7, cmpEnc1_qz n qa qb st qz qx u W 0 j (by omega) hzx]; simp)
    (fun y hy => by rw [hh7, cmpEnc1_qx n qa qb st qz qx u W 0 y (by omega)])
  -- ★ off the width-`n-1` targets, the composite moves nothing
  have h7off : ∀ w, (∀ j, 1 ≤ j → j ≤ n - 1 → w ≠ qz + j) →
      (∀ i, 1 ≤ i → i < n - 1 → w ≠ qb + st * i) → (∀ y, y < n - 1 → w ≠ qx + y) →
      Gate.applyNat (computeGate (n - 1) L qa qb st qz qx) h7 w = h7 w :=
    fun w hz hb hx => computeGate_off (n - 1) L qa qb st qz qx h7 w hz hb hx
  have hC : Gate.applyNat (computeGate (n - 1) L qa qb st qz qx) h7 = f6 := by
    funext w
    by_cases hxc : ∃ y, y < n ∧ w = qx + y
    · obtain ⟨y, hy, rfl⟩ := hxc
      rw [h6x y hy]
      rcases Nat.lt_or_ge y (n - 1) with hy' | hy'
      · exact hact7.2.2.2 y hy'
      · rw [h7off _ (fun j _ hj => hzx y hy j (by omega))
            (fun i _ hi => (hbx i (by omega) y hy).symm)
            (fun z hz => by intro he; omega),
          hh7, cmpEnc1_qx n qa qb st qz qx u W 0 y hy]
    by_cases hzc : ∃ j, j ≤ n ∧ w = qz + j
    · obtain ⟨j, hj, rfl⟩ := hzc
      rcases Nat.lt_or_ge j n with hj' | hj'
      · rw [hact7.2.2.1 j (by omega), h6zv j (by omega),
          carryAtB_congr_below u W u2 W2 (n - 1) hu2b hW2b j (by omega)]
        exact hZW j (by omega)
      · rw [show j = n from by omega, h6zn,
          h7off _ (fun k _ hk => by omega) (fun i _ hi => (hbz i (by omega) n le_rfl).symm)
            (fun y hy => (hzx y (by omega) n le_rfl).symm),
          hh7, cmpEnc1_qz n qa qb st qz qx u W 0 n le_rfl hzx]
        simp
    by_cases hbc : ∃ i, i < n ∧ w = qb + st * i
    · obtain ⟨i, hi, rfl⟩ := hbc
      rw [h6b i hi]
      rcases Nat.lt_or_ge i (n - 1) with hi' | hi'
      · rw [hact7.2.1 i hi']
        rcases Nat.eq_zero_or_pos i with hi0 | hi0
        · subst hi0
          rw [if_neg (by omega), cmpP, testBit_xorNN _ _ (n - 1) 0 (by omega),
            show Nat.testBit (u2 - u2 % 2) 0 = false from by
              rw [show u2 - u2 % 2 = u2 / 2 * 2 ^ 1 from by omega, Nat.testBit_mul_two_pow]
              simp,
            hW2b 0 hi']
          simp
        · rw [if_pos ⟨hi0, hi'⟩,
            testBit_cmpP (n - 1) u2 W2 (Nat.mod_lt _ (Nat.two_pow_pos _))
              (Nat.mod_lt _ (Nat.two_pow_pos _)) i hi0, hu2b i hi', hW2b i hi']
          exact Bool.xor_comm _ _
      · rw [if_neg (by omega),
          h7off _ (fun j _ hj => hbz i hi j (by omega))
            (fun k _ hk => by
              intro he
              have : i = k := Nat.eq_of_mul_eq_mul_left hst (by omega)
              omega)
            (fun y hy => hbx i hi y (by omega)),
          hh7, cmpEnc1_qb n qa qb st qz qx u W 0 i hst hi hbz hbx]
    by_cases hac : ∃ i, i < n ∧ w = qa + st * i
    · obtain ⟨i, hi, rfl⟩ := hac
      rw [h6a i hi,
        h7off _ (fun j _ hj => haz i hi j (by omega))
          (fun k _ hk => hab i hi k (by omega)) (fun y hy => hax i hi y (by omega)),
        hh7, cmpEnc1_qa n qa qb st qz qx u W 0 i hst hi hab haz hax]
    · simp only [not_exists, not_and] at hxc hzc hbc hac
      rw [h6off w (fun i hi => hac i hi) (fun i hi => hbc i hi) (fun j hj => hzc j hj)
          (fun y hy => hxc y hy),
        h7off _ (fun j _ hj => hzc j (by omega)) (fun i _ hi => hbc i (by omega))
          (fun y hy => hxc y (by omega)),
        hh7, cmpEnc1_off n qa qb st qz qx u W 0 w (fun i hi => hac i hi) (fun i hi => hbc i hi)
          (fun j hj => hzc j hj) (fun y hy => hxc y hy)]
  have hcancel : Gate.applyNat (computeInvGate (n - 1) L qa qb st qz qx) f6 = h7 := by
    rw [← hC]
    exact computeInv_cancels (n - 1) L qa qb st qz qx hst
      (fun i hi j hj => hab i (by omega) j (by omega))
      (fun i hi j hj => haz i (by omega) j (by omega))
      (fun i hi j hj => hbz i (by omega) j (by omega))
      (fun i hi y hy => hbx i (by omega) y (by omega))
      (fun y hy j hj => hzx y (by omega) j (by omega)) h7
  -- ═══ STAGE 8: complement back ═══
  show Gate.applyNat (xLevel qb st (n - 1))
      (Gate.applyNat (computeInvGate (n - 1) L qa qb st qz qx) f6) = _
  rw [hcancel]
  funext w
  by_cases hbc : ∃ i, i < n ∧ w = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := hbc
    rw [cmpEnc1_qb n qa qb st qz qx u s 0 i hst hi hbz hbx]
    rcases Nat.lt_or_ge i (n - 1) with hi' | hi'
    · rw [xLevel_at qb st hst h7 (n - 1) i hi', hh7,
        cmpEnc1_qb n qa qb st qz qx u W 0 i hst hi hbz hbx, hWbit i hi']
      cases Nat.testBit s i <;> rfl
    · rw [xLevel_off qb st h7 _ (n - 1) (fun k hk => by
          intro he
          have : i = k := Nat.eq_of_mul_eq_mul_left hst (by omega)
          omega),
        hh7, cmpEnc1_qb n qa qb st qz qx u W 0 i hst hi hbz hbx, hW, testBit_ipW]
      simp only [show ¬ (i < n - 1) from by omega, decide_false, Bool.xor_false]
  · simp only [not_exists, not_and] at hbc
    rw [xLevel_off qb st h7 _ (n - 1) (fun k hk => hbc k (by omega)), hh7]
    by_cases hac : ∃ i, i < n ∧ w = qa + st * i
    · obtain ⟨i, hi, rfl⟩ := hac
      rw [cmpEnc1_qa n qa qb st qz qx u W 0 i hst hi hab haz hax,
        cmpEnc1_qa n qa qb st qz qx u s 0 i hst hi hab haz hax]
    by_cases hzc : ∃ j, j ≤ n ∧ w = qz + j
    · obtain ⟨j, hj, rfl⟩ := hzc
      rw [cmpEnc1_qz n qa qb st qz qx u W 0 j hj hzx,
        cmpEnc1_qz n qa qb st qz qx u s 0 j hj hzx]
    by_cases hxc : ∃ y, y < n ∧ w = qx + y
    · obtain ⟨y, hy, rfl⟩ := hxc
      rw [cmpEnc1_qx n qa qb st qz qx u W 0 y hy, cmpEnc1_qx n qa qb st qz qx u s 0 y hy]
    · simp only [not_exists, not_and] at hac hzc hxc
      rw [cmpEnc1_off n qa qb st qz qx u W 0 w (fun i hi => hac i hi) (fun i hi => hbc i hi)
          (fun j hj => hzc j hj) (fun y hy => hxc y hy),
        cmpEnc1_off n qa qb st qz qx u s 0 w (fun i hi => hac i hi) (fun i hi => hbc i hi)
          (fun j hj => hzc j hj) (fun y hy => hxc y hy)]


/-! ## §47 **THE `qclaInPlace` ROW** — `ensures |(u + v) % 2^n⟩` ON THE OPERAND BAND -/

theorem inPlaceGate_wellTyped (dim n lg qa qb st qz qx : Nat) (hst : 0 < st) (h2n : 2 < n)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (inPlaceGate n lg qa qb st qz qx) := by
  obtain ⟨hlo', hhi'⟩ := lgIn_bounds n lg h2n hlo hhi
  have h0d : 0 < dim := by omega
  have haf : ∀ i, i < n → qa + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have hbf : ∀ i, i < n → qb + st * i < dim := by
    intro i hi
    have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    omega
  have hcw := computeInvGate_wellTyped dim (n - 1) (lgIn n lg) qa qb st qz qx hst (by omega)
    (by have := haf (n - 1) (by omega); omega) (by have := hbf (n - 1) (by omega); omega)
    (by omega) (by omega)
    (fun i hi j hj => hab i (by omega) j (by omega))
    (fun i hi j hj => haz i (by omega) j (by omega))
    (fun i hi j hj => hbz i (by omega) j (by omega))
    (fun i hi w hw => hbx i (by omega) w (by omega))
    (fun w hw j hj => hzx w (by omega) j (by omega))
  have hxl : Gate.WellTyped dim (xLevel qb st (n - 1)) :=
    xLevel_wellTyped dim qb st h0d (n - 1) (fun k hk => hbf k (by omega))
  refine ⟨?_, ?_, ?_, ?_, hxl, ?_, hcw, hxl⟩
  · -- `qclaInitG(n - 1)`
    refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
    refine ⟨haf k (by omega), hbf k (by omega), ?_, hab k (by omega) k (by omega), ?_, ?_⟩
    · rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]; omega
    · rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]
      exact haz k (by omega) (1 + k) (by omega)
    · rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]
      exact hbz k (by omega) (1 + k) (by omega)
  · -- `qclaInitP(n)`
    refine cxLevel_wellTyped dim _ _ _ _ h0d _ (fun k hk => ?_)
    exact ⟨haf k hk, hbf k hk, hab k hk k hk⟩
  · -- `qclaCarry(n - 1)`
    exact carryGate_wellTyped dim (n - 1) (lgIn n lg) qb st qz qx hst (by omega)
      (by have := hbf (n - 1) (by omega); omega) (by omega) (by omega)
      (fun i hi j hj => hbz i (by omega) j (by omega))
      (fun i hi w hw => hbx i (by omega) w (by omega))
      (fun w hw j hj => hzx w (by omega) j (by omega))
  · -- `qclaSumIn(n - 1)`
    refine cxLevel_wellTyped dim _ _ _ _ h0d _ (fun k hk => ?_)
    refine ⟨by rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring]; omega, ?_, ?_⟩
    · rw [show qb + st + st * k = qb + st * (1 + k) from by ring]; exact hbf _ (by omega)
    · rw [show qz + 1 + 1 * k = qz + (1 + k) from by ring,
        show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact (hbz (1 + k) (by omega) (1 + k) (by omega)).symm
  · -- `qclaInitP(n - 2)`
    refine cxLevel_wellTyped dim _ _ _ _ h0d _ (fun k hk => ?_)
    refine ⟨?_, ?_, ?_⟩
    · rw [show qa + st + st * k = qa + st * (1 + k) from by ring]; exact haf _ (by omega)
    · rw [show qb + st + st * k = qb + st * (1 + k) from by ring]; exact hbf _ (by omega)
    · rw [show qa + st + st * k = qa + st * (1 + k) from by ring,
        show qb + st + st * k = qb + st * (1 + k) from by ring]
      exact hab _ (by omega) _ (by omega)

def ipPost : Writer :=
  .tensor (.tensor (.tensor (.ketE (.var "u") qcABand)
      (.ketE (SExpr.mod ((SExpr.var "u").add (.var "v")) ((SExpr.lit 2).pow (.var "n")))
        qcPBand))
    (.ketConst false qcZBand)) (.ketConst false qcXBand)

qparmspec_def cxInPlaceReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaInPlace"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxInPlaceReq_is_a_full_triple :
    (cxInPlaceReq.assumes.isSome && cxInPlaceReq.ensures.isSome) = true := rfl

/-- ⭐ its `assumes` is `qclaCompute`'s and `qclaOutOfPlace`'s, byte for byte. -/
theorem ip_assumes : cxInPlaceReq.assumes = some { ket := .w cmpPre } := rfl

theorem ip_ensures : cxInPlaceReq.ensures = some { ket := .w ipPost } := rfl

theorem ip_binders : cxInPlaceReq.binders = cxComputeReq.binders := rfl

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaInPlace` MEETS ITS SPEC — DRAPER'S IN-PLACE ADDER.**

⭐ The sum lands on the OPERAND band, and the `n + 1` carry ancillas come back to `|0⟩` — which is
the whole point of the gadget and the only reason it can appear inside a modular exponentiation. -/
theorem qclaInPlace_correct (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    specTriple cxInPlaceReq cxDefs (F + 2) c dim
      (gateCom dim (inPlaceGate n lg qa qb st qz qx)) := by
  have hwt := inPlaceGate_wellTyped dim n lg qa qb st qz qx hst h2n hlo hhi had hbd hzd hxd
    hab haz hbz hbx hzx
  refine specTriple_of_basis_relabel cxInPlaceReq cxDefs (F + 2) c dim _ cmpPre ipPost
    (fun c' => Gate.applyNat (inPlaceGate n lg qa qb st qz qx)
      (basisOf cxDefs (F + 2) c' cmpPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [ip_binders, cmp_binders]
  intro ju hju jv hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have haa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqa]; rfl)
  have hbb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqb]; rfl)
  have hss : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hstv]; rfl)
  have hzz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqzv]; rfl)
  have hxx : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qx") = ((qx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqxv]; rfl)
  have huu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hvv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hu2 : ju < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) c _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hn))] at hju
    exact hju
  have hv2 : jv < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjv
    exact hjv
  have hwa : Band.wires cxDefs (F + 2) cc qcABand = strideWires qa st n := by
    rw [qcABand, wires_strided_q cxDefs (F + 2) cc _ _ _ qa (qa + st * n) st
      (haa _) (valN_add _ _ _ _ _ qa (st * n) (haa _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qa + st * n - qa + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwb : Band.wires cxDefs (F + 2) cc qcPBand = strideWires qb st n := by
    rw [qcPBand, wires_strided_q cxDefs (F + 2) cc _ _ _ qb (qb + st * n) st
      (hbb _) (valN_add _ _ _ _ _ qb (st * n) (hbb _)
        (valN_mul _ _ _ _ _ st n (hss _) (hnn _))) (hss _) hst,
      show qb + st * n - qb + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hwz : Band.wires cxDefs (F + 2) cc qcZBand = strideWires qz 1 (n + 1) := by
    rw [qcZBand, wires_range_q cxDefs (F + 2) cc _ _ qz (qz + n + 1)
      (hzz _) (valN_add _ _ _ _ _ (qz + n) 1
        (valN_add _ _ _ _ _ qz n (hzz _) (hnn _)) (valN_lit _ _ _ _))]
    congr 1; omega
  have hwx : Band.wires cxDefs (F + 2) cc qcXBand = strideWires qx 1 n := by
    rw [qcXBand, wires_range_q cxDefs (F + 2) cc _ _ qx (qx + n)
      (hxx _) (valN_add _ _ _ _ _ qx n (hxx _) (hnn _))]
    congr 1; omega
  have hSum : toN (SExpr.evalF cxDefs (F + 2) cc
      (SExpr.mod ((SExpr.var "u").add (.var "v")) ((SExpr.lit 2).pow (.var "n"))))
      = (ju + jv) % 2 ^ n :=
    valN_toN (valN_mod _ _ _ _ _ (ju + jv) (2 ^ n)
      (valN_add _ _ _ _ _ ju jv (huu _) (hvv _))
      (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _)) (Nat.two_pow_pos n))
  have hpre : basisOf cxDefs (F + 2) cc cmpPre (fun _ => false)
      = cmpEnc0 n qa qb st qz qx ju jv := by
    simp only [basisOf, cmpPre, hwa, hwb, hwz, hwx, valN_toN (huu _), valN_toN (hvv _), cmpEnc0]
  have hact : Gate.applyNat (inPlaceGate n lg qa qb st qz qx)
      (basisOf cxDefs (F + 2) cc cmpPre (fun _ => false))
      = cmpEnc1 n qa qb st qz qx ju ((ju + jv) % 2 ^ n) 0 := by
    rw [hpre]
    exact inPlaceGate_action n lg qa qb st qz qx ju jv hst h2n hlo hhi hu2 hv2
      hab haz hbz hax hbx hzx
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, ipPost, hwa, hwb, hwz, hwx, valN_toN (huu _), hSum,
      List.mem_append] at hq
    dsimp only
    rw [hact]
    rcases hq with ((hq | hq) | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qa st n r.2 dim hst hlt had, ?_⟩
      rw [hval]
      exact cmpEnc1_qa n qa qb st qz qx ju _ 0 r.2 hst hlt hab haz hax
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n r hr
      subst hre
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n r.2 dim hst hlt hbd, ?_⟩
      rw [hval]
      exact cmpEnc1_qb n qa qb st qz qx ju _ 0 r.2 hst hlt hbz hbx
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qz 1 (n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qz + 1 * r.2 = qz + r.2 from by ring,
        cmpEnc1_qz n qa qb st qz qx ju _ 0 r.2 (by omega) hzx]
      simp
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qx 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qx + 1 * r.2 = qx + r.2 from by ring]
      exact cmpEnc1_qx n qa qb st qz qx ju _ 0 r.2 hlt
  · dsimp only
    exact c_eval_gateCom (inPlaceGate n lg qa qb st qz qx) hwt _

theorem qclaInPlace_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim n lg qa qb st qz qx : Nat) (env venv : VarEnv)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 22) env
          (Circ.call "qclaInPlace"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit qa, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
             GExpr.lit qx]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxInPlaceReq cxDefs (F + 2) c dim C :=
  ⟨gateCom dim (inPlaceGate n lg qa qb st qz qx),
   qclaInPlace_lower dim n lg qa qb st qz qx G env venv,
   qclaInPlace_correct F c dim n lg qa qb st qz qx hst h2n hlo hhi had hbd hzd hxd
     hab haz hbz hax hbx hzx hn hqa hqb hstv hqzv hqxv⟩

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at the paper's interleaved layout. -/
theorem qclaInPlace_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 110,
      (elabAt cxGadgets [] (G + 22) []
          (Circ.call "qclaInPlace"
            [GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 1, GExpr.lit 2, GExpr.lit 100,
             GExpr.lit 20]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 110 [] 0 = some C
        ∧ specTriple cxInPlaceReq cxDefs (F + 2) cmpCtx 110 C :=
  qclaInPlace_spec_is_about_the_parsed_call F G cmpCtx 110 4 2 0 1 2 100 20 [] []
    (by omega) (by omega) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega)
    (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
    (by intro i _ w _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
    rfl rfl rfl rfl rfl rfl

/-- ⚠⚠ ANTI-VACUITY, AT THE WITNESS'S OWN `n = 4`: the adder WRAPS, which is the whole difference
between this row and `qclaOutOfPlace`'s.  `0b1111 + 0b0011 = 0b10010`, and mod `2^4` that is
`0b0010` — so the answer is NOT `u + v`, and a row that had confused the two would be red here. -/
theorem qclaInPlace_witness_really_wraps :
    (15 + 3) % 2 ^ 4 = 2 ∧ (15 + 3) ≠ 2 := by
  refine ⟨by decide, by decide⟩

/-- ★ `cmpEnc1` with a ZERO target word IS `cmpEnc0`.  ⚠ The two write the `qz` band differently —
`writeBits … 0` against `foldl setAt false` — so this is a `funext`, not a `rfl`, and it is what
lets the whole chain be stated in ONE encoding. -/
theorem cmpEnc1_zero_eq_cmpEnc0 (n qa qb st qz qx uv pv : Nat) (B : BasisFn) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    cmpEnc1 n qa qb st qz qx uv pv 0 B = cmpEnc0 n qa qb st qz qx uv pv B := by
  funext w
  by_cases hxc : ∃ y, y < n ∧ w = qx + y
  · obtain ⟨y, hy, rfl⟩ := hxc
    rw [cmpEnc1_qx n qa qb st qz qx uv pv 0 y hy, cmpEnc0_qx n qa qb st qz qx uv pv y hy]
  by_cases hzc : ∃ j, j ≤ n ∧ w = qz + j
  · obtain ⟨j, hj, rfl⟩ := hzc
    rw [cmpEnc1_qz n qa qb st qz qx uv pv 0 j hj hzx,
      cmpEnc0_qz n qa qb st qz qx uv pv j hj hzx]
    simp
  by_cases hbc : ∃ i, i < n ∧ w = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := hbc
    rw [cmpEnc1_qb n qa qb st qz qx uv pv 0 i hst hi hbz hbx,
      cmpEnc0_qb n qa qb st qz qx uv pv i hst hi hbz hbx]
  by_cases hac : ∃ i, i < n ∧ w = qa + st * i
  · obtain ⟨i, hi, rfl⟩ := hac
    rw [cmpEnc1_qa n qa qb st qz qx uv pv 0 i hst hi hab haz hax,
      cmpEnc0_qa n qa qb st qz qx uv pv i hst hi hab haz hax]
  · simp only [not_exists, not_and] at hxc hzc hbc hac
    rw [cmpEnc1_off n qa qb st qz qx uv pv 0 w (fun i hi => hac i hi) (fun i hi => hbc i hi)
        (fun j hj => hzc j hj) (fun y hy => hxc y hy),
      cmpEnc0_off n qa qb st qz qx uv pv w (fun i hi => hac i hi) (fun i hi => hbc i hi)
        (fun j hj => hzc j hj) (fun y hy => hxc y hy)]


/-! ## §48 THE ADDER IS THE IDENTITY ON AN ALL-ZERO BLOCK

⭐ **THIS IS WHAT MAKES A RUNWAY LOOP TRACTABLE WITHOUT A FRAME LEMMA.**  `qclaRunwayAdd` runs the
piece adder on EVERY piece, but its row names only ONE piece's bands — and `basisOf` pads every
wire the writer does not name with `|0⟩`.  So every OTHER trip runs on a block that is entirely
zero, where the adder computes `(0 + 0) mod 2ⁿ = 0` and writes back what was already there.

★ No frame lemma, no locality argument: the other trips are literally the identity ON THIS INPUT,
which `ascGate_only_trip` then turns into "the loop IS its `p`-th trip". -/

/-- ★ writing zeros over wires that are already zero is the identity. -/
theorem cmpEnc0_zero_eq_base (n qa qb st qz qx : Nat) (B : BasisFn) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ y, y < n → qa + st * i ≠ qx + y)
    (hbx : ∀ i, i < n → ∀ y, y < n → qb + st * i ≠ qx + y)
    (hzx : ∀ y, y < n → ∀ j, j ≤ n → qx + y ≠ qz + j)
    (hBa : ∀ i, i < n → B (qa + st * i) = false)
    (hBb : ∀ i, i < n → B (qb + st * i) = false)
    (hBz : ∀ j, j ≤ n → B (qz + j) = false)
    (hBx : ∀ y, y < n → B (qx + y) = false) :
    cmpEnc0 n qa qb st qz qx 0 0 B = B := by
  funext w
  by_cases hxc : ∃ y, y < n ∧ w = qx + y
  · obtain ⟨y, hy, rfl⟩ := hxc
    rw [cmpEnc0_qx n qa qb st qz qx 0 0 y hy, hBx y hy]
  by_cases hzc : ∃ j, j ≤ n ∧ w = qz + j
  · obtain ⟨j, hj, rfl⟩ := hzc
    rw [cmpEnc0_qz n qa qb st qz qx 0 0 j hj hzx, hBz j hj]
  by_cases hbc : ∃ i, i < n ∧ w = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := hbc
    rw [cmpEnc0_qb n qa qb st qz qx 0 0 i hst hi hbz hbx, hBb i hi]
    simp
  by_cases hac : ∃ i, i < n ∧ w = qa + st * i
  · obtain ⟨i, hi, rfl⟩ := hac
    rw [cmpEnc0_qa n qa qb st qz qx 0 0 i hst hi hab haz hax, hBa i hi]
    simp
  · simp only [not_exists, not_and] at hxc hzc hbc hac
    exact cmpEnc0_off n qa qb st qz qx 0 0 w (fun i hi => hac i hi) (fun i hi => hbc i hi)
      (fun j hj => hzc j hj) (fun y hy => hxc y hy)

/-- ★★★★★★ **`qclaInPlace` IS THE IDENTITY ON A BLOCK THAT IS ALL ZERO.** -/
theorem inPlaceGate_id_on_zero (n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ y, y < n → qa + st * i ≠ qx + y)
    (hbx : ∀ i, i < n → ∀ y, y < n → qb + st * i ≠ qx + y)
    (hzx : ∀ y, y < n → ∀ j, j ≤ n → qx + y ≠ qz + j)
    (f : BasisFn)
    (hfa : ∀ i, i < n → f (qa + st * i) = false)
    (hfb : ∀ i, i < n → f (qb + st * i) = false)
    (hfz : ∀ j, j ≤ n → f (qz + j) = false)
    (hfx : ∀ y, y < n → f (qx + y) = false) :
    Gate.applyNat (inPlaceGate n lg qa qb st qz qx) f = f := by
  have h0 : cmpEnc0 n qa qb st qz qx 0 0 f = f :=
    cmpEnc0_zero_eq_base n qa qb st qz qx f hst hab haz hbz hax hbx hzx hfa hfb hfz hfx
  calc Gate.applyNat (inPlaceGate n lg qa qb st qz qx) f
      = Gate.applyNat (inPlaceGate n lg qa qb st qz qx)
          (cmpEnc0 n qa qb st qz qx 0 0 f) := by rw [h0]
    _ = cmpEnc1 n qa qb st qz qx 0 ((0 + 0) % 2 ^ n) 0 f :=
          inPlaceGate_action n lg qa qb st qz qx 0 0 hst h2n hlo hhi
            (Nat.two_pow_pos n) (Nat.two_pow_pos n) hab haz hbz hax hbx hzx
    _ = cmpEnc0 n qa qb st qz qx 0 0 f := by
          rw [show (0 + 0) % 2 ^ n = 0 from by simp]
          exact cmpEnc1_zero_eq_cmpEnc0 n qa qb st qz qx 0 0 f hst hab haz hbz hax hbx hzx
    _ = f := h0

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
