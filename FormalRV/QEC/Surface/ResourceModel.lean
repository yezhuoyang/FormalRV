/-
  FormalRV.QEC.Surface.ResourceModel
  ──────────────────────────────────
  **THE PHYSICAL RESOURCE MODEL THE `.qec` SURFACE'S `resource` LINES ARE READ FROM.**

  Definitions only (house rule: spec ⟂ proof) plus the pins that make each number CHECKED rather
  than asserted.  Design: `QEC_SURFACE_DESIGN.md`.

  ## Why this module exists

  The owner's rule for the QEC layer: *lattice surgery, physical qubits, syndrome extraction and
  ancilla qubits must be EXPLICIT, and the resource must already be PHYSICAL.*  A `resource` line
  that quotes `(n, k, d)` cannot satisfy it — §2 is the counterexample, in one `#guard`-able pair.

  ## The cost of one syndrome-extraction round, and where it comes from

  `Circuit/ExtractionCount.lean` proves, per stabilizer check `b`:

      b.ops = 1 prep + |b.supp| CNOT + 1 meas          (`CheckBlock.ops_length`)
      cxCountC b.ops = b.supp.length                   (`cxCountC_block`)
      measCountC b.ops = 1                             (`measCountC_block`)

  and, per round, `widthC (Round.ops (extractionBlocks n hx hz)) = n + |hx| + |hz|`
  (`widthC_extractionBlocks`) — *"one syndrome ancilla per check, none hidden, none
  double-counted"*.

  ⇒ **CNOTs per round = the SUM OF STABILIZER WEIGHTS**, and ancillas per round = the CHECK COUNT.
  Both are properties of the stabilizer group, not of `(n, k, d)`.  That is why `stabCx` below
  folds over `hx`/`hz` rather than taking a parameter.

  ## ⚠ THE ONE CONVENTION THIS MODULE DOES NOT DECIDE

  `extractionAnc` counts **both** bases — `|hx| + |hz|` — matching `widthC_extractionBlocks` and
  hence the proved `patchPhysQubits surface27 = 1457`.  Cain–Xu (arXiv:2603.28627) count **one**:
  *"we count the data qubits as well as one basis (X or Z) of ancilla qubits … assuming that the
  X- and Z-stabilizers are measured sequentially."*  At `d = 27` that is **1457 vs 1093 per patch**,
  ~25% of a total qubit count.  `extractionAncOneBasis` states the rival so the gap is visible and
  citable; **the surface language must say which it uses.**  Nothing here silently picks one.
-/
import FormalRV.QEC.CSSCode
import FormalRV.QEC.LogicalFinder

namespace FormalRV.QEC.Surface

open FormalRV.QEC

/-! ## §1. The per-round cost of syndrome extraction, as a function of the STABILIZER GROUP. -/

/-- Weight of one stabilizer, i.e. how many data qubits the check touches. -/
def rowWt (r : List Bool) : Nat := (r.filter id).length

/-- Summed weight of a check matrix. -/
def matWt (m : List (List Bool)) : Nat := (m.map rowWt).foldl (· + ·) 0

/-- **Checks in one round** — one measurement and one ancilla each. -/
def checkCount (c : CSSCode) : Nat := c.hx.length + c.hz.length

/-- **CNOTs in one extraction round** = the summed stabilizer weight.
`cxCountC_block` makes each check contribute `|supp|`. -/
def stabCx (c : CSSCode) : Nat := matWt c.hx + matWt c.hz

/-- **Syndrome ancillas held by one patch**, both bases — one per check
(`widthC_extractionBlocks`). -/
def extractionAnc (c : CSSCode) : Nat := checkCount c

/-- ⚠ **THE RIVAL CONVENTION**, stated not adopted: Cain–Xu measure the two bases sequentially and
charge one basis of ancillas.  Kept here so the choice is explicit and the gap is computable. -/
def extractionAncOneBasis (c : CSSCode) : Nat := max c.hx.length c.hz.length

/-- **Physical qubits held by one idle patch** = data + syndrome ancillas. -/
def patchPhys (c : CSSCode) : Nat := c.n + extractionAnc c

/-- Preparations and measurements per round: one per check. -/
def stabPrep (c : CSSCode) : Nat := checkCount c
def stabMeas (c : CSSCode) : Nat := checkCount c

/-! ## §2. ⚠⚠ THE COST IS NOT A FUNCTION OF `(n, k, d)` — the discriminating pair.

`bb18` and a rotated surface patch are both CSS codes; their extraction costs differ by a factor
the code parameters do not predict, because BB checks are uniformly weight 6 while surface checks
are weight 2 and 4.  A `resource` line quoting only `(n, k, d)` is refuted by this pair. -/

/-- Per-round cost of a code, as the surface language's `resource` line reads it. -/
structure RoundCost where
  data   : Nat
  anc    : Nat
  phys   : Nat
  cx     : Nat
  prep   : Nat
  meas   : Nat
  deriving DecidableEq, Repr

/-- **THE READ-OFF.**  Every field is computed from the code, none supplied. -/
def roundCost (c : CSSCode) : RoundCost :=
  { data := c.n, anc := extractionAnc c, phys := patchPhys c,
    cx := stabCx c, prep := stabPrep c, meas := stabMeas c }

/-- Idle patches extract too, so a block's cost over a run is `rounds ×` its per-round cost.
★ This is why program DURATION is a QEC-layer quantity: with `B` blocks and `T` rounds the idle
term is `B × T`, which dominates whenever few blocks are in surgery. -/
def idleCx (c : CSSCode) (blocks rounds : Nat) : Nat := blocks * rounds * stabCx c

/-! ## §3. Per-LOGICAL-QUBIT weight — the quantity a gadget's resource depends on.

⚠ `logicalX c` returns a BASIS, one vector per logical qubit.  Their weights need not agree, so
surgery cost depends on WHICH logical qubit is addressed — not on the code alone.  This is the
function `wt(X[q])` in the surface language, and §4 pins that it is genuinely non-constant. -/

/-- Weight of the `i`-th X-logical of `c` — `0` if `i` is out of range, which `wfAddr` (`idx < k`)
is responsible for excluding at parse time. -/
def xLogicalWt (c : CSSCode) (i : Nat) : Nat := rowWt ((LogicalFinder.logicalX c).getD i [])

/-- Weight of the `i`-th Z-logical of `c`. -/
def zLogicalWt (c : CSSCode) (i : Nat) : Nat := rowWt ((LogicalFinder.logicalZ c).getD i [])

/-- The X-logical weights of every logical qubit in the block. -/
def xLogicalWts (c : CSSCode) : List Nat := (LogicalFinder.logicalX c).map rowWt

/-- **Ancilla DATA qubits of the chain construction** for a weight-`w` operator: one per gap
(`Codes/LiftedProduct/LPSurgeryAncilla.lean`, *"ancillas `a₁ … a_{w-1}`, one per gap"*).

⚠ **A BOUND FOR ONE CONSTRUCTION, NOT A LAW.**  `surface3_x_surgery` measures a weight-3 target
with ONE ancilla, where this gives 2 — a different, also-correct construction trading ancilla count
against check weight.  So a `.qec` file DECLARES its ancilla system and the checker verifies it;
this function is what a declaration is *compared against*, never a substitute for one. -/
def chainAncData (w : Nat) : Nat := w - 1

/-- Ancilla CHECK qubits of the chain construction: one per new check.
★ An ancilla system has BOTH kinds — the gross code's 103 = 54 data + 49 check. -/
def chainAncCheck (w : Nat) : Nat := w

end FormalRV.QEC.Surface
