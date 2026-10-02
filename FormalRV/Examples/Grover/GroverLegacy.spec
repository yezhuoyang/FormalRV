# ══════════════════════════════════════════════════════════════════════════════════════════════
# Grover — THE SPECIFICATION.  The PROGRAM is `GroverLegacy.prog`; this file says what it MUST DO.
#
# ★★★ TWO LANGUAGES, TWO FILES.  `GroverLegacy.prog` is written in QParam, the parametric CIRCUIT
# language (`params` / `gadget` / `program[...]`).  THIS file is written in QParamSpec, the
# SPECIFICATION language layered on it (`requires` / `assumes` / `ensures` / `outcomes` /
# `resource`).  A reader who wants to know WHAT IS CLAIMED opens this file and nothing else; a
# reader who wants to know WHAT IS RUN opens `GroverLegacy.prog`.  Neither is a `.lean`.
#
# ★ `use` IS WHAT MAKES THE SPLIT POSSIBLE, and it is the grammar's own production
# (`FormalRV/QParamSpec/QParam/GRAMMAR.md`): it makes the named file's `define`s and gadget
# declarations visible here.  Three things are needed from it and would otherwise be MISSING:
#   * `params`                 -- or every name below is unbound, and an unbound name EVALUATES
#                                 TO 0 rather than failing
#   * the `define` table       -- same reason
#   * the `program[q: ...]` /  -- this is what fixes the RECORD BASE.  Without it `parseQWidth`
#     `gadget X[q: ...]` lines    returns `none`, `Ctx.recBase` reads 0, and every `c[j]` below
#                                 would silently address the DATA band.
# ══════════════════════════════════════════════════════════════════════════════════════════════
use GroverLegacy.prog

# ── ★★★ THE GADGET SPECIFICATIONS ─────────────────────────────────────────────────────────────
# ⚠⚠ A `.prog` FILE HAS ONE SPEC PER UNIT, NOT ONE SPEC.  Until 2026-08-21 this file carried a
# `spec program:` block and nothing else, so the three gadgets it DEFINES had no obligation at all
# — and the program's own `resource` line was an unexplained closed form rather than the SUM of
# what its parts cost.  `qparmspec_def NAME from "..." for "<gadget>"` has always been able to select
# a gadget unit; there was simply nothing to select.
#
# ★★ AND THE COMPOSITION IS THE POINT.  `FormalRV/QParamSpec/GroverParsed.lean` §8 proves the program's
# parsed `resource` line FROM these three, arithmetically:
#     oracle   = andChain + CZ + uncompute andChain  + the two X-masks
#     program  = 2n·clifford  +  k·(oracle + diffusion)  +  n·meas
# so a gadget number that drifts takes the PROGRAM's column red, which is what "the program spec is
# proved from the gadget specs" has to mean if it means anything.
#
# ⚠⚠⚠ THE CORPUS'S CLIFFORD NUMBERS ARE WRONG HERE TOO, AND THE ROOT CAUSE IS SINGLE.
# `FormalRV/QParamSpec/QParam/Grover.prog` prices a `CZ` at ONE Clifford; `Circ.CZ a b` is `.ctrl a (.Rz b 0)` and
# `crzCost` prices it at THREE.  So each gadget CONTAINING a `CZ` is short by exactly 2:
#     mcz          corpus `clifford: 1`                 -> 3      (one CZ)
#     groverOracle corpus `clifford: 2*zeroBits(n,s)+1` -> +3     (one CZ, inside its mcz)
#     andChain     corpus `clifford: 0`                 -> 0      ✓ EXACT (pure CCX, no CZ)
# and the program has TWO `CZ`s per iteration, hence the `4*k` gap recorded below.  ★ `andChain`
# matching exactly is the control: the corpus is not randomly wrong, it has ONE wrong price.
#
# ⚠ ONLY `requires` AND `resource` ARE PORTED FOR THE GADGETS.  Their `assumes`/`ensures` are
# superposition kets over a declared amplitude family (`∀α .`, `Σ x < 2^n . α(x) * …`) and
# `andChain`'s `ensures` cites `andChainOut`, a RECURSIVE `define` — so those lines are fuel-bounded
# (see `FormalRV/QParamSpec/QParamEval.lean`'s header) and are owed a separate, honest treatment.
# Writing them without proving them is fine; writing them and quietly reading `0` is not.

spec groverOracle:
  requires  2 ≤ n ∧ s < 2^n ∧ n ≤ anc ∧ anc + n ≤ dim
  resource  { toffoli: 2*(n - 2), t: 14*(n - 2), clifford: 2*(n - (Σ i < n . (s >> i) % 2)) + 3, rot: 0, meas: 0 }

spec mcz:
  requires  2 ≤ n ∧ n ≤ anc ∧ anc + n ≤ dim
  resource  { toffoli: 2*(n - 2), t: 14*(n - 2), clifford: 3, rot: 0, meas: 0 }

spec andChain:
  requires  3 ≤ n ∧ n ≤ anc ∧ anc + n - 2 ≤ dim
  resource  { toffoli: n - 2, t: 7*(n - 2), clifford: 0, rot: 0, meas: 0 }

# ── THE SPECIFICATION ─────────────────────────────────────────────────────────────────────────
# ★★★ THE PRECONDITION IS PART OF THE FILE, NOT PART OF A .lean.  `FormalRV/QParamSpec/Grover.lean`'s
# `GroverW` IS the `holds` of this line at `groverEnv n k s anc rec` -- there is no second copy in
# Lean that could drift.  The five clauses, in the order `GroverW`'s fields were written:
#   hn    2 <= n                 at n < 2 the compile-time `if n-2 != 0` in `mcz` takes its
#                                `CZ(0,1)` branch through N-truncation and reads wire 1, outside
#                                the input band
#   hs    s < 2^n                the marked string is an n-bit string.  ⚠ DECORATIVE -- the
#                                elaborate reads `s` only through `(s >> i) % 2` for i < n, so
#                                every obligation at `s` is the same proposition as at `s mod 2^n`
#                                (`grover_hs_is_decorative`).  Kept as documentation of the
#                                intended parameter range; do not cite it as load-bearing
#   hanc  n <= anc               the AND-chain ancilla band [anc, anc+n-2) clears the input band
#   hrec  anc + (n - 2) <= rec   ...and the record base clears the ancilla band.  ⚠ `n - 2` is
#                                N-MONUS here exactly as it is in Lean, so at n = 2 the clause is
#                                `anc <= rec`, which is the intended reading
#   hdim  rec + n + n <= dim     the record band [rec+n, rec+2n) fits the device
# `dim` is the RESERVED ambient device width (never a `params` entry); the other four names are
# `params` above.  A name that is neither is REFUSED, because an unbound name evaluates to 0.
# ⚠ `k` is deliberately UNCONSTRAINED: k = 0 is a true and empty point of `S`, not a bad one.
spec program:
  requires  2 ≤ n ∧ s < 2^n ∧ n ≤ anc ∧ anc + (n - 2) ≤ rec ∧ rec + n + n ≤ dim

# ── ★★★ THE SEMANTIC AND RESOURCE COLUMNS, APPENDED 2026-08-21 ────────────────────────────────
# Until now this file carried `requires` ONLY, so BOTH of the columns below read as nothing:
# `specTriple` was FALSE by construction (`triple_fails_without_assumes`) and `specCostOK` was
# VACUOUSLY TRUE, because it is `∀ (k,v) ∈ resource, …` over an EMPTY list.  A lane reporting
# "spec satisfied" off a `requires`-only file would have been reporting nothing.
#
#   assumes  the whole qubit band [0, rec+n) starts at |0>.  Taken from `FormalRV/QParamSpec/QParam/Grover.prog:41`
#            unchanged.  The records live ABOVE this band, at [rec+n, rec+2n).
#   ensures  ...and the whole qubit band is back at |0> when the program ends.  Taken from
#            `FormalRV/QParamSpec/QParam/Grover.prog:42` unchanged.  Three separate facts make it true: the AND
#            chain is uncomputed by `uncompute andChain` (so [anc, anc+n-2) is released), the
#            readout cell `measure i -> c[i]; when c[i]: X(i)` resets each input wire, and the
#            padding bands [n, anc) and [anc+n-2, rec+n) are never addressed by any gate.
#            ⚠ STATED, NOT YET PROVED -- `FormalRV/QParamSpec/GroverParsed.lean` §3 carries it as a
#            `def`, deliberately NOT `sorry`ed, so nothing downstream can mistake it for
#            discharged.  `FormalRV/QParamSpec/GroverAncilla.lean`'s `grover_A_holds` supplies the
#            ancilla third of it only.
#   resource SIX keys: the five `Cost` ones (`specCostOK`) plus `toffdepth`
#            (`FormalRV/QParamSpec/QParamLayering.specLayeringOK`, added 2026-08-21 against
#            `Layering.toffoliDepth`).  ⚠⚠ `width`, `ops` and `qubits` ARE STILL OMITTED ON
#            PURPOSE -- no shipped function computes them, so writing one would manufacture a
#            green obligation no program could fail.  `resourceIsFullyMeant` is the pin that they
#            stay out.  Per key:
#              width:   §7 means MAX LAYER WIDTH over ALL operations; `Layering.maxLayerWidth` is
#                       documented as "the widest batch of simultaneously-executable TOFFOLIS" --
#                       a different metric wearing the same name.  The corpus writes `width: n`
#                       (all-gate); Grover PROVES `maxLayerWidth <= 1` (Toffoli-only).  Binding
#                       one to the other would be a silent reinterpretation, so neither is used.
#              ops:     no shipped function counts total operations.
#              qubits:  `QParamAst.lean:170` fixes it as a COUNT OF DISTINCT WIRES TOUCHED, which
#                       is neither `Circ.wireBound` nor a band width.  Nothing computes it.
#            ★ `depth:` IS now checkable (`FormalRV.QParam.ExH.circDepth`) but Grover has no proved
#            all-operation depth, so it is not claimed here.  DJ does (`dj_R_depth_holds`).
#
# ⚠⚠ TWO DELIBERATE DEVIATIONS FROM `FormalRV/QParamSpec/QParam/Grover.prog:44-53`, BOTH RECORDED RATHER THAN
#    SILENT.  The design corpus is the source; where it disagrees with the shipped cost model the
#    shipped model is what a `resource` line is ABOUT, so the corpus is what gets corrected:
#  1. `clifford` reads `+ 6` where the corpus writes `+ 2`.  The corpus prices a `CZ` at ONE
#     Clifford.  `Circ.CZ a b` is `.ctrl a (.Rz b 0)` and `crzCost` prices it at THREE, and there
#     are two `CZ`s per iteration, so the corpus is short by `4*k`.  `FormalRV/QParamSpec/Grover.lean`'s
#     `groverCost` says `+ 6` and `grover_R_count_holds` PROVES it at every parameter point with
#     2 <= n.  ⚠ AND NEITHER NUMBER IS THE DEVICE TRUTH: `rzCtrlCost`'s own docstring records that
#     the emission is 3 rotations + 2 CNOT = FIVE.  This line is a claim about `Circ.cost?`, which
#     is what `specCostOK` compares against -- not a claim about hardware.
#  2. `zeroBits(n, s)` is INLINED as `n - (Σ i < n . (s >> i) % 2)`, and the reason is now a
#     SEMANTIC one, not a parser one.  ⚠⚠ `SExpr.evalF`'s `.app` arm is THE ONLY FUEL-CONSUMING
#     ARM (`QParamExpr.lean:441`), and a RECURSIVE `define` burns one unit per step: evaluating
#     `zeroBits(n, s)` needs fuel > n, and at the fuel every consumer passes (64) it returns `0`
#     for n >= 64.  A claim `∀ n` written in a recursive `define` is therefore FALSE at large n
#     unless it carries a fuel side condition.  `Σ` consumes NO fuel, so the inlined form is
#     parametrically correct at every n.  Same function -- `n` minus the popcount of the low `n`
#     bits of `s` -- and `GroverParsed.evalF_popcount` is the proof of that, not the assertion.
#
# ⚠⚠ `outcomes` IS THE CORPUS LINE, VERBATIM (`FormalRV/QParamSpec/QParam/Grover.prog:43`), AND IT INHERITS THE
#    FUEL BOUND ABOVE.  `groverProb -> grvAmp -> binom` and `binom` is recursive in its first
#    argument, called at `2*k+1`, so the line is a claim about `Pr[…]` only while the fuel exceeds
#    `2*k+1`.  That is a property of the SEMANTICS, not of the spec, so the obligation carries it
#    as a hypothesis rather than the file carrying a weaker line.
#    ⚠ The left-hand side is already bridged (`QParamBridge.grover_readsProb_eq` -- `readsProb`
#    IS `bandReadsProb`), and `FormalRV/QParamSpec/GroverSClose.lean`'s `grover_S_holds` proves
#    `readsProb … = groverProb n k` with `groverProb n k = sin((2k+1)·arcsin(2^(-n/2)))^2`.  The
#    file's `grvAmp` is the SIGNED BINOMIAL SUM for the same quantity, so binding the two is
#    de Moivre's expansion of `sin((2k+1)θ)` -- a real identity, and the one thing still owed.
  assumes   {{ |0⟩_q[0, rec + n) }}
  ensures   {{ |0⟩_q[0, rec + n) }}
  outcomes  Pr[ c[0, n) = s ]  =  groverProb(n, k)
  resource  { toffoli: 4*k*(n - 2), t: 28*k*(n - 2), clifford: 2*n + k*(4*n + 2*(n - (Σ i < n . (s >> i) % 2)) + 6), rot: 0, meas: n, toffdepth: 4*k*(n - 2) }
