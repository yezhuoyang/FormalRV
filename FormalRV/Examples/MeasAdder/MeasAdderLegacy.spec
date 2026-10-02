# ══════════════════════════════════════════════════════════════════════════════════════════════
# MeasAdder — THE SPECIFICATION.  The PROGRAM is `MeasAdderLegacy.prog`; this file says what it MUST DO.
#
# ★★★ TWO LANGUAGES, TWO FILES.  `MeasAdderLegacy.prog` is written in QParam, the parametric CIRCUIT
# language (`params` / `gadget` / `program[...]`).  THIS file is written in QParamSpec, the
# SPECIFICATION language layered on it (`requires` / `assumes` / `ensures` / `outcomes` /
# `resource`).  A reader who wants to know WHAT IS CLAIMED opens this file and nothing else; a
# reader who wants to know WHAT IS RUN opens `MeasAdderLegacy.prog`.  Neither is a `.lean`.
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
use MeasAdderLegacy.prog

# ── ★★★ THE ELEVEN GADGET SPECIFICATIONS, APPENDED 2026-08-21 ─────────────────────────────────
# ⚠⚠ A `.prog` FILE HAS ONE SPEC PER UNIT.  This file DEFINES eleven gadgets and, until now, gave
# none of them an obligation — so the program's `clifford: 14*n - 6` was an unexplained closed form
# rather than the SUM of what its parts cost.
#
# ★★ AND THE COMPOSITION IS THREE LEVELS DEEP, closing exactly at each:
#     gidneyFirst + (m-1)*gidneyInterior            = 3*m - 1   -> gidneyForwardProp(m)
#     gidneyForwardProp(n-1) + gidneyLast(n-1)      = 3*n - 3   -> gidneyForward(n)
#     lastRev + (n-2)*interiorRev + firstRev        = 10*n - 3  -> gidneyMeasReverse(n, cb)
#     forward + finalCxCascade + measReverse        = 14*n - 6  -> gidneyAddMeasured(n, cb)
#   and the program body is `gidneyAddMeasured(n, 3*n)`, so THE PROGRAM'S COLUMN IS THE GADGET'S
#   AT `cb := 3*n`.  `FormalRV/QParamSpec/MeasAdderGadgets.lean` proves each level.
#
# ⚠ EACH `requires` IS THE GADGET'S OWN DECLARED WIDTH FITTING THE DEVICE, plus the truncation
#   guards the cost lemmas actually consume (`gidneyLast` and `gidneyMeasLastRev` cost one Clifford
#   LESS at `i = 0`, because their incoming-carry `CX` sits behind an `i != 0` compile-time guard).
#   ⚠ A gadget's `requires` is LOAD-BEARING for its own `resource`: `-` in the spec tower is EXACT
#   subtraction, not N-monus, so `3*n - 3` is FALSE at `n = 0` without `2 <= n`.
#
# ⚠ FIVE `Cost` KEYS ONLY.  No gadget carries `depth:` or `toffdepth:` — there is not one
#   `circDepth` or `toffoliDepth` theorem about a SINGLE gadget anywhere in the tree — and
#   `width`/`ops`/`qubits` have no meaning function at all (`resourceIsFullyMeant` is the pin).

spec gidneyAddMeasured:
  requires  2 ≤ n ∧ 3*n ≤ dim
  resource  { toffoli: n, t: 7*n, clifford: 14*n - 6, rot: 0, meas: n }

spec gidneyForward:
  requires  2 ≤ n ∧ 3*n ≤ dim
  resource  { toffoli: n, t: 7*n, clifford: 3*n - 3, rot: 0, meas: 0 }

spec gidneyForwardProp:
  requires  1 ≤ m ∧ 3*m + 2 ≤ dim
  resource  { toffoli: m, t: 7*m, clifford: 3*m - 1, rot: 0, meas: 0 }

spec gidneyInterior:
  requires  3*i + 5 ≤ dim
  resource  { toffoli: 1, t: 7, clifford: 3, rot: 0, meas: 0 }

spec gidneyFirst:
  requires  5 ≤ dim
  resource  { toffoli: 1, t: 7, clifford: 2, rot: 0, meas: 0 }

spec gidneyLast:
  requires  i ≠ 0 ∧ 3*i + 3 ≤ dim
  resource  { toffoli: 1, t: 7, clifford: 1, rot: 0, meas: 0 }

spec finalCxCascade:
  requires  3*n ≤ dim
  resource  { toffoli: 0, t: 0, clifford: n, rot: 0, meas: 0 }

spec gidneyMeasReverse:
  requires  2 ≤ n ∧ 3*n ≤ dim
  resource  { toffoli: 0, t: 0, clifford: 10*n - 3, rot: 0, meas: n }

spec gidneyMeasLastRev:
  requires  i ≠ 0 ∧ 3*i + 3 ≤ dim
  resource  { toffoli: 0, t: 0, clifford: 8, rot: 0, meas: 1 }

spec gidneyMeasInteriorRev:
  requires  3*i + 5 ≤ dim
  resource  { toffoli: 0, t: 0, clifford: 10, rot: 0, meas: 1 }

spec gidneyMeasFirstRev:
  requires  5 ≤ dim
  resource  { toffoli: 0, t: 0, clifford: 9, rot: 0, meas: 1 }

# ── THE SPECIFICATION ─────────────────────────────────────────────────────────────────────────
# ★★★ THE PRECONDITION IS PART OF THIS FILE, NOT PART OF A .lean.  `FormalRV/QParamSpec/MeasAdder.lean`'s
# `measAdder_W` IS the `holds` of the line below -- there is no second copy in Lean that could
# drift from the program it is a precondition FOR.
#   W1  2 <= n            wire-distinctness of the interleaved layout; at n = 1 the reverse pass
#                         degenerates (gidneyMeasFirstRev's CX(2,3)/CX(2,4) leave the 3-wire band)
#   W2  3·n <= dim        the QUBIT band [0, 3n) fits the device
#   W3  3·n + n <= dim    the record band [3n, 4n) fits too -- CONTAINMENT of the whole footprint
#
# ⚠ `cb` IS NOT A `params` ENTRY AND MUST NOT BECOME ONE.  A program's slot `c[j]` IS record wire
# `qubits + j`, so the record base this program hands its callee is its OWN declared qubit width,
# `3·n` -- see the `program[…]` body above, which passes exactly that.  W3 therefore spells the
# base as `3·n` rather than naming a variable; `FormalRV/QParamSpec/MeasAdder.lean`'s `cbOf` is the same
# expression (`GExpr.mul (GExpr.lit 3) (GExpr.var "n")`), which is what makes `measAdder_W_eq` an
# `Iff.rfl`.  ★ The old fourth conjunct `3·n <= cb` is GONE: with the base pinned to `3·n` it reads
# `3n <= 3n`, true at every environment -- it is the unconditional theorem `measAdder_recSep`, not
# a precondition.
# `dim` is the RESERVED ambient device width (never a `params` entry); `n` is the `params` line
# above.  A name that is neither is REFUSED, because an unbound name evaluates to 0.
spec program:
  requires  2 ≤ n ∧ 3*n ≤ dim ∧ 3*n + n ≤ dim

# ── ★★★ THE RESOURCE COLUMN, APPENDED 2026-08-21 ──────────────────────────────────────────────
# SIX keys: the five `Cost` ones (`FormalRV/QParamSpec/QParamMeaning.specCostOK`, against `Circ.cost?`)
# and `depth` (`FormalRV/QParamSpec/QParamLayering.specLayeringOK`, against `FormalRV.QParam.ExH.circDepth`
# -- "ASAP depth over ALL operations", which is exactly what `GRAMMAR.md` §7's `depth:` means).
# Both halves are already PROVED in Lean and are welded to ONE object:
#   `MeasAdderResource.measAdder_R_holds`        -- the five counts, via `costSym` + `costSymN_sound`
#   `MeasAdderDepth.measAdder_R_depth_holds`     -- `circDepth (elabProg env) = 12*n - 5`
#   `MeasAdderResource.measAdder_R_same_object_holds` -- `costN? (elabProg) = costN? (pevalAt …)`,
#                                                   which is what lets ONE `resource` line be about
#                                                   ONE circuit rather than two that happen to agree.
#
# ⚠⚠ `clifford` READS `14*n - 6` WHERE `FormalRV/QParamSpec/QParam/MeasAdder.prog:50` WRITES `12*n - 6`.
#    The corpus is short by `2*n`.  `FormalRV/QParamSpec/MeasAdder.lean:940` says `14*n - 6` and
#    `measAdder_R_holds` PROVES it at every `n >= 2`; `MeasAdderDepth` independently measures
#    `(opWires …).length = 14*n - 6`, i.e. the OPERATION COUNT agrees with the Clifford count
#    because this program has no non-Clifford Clifford-class gate.  ⚠ This is the SECOND corpus
#    Clifford error, and it is NOT the same root cause as Grover's (there the corpus priced `CZ` at
#    1 instead of 3); recorded as a distinct defect rather than assimilated to it.
#
# ⚠ `toffdepth`, `width`, `ops`, `qubits` are OMITTED.  `ops: 14*n - 6` is TRUE and PROVED
#    (`measAdder_R_depth`'s third conjunct) but `ops` has NO meaning function -- `resKeyHasMeaning`
#    is `false` for it -- so writing it would manufacture a green obligation no program could fail.
#    ★ THIS IS THE FIRST CASE WHERE A KEY IS OMITTED DESPITE THE FACT BEING PROVED: the gap is in
#    the SEMANTICS, not in the lane, and `ops` is the strongest candidate for the next meaning
#    function because `Layering.opWires` already computes it.
  resource  { toffoli: n, t: 7*n, clifford: 14*n - 6, rot: 0, meas: n, depth: 12*n - 5 }
