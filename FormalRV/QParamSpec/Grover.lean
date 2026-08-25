/-
  FormalRV.QParamSpec.Grover — **`SPECS.md` §2 (GROVER, ONE SOLUTION) AS A LEAN OBJECT.**

  The prose spec cannot be discharged by a proof.  This file turns each of its five lines into a
  FIELD VALUE of `FormalRV.QParamSpec.GadgetSpec` (`FormalRV/QParamSpec/Norm.lean:119`), so that a missing line
  is a TYPE ERROR and the circuit is carried, not cited.

  ## WHAT IS STATED HERE, AND WHAT IS NOT

  Statements only.  Nothing is proved: every obligation is a `Prop`-valued `def` named per
  `SPEC_NORM.md` §7 (`grover_W` / `grover_S` / `grover_A` / `grover_R_count` / `grover_R_depth` /
  `grover_N`), and `groverSpec` (§8) is the ASSEMBLER — it takes those seven `Prop`s as hypotheses
  and returns the `GadgetSpec`.  It compiles today, with no `sorry`, which is exactly the check
  that the statements below have the record's field shapes: if any line were missing, mistyped, or
  quantified at the wrong place, `groverSpec` would not elaborate.

  What IS proved here is small and deliberate: the compiled controls of §7 (`#guard`s and `rfl`
  facts) that keep the resource claims and the residuals honest.

  ## THE PROGRAM

  `FormalRV.QParamSpec.Programs.grover` (`FormalRV/QParamSpec/Programs.lean:61`), resolved in
  `FormalRV.QParamSpec.Oracles.exerciseGadgets` — the call closure is `groverOracle → mcz → andChain`, all
  three defined there, so `genv` may be the oracle library rather than `Emit.fullEnv` (which is
  `exerciseGadgets ++ …`; `GadgetEnv.find` takes the first match, so the two agree on all three
  names, and importing `Emit` would run its file-writing `#eval` on every build).

  Parameters: `n` (input width), `k` (iterations), `s` (the marked string), `anc` (AND-chain
  ancilla base), `rec`.  Wires: inputs `[0,n)`, ancillas `[anc, anc+n−2)`, records
  `[rec+n, rec+2n)`.

  ⚠⚠ **`rec` IS NO LONGER THE RECORD BASE — IT IS `rec + n`.**  The `.prog` surface declares the
  program's classical register PRIVATELY and 0-BASED (`program[q: rec + n, c: n]`), and
  `FormalRV/QParamSpec/Parser.lean` resolves the program's `c[i]` to the physical wire
  `<program qubits> + i = (rec + n) + i`.  So the readout band of `FormalRV.QParamSpec.Programs.grover` is
  `Circ.mzInto (v "i") (add (add (v "rec") (v "n")) (v "i"))`, and everything in this file that
  named a record wire moved by `+ n`: `GroverW.hdim` (§2) and `groverS` (§3).  The `dim = 6`
  configurations of `N` (§6) are re-based from `rec = 4` to `rec = 2` so that the PHYSICAL layout
  they are about — inputs `{0,1}`, records `{4,5}`, width `6` — is exactly the one it always was;
  every explicit `BaseCom 6` term in §15/§17 is therefore unchanged.

  ## SIX SHARPENINGS OF THE PROSE — every one of them visible

  `SPECS.md` §2 is the STARTING POINT.  Six lines are changed, and a weakening is marked ⚠.

  1. **`W`: "ancilla band disjoint from the input band" ⇒ an ORDERED LAYOUT**
     `n ≤ anc`, `anc + (n−2) ≤ rec`, `rec + n + n ≤ dim`.  ⚠ WEAKENING: general disjointness admits
     layouts this refuses (records below inputs, ancillas interleaved).  Taken because it is the
     repo's own convention for a band hypothesis (`ExI_Adder`'s `hfit : q + (2*n+1) ≤ dim`), and
     because `rec + n + n ≤ dim` is needed anyway — `SPECS.md` §2 omits the `dim` bound entirely,
     and without it the record projector of `S` is a projector onto wires that do not exist.

  2. **`W`: "The oracle entry realises the phase flip … for exactly ONE `s`" is DELETED as a
     hypothesis.**  It is not a hypothesis in this exercise: `groverOracle` is DEFINED
     (`FormalRV/QParamSpec/Oracles.lean:80`) and `s` is a NUMBER.  What survives is `s < 2^n`.  This is a
     STRENGTHENING (the same removal §1 DJ already makes for `a`), and it is why the two-solution
     falsifier of `N` has to be stated as a claim about the VALUE and not about an environment.

  3. **`S`: "P(measure = s)" is made precise as the record-band MARGINAL**, `tr(P_s · ρ_out)` with
     `P_s = ∏_{i<n} proj (rec+n+i) dim (s.testBit i)` on the density rail — NOT as the diagonal entry
     of `ρ_out` at the all-else-zero basis state.  The diagonal-entry reading is strictly stronger
     but it is TRUE ONLY IF `A` HOLDS (mass on a dirty-ancilla basis state would not be counted),
     and `SPEC_NORM.md` §5 forbids an `S` whose truth needs conditions not in `W`.  Keeping the
     marginal is what keeps `S` and `A` independent, which is the whole reason `A` is its own line.

  4. **`R` count: THE ORACLE'S OWN COST IS COUNTED.**  `SPECS.md` §2 prices "oracle + 2n H + 2n X +
     2(n−2) CCX + 1 CZ" per iteration, treating the oracle as a parameter.  It is not one here: the
     defined `groverOracle` contains a SECOND `mcz`, so the true per-iteration cost is `4(n−2)`
     Toffoli, and its X-mask cost is `2·zeroBits(s,n)`, which depends on `s`.  The prose line
     under-counts the Toffolis by a factor of two.  §7 pins the closed form at five parameter
     points.

  5. **`R` depth: stated in the repo's shipped TOFFOLI-LAYER model** (`Layering.toffoliDepth`,
     where Cliffords propagate dependencies but occupy no layer), not as an unqualified `O(n)`.
     The claim is exact and sharper than the prose: `toffoliDepth = 4·k·(n−2)` AND
     `maxLayerWidth ≤ 1` — the schedule extracts NO parallelism at all, which is the strongest form
     of "the AND chain is sequential".  Same shape as `ExG_NestedShape.nested_R_depth`.

  6. **⚠ `N`: the prose's "false at `k = 0`" IS ITSELF FALSE, and is replaced.**  At `k = 0` the
     program is the H-layer plus the record loop and `P = 2^{−n}`; the spec's formula at `k = 0` is
     `sin²(θ) = 2^{−n}`.  The two AGREE — `k = 0` is a point where the spec is TRUE and empty, not
     a falsification.  (Likewise `n = 1`, which the `2 ≤ n` clause of `W` might suggest: there
     `n−2` truncates to `0`, `mcz` takes its `CZ 0 1` branch, wire `1` stays `|0⟩` so that `CZ` is
     the identity, the whole iterate is the identity and `P = 1/2` — while `arcsin(2^{−1/2}) = π/4`
     makes the formula `sin²((2k+1)π/4) = 1/2` for EVERY `k`.  `n = 1` does not falsify it either;
     `n = 0` likewise gives `1 = 1`.  Checked before being written down, per the standing rule that
     a zero-trip witness must be shown to be a real degeneracy.)  The replacement is the
     three-disjunct `grover_N_false_at` of §6.

  7. **⚠ `A` IS NOT LITERALLY "AFTER EVERY DIFFUSION"** — it is "after `t` diffusions AND a full
     record readout", read off the program run at `k := t`.  The two are not the same statement.
     The direction is safe, and that is why the encoding is taken: `mzInto` measures an INPUT
     wire and writes a RECORD wire, and a computational-basis measurement on those bands cannot
     move ancilla population from `|1⟩` to `|0⟩`, so "clean at the end of the `k := t` run" IMPLIES
     "clean after the `t`-th diffusion".  The stated `A` is therefore ≥ the prose `A`.  ⚠ That
     implication is PROSE here: it is argued, not compiled and not proved.

  ## ⚠ THREE RESIDUALS — CORRECTED BY THE ADVERSARIAL PASS, 2026-08-14

  ⚠⚠ The first two paragraphs of this section previously asserted (a) that `GadgetSpec.R_holds` is
  "UNSATISFIABLE for this program" and `GadgetSpec` "uninhabitable for Grover", and (b) that "the
  guard that DOES bite here is `N`".  **BOTH WERE FALSE**, and both were false in the direction that
  hides a defect.  They are replaced, and the replacements are FENCED BY COMPILED CONTROLS in §7 —
  not by this prose.

  **(a) `R_holds` IS UNSATISFIABLE ONLY AT `rknown := []`, AND THE ESCAPE HATCH IS A PERMISSIVE
  CONSTANT.**  `Norm.lean` §5(b) is right that `Circ.pevalAt` leaves the `.inv` with which `mcz`
  uncomputes its chain, and that `Circ.costSymN` is `none` on `.inv` — at `rknown := []`.  It is
  WRONG that this holds "at every `rknown`".  §7's `grover_symbolic_cost_needs_no_rknown_pin`
  is the compiled refutation: at `rknown := [("n", 2)]` — a value the record's own `rknown` field
  admits — partial evaluation folds `mcz`'s compile-time `ite (nonzero (n−2))` to the chain-free
  `CZ 0 1` branch, NO `.inv` survives, and `Circ.costSym` SUCCEEDS.  The `CostExpr` it returns is
  even correct at `n = 2` for every `k` and every `s`.  What it is not is a SPEC: §7 pins
  `Circ.costN?` of that term at an environment claiming `n = 5` to `{toff := 0, meas := 5}` — a
  five-qubit Grover with zero Toffolis.  ⇒ the honest statement is that `R_holds` is unsatisfiable
  while `rknown` is empty AND `R_count` is `groverRcount`'s `∀ n ≥ 2`; pinning the LOOP BOUND `n`
  in `rknown` (which `Norm.lean:170` forbids in prose and nothing enforces) buys a GREEN `R_holds`
  for a cost claim that is content-free above `n = 2`.  That is the trap this file exists to fence.
  The dischargeable path is `grover_R_count`, on `Circ.cost?` of the ELABORATE at every
  parameter point — the same shipped walk `CostSym.costSymN_sound` equates to `costSym`, weaker
  only in that no single `CostExpr` witnesses it.

  ★ **UPDATE (2026-08-15): `grover_R_count` IS NOW DISCHARGED** — `grover_R_count_holds` (§13.7),
  unconditional, ∀ `n ≥ 2`, ∀ `k`, ∀ `s`, ∀ ancilla/record base.  So the honest reading of residual
  (a) is now sharper than it was: the CONCRETE cost of Grover is a theorem, and what remains open is
  only whether ONE `CostExpr` can witness it symbolically at `rknown := []` — which
  `grover_symbolic_cost_is_available` says it now CAN, because `Circ.costSymN` charges the `.inv`
  that partial evaluation leaves behind.  ⚠ The gap is in `costSym`'s domain, NOT in the cost of
  this program.  A lane that wants `groverSpec` inhabited should widen `costSymN` to `.inv` (the
  content is `cost_reverse`, §13.1, already proved) — NOT pin `n` in `rknown`.

  **(b) `loopsLive` IS VACUOUS — BUT THE GUARD IS ALIVE ONE STEP EARLIER, AND THAT IS WHERE THE
  DEFECT IS.**  `loopsRun` walks `forRange` nodes; `lowers` forces FULL elaboration, and an
  elaborated program has no `forRange` left, so the record's zero-trip guard cannot see `k = 0`.
  ⚠ But it is NOT true that "`N` bites instead": no disjunct of `grover_N_false_at` mentions `k`
  at all (see the review note on `N` below).  §7's `grover_zero_trip_guard_is_alive_at_source`
  pins the real shape: `loopsRun [] env groverProg` is **FALSE** at `k = 0` and at `n = 0`, and
  `true` at `k = 1`.  The walk bites on the SOURCE program and dies only because
  `GadgetSpec.loopsLive`'s TYPE applies it after `elabAt`.  The vacuity is a property of where the
  record puts the guard, not of Grover.  Not repaired here — the field's type lives in
  `Norm.lean`, another lane's file — but made ATTRIBUTABLE.

  **(c) BOTH `R` LINES GO THROUGH `elabAt`, WHICH `Norm.lean`'s OWN HEADER FORBIDS** ("⚠ `R` DOES
  NOT GO THROUGH `elabAt`, AND MUST NOT").  For the count that is residual (a).  For the DEPTH
  there is no choice at all, and the alternative is strictly worse: §7 pins
  `toffoliDepth … (Circ.pevalAt … groverProg) = 0` and `… groverProg = 0` — the layering walker
  returns `0`, not `none`, on a term it cannot walk, so a `pevalAt`-based depth line would be
  SILENTLY WRONG rather than symbolic.  Disclosed, not removed: removing it needs a `.inv`-aware
  `costSymN` and a `.call`/`.inv`-aware `supportsOf`, both in frozen `FormalRV/`.

  ## ⚠ WHAT THE ADVERSARIAL PASS FOUND AND COULD NOT FIX — read before trusting a green build

  * **`N` DOES NOT GUARD `S`.**  Every disjunct of the ORIGINAL `groverNfalse` was independent of
    `groverS`, `groverA`, `groverRcount` and `groverRdepth`: two were arithmetic non-identities
    between `groverProb`/`groverProbTwo` (reference VALUES — no circuit), and the third,
    `groverProg.comReady = true`, is a syntactic fact already discharged in §7.  Literal deletion
    test: replace `groverProb n k` by `groverProb n (k+1)` inside `groverS` — a formula wrong at
    every `k` — and `grover_N` is UNCHANGED and still true.  §6 now adds three disjuncts that DO
    name configurations where the spec is false, on the circuit (`_S_shifted`, `_A_band`,
    `_R_blind`).  ⚠ Their refutations are real obligations, not free.
  * **`hs : s < 2^n` IS DECORATIVE.**  §7's "`hs` IS DECORATIVE" `#guard` block pins
    `groverElab 3 2 5 3 6 = groverElab 3 2 13 3 6` and `groverElab 4 1 9 4 8 = groverElab 4 1 25 4 8`
    (`13 ≥ 2^3`, `25 ≥ 2^4`): the elaborate reads `s` only through `GPred.testBit s i` for `i < n`,
    and `recProj` likewise, so EVERY obligation in this file at `s` is the SAME PROPOSITION as at
    `s % 2^n`.  Dropping `hs` would change no truth value.  Kept — it documents the intended
    parameter range and `SPEC_NORM` rule 8 forbids silent deletion — but it is no longer advertised
    as load-bearing.
  * **THE `n = 2` CONFIGURATION COMPILES THE EXERCISE AWAY.**  §7's "`anc` IS AN UNREAD PARAMETER"
    `#guard` block pins `groverElab 2 1 3 2 2 = groverElab 2 1 3 99 2` (TRUE — `anc` is unread at
    `n = 2`) against
    `groverElab 3 1 5 3 6 ≠ groverElab 3 1 5 99 6`.  At `n = 2` the `ite` erases the AND chain, the
    ancilla band, the `.inv` and every Toffoli; `groverA` becomes `∀ j < 0`; and `W`'s `hanc`/`hrec`
    — sharpening 1's headline — constrain a parameter the circuit never reads.  The original file
    put its ONLY `W`-inhabitation and its ONLY state-movement claim there.  §7 now also inhabits
    `W` at `n = 4`, where the chain, the ancillas and the `.inv` are all live.  ⚠ `groverNmoves`
    is still stated at `n = 2` — it is the point where Grover is EXACT, which is what makes it
    provable by hand — so the movement claim still exercises no ancilla.
  * ⚠⚠ **CORRECTED 2026-08-15 — THE NOTE THAT WAS HERE WAS STALE AND WRONG ON BOTH COUNTS.**  It
    read: *"THIS FILE IS OUTSIDE `lake build Exercise`.  It is untracked, and `FormalRV.QParamSpec.lean` does
    not import `FormalRV.QParamSpec.*`."*  `FormalRV.QParamSpec.lean:79` DOES import `FormalRV.QParamSpec.Grover` (all five
    spec files were wired in on 2026-08-14), the file IS tracked (`git status` reports `A`), and
    `lake build Exercise` builds it.  ⇒ the verification quoted for this module is the LIBRARY
    build, not a single-module one.  A note claiming weaker coverage than actually exists is the
    same defect class as one claiming more: it invites a reviewer to discount a real green.
-/
import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
-- ★ THE ONE STRUCTURAL TRAVERSAL (`FormalRV/QParamSpec/Core/Ledger.lean`): §13.3's cost loop rule is an
-- INSTANCE of it, at the `Cost` carrier, and so is MeasAdder's head/rest variant.
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.Shor.Program.Layering
-- ⚠ §12 ONLY: `pad_u_conjTranspose` (the projector is Hermitian) and the SHIPPED Born read-off.
-- The second is what makes §2's `readsProb` an extension of the canonical read-off rather than a
-- second one — see §12's header.
import FormalRV.Core.UComUnitary
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
-- `Real.arcsin` is NOT in the `FormalRV` import closure (`Real.sin` / `Real.sqrt` are).  `S`'s
-- circuit-free object is `sin²((2k+1)·arcsin(2^(-n/2)))`, so the inverse-trig module is pulled in
-- explicitly rather than the angle being smuggled in as a free variable with a `sin θ = …` side
-- condition — which would let a proof pick a `θ` that suits it.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
-- ★ §21's ripple rule: the GENERAL scheduling lemma lives in `FormalRV.QParam.DepthOne`, beside the
-- depth merge, NOT in this spec file. Acyclic: nothing under `FormalRV/` imports `FormalRV/QParamSpec/`.
import FormalRV.QParam.DepthOne

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.Grover

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)

/-! ## §1. THE PROGRAM, ITS ENVIRONMENT, AND ITS FUEL — the `GadgetSpec` data fields -/

/-- ★ **THE CIRCUIT.**  Not a copy: the canonical term of `FormalRV/QParamSpec/Programs.lean`. -/
def groverProg : Circ := FormalRV.QParamSpec.Programs.grover

/-- ★ Where its `call`s resolve.  Closure: `groverOracle → mcz → andChain`. -/
def groverGenv : GadgetEnv := FormalRV.QParamSpec.Oracles.exerciseGadgets

/-- The parameter point, as the program's five names.  `Circ` reads parameters out of a `VarEnv`,
so every obligation below is stated at `groverEnv n k s anc rec` and is therefore ∀-parametric in
all five at once. -/
def groverEnv (n k s anc rec : Nat) : VarEnv :=
  [("n", n), ("k", k), ("s", s), ("anc", anc), ("rec", rec)]

/-- Elaboration fuel.  `Circ.instantiate`'s fuel bounds CALL/NESTING depth only — a loop unrolls
every trip at the SAME fuel — so a CONSTANT is ∀-parametric in `n` and `k`.  `13` is the least
fuel at which the elaborate is `comReady` (§7 pins both the failure at `12` and the success at
`13`); `32` is taken for headroom.  ⚠ Fuel is the one knob that fails SILENTLY (`elab_fuel_zero`);
here it cannot, because too little fuel leaves a `.call` and `Circ.toBaseCom` then returns `none`,
which is a FAILED `grover_W`, not a weaker theorem. -/
def groverFuel : VarEnv → Nat := fun _ => 32

/-- The elaborate at a parameter point — the ONE object every obligation below is stated about. -/
def groverElab (n k s anc rec : Nat) : Circ :=
  elabAt groverGenv [] (groverFuel (groverEnv n k s anc rec)) (groverEnv n k s anc rec) groverProg

/-- Its lowering into the repo's quantum IR, at width `dim`.  `elab → lower`, the canonical path,
no third arrow. -/
noncomputable def groverLower (dim n k s anc rec : Nat) : Option (BaseCom dim) :=
  (groverElab n k s anc rec).toBaseCom [] dim (groverEnv n k s anc rec) 0

/-! ## §2. `W` — WELL-FORMEDNESS.  Highest priority: without these the claim is about another
operator (`SPEC_NORM.md` §1).  The language cannot state any of them. -/

/-! ### ★ **THE PRECONDITIONS**, on the NUMBERS.

* `2 ≤ n` — at `n < 2` the compile-time `ite (nonzero (n−2))` in `mcz` takes its `CZ 0 1` branch
  through ℕ-truncation, and that gate reads wire `1`, which is outside the input band.
* `s < 2^n` — the marked string is an `n`-bit string.  (There is NO hypothesis that the oracle
  "realises a phase flip": `groverOracle` is defined and `s` is a number — sharpening 2.)
  ⚠ **THIS CLAUSE IS DECORATIVE AND IS KEPT AS DOCUMENTATION ONLY.**  §7's "`hs` IS DECORATIVE"
  `#guard` block pins that the elaborate at `s` and at `s + 2^n` are the SAME TERM, and `recProj` reads only
  `s.testBit i` for `i < n`; so every obligation below at `s` is the same proposition as at
  `s % 2^n`, and dropping this clause would change no truth value.  Do not cite it as a
  precondition anything needs.
* the ordered band layout — inputs `[0,n)`, then ancillas `[anc, anc+n−2)`, then records
  `[rec+n, rec+2n)`, all inside `dim` (sharpening 1).

⚠⚠ **`hdim` CHANGED FROM `rec + n ≤ dim` TO `rec + n + n ≤ dim`, AND IT IS A CORRECTION, NOT A
  TIGHTENING FOR CONVENIENCE.**  The surface now declares the program's classical register
  PRIVATELY and 0-BASED (`program[q: rec + n, c: n]` in `Exercise/programs/Grover.prog`), and the
  parser resolves record slot `c[i]` to the physical wire `<program qubits> + i` = `(rec + n) + i`.
  So the record BAND is `[rec+n, rec+2n)`, not `[rec, rec+n)`: `rec` is now the top of the QUBIT
  band minus `n`, and the old clause no longer says "the record band fits inside `dim`".  Left
  unchanged it would be FALSE as a statement of what it names, and `gN_recCell_pure`'s `hr : r < dim`
  would no longer follow from `W`.  ⚠ `hrec` is deliberately NOT relaxed to the weakest sufficient
  `anc + (n−2) ≤ rec + n`: relaxing a `W` clause STRENGTHENS every obligation guarded by it, which
  is not a repair this pass is entitled to make.

⚠ `k` is deliberately UNCONSTRAINED: `k = 0` is a true and empty point of `S`, not a bad one.

⚠⚠ **THE FIVE CLAUSES ARE NOT WRITTEN HERE ANY MORE — 2026-08-20.**  They are the `requires` line
of `Exercise/programs/Grover.prog`'s `spec program:` block, and `grover_requires` below IS that
line's parse (`spec_def`, the same mechanism, the same file and the same `parseChecked` as
`prog_def grover`).  `GroverW` is the `holds` of it, under the ONE interpreter, at this lane's own
parameter point `groverEnv n k s anc rec`.  So the precondition and the circuit it is a
precondition FOR now come from one text, and the copy that could drift is gone.

★ **`GroverW` IS NO LONGER A `structure`, AND THE FIVE FIELD NAMES SURVIVE AS THEOREMS.**  A
`structure` cannot be re-sourced — its fields ARE the arithmetic — so the arithmetic moved to the
`.prog` and `GroverW.hn` … `GroverW.hdim` (§2b) became one-line projections through
`GroverW_eq`.  Dot notation is unchanged: `hW.hn` still elaborates, at the SAME type it had.  What
changed is that the five types are now DERIVED from the file rather than declared here.

⚠ ONE CONSTRUCTION SITE PER FILE HAD TO MOVE: `{ hn := …, hs := … }` structure-instance syntax
does not apply to a `def`, so the three sites that used it now call `GroverW.mk` (§2b), which takes
the same five proofs in the same order. -/
spec_def grover_requires from "programs/Grover.spec" for "program"

/-- ★ **THE PRECONDITIONS**, on the NUMBERS — the `holds` of the parsed `requires` at this lane's
    parameter point.  See the five clauses above and in the `.prog` file. -/
def GroverW (dim n k s anc rec : Nat) : Prop :=
  grover_requires.holds dim (groverEnv n k s anc rec) []

/-! ### §2b. ★★★ THE PIN, AND THE FIVE FIELD NAMES THE REST OF THE TREE STILL USES

`GroverW_eq` is `Iff.rfl` — a DEFINITIONAL equality, not an equivalence — so the parsed
precondition is not merely equivalent to the one this lane always proved under, it IS it.

⚠ WHY THE ACCESSORS ARE STATED WITH THEIR ARITHMETIC TYPES AND NOT AS `h.1`, `h.2.1`, …  An
`obtain`/`.1` against `GroverW` takes its hypotheses' STATED types from the whnf of the parse,
which names `GExpr.eval (("dim", dim) :: groverEnv n k s anc rec) [] …` rather than `n`.  Those
are defeq, but `omega` matches atoms SYNTACTICALLY, so a projection whose result feeds `omega`
must go through `(GroverW_eq …).mp` to recover the bare-variable spelling.  Doing it HERE, once,
inside the five accessors, is what keeps the ~25 downstream `hW.hn`/`hW.hdim` sites untouched —
they consume `2 ≤ n` and `rec + n + n ≤ dim` exactly as they did against the structure. -/

/-- ★★★ **THE PIN: THE PARSED PRECONDITION IS THE ONE THIS LANE ALWAYS PROVED UNDER.**  `Iff.rfl`.
    Edit the `.prog` line and this breaks. -/
theorem GroverW_eq (dim n k s anc rec : Nat) :
    GroverW dim n k s anc rec ↔
      (2 ≤ n ∧ s < 2 ^ n ∧ n ≤ anc ∧ anc + (n - 2) ≤ rec ∧ rec + n + n ≤ dim) := Iff.rfl

/-- The five clauses, in field order — the `structure`'s constructor, as a theorem. -/
theorem GroverW.mk {dim n k s anc rec : Nat} (hn : 2 ≤ n) (hs : s < 2 ^ n) (hanc : n ≤ anc)
    (hrec : anc + (n - 2) ≤ rec) (hdim : rec + n + n ≤ dim) : GroverW dim n k s anc rec :=
  (GroverW_eq dim n k s anc rec).mpr ⟨hn, hs, hanc, hrec, hdim⟩

/-- `W1` — at `n < 2` `mcz`'s `CZ 0 1` branch reads wire `1`, outside the input band. -/
theorem GroverW.hn {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) : 2 ≤ n :=
  ((GroverW_eq dim n k s anc rec).mp h).1

/-- `W2` — the marked string is an `n`-bit string.  ⚠ DECORATIVE (`grover_hs_is_decorative`). -/
theorem GroverW.hs {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) : s < 2 ^ n :=
  ((GroverW_eq dim n k s anc rec).mp h).2.1

/-- `W3` — the ancilla band clears the input band. -/
theorem GroverW.hanc {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) : n ≤ anc :=
  ((GroverW_eq dim n k s anc rec).mp h).2.2.1

/-- `W4` — the record base clears the ancilla band.  `n - 2` is ℕ-monus on both sides. -/
theorem GroverW.hrec {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) :
    anc + (n - 2) ≤ rec :=
  ((GroverW_eq dim n k s anc rec).mp h).2.2.2.1

/-- `W5` — the record band `[rec+n, rec+2n)` fits the device. -/
theorem GroverW.hdim {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) :
    rec + n + n ≤ dim :=
  ((GroverW_eq dim n k s anc rec).mp h).2.2.2.2

/-- `W` in the record's shape.  Off the five-name shape the predicate is `False`, so no obligation
below is ever read at an environment the program was not written for. -/
def groverW (dim : Nat) (env : VarEnv) : Prop :=
  ∃ n k s anc rec : Nat, env = groverEnv n k s anc rec ∧ GroverW dim n k s anc rec

/-! ## §3. `S` — SEMANTIC ACTION.  Exact, ∀-parametric, on the canonical path. -/

/-- The Grover angle: the unique `θ ∈ [0, π/2]` with `sin θ = 2^(−n/2)`.  `2^(−n/2)` is written
`1 / √(2^n)` to stay inside `Real.sqrt` rather than `rpow`. -/
noncomputable def groverAngle (n : Nat) : ℝ := Real.arcsin (1 / Real.sqrt ((2 : ℝ) ^ n))

/-- ★ **THE PAPER'S CIRCUIT-FREE OBJECT** — `sin²((2k+1)·θ)`.  No asymptotics, no `O(·)`, and it
names no reference circuit (`SPEC_NORM.md` rule 2). -/
noncomputable def groverProb (n k : Nat) : ℝ :=
  Real.sin ((2 * (k : ℝ) + 1) * groverAngle n) ^ 2

/-- The projector "the band `[base, base+n)` reads the bits of `s`", where the parameter still
carries the historical name `rec`.  ⚠ `groverS` (§3) applies it at `base := rec + n`, NOT at `rec`:
the record band is `[rec+n, rec+2n)` since the program's classical register is private and 0-based.
A product of
computational-basis projectors at DISTINCT wires, so it is itself a projector. -/
noncomputable def recProj (dim rec n s : Nat) : Square dim :=
  (List.range n).foldl (fun M i => M * proj (rec + i) dim (s.testBit i)) 1

/-- The Born read-off on the density rail: `tr(P_s · ρ)`.  Stated in ℂ rather than through `.re`,
which is STRONGER — it also asserts the imaginary part vanishes. -/
noncomputable def readsProb (dim rec n s : Nat) (ρ : DensityMat dim) : ℂ :=
  Matrix.trace (recProj dim rec n s * ρ)

/-- ★ **`S`.**  From `|0…0⟩`, after `k` iterations, the probability that the record band reads `s`
is EXACTLY `sin²((2k+1)θ)`.  ∀ `n`, ∀ `k`, ∀ `s`, ∀ `anc`, ∀ `rec`, ∀ `dim`.

The obligation is about `C`, the program's own lowering — the circuit is not decoration.

⚠⚠ **THE BAND BASE MOVED FROM `rec` TO `rec + n`, AND THE CLAIM'S CONTENT MOVED WITH IT.**  The
`.prog` surface writes `measure i -> c[i]` into the program's PRIVATE, 0-based classical register,
and the parser resolves `c[i]` to the physical wire `<program qubits> + i`; with
`program[q: rec + n, c: n]` that is `(rec + n) + i`.  `FormalRV.QParamSpec.Programs.grover`'s readout band is
therefore `Circ.mzInto (v "i") (add (add (v "rec") (v "n")) (v "i"))`, and an `S` still reading
`[rec, rec+n)` would be a claim about `n` wires the program never writes — TRUE and empty at every
`W`-admitted point rather than false, which is the worse failure.  Re-pointed, not weakened. -/
def groverS : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C => ∀ n k s anc rec : Nat, env = groverEnv n k s anc rec →
    GroverW dim n k s anc rec →
      readsProb dim (rec + n) n s (c_eval C (pureOf dim (fun _ => false)))
        = ((groverProb n k : ℝ) : ℂ)

/-! ## §4. `A` — ANCILLA CLEANLINESS.  Its own line, never folded into `S`: no value proof detects
its failure (`SPEC_NORM.md` §3). -/

/-- Wire `q` is `|0⟩` in `ρ`: the state is supported in the range of the zero-projector. -/
def ZeroAt (dim q : Nat) (ρ : DensityMat dim) : Prop := proj q dim false * ρ = ρ

/-- ★ **`A`.**  Every AND-chain ancilla returns to `|0⟩` after EVERY diffusion — not merely at the
end.

"After the `t`-th diffusion" is expressed WITHOUT naming a second circuit: the record loop measures
the input band and writes the record band, and touches no ancilla, so the ancilla state after `t`
diffusions is the ancilla state of the WHOLE program run at `k := t`.  Quantifying `t ≤ k` is
therefore exactly the per-iteration claim, stated about `groverProg` alone.

⚠ This is `A` at its hardest — an induction through the `k`-loop, through the `inv` that uncomputes
the chain, and the induction hypothesis is needed at every `t`, which is why `t` is quantified here
and not in `S`. -/
def groverA (dim : Nat) (env : VarEnv) : Prop :=
  ∀ n k s anc rec : Nat, env = groverEnv n k s anc rec → GroverW dim n k s anc rec →
    ∀ t : Nat, t ≤ k → ∀ C : BaseCom dim, groverLower dim n t s anc rec = some C →
      ∀ j : Nat, j < n - 2 → ZeroAt dim (anc + j) (c_eval C (pureOf dim (fun _ => false)))

/-! ## §5. `R` — RESOURCE.  An INDEPENDENT path: nothing in this section mentions `BaseCom`,
`c_eval` or a matrix, and nothing in §3/§4 mentions `Cost`.  They share only `groverProg`. -/

/-- How many of the low `n` bits of `s` are ZERO — the width of the oracle's X-mask, and the one
place the cost depends on the marked string. -/
def zeroBits (s n : Nat) : Nat := ((List.range n).filter (fun i => ! s.testBit i)).length

/-- ★ **THE CLOSED FORM**, in the repo's shipped `Cost` vector.

`2n` Clifford for the opening H-layer plus the record loop's `n·X`; per iteration `4n`
(two H-layers and two X-layers of the diffusion) `+ 2·zeroBits(s,n)` (the oracle's two X-masks)
`+ 6` (two controlled-`Z`s at `crzCost 0 = {cliff := 3}` — one in the oracle's `mcz`, one in the
diffusion's); `4(n−2)` Toffoli per iteration at `7` T each; `n` measurements.

The `(n−2)` factors are ℕ-truncated ON PURPOSE: at `n = 2` `mcz` has no AND chain and the same
formula gives `0` Toffoli, so ONE expression covers `n ≥ 2`.  Pinned at five points in §7.

⚠⚠ **`cliff` FELL FROM `3n + k·(…)` TO `2n + k·(…)` — EXACTLY ONE CLIFFORD PER RELEASED QUBIT, AND
IT IS THE RECORD MIGRATION MEASURED, NOT A WEAKENING.**  The readout cell was
`Circ.mzRecord i (rec+i)` = `measure i i ⨾ cif i (CX i (rec+i) ⨾ X i)`, whose `CX` COPIED the
outcome onto a durable wire — a copy that existed only because `Circ.toBaseCom` discarded
`measure`'s record index.  The lowering now honours it, so the cell is
`Circ.mzInto i ((rec+n)+i)` = `measure i ((rec+n)+i) ⨾ cif ((rec+n)+i) (X i)` and the copy is
gone (the SLOT moved to `(rec+n)+i` separately, on 2026-08-18): the record
loop costs `n` Clifford where it cost `2n`.  Re-measured at eleven parameter points (§7) and proved
at abstract `n`, `k`, `s` by `groverProg_cost` (§13.7) — not adjusted to fit. -/
def groverCost (n k s : Nat) : Cost :=
  { t     := 28 * k * (n - 2)
  , toff  := 4 * k * (n - 2)
  , cliff := 2 * n + k * (4 * n + 2 * zeroBits s n + 6)
  , rot   := 0
  , meas  := n }

/-- `R_count` in the record's shape: the predicate the symbolic cost expression would have to
satisfy — it must evaluate to the closed form at EVERY parameter point, which is what makes an
`R`-spec a spec rather than a measurement at one size. -/
def groverRcount (ce : CostExpr) : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n → ce.eval (groverEnv n k s anc rec) [] = groverCost n k s

/-- ★ **`R` DEPTH IS A PARALLELISM CLAIM**, and here the claim is that there is NO parallelism:
the Toffoli depth EQUALS the Toffoli count and no layer ever holds two gates, because every CCX of
the AND chain shares the previous ancilla.  Model: `Layering.toffoliDepth` / `maxLayerWidth`
(Cliffords propagate ready-times but occupy no layer) — the same pair as
`ExG_NestedShape.nested_R_depth`. -/
def groverRdepth : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n →
    toffoliDepth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = 4 * k * (n - 2)
      ∧ maxLayerWidth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) ≤ 1

/-! ## §6. `N` — NON-VACUITY.  Guards everything above. -/

/-- The `M = 2` companion of `groverProb`: with two marked strings the angle is
`arcsin(√(2/2^n))` and the mass splits between them, so the per-string probability is
`sin²((2k+1)θ₂)/2`.  Present ONLY as the second disjunct of `grover_N_false_at` — it is the
circuit-free object the two-solution falsifier compares against, and no circuit realises it here.
-/
noncomputable def groverProbTwo (n k : Nat) : ℝ :=
  Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt 2 / Real.sqrt ((2 : ℝ) ^ n))) ^ 2 / 2

/-- ★ **A STATE THE GADGET MOVES** — and it is an `∃`, so it asserts that the two lowerings EXIST.
At `n = 2, s = 3, anc = 2, rec = 2, dim = 6` — record band `[rec+n, rec+2n) = {4,5}` — ONE Grover
iteration changes the record-band
distribution: `1/4 ↦ 1`.  `n = 2, k = 1` is the sharp point — Grover is EXACT on four elements. -/
def groverNmoves : Prop :=
  ∃ C₀ C₁ : BaseCom 6,
    groverLower 6 2 0 3 2 2 = some C₀ ∧ groverLower 6 2 1 3 2 2 = some C₁ ∧
      readsProb 6 4 2 3 (c_eval C₀ (pureOf 6 (fun _ => false)))
        ≠ readsProb 6 4 2 3 (c_eval C₁ (pureOf 6 (fun _ => false)))

/-- ⚠ **`S` WITH THE ITERATION COUNT SHIFTED BY ONE.**  At `n = 2, k = 0` the record band reads `s`
with the `k = 1` probability.  A configuration where THE SPEC — not a reference value — is FALSE,
stated ON THE CIRCUIT: refuting it needs the `k = 0` lowering to EXIST and its record-band marginal
to be `1/4`, not `1`.  Stated in `∀ C, lowering = some C → …` form ON PURPOSE, so that its negation
is `∃ C, lowering = some C ∧ …` and a `none` lowering cannot refute it for free. -/
def groverNfalse_S_shifted : Prop :=
  ∀ C : BaseCom 6, groverLower 6 2 0 3 2 2 = some C →
    readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = ((groverProb 2 1 : ℝ) : ℂ)

/-- ⚠ **THE RECORD BAND IS NEVER WRITTEN.**  `rec + 0` is still `|0⟩` at the end of the `n = 2,
k = 1` run.  False, because bit `0` of `s = 3` is set and Grover is exact there — so the record loop
is load-bearing and `A`'s band choice is not arbitrary.  Same `∀ C, … = some C → …` shape, same
reason. -/
def groverNfalse_A_band : Prop :=
  ∀ C : BaseCom 6, groverLower 6 2 1 3 2 2 = some C →
    ZeroAt 6 4 (c_eval C (pureOf 6 (fun _ => false)))

/-- ⚠ **`R` IS BLIND TO THE MARKED STRING.**  The cost at `s = 9` equals the cost at `s = 0`.
False — `zeroBits 9 4 = 2` against `zeroBits 0 4 = 4`, a four-Clifford gap at `k = 1` — and it is
the ONLY disjunct that makes `N` guard the resource rail at all.  Compiled control in §7. -/
def groverNfalse_R_blind : Prop :=
  Circ.cost? (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = some (groverCost 4 1 0)

/-- ★ **SIX NAMED CONFIGURATIONS WHERE THE SPEC IS FALSE**, as a DISJUNCTION — so `N_refuted` must
refute ALL SIX, not merely the easiest.

⚠ **2026-08-14, ADVERSARIAL PASS: disjuncts 4–6 were ADDED because 1–3 do not guard the spec.**
Disjuncts 1 and 2 are non-identities between REFERENCE VALUES and mention no circuit; disjunct 3 is
a syntactic fact about `groverProg` already discharged in §7.  The deletion test they all fail:
replace `groverProb n k` by `groverProb n (k+1)` inside `groverS` — wrong at every `k` — and
`grover_N` is unchanged and still true.  Disjuncts 4–6 are the repair: each names a configuration
at which `groverS`, `groverA`'s band, or `grover_R_count` is false, and each mentions the LOWERING
or the ELABORATE, so none of them survives deleting the circuit.

1. **THE LOOP IS LOAD-BEARING (on the VALUE).**  `groverProb 2 1 = groverProb 2 0` says one
   iteration changes nothing.  False: `1 ≠ 1/4`.  (This is what `SPECS.md` §2's "false at `k = 0`"
   was reaching for; `k = 0` itself is a point where the spec is TRUE — sharpening 6.)  ⚠ Discriminates
   a `k`-independent REFERENCE FORMULA, not a `k`-independent circuit claim.
2. **THE SPEC IS ABOUT ONE SOLUTION (on the VALUE).**  `groverProb 2 1 = groverProbTwo 2 1` says an
   oracle marking TWO strings would give the same number.  False: `1 ≠ 1/4`.  This is `SPECS.md`
   §2's headline falsifier, stated on the VALUE because sharpening 2 removed the free oracle the
   prose varied.  ⚠ Same limitation as 1.
3. **THE CALLS MUST BE RESOLVED.**  `comReady` of the UNELABORATED program says `Circ.toBaseCom`
   would accept it.  False — `groverProg` is a `.call` tree — which makes `groverFuel` load-bearing.
   ⚠ Syntactic, and already proved in §7, so this disjunct is free.
4. **`S` OFF BY ONE ITERATION** — `groverNfalse_S_shifted`, on the circuit.
5. **`A`'s BAND IS ARBITRARY** — `groverNfalse_A_band`, on the circuit.
6. **`R` IS BLIND TO `s`** — `groverNfalse_R_blind`, on the elaborate. -/
def groverNfalse : Prop :=
  groverProb 2 1 = groverProb 2 0
    ∨ groverProb 2 1 = groverProbTwo 2 1
    ∨ groverProg.comReady = true
    ∨ groverNfalse_S_shifted
    ∨ groverNfalse_A_band
    ∨ groverNfalse_R_blind

/-! ## §7. THE COMPILED CONTROLS — the only proofs in this file

Every one of these is a fact the statements above depend on.  They are compiled so that the
resource closed form, the fuel choice and the two residuals cannot drift into prose. -/

/-- ⚠ **RESIDUAL (a), AS A FACT ABOUT GROVER — AND ONLY AT THESE TWO `rknown`.**  Partial
evaluation inlines EVERY call (`hasCall = false`) and the symbolic cost is STILL `none`; the blocker
was the `.inv` with which `mcz` uncomputes its AND chain.

★★★ **CLOSED 2026-08-17, AND THIS THEOREM IS THE REVERSAL.**  It used to be
`grover_symbolic_cost_is_blocked` and assert `isNone = true`.  `Circ.costN?`, `Circ.costSymN` and
`Layering.opSupports` now charge an `.inv` its BODY'S tally, in lockstep, under
`Circ.revCostOk` (`GateLang.lean` §8b) — so the walk that refused Grover's uncompute no longer
does.  Measured at the same two points the old theorem refused at. -/
theorem grover_symbolic_cost_is_available :
    (Circ.pevalAt groverGenv [] [] 64 groverProg).hasCall = false
      ∧ (Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg)).isSome = true
      ∧ (Circ.costSym (Circ.pevalAt groverGenv [] (groverEnv 4 1 9 4 8) 64 groverProg)).isSome
          = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- ★★★ **THE PERMISSIVE-CONSTANT TRAP IS CLOSED, AND THIS THEOREM RECORDS THAT.**

This was `grover_rknown_pin_reopens_the_symbolic_cost`, and it existed because the symbolic cost
succeeded ONLY when the loop bound was pinned in `rknown`: at `n := 2` the compile-time
`ite (nonzero (n−2))` folded to the chain-free `CZ 0 1` branch, no `.inv` survived, and
`Circ.costSym` succeeded — while at `n := 3` and at `rknown := []` it refused.  So a green
`R_holds` could be bought by pinning a loop bound, which `Norm.lean:170` forbids in prose and
nothing enforced.

⇒ **There is nothing left to buy.**  The `.inv` widening makes the walk succeed at `n := 3` and at
`rknown := []` as well, so the pin is no longer the difference between a costed program and a
refused one.  The three conjuncts are the same three points, now all `true`. -/
theorem grover_symbolic_cost_needs_no_rknown_pin :
    (Circ.costSym (Circ.pevalAt groverGenv [] [("n", 2)] 64 groverProg)).isSome = true
      ∧ (Circ.costSym (Circ.pevalAt groverGenv [] [("n", 3)] 64 groverProg)).isSome = true
      ∧ (Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg)).isSome = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

-- ⚠ …AND WHAT THAT GREEN `R_holds` WOULD BE CLAIMING.  The `n := 2`-pinned term, costed at an
-- environment that says `n = 5`: FIVE measurements, ZERO Toffoli.  A five-qubit Grover whose
-- multi-control is free.  This is the content-free object the hole above hands out.
-- ★ `cliff` FELL FROM `45` TO `40` — the five released qubits each lost the `CX` copy-out that
--   `Circ.mzRecord` needed and `Circ.mzInto` does not.  Re-measured, not adjusted.
#guard Circ.costN? 0 (groverEnv 5 1 21 5 10) []
         (Circ.pevalAt groverGenv [] [("n", 2)] 64 groverProg)
       = some { t := 0, toff := 0, cliff := 40, rot := 0, meas := 5 }

/-- ⚠ **RESIDUAL (b), AS A FACT ABOUT GROVER.**  `GadgetSpec.loopsLive` cannot see `k = 0`: the
elaborate has no `forRange` node left, so `loopsRun` is `true` at `k = 0` exactly as at `k = 1`.
The record's zero-trip guard is therefore vacuous here. -/
theorem grover_loopsLive_is_vacuous :
    loopsRun [] (groverEnv 4 0 9 4 8) (groverElab 4 0 9 4 8) = true
      ∧ loopsRun [] (groverEnv 4 1 9 4 8) (groverElab 4 1 9 4 8) = true := by
  refine ⟨by rfl, by rfl⟩

/-- ⚠⚠ **…BUT THE ZERO-TRIP GUARD IS ALIVE ONE STEP EARLIER.**  On the SOURCE program the very same
walk REFUSES `k = 0` and `n = 0` and accepts `k = 1`.  So `loopsLive`'s vacuity is a property of
WHERE `GadgetSpec` applies the guard (after `elabAt`, which has already unrolled the loop away), not
a property of Grover — and the claim that "`N` bites instead" is false, since no disjunct of
`groverNfalse` mentions `k`.  This theorem is what makes the vacuity ATTRIBUTABLE. -/
theorem grover_zero_trip_guard_is_alive_at_source :
    loopsRun [] (groverEnv 3 0 5 3 6) groverProg = false
      ∧ loopsRun [] (groverEnv 0 1 0 0 0) groverProg = false
      ∧ loopsRun [] (groverEnv 3 1 5 3 6) groverProg = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- ★ **THE FUEL IS NOT ARBITRARY.**  `11` leaves a `.call` (so `Circ.toBaseCom` returns `none`);
`12` is enough; `32` is the value taken.

★★ **THE THRESHOLD FELL FROM 13 TO 12 WHEN `Circ.inv` WAS DELETED, AND THAT IS THE DELETION
MEASURED.**  `mcz`'s uncompute used to be `.inv (.call "andChain" …)` — TWO nodes, and
`instantiate` spends one fuel level per node, so the reversal cost a level of its own.  It is now
`.call "!rev!andChain" …`: ONE node, resolved in one step, because the direction rides on the name
rather than on a wrapper.  Measured, not argued — `comReady` first holds at 12. -/
theorem grover_fuel_threshold :
    (Circ.instantiate groverGenv [] 11 (groverEnv 4 1 9 4 8) groverProg).comReady = false
      ∧ (Circ.instantiate groverGenv [] 12 (groverEnv 4 1 9 4 8) groverProg).comReady = true
      ∧ (groverElab 4 1 9 4 8).comReady = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- ★ **DISJUNCT 3 OF `grover_N_false_at`, DISCHARGED.**  The unelaborated program is not
`comReady`. -/
theorem grover_prog_is_not_comReady : groverProg.comReady = false := by rfl

/-- ⚠ **`W` IS SATISFIABLE, AND IT IS SATISFIED AT THE POINT `N` USES.**  `LoweringCert`'s lesson:
a precondition nothing can meet blocks every defect by blocking everything, so the bar has to be
shown to admit something.  `dim = 6`, `n = 2`, `s = 3`, `anc = 2`, `rec = 2` is exactly
`groverNmoves`'s configuration — the sharp point where Grover is exact. -/
theorem grover_W_is_inhabited : GroverW 6 2 1 3 2 2 ∧ groverW 6 (groverEnv 2 1 3 2 2) :=
  have h : GroverW 6 2 1 3 2 2 :=
    GroverW.mk (by omega) (by omega) (by omega) (by omega) (by omega)
  ⟨h, ⟨2, 1, 3, 2, 2, rfl, h⟩⟩

/-- ⚠⚠ **AND THE INHABITATION ABOVE IS AT THE ONE POINT WHERE THE EXERCISE IS COMPILED AWAY.**
At `n = 2` the `ite` erases the AND chain, the ancilla band, the `.inv` and every Toffoli, so
`grover_W_is_inhabited` witnesses `W` at a point where `groverA` is `∀ j < 0` and `hanc`/`hrec`
constrain a parameter the circuit never reads (the `#guard` block below).  This is the same
`W`, inhabited at `n = 4`, where the chain, the two ancillas `[4,6)` and the `.inv` are all LIVE
and the elaborate carries `4·k·(n−2) = 8` Toffoli.

⚠ `dim` MOVED FROM `12` TO `16` — the record band of this configuration is `[rec+n, rec+2n)`
= `[12,16)`, not `[8,12)` (see `GroverW.hdim`).  `12` no longer satisfies `W` here; `16` is the
least width that does.  The chain / ancilla / Toffoli content of the point is unchanged. -/
theorem grover_W_is_inhabited_with_a_live_chain :
    GroverW 16 4 1 9 4 8 ∧ groverW 16 (groverEnv 4 1 9 4 8) :=
  have h : GroverW 16 4 1 9 4 8 :=
    GroverW.mk (by omega) (by norm_num) (by omega) (by omega) (by omega)
  ⟨h, ⟨4, 1, 9, 4, 8, rfl, h⟩⟩

/-- ★ **…AND IT IS NOT `True`.**  ⚠ **2026-08-14: EXTENDED FROM THREE CLAUSES TO FIVE.**  The
previous version separated `hn`, `hs`, `hanc` and advertised itself as "one per clause that could
have been dropped"; `hrec` and `hdim` had none, and `hs` is DECORATIVE
(`grover_hs_is_decorative`), so only ONE of the three separated a clause any obligation needs.
Five configurations now, one per field:
`n = 1` (`mcz` reads the out-of-band wire `1`); an `s` too wide for the input band (kept, but see
the ⚠ on `GroverW.hs`); an ancilla band colliding with the input band; a record base BELOW the top
of the ancilla band; and a record band running off the end of `dim`. -/
theorem grover_W_separates :
    ¬ GroverW 6 1 1 1 1 2 ∧ ¬ GroverW 6 2 1 4 2 4 ∧ ¬ GroverW 8 3 1 7 2 5
      ∧ ¬ GroverW 9 3 1 5 4 4 ∧ ¬ GroverW 5 2 1 3 2 2 :=
  ⟨fun h => by have := h.hn; omega,
   fun h => by have := h.hs; omega,
   fun h => by have := h.hanc; omega,
   fun h => by have := h.hrec; omega,
   fun h => by have := h.hdim; omega⟩

-- ⚠ `hs : s < 2^n` IS DECORATIVE — the compiled proof.  `13 ≥ 2^3` and `25 ≥ 2^4` both VIOLATE the
-- clause, and both elaborate to the SAME TERM as an admitted `s`.  The elaborate reads `s` only
-- through `GPred.testBit s i` for `i < n`, and `recProj` likewise, so every obligation in this file
-- at `s` is the same proposition as at `s % 2^n`.  Dropping `hs` would change no truth value.
#guard groverElab 3 2 5 3 6 = groverElab 3 2 13 3 6
#guard groverElab 4 1 9 4 8 = groverElab 4 1 25 4 8
#guard Circ.cost? (groverEnv 3 2 13 3 6) [] (groverElab 3 2 13 3 6) = some (groverCost 3 2 13)

-- ⚠⚠ `anc` IS AN UNREAD PARAMETER AT `n = 2` — the compiled proof, and the reason
-- `grover_W_is_inhabited` and `groverNmoves` are not enough on their own.  Moving `anc` from `2` to
-- `99` changes NOTHING at `n = 2`, and changes the term at `n = 3`.  `Circ.wires` at `n = 2` is
-- `{0,1,4,5}` — the ancilla wire `2` never appears — and the Toffoli count there is `0`.
#guard groverElab 2 1 3 2 2 = groverElab 2 1 3 99 2
#guard ¬ (groverElab 3 1 5 3 6 = groverElab 3 1 5 99 6)
#guard (Circ.cost? (groverEnv 2 1 3 2 2) [] (groverElab 2 1 3 2 2)).map Cost.toff = some 0
#guard (Circ.cost? (groverEnv 3 1 5 3 6) [] (groverElab 3 1 5 3 6)).map Cost.toff = some 4

-- ★ THE MASK COUNTER, PINNED.  `zeroBits` is the only place `R` depends on the marked string,
-- so a wrong reading of it would silently shift every Clifford count.
#guard zeroBits 3 2 = 0
#guard zeroBits 0 2 = 2
#guard zeroBits 5 3 = 1
#guard zeroBits 9 4 = 2

-- ★ THE CLOSED FORM, PINNED AT FIVE PARAMETER POINTS (`n = 2,3,4`; `k = 0,1,2`; `s` with 0, 1 and
-- 2 zero bits).  `#guard` at small scale is the sanity check the spec is NOT stated as
-- (`SPEC_NORM.md` rule 1) — `grover_R_count` below is the claim.
#guard Circ.cost? (groverEnv 2 1 3 2 2) [] (groverElab 2 1 3 2 2) = some (groverCost 2 1 3)
#guard Circ.cost? (groverEnv 2 1 0 2 2) [] (groverElab 2 1 0 2 2) = some (groverCost 2 1 0)
#guard Circ.cost? (groverEnv 3 1 7 3 4) [] (groverElab 3 1 7 3 4) = some (groverCost 3 1 7)
#guard Circ.cost? (groverEnv 3 2 5 3 6) [] (groverElab 3 2 5 3 6) = some (groverCost 3 2 5)
#guard Circ.cost? (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = some (groverCost 4 1 9)
#guard Circ.cost? (groverEnv 4 0 9 4 8) [] (groverElab 4 0 9 4 8) = some (groverCost 4 0 9)

-- ⚠ …AND BEYOND THE ORIGINAL SIX.  The closed form was pinned only at `n ≤ 4`, `k ≤ 2`; these are
-- the points an adversarial pass added, including a `k` well above `n` and an all-zero `s`.
#guard Circ.cost? (groverEnv 5 3 21 5 10) [] (groverElab 5 3 21 5 10) = some (groverCost 5 3 21)
#guard Circ.cost? (groverEnv 6 2 40 6 12) [] (groverElab 6 2 40 6 12) = some (groverCost 6 2 40)
#guard Circ.cost? (groverEnv 7 1 100 7 14) [] (groverElab 7 1 100 7 14) = some (groverCost 7 1 100)
#guard Circ.cost? (groverEnv 3 5 5 3 6) [] (groverElab 3 5 5 3 6) = some (groverCost 3 5 5)
#guard Circ.cost? (groverEnv 4 4 0 4 8) [] (groverElab 4 4 0 4 8) = some (groverCost 4 4 0)

-- ★ THE `R` FALSIFIER OF `N` (disjunct 6), COMPILED: the cost at `s = 9` is NOT the cost at
-- `s = 0`.  Without this `N` says nothing whatever about the resource rail.
#guard ¬ (groverCost 4 1 9 = groverCost 4 1 0)
#guard ¬ (Circ.cost? (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = some (groverCost 4 1 0))

-- ★ AND THE DEPTH CLAIM, AT THE SAME POINTS: depth = Toffoli count, width ≤ 1.
#guard toffoliDepth (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = 4 * 1 * (4 - 2)
#guard maxLayerWidth (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) ≤ 1
#guard toffoliDepth (groverEnv 3 2 5 3 6) [] (groverElab 3 2 5 3 6) = 4 * 2 * (3 - 2)
#guard maxLayerWidth (groverEnv 3 2 5 3 6) [] (groverElab 3 2 5 3 6) ≤ 1
#guard toffoliDepth (groverEnv 5 3 21 5 10) [] (groverElab 5 3 21 5 10) = 4 * 3 * (5 - 2)
#guard maxLayerWidth (groverEnv 5 3 21 5 10) [] (groverElab 5 3 21 5 10) ≤ 1
#guard toffoliDepth (groverEnv 6 2 40 6 12) [] (groverElab 6 2 40 6 12) = 4 * 2 * (6 - 2)
#guard maxLayerWidth (groverEnv 6 2 40 6 12) [] (groverElab 6 2 40 6 12) ≤ 1
-- ⚠ THIS ONE IS `0 = 0` AND CARRIES NO INFORMATION — kept only to mark that it does not.
#guard toffoliDepth (groverEnv 2 1 3 2 2) [] (groverElab 2 1 3 2 2) = 4 * 1 * (2 - 2)

-- ⚠⚠ WHY THAT GUARD IS UNINFORMATIVE, AND WHY `R_depth` MUST STAY ON THE ELABORATE.
-- `Layering.toffoliDepth` returns `0` — NOT `none` — on a term it cannot walk.  On the
-- call-bearing SOURCE program, and on the `.inv`-bearing partial evaluate, it reports `0` while the
-- real Toffoli depth at that point is `8`.  So (i) the `n = 2` guard above is satisfied by a
-- REFUSAL exactly as by a correct walk, and (ii) restating `grover_R_depth` on `Circ.pevalAt` — the
-- non-elaborating entry point `Norm.lean`'s header demands for `R` — would make it SILENTLY WRONG
-- rather than symbolic.  Residual (c).
#guard toffoliDepth (groverEnv 4 1 9 4 8) [] groverProg = 0
#guard toffoliDepth (groverEnv 4 1 9 4 8) [] (Circ.pevalAt groverGenv [] [] 64 groverProg) = 8
#guard toffoliDepth (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = 8

-- ★ THE `n = 1` / `n = 0` DEGENERACIES OF SHARPENING 6 ARE REAL, NOT ASSUMED: at `n ≤ 1` the
-- `mcz` gadget emits `CZ 0 1`, a gate that reads wire `1` — outside an input band of width `n`.
-- (That is why `2 ≤ n` is in `W`; it is NOT why the formula fails, because it does not fail.)
#guard (Circ.instantiate groverGenv [] 32 (groverEnv 1 1 1 1 2) groverProg).comReady = true
#guard 1 ∈ Circ.wires (groverEnv 1 1 1 1 2) [] (Circ.instantiate groverGenv [] 32
          (groverEnv 1 1 1 1 2) groverProg)

/-! ## §8. THE FIVE OBLIGATIONS, NAMED PER `SPEC_NORM.md` §7

Each is the record's field type at Grover's field values.  A proof lane turns each `def … : Prop`
into a `theorem` of the same name-stem. -/

/-- **`grover_W`** — at every `W`-admitted point the program LOWERS and the lowering DOES SOMETHING
(`GadgetSpec.lowers`), and no loop is empty (`GadgetSpec.loopsLive`).  ⚠ The second conjunct is
vacuous here; see residual (b). -/
def grover_W : Prop :=
  ∀ (dim : Nat) (env : VarEnv), groverW dim env →
    (∃ C : BaseCom dim,
        (elabAt groverGenv [] (groverFuel env) env groverProg).toBaseCom [] dim env 0 = some C
          ∧ 0 < comOps C)
      ∧ loopsRun [] env (elabAt groverGenv [] (groverFuel env) env groverProg) = true

/-- **`grover_S`** — the exact amplitude law, on the program's own lowering. -/
def grover_S : Prop :=
  ∀ (dim : Nat) (env : VarEnv), groverW dim env → ∀ C : BaseCom dim,
    (elabAt groverGenv [] (groverFuel env) env groverProg).toBaseCom [] dim env 0 = some C →
      groverS dim env C

/-- **`grover_A`** — the ancillas are clean after every diffusion. -/
def grover_A : Prop := ∀ (dim : Nat) (env : VarEnv), groverW dim env → groverA dim env

/-- **`grover_R_count`** — the DISCHARGEABLE resource rail: the shipped concrete cost walk on the
elaborate equals the closed form at EVERY parameter point.  Independent of `S`/`A`: it mentions no
`BaseCom`, no `dim` and no state. -/
def grover_R_count : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n →
    Circ.cost? (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = some (groverCost n k s)

/-- ★★★★★★ **`grover_R_count_symbolic` — DISCHARGED** by `GroverSClose.grover_R_holds`.
`GadgetSpec.R_holds`'s exact shape AT `rknown := []`: `grover_symbolic_cost_is_available` shows the
symbolic walk succeeds there, and `GroverSClose` §8 proves the resulting `CostExpr` evaluates to
`groverCost n k s` at every parameter point with `2 ≤ n`.  Stated rather than omitted, because a
residual that is not in the build is a residual that gets forgotten — and this one got closed.

⚠⚠ **DO NOT "CLOSE" THIS BY MOVING `rknown`.**  `grover_symbolic_cost_needs_no_rknown_pin` shows
`rknown := [("n", 2)]` makes the first conjunct TRUE — by folding the multi-control away.  What
still fails there is `groverRcount`'s `∀ n ≥ 2`; a lane that ALSO weakens `R_count` to the `n = 2`
slice gets a green `GadgetSpec` claiming a five-qubit Grover costs zero Toffoli.  The `∀ n ≥ 2` in
`groverRcount` is the only thing standing between this record and that. -/
def grover_R_count_symbolic : Prop :=
  ∃ ce : CostExpr, Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg) = some ce
    ∧ groverRcount ce

/-! ### ★★ CALIBRATION FOR `grover_R_count_symbolic` — the closed form AGREES with the symbolic
walk at eight spread parameter points, now that the walk exists.

⚠ THIS IS NOT THE SPEC AND MUST NOT BE READ AS ONE (`SPEC_NORM.md` rule 1): `groverRcount` demands
the equality at EVERY `n k s` with `2 ≤ n`, and eight points are eight points.  What they are for is
calibration — before the widening the symbolic walk was `none`, so there was no `ce` to compare
anything against and no way to tell a wrong closed form from an unreachable one.  Now there is.

★ THE TWO `n = 2` ROWS ARE THE INTERESTING ONES: there `mcz`'s compile-time `ite (nonzero (n−2))`
takes the CHAIN-FREE `CZ 0 1` branch, so the Toffoli terms vanish — and `groverCost`'s
`4·k·(n−2)` vanishes with them.  A parametric proof must case-split exactly there.

⚠ AND THE ARITHMETIC IS ℕ: at `n = 2` the factor `n − 2` is `0` by truncation, not by cancellation,
which is why `2 ≤ n` is a hypothesis of `groverRcount` and not a convenience. -/
private def groverRcountAt (n k s : Nat) : Bool :=
  (Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg)).map
      (fun ce => CostExpr.eval (groverEnv n k s (n + 1) (2 * n + 2)) [] ce)
    == some (groverCost n k s)

#guard groverRcountAt 2 1 3
#guard groverRcountAt 2 2 1
#guard groverRcountAt 3 1 5
#guard groverRcountAt 3 2 0
#guard groverRcountAt 4 1 9
#guard groverRcountAt 4 3 6
#guard groverRcountAt 5 1 21
#guard groverRcountAt 6 2 40

-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL — the guards above are not satisfied by just any closed form.
-- Shifting the iteration count by one makes the comparison FALSE at a point where the correct form
-- holds, so the eight `#guard`s are discriminating rather than decorative.
#guard ((Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg)).map
          (fun ce => CostExpr.eval (groverEnv 4 1 9 5 10) [] ce)
        == some (groverCost 4 2 9)) = false

/-- **`grover_R_depth`** — depth equals the Toffoli count; no layer holds two gates. -/
def grover_R_depth : Prop := groverRdepth

/-- **`grover_N`** — a state the gadget moves, AND all three named falsifying configurations are
genuinely false. -/
def grover_N : Prop := groverNmoves ∧ ¬ groverNfalse

/-! ## §9. THE ASSEMBLER — the check that §8 really is `GadgetSpec`

⚠ It compiles TODAY, with no `sorry`: the seven obligations are hypotheses, not axioms, and their
types are the record's field types at Grover's field values.  A missing or mis-quantified line
below would be a TYPE ERROR here, which is the whole point of turning prose into a record.

★★★★★★ **AND IT IS NOW APPLIED, AT THE FIELD VALUES CHOSEN BELOW, WITH ZERO HYPOTHESES.**
`FormalRV/QParamSpec/GroverSClose.lean` §9's `groverSpecFull` is this record with all six obligations
supplied by name — `grover_R_holds` (§8 there) discharges `hRsym` at `rknown := []`, the honest
point, with `groverRcount`'s `∀ n k s anc rec, 2 ≤ n` intact.

⚠⚠ **THIS BLOCK USED TO SAY "It can never be APPLIED at the field values chosen below" AND THAT
WAS WRONG TWICE OVER.**  It was already stale when written — `rknown := []` makes `hRsym`
REACHABLE (`grover_symbolic_cost_is_available`, §7), which is the opposite of unreachable — and it
is now refuted outright by a proof.  ⚠ What remains TRUE and load-bearing is the warning below
`grover_R_count_symbolic`: `rknown` is a FIELD, pinning the loop bound `n := 2` in it folds the
multi-control away (`grover_symbolic_cost_needs_no_rknown_pin`), and the `∀ n ≥ 2` in
`groverRcount` is the only thing standing between this record and a green claim that a five-qubit
Grover costs zero Toffoli.  `rknown := []` stays. -/
noncomputable def groverSpec
    (hW : grover_W) (hS : grover_S) (hA : grover_A)
    (hRsym : grover_R_count_symbolic) (hRd : grover_R_depth)
    (hN : grover_N) : GadgetSpec where
  name        := "grover"
  prog        := groverProg
  genv        := groverGenv
  aenv        := []
  fuel        := groverFuel
  W           := groverW
  S           := groverS
  lowers      := fun dim env h => (hW dim env h).1
  loopsLive   := fun dim env h => (hW dim env h).2
  S_holds     := hS
  A           := groverA
  A_holds     := hA
  rknown      := []
  rfuel       := 64
  R_count     := groverRcount
  R_holds     := hRsym
  R_depth     := groverRdepth
  R_depth_holds := hRd
  N_moves     := groverNmoves
  N_moves_holds := hN.1
  N_false_at  := groverNfalse
  N_refuted   := hN.2

/-- …and the assembled spec really carries THE program, not a lookalike. -/
theorem groverSpec_prog
    (hW : grover_W) (hS : grover_S) (hA : grover_A)
    (hRsym : grover_R_count_symbolic) (hRd : grover_R_depth) (hN : grover_N) :
    (groverSpec hW hS hA hRsym hRd hN).prog = FormalRV.QParamSpec.Programs.grover := rfl

#verify_clean FormalRV.QParamSpec.Grover.grover_symbolic_cost_is_available
#verify_clean FormalRV.QParamSpec.Grover.grover_symbolic_cost_needs_no_rknown_pin
#verify_clean FormalRV.QParamSpec.Grover.grover_loopsLive_is_vacuous
#verify_clean FormalRV.QParamSpec.Grover.grover_zero_trip_guard_is_alive_at_source
#verify_clean FormalRV.QParamSpec.Grover.grover_fuel_threshold
#verify_clean FormalRV.QParamSpec.Grover.grover_prog_is_not_comReady
#verify_clean FormalRV.QParamSpec.Grover.grover_W_is_inhabited
#verify_clean FormalRV.QParamSpec.Grover.grover_W_is_inhabited_with_a_live_chain
#verify_clean FormalRV.QParamSpec.Grover.grover_W_separates
#verify_clean FormalRV.QParamSpec.Grover.groverSpec_prog


/-! ## §10. ★ THE PROOF LANE — GROUNDNESS, AT ABSTRACT `n`, `k`, `s`, `anc`, `rec`

★ **This is the Layer-1 half of `grover_W`**, and it is the structurally hard half: `Circ.toBaseCom`
returns `none` on any surviving `.call`, `.ite`, `forRange*` or `.inv`, so without this there is no
`BaseCom` for `S` or `A` to be about.  Nothing below evaluates `n`, `k` or `s`.

Three things make Grover harder than §1 DJ, and each is handled explicitly:

  * **A COMPILE-TIME BRANCH ON A PARAMETER, not on a loop binder.**  `mcz`'s
    `ite (nonzero (n−2))` cannot resolve at abstract `n`, so `mcz_elab_isGround` CASE-SPLITS on it
    and proves BOTH arms ground — the `n = 2` arm (bare `CZ 0 1`, no chain, no ancilla, no `.inv`)
    and the `n > 2` arm.
  * **AN `.inv`.**  `elab_inv` is elaborate-THEN-reverse, so the elaborate carries a
    `Circ.reverse`, not an `.inv`; `isGround_reverse` is what keeps it ground.
  * **NESTED LOOPS.**  The `k`-loop's body contains the oracle call and the whole diffusion, each
    of which contains further loops.  `isGround_unrollAsc` applies at BOTH levels, at abstract trip
    counts.

⚠ **FUEL.**  `groverFuel = 32` and the requirement is `f + 17`; §7's `grover_fuel_threshold` pins
`13` as the least fuel for `comReady`, which is a WEAKER test (it accepts surviving `ite`/`forRange`
and only forbids `call`/`inv`/`prim`).  Groundness needs the loops unrolled too, hence the larger
figure.  Both are constants: a loop unrolls every trip at the SAME fuel.
-/

/-! ### The gadget definitions, DOC-INSENSITIVELY -/

theorem andChain_defines :
    ∃ d : GadgetDef, groverGenv.find "andChain" = some d
      ∧ d.params = ["n", "anc"]
      ∧ d.body = (Circ.CCX (.lit 0) (.lit 1) (.var "anc")
          ⨾ Circ.forRange "j" (.lit 1) ((GExpr.var "n").sub (.lit 2))
              (Circ.CCX ((GExpr.var "j").add (.lit 1))
                (((GExpr.var "anc").add (GExpr.var "j")).sub (.lit 1))
                ((GExpr.var "anc").add (GExpr.var "j")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mcz_defines :
    ∃ d : GadgetDef, groverGenv.find "mcz" = some d
      ∧ d.params = ["n", "anc"]
      ∧ d.body = Circ.ite (GPred.nonzero ((GExpr.var "n").sub (.lit 2)))
          (Circ.call "andChain" [.var "n", .var "anc"] MapExpr.idM
            ⨾ Circ.ctrl (((GExpr.var "anc").add (GExpr.var "n")).sub (.lit 3))
                (Circ.Z ((GExpr.var "n").sub (.lit 1)))
            ⨾ Circ.callRev "andChain" [.var "n", .var "anc"] MapExpr.idM)
          (Circ.CZ (.lit 0) (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem groverOracle_defines :
    ∃ d : GadgetDef, groverGenv.find "groverOracle" = some d
      ∧ d.params = ["n", "s", "anc"]
      ∧ d.body = (Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "s") (.var "i")) Circ.skip (Circ.X (.var "i")))
          ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.ite (GPred.testBit (.var "s") (.var "i")) Circ.skip (Circ.X (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §1. The AND chain elaborates ground, ∀ width -/

theorem andChain_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
      (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 1 + 1 + 1) env
      (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
        ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
            (Circ.CCX ((GExpr.var "j").add (.lit 1))
              (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
              ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))) = true
  rw [FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [FormalRV.QParam.elab_CCX]; rfl
  · rw [FormalRV.QParam.elab_forRange]
    refine FormalRV.QParam.isGround_unrollAsc (fun j => ?_) _
    rw [FormalRV.QParam.elab_CCX]; rfl

/-! ### §2. `mcz` elaborates ground — BOTH branches of its compile-time `ite` -/

theorem mcz_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 8 + 1) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 7 + 1) env
      (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
        (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
          ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
                (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
              (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
          ⨾ Circ.callRev "andChain"
              [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
        (Circ.CZ (.lit 0) (.lit 1)))) = true
  rw [FormalRV.QParam.elab_ite]
  -- ★ THE COMPILE-TIME BRANCH.  At `n = 2` the chain, the ancillas and the `.inv` all vanish.
  by_cases hb : (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true
  · rw [if_pos hb]
    show FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 5 + 1 + 1) env
        (Circ.call "andChain" [_, _] MapExpr.idM ⨾ _ ⨾ Circ.callRev "andChain" [_, _] MapExpr.idM)) = true
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
    refine ⟨andChain_elab_isGround aenv env (f + 1) _ _, ?_, ?_⟩
    · -- the controlled phase: `Circ.Z t = Rz t 0`, a leaf
      rw [FormalRV.QParam.elab_ctrl]
      show (FormalRV.QParam.isLitE _ && FormalRV.QParam.isGround
        (elabAt groverGenv aenv (f + 5) env (Circ.Rz _ (.lit 0)))) = true
      rw [FormalRV.QParam.elab_Rz]
      rfl
    · -- the uncompute: elaborate THEN reverse, and `reverse` keeps a ground term ground
      rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl]
      exact FormalRV.QParam.isGround_reverse _ (andChain_elab_isGround aenv env (f + 1) _ _)
  · rw [if_neg hb]
    show FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 6 + 1) env (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))))
        = true
    rw [FormalRV.QParam.elab_ctrl]
    show (FormalRV.QParam.isLitE _ && FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 6) env (Circ.Rz (.lit 1) (.lit 0)))) = true
    rw [FormalRV.QParam.elab_Rz]
    rfl

/-! ### §3. The bands, and the X-mask -/

/-- An `H` (or `X`) layer over `[0,n)`. -/
theorem leafBand_elab_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE : GExpr)
    (cell : GExpr → Circ)
    (hc : ∀ (e : GExpr) (env' : VarEnv) (g' : Nat),
      FormalRV.QParam.isGround (elabAt groverGenv aenv (g' + 1) env' (cell e)) = true) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (cell (.var "i")))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParam.isGround_unrollAsc (fun k => hc _ _ g) _

theorem hBand_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) = true :=
  leafBand_elab_isGround aenv env g nE Circ.H (fun e env' g' => by
    rw [FormalRV.QParam.elab_H]; rfl)

theorem xBand_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))) = true :=
  leafBand_elab_isGround aenv env g nE Circ.X (fun e env' g' => by
    rw [FormalRV.QParam.elab_X]; rfl)

/-- ★ The X-MASK: `ite (testBit s i) skip (X i)` — the compile-time branch on the loop BINDER,
    the same shape as DJ's oracle and `unaryQROMSeg`'s leaf. -/
theorem xMask_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE sE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit sE (.var "i")) Circ.skip (Circ.X (.var "i"))))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  rw [FormalRV.QParam.elab_ite]
  cases (GPred.testBit sE (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
  · simp only [Bool.false_eq_true, if_false, FormalRV.QParam.elab_X]
    rfl
  · simp only [if_true, FormalRV.QParam.elab_skip]
    rfl

/-! ### §4. The oracle and the diffusion -/

theorem groverOracle_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (nE sE ancE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 11 + 1) env
      (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 9 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i")))
        ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
            (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
              (Circ.X (.var "i"))))) = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  exact ⟨xMask_isGround aenv env (f + 6) _ _, mcz_elab_isGround aenv env f _ _,
         xMask_isGround aenv env (f + 6) _ _⟩

theorem groverDiffusion_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 13) env FormalRV.QParamSpec.Programs.groverDiffusion) = true := by
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 9 + 1 + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
        ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))) = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  exact ⟨hBand_isGround aenv env (f + 10) _, xBand_isGround aenv env (f + 10) _,
         mcz_elab_isGround aenv env f _ _,
         xBand_isGround aenv env (f + 10) _, hBand_isGround aenv env (f + 10) _⟩

/-! ### §5. ★★★★★ THE WHOLE PROGRAM ELABORATES GROUND — ∀ `n`, ∀ `k`, ∀ `s`, ∀ `anc`, ∀ `rec` -/

/-- The readout band, ∀ trip count, ∀ fuel ≥ 5.
    ⚠ **THE CELL IS `Circ.mzInto`, NOT `Circ.mzRecord`** — and its slot is `(rec+n)+i`:
    `measure i ((rec+n)+i) ⨾ cif ((rec+n)+i) (X i)`.
    The elaboration chain is one step shorter than it was: `mzInto` has no `CX` copy inside the
    `cif` body, so the old `elab_seq ; elab_CX` pair is gone. -/
theorem recordBand_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE recE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE (Circ.mzInto (.var "i") (recE.add (.var "i"))))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X]
  rfl

theorem groverProg_elab_isGround (env : VarEnv) (f : Nat) :
    FormalRV.QParam.isGround (elabAt groverGenv [] (f + 17) env groverProg) = true := by
  show FormalRV.QParam.isGround
    (elabAt groverGenv [] (f + 15 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "t" (.lit 0) (.var "k")
            (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
              ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))) = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  refine ⟨hBand_isGround [] env (f + 13) _, ?_, recordBand_isGround [] env (f + 10) _ _⟩
  -- ★ the `k`-LOOP, at an ABSTRACT iteration count
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun t => ?_) _
  rw [FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  exact ⟨groverOracle_elab_isGround [] _ (f + 2) _ _ _,
         groverDiffusion_elab_isGround [] _ (f + 1)⟩

/-! ### §6. ⚠⚠ A FINDING GROVER PRODUCES ABOUT THE NORM'S OWN GUARD -/

/-- ★★ **`ctrlFree` ADMITS THE CONTROLLED PHASE — the repair this section used to record as a
    defect, now LANDED.**

    `Circ.toBaseCom` has a DEDICATED arm for `.ctrl q (.Rz t k)` (`GateLangLower.lean:105`, the
    ABC-decomposed `CRz`) which emits a single `Com.embedU` and never consults `Com.control?`, so
    it can never refuse — ∀ `q`, ∀ `t`, ∀ `k`, ∀ `dim`, ∀ `env`, ∀ `off`.

    ★ This is exactly `mcz`'s shape (`Circ.Z q = Rz q 0`, so `ctrl c (Z t)` is a controlled phase),
    so it was the GUARD, not the program, that kept §2 Grover out of the norm's totality theorem.

    ⚠ HISTORY, recorded so the repair is not re-litigated: this theorem previously ASSERTED
    `ctrlFree (Circ.ctrl q (Circ.Rz t k)) = false` and billed it as a compiled finding AGAINST
    `Norm.lean`.  The finding was correct; applying it (`Norm.lean`'s first `ctrlFree` arm) makes
    the old statement false, so the statement has been replaced by the fact it was arguing for. -/
theorem ctrlFree_admits_the_shape_the_lowering_always_accepts
    {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q t k : GExpr) :
    FormalRV.QParamSpec.ctrlFree (Circ.ctrl q (Circ.Rz t k)) = true
      ∧ ((Circ.ctrl q (Circ.Rz t k)).toBaseCom aenv dim env off).isSome = true :=
  ⟨rfl, rfl⟩

/-- ⚠ **THE ANTI-VACUITY CONTROL FOR THAT WIDENING.**  `ctrlFree` still REFUSES general quantum
    control, and it must: the lowering genuinely returns `none` on `ctrl q (X q)`
    (`Norm.lean`'s `comReady_does_not_imply_lowering`), so a `ctrlFree` that accepted every
    `.ctrl` would make `toBaseCom_isSome_of_comReady_ctrlFree` FALSE rather than merely
    inapplicable.  Widening the PHASE arm did not widen the guard into vacuity. -/
theorem ctrlFree_still_refuses_general_control (q t : GExpr) :
    FormalRV.QParamSpec.ctrlFree (Circ.ctrl q (Circ.X t)) = false := rfl

/-- …and the shape is REACHED by Grover: `mcz`'s phase kick is a controlled `Rz`. -/
theorem grover_mcz_uses_a_controlled_phase (ancE nE : GExpr) :
    Circ.ctrl ancE (Circ.Z nE) = Circ.ctrl ancE (Circ.Rz nE (.lit 0)) := rfl

#verify_clean FormalRV.QParamSpec.Grover.andChain_defines
#verify_clean FormalRV.QParamSpec.Grover.mcz_defines
#verify_clean FormalRV.QParamSpec.Grover.groverOracle_defines
#verify_clean FormalRV.QParamSpec.Grover.andChain_elab_isGround
#verify_clean FormalRV.QParamSpec.Grover.mcz_elab_isGround
#verify_clean FormalRV.QParamSpec.Grover.leafBand_elab_isGround
#verify_clean FormalRV.QParamSpec.Grover.hBand_isGround
#verify_clean FormalRV.QParamSpec.Grover.xBand_isGround
#verify_clean FormalRV.QParamSpec.Grover.xMask_isGround
#verify_clean FormalRV.QParamSpec.Grover.groverOracle_elab_isGround
#verify_clean FormalRV.QParamSpec.Grover.groverDiffusion_elab_isGround
#verify_clean FormalRV.QParamSpec.Grover.recordBand_isGround
#verify_clean FormalRV.QParamSpec.Grover.groverProg_elab_isGround
#verify_clean FormalRV.QParamSpec.Grover.ctrlFree_admits_the_shape_the_lowering_always_accepts
#verify_clean FormalRV.QParamSpec.Grover.ctrlFree_still_refuses_general_control
#verify_clean FormalRV.QParamSpec.Grover.grover_mcz_uses_a_controlled_phase


/-! ## §11. ★★★★★ `grover_W` — DISCHARGED.  The program LOWERS, and no loop is empty

★ **The first of Grover's six obligations.**  ∀ `dim`, ∀ `env`, at every `W`-admitted point.

Two rules `Norm.lean` does not have had to be added, and both are consequences of §10's finding:

  * `lower_ctrl_Rz` — a controlled PHASE always lowers, by `rfl`.  This is exactly what `ctrlFree`
    withholds, so it is the repair stated as a usable rule rather than as a complaint.
  * `revOK` / `revOK_reverse` / `lower_revOK` — the uncompute.  `elab_inv` leaves a `Circ.reverse`,
    and lowering has to survive it.  ⚠ A GENERAL "reverse preserves lowerability" is NOT available:
    `reverse` descends into `.ctrl` and nothing says `Com.control?` still succeeds on the reversed
    body.  What IS available is the fragment `reverse` acts on by leaf-identity and `seq`-swap —
    and the AND chain's elaborate is in it, which is all Grover needs.

⚠ `0 < comOps` is where `W`'s `2 ≤ n` earns its keep on this line.  Unlike §1 DJ — whose `X (var n)`
is a single unconditional leaf — EVERY band of Grover is indexed by `n` or `k`, so there is no
gate that survives at `n = 0`.  The first `H` band has `n ≥ 2` cells, each one `embedU`.

⚠ The second conjunct (`loopsLive`) is VACUOUS as `GadgetSpec` states it — §7's
`grover_loopsLive_is_vacuous` compiles that, and `grover_zero_trip_guard_is_alive_at_source` shows
the guard bites one step earlier, on the SOURCE.  Discharging it here is bookkeeping, not a guard.
-/

/-! ### §1. The two rules `Norm.lean` does not have -/

/-- ★ **A CONTROLLED PHASE ALWAYS LOWERS.**  `Circ.toBaseCom` has a dedicated arm for
    `.ctrl q (.Rz t k)` (the ABC-decomposed `CRz`) which never consults `Com.control?`.  This is
    the rule `ctrlFree` wrongly withholds (§10). -/
theorem lower_ctrl_Rz {dim : Nat} (aenv : ArrEnv) (q t k : GExpr) (env : VarEnv) (off : Nat) :
    ((Circ.ctrl q (Circ.Rz t k)).toBaseCom aenv dim env off).isSome = true := rfl

/-- The fragment `Circ.reverse` acts on by LEAF-IDENTITY and `seq`-swap.  Everything in it lowers
    unconditionally, which is what makes the uncompute's lowering free.

    ⚠ A GENERAL "reverse preserves lowerability" is NOT available: `reverse` descends into `.ctrl`
    and nothing says `Com.control?` still succeeds on the reversed body. -/
def revOK : Circ → Bool
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _ => true
  | .seq a b => revOK a && revOK b
  | _ => false

theorem revOK_reverse : ∀ c : Circ, revOK c = true → revOK c.reverse = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ => intro h; exact h
  | seq a b iha ihb =>
      intro h
      simp only [revOK, Bool.and_eq_true] at h
      show revOK (Circ.seq b.reverse a.reverse) = true
      simp only [revOK, Bool.and_eq_true]
      exact ⟨ihb h.2, iha h.1⟩
  | prim _ _ | call _ _ _ | cif _ _ _ | ctrl _ _ _ | embed _ _ _ | ite _ _ _ _ _
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ =>
      intro h; simp [revOK] at h

theorem lower_revOK {dim : Nat} (aenv : ArrEnv) : ∀ (c : Circ) (env : VarEnv) (off : Nat),
    revOK c = true → (c.toBaseCom aenv dim env off).isSome = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ => intro _ _ _; rfl
  | seq a b iha ihb =>
      intro env off h
      simp only [revOK, Bool.and_eq_true] at h
      exact FormalRV.QParamSpec.lower_seq aenv (iha env off h.1) (ihb env off h.2)
  | prim _ _ | call _ _ _ | cif _ _ _ | ctrl _ _ _ | embed _ _ _ | ite _ _ _ _ _
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ =>
      intro _ _ h; simp [revOK] at h

/-- ★ The `revOK` structural column as an instance of the ONE traversal (carrier `Unit`: a
    property, no value) — see `FormalRV/QParamSpec/Core/Ledger.lean`. -/
def revOKLedger : FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp (fun c => revOK c = true) rfl
    (fun ha hb => by simp only [revOK, Bool.and_eq_true]; exact ⟨ha, hb⟩)

theorem revOK_unrollAsc {g : Nat → Circ} (hg : ∀ k, revOK (g k) = true) :
    ∀ n, revOK (FormalRV.QParam.unrollAsc g n) = true :=
  fun n => revOKLedger.unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl) n
    (fun k _ => hg k)

/-! ### §2. The AND chain's elaborate is in that fragment, so its UNCOMPUTE lowers -/

theorem andChain_elab_revOK (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr) :
    revOK (elabAt groverGenv aenv (f + 4) env
      (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show revOK (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show revOK (elabAt groverGenv aenv (f + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))) = true
  rw [FormalRV.QParam.elab_seq]
  simp only [revOK, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [FormalRV.QParam.elab_CCX]; rfl
  · rw [FormalRV.QParam.elab_forRange]
    exact revOK_unrollAsc (fun j => by rw [FormalRV.QParam.elab_CCX]; rfl) _

theorem andChain_uncompute_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (off f : Nat)
    (nE ancE : GExpr) :
    (((elabAt groverGenv aenv (f + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)).reverse).toBaseCom aenv dim envL off).isSome
      = true :=
  lower_revOK aenv _ envL off (revOK_reverse _ (andChain_elab_revOK aenv env f nE ancE))

/-! ### §3. The equational band lowering, and `0 < comOps` -/

theorem lower_unrollAsc_eq {dim : Nat} {aenv : ArrEnv} {g : Nat → Circ}
    {cell : Nat → BaseCom dim} {env : VarEnv} {off : Nat}
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
          = some ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [FormalRV.QParam.unrollAsc_succ, FormalRV.QParamSpec.lower_seq_eq aenv ih (hg k),
        List.range_succ, List.foldl_append]
      rfl

theorem comOps_foldl_pos {dim : Nat} (cell : Nat → BaseCom dim) (hc : ∀ k, 0 < comOps (cell k)) :
    ∀ n, 0 < n →
      0 < comOps ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ k _ =>
      intro _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show 0 < comOps (Com.useq _ (cell k))
      simp only [comOps]
      have := hc k
      omega

/-! ### §4. Every component lowers -/

theorem hBand_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat) (nE : GExpr) :
    ((elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom aenv dim envL off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParamSpec.lower_unrollAsc aenv
    (fun k => by rw [FormalRV.QParam.elab_H]; exact FormalRV.QParamSpec.lower_H aenv _ envL off) _

theorem xBand_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat) (nE : GExpr) :
    ((elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))).toBaseCom aenv dim envL off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParamSpec.lower_unrollAsc aenv
    (fun k => by rw [FormalRV.QParam.elab_X]; exact FormalRV.QParamSpec.lower_X aenv _ envL off) _

theorem xMask_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (nE sE : GExpr) :
    ((elabAt groverGenv aenv (g + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit sE (.var "i")) Circ.skip
            (Circ.X (.var "i"))))).toBaseCom aenv dim envL off).isSome = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParamSpec.lower_unrollAsc aenv (fun k => ?_) _
  rw [FormalRV.QParam.elab_ite]
  cases (GPred.testBit sE (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
  · simp only [Bool.false_eq_true, if_false, FormalRV.QParam.elab_X]
    exact FormalRV.QParamSpec.lower_X aenv _ envL off
  · simp only [if_true, FormalRV.QParam.elab_skip]
    exact FormalRV.QParamSpec.lower_skip aenv envL off

theorem andChain_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off : Nat)
    (nE ancE : GExpr) :
    ((elabAt groverGenv aenv (f + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome
      = true :=
  lower_revOK aenv _ envL off (andChain_elab_revOK aenv env f nE ancE)

theorem mcz_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off : Nat)
    (nE ancE : GExpr) :
    ((elabAt groverGenv aenv (f + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show ((elabAt groverGenv aenv (f + 8 + 1) env
    (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt groverGenv aenv (f + 7 + 1) env
    (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
      (Circ.CZ (.lit 0) (.lit 1)))).toBaseCom aenv dim envL off).isSome = true
  rw [FormalRV.QParam.elab_ite]
  by_cases hb : (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true
  · rw [if_pos hb]
    show ((elabAt groverGenv aenv (f + 5 + 1 + 1) env
      (Circ.call "andChain" [_, _] MapExpr.idM ⨾ _ ⨾ Circ.callRev "andChain" [_, _] MapExpr.idM)).toBaseCom aenv dim envL off).isSome = true
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    refine FormalRV.QParamSpec.lower_seq aenv (andChain_lowers aenv env envL (f + 1) off _ _)
      (FormalRV.QParamSpec.lower_seq aenv ?_ ?_)
    · rw [FormalRV.QParam.elab_ctrl]
      show ((Circ.ctrl _ (elabAt groverGenv aenv (f + 5) env (Circ.Rz _ (.lit 0)))).toBaseCom
        aenv dim envL off).isSome = true
      rw [FormalRV.QParam.elab_Rz]
      exact lower_ctrl_Rz aenv _ _ _ envL off
    · rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl]
      exact andChain_uncompute_lowers aenv env envL off (f + 1) _ _
  · rw [if_neg hb]
    show ((elabAt groverGenv aenv (f + 6 + 1) env
      (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0)))).toBaseCom aenv dim envL off).isSome = true
    rw [FormalRV.QParam.elab_ctrl]
    show ((Circ.ctrl _ (elabAt groverGenv aenv (f + 6) env (Circ.Rz (.lit 1) (.lit 0)))).toBaseCom
      aenv dim envL off).isSome = true
    rw [FormalRV.QParam.elab_Rz]
    exact lower_ctrl_Rz aenv _ _ _ envL off

theorem groverOracle_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off : Nat)
    (nE sE ancE : GExpr) :
    ((elabAt groverGenv aenv (f + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome
      = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show ((elabAt groverGenv aenv (f + 11 + 1) env
    (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome
      = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt groverGenv aenv (f + 9 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i"))))).toBaseCom aenv dim envL off).isSome = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact FormalRV.QParamSpec.lower_seq aenv (xMask_lowers aenv env envL (f + 6) off _ _)
    (FormalRV.QParamSpec.lower_seq aenv (mcz_lowers aenv env envL f off _ _)
      (xMask_lowers aenv env envL (f + 6) off _ _))

theorem groverDiffusion_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off : Nat) :
    ((elabAt groverGenv aenv (f + 13) env
        FormalRV.QParamSpec.Programs.groverDiffusion).toBaseCom aenv dim envL off).isSome = true := by
  show ((elabAt groverGenv aenv (f + 9 + 1 + 1 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.H (.var "i")))).toBaseCom aenv dim envL off).isSome = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  exact FormalRV.QParamSpec.lower_seq aenv (hBand_lowers aenv env envL (f + 10) off _)
    (FormalRV.QParamSpec.lower_seq aenv (xBand_lowers aenv env envL (f + 10) off _)
      (FormalRV.QParamSpec.lower_seq aenv (mcz_lowers aenv env envL f off _ _)
        (FormalRV.QParamSpec.lower_seq aenv (xBand_lowers aenv env envL (f + 10) off _)
          (hBand_lowers aenv env envL (f + 10) off _))))

/-- ⚠ The cell is `Circ.mzInto`: no `CX` leg any more, because the measurement writes the record
    slot itself, so the `cif` body is a single `X` rather than a `seq`. -/
theorem recordBand_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (nE recE : GExpr) :
    ((elabAt groverGenv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))).toBaseCom aenv dim envL off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParamSpec.lower_unrollAsc aenv (fun k => ?_) _
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X]
  exact FormalRV.QParamSpec.lower_seq aenv (FormalRV.QParamSpec.lower_measure aenv _ _ envL off)
    (FormalRV.QParamSpec.lower_cif aenv (FormalRV.QParamSpec.lower_X aenv _ envL off))

/-! ### §5. ★★★★★ `grover_W` — the program LOWERS, does something, and no loop is empty -/

/-- The `H` band's lowering, NAMED — needed because `0 < comOps` is a fact about the term, not
    about its existence. -/
theorem hBand_lowers_eq {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (g off : Nat) (nE : GExpr) :
    (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom aenv dim env off
      = some ((List.range (nE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.H (off + ((GExpr.lit 0).eval env aenv + k))))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  exact lower_unrollAsc_eq (fun k => by rw [FormalRV.QParam.elab_H]; rfl) _

/-- ★★★★★ **DISCHARGED — `grover_W`.**  ∀ `dim`, ∀ `env`, at every `W`-admitted point: the
    elaboration of `FormalRV.QParamSpec.Programs.grover` LOWERS into the canonical IR, the lowering does at
    least one operation, and `loopsRun` accepts it.

    ⚠ `0 < comOps` is where `W`'s `2 ≤ n` earns its keep on this line: EVERY band of Grover is
    indexed by `n` or `k`, so unlike §1 DJ there is no unconditional leaf to appeal to.  The first
    `H` band has `n ≥ 2` cells, each a single `embedU`.

    ⚠ The second conjunct is VACUOUS as `GadgetSpec` states it (§7's
    `grover_loopsLive_is_vacuous`); the guard that bites is on the SOURCE
    (`grover_zero_trip_guard_is_alive_at_source`).  Discharging it here is bookkeeping. -/
theorem grover_W_holds : grover_W := by
  intro dim env hw
  obtain ⟨n, k, s, anc, rec, henv, hW⟩ := hw
  subst henv
  have hn : 0 < n := by have := hW.hn; omega
  refine ⟨?_, ?_⟩
  · -- ── LOWERS ──
    show ∃ C : BaseCom dim,
      (elabAt groverGenv [] 32 (groverEnv n k s anc rec) groverProg).toBaseCom [] dim
        (groverEnv n k s anc rec) 0 = some C ∧ 0 < comOps C
    show ∃ C : BaseCom dim,
      (elabAt groverGenv [] (15 + 1 + 1) (groverEnv n k s anc rec)
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "t" (.lit 0) (.var "k")
              (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
                ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.mzInto (.var "i")
                (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom [] dim
        (groverEnv n k s anc rec) 0 = some C ∧ 0 < comOps C
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    obtain ⟨C2, h2⟩ := Option.isSome_iff_exists.mp
      (show ((elabAt groverGenv [] 15 (groverEnv n k s anc rec)
          (Circ.forRange "t" (.lit 0) (.var "k")
            (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
              ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))).toBaseCom [] dim
          (groverEnv n k s anc rec) 0).isSome = true by
        rw [FormalRV.QParam.elab_forRange]
        refine FormalRV.QParamSpec.lower_unrollAsc [] (fun t => ?_) _
        rw [FormalRV.QParam.elab_seq]
        exact FormalRV.QParamSpec.lower_seq [] (groverOracle_lowers [] _ _ 1 0 _ _ _)
          (groverDiffusion_lowers [] _ _ 0 0))
    obtain ⟨C3, h3⟩ := Option.isSome_iff_exists.mp
      (recordBand_lowers (dim := dim) [] (groverEnv n k s anc rec) (groverEnv n k s anc rec) 10 0
        (.var "n") ((GExpr.var "rec").add (.var "n")))
    refine ⟨_, FormalRV.QParamSpec.lower_seq_eq []
      (hBand_lowers_eq (dim := dim) [] (groverEnv n k s anc rec) 14 0 (.var "n"))
      (FormalRV.QParamSpec.lower_seq_eq [] h2 h3), ?_⟩
    simp only [comOps]
    -- ⚠ `exact` (defeq), not `omega`: the fold appears with `Com.useq acc _` in one place and the
    -- dot-notation `acc.useq _` in the other, and `omega` treats those as DIFFERENT atoms.
    exact Nat.lt_of_lt_of_le
      (comOps_foldl_pos
        (fun k_1 => (Com.embedU (BaseUCom.H
          (0 + ((GExpr.lit 0).eval (groverEnv n k s anc rec) [] + k_1))) : BaseCom dim))
        (fun _ => by simp [comOps]) n hn)
      (Nat.le_add_right _ _)
  · -- ── loopsLive: a GROUND circuit has no loop to run ──
    exact FormalRV.QParamSpec.loopsRun_of_isGround _ (groverProg_elab_isGround _ 15) []
      (groverEnv n k s anc rec)

#verify_clean FormalRV.QParamSpec.Grover.lower_ctrl_Rz
#verify_clean FormalRV.QParamSpec.Grover.revOK_reverse
#verify_clean FormalRV.QParamSpec.Grover.lower_revOK
#verify_clean FormalRV.QParamSpec.Grover.revOK_unrollAsc
#verify_clean FormalRV.QParamSpec.Grover.andChain_elab_revOK
#verify_clean FormalRV.QParamSpec.Grover.andChain_uncompute_lowers
#verify_clean FormalRV.QParamSpec.Grover.lower_unrollAsc_eq
#verify_clean FormalRV.QParamSpec.Grover.comOps_foldl_pos
#verify_clean FormalRV.QParamSpec.Grover.hBand_lowers
#verify_clean FormalRV.QParamSpec.Grover.xBand_lowers
#verify_clean FormalRV.QParamSpec.Grover.xMask_lowers
#verify_clean FormalRV.QParamSpec.Grover.andChain_lowers
#verify_clean FormalRV.QParamSpec.Grover.mcz_lowers
#verify_clean FormalRV.QParamSpec.Grover.groverOracle_lowers
#verify_clean FormalRV.QParamSpec.Grover.groverDiffusion_lowers
#verify_clean FormalRV.QParamSpec.Grover.recordBand_lowers
#verify_clean FormalRV.QParamSpec.Grover.hBand_lowers_eq
#verify_clean FormalRV.QParamSpec.Grover.grover_W_holds



/-! ## §12. ★★★★★ THE READ-OFF IS ONE OBJECT — `Tr(P ρ)` AND `Tr(P ρ Pᴴ)` MERGED

⚠⚠ **A DIVERGENCE FROM §1 DJ, FOUND BY COMPARING THE TWO SPEC FILES, AND CLOSED HERE.**

The two exercises spell the Born read-off differently:

| | §1 DJ | §2 Grover |
|---|---|---|
| projector | `List.prod` of `proj … false` | `foldl` of `proj … (s.testBit i)` |
| read-off | `Tr(P ρ Pᴴ)`, then `.re` | `Tr(P ρ)`, stays in ℂ |

`NORM.md`: *"if two evaluators disagree, that is a defect to close, not a distinction to
maintain."*  They do NOT disagree — but the reason is a THEOREM, and nothing in the tree stated it:
`P` is Hermitian and idempotent, so `Pᴴ P = P` and cyclicity of the trace collapses the sandwich.

★ **`readsProb_eq_born_sandwich` is that theorem**, and `readsProb_one` closes the loop to the
SHIPPED one-wire read-off `CircBornRail.outcomeProb` — the exact counterpart of
`FormalRV.QParamSpec.DJ.probAllRecordsZero_one`.  ⇒ §2's `readsProb` is an EXTENSION of the canonical
read-off, not a second one, and that is now compiled rather than asserted.

⚠ §3's docstring already CLAIMED `recProj` "is itself a projector".  That was prose; §12.2 is the
same sentence as theorems, and `readsProb`'s agreement with the canonical read-off depends on it.

⚠ Two imports were added for this and for nothing else: `FormalRV.Core.UComUnitary`
(`pad_u_conjTranspose`) and the shipped Born rail `…Semantics.Measured.CircBornRail`.  The second
is the point — connecting to the shipped read-off is what "one semantics" means here.
-/

-- ⚠ `ᴴ` is SCOPED notation in `Matrix`, and this file does not open it above.  §12 only.
open Matrix

/-! #### §12.1 A computational-basis projector is HERMITIAN and IDEMPOTENT -/

theorem proj_herm (q dim : Nat) (b : Bool) : (proj q dim b)ᴴ = proj q dim b := by
  show (pad_u dim q (BaseUCom.bool_to_matrix b))ᴴ = _
  rw [pad_u_conjTranspose]
  congr 1
  cases b
  · show (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]
  · show (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj1]

/-! #### §12.2 Grover's `recProj` really IS a projector — the docstring's claim, compiled

⚠ `Grover.lean` §3 says of `recProj`: *"A product of computational-basis projectors at DISTINCT
wires, so it is itself a projector."*  That is PROSE.  Everything below is that sentence made into
theorems, because `readsProb`'s agreement with the shipped Born read-off DEPENDS on it. -/

theorem recProj_succ (dim rec n s : Nat) :
    recProj dim rec (n + 1) s = recProj dim rec n s * proj (rec + n) dim (s.testBit n) := by
  show (List.range (n + 1)).foldl _ 1 = _
  rw [List.range_succ, List.foldl_append]
  rfl

/-- The band projector commutes with any single-wire projector OFF the band. -/
theorem recProj_comm (dim rec s q : Nat) (b : Bool) : ∀ n, (∀ i, i < n → rec + i ≠ q) →
    recProj dim rec n s * proj q dim b = proj q dim b * recProj dim rec n s := by
  intro n
  induction n with
  | zero =>
      intro _
      show (1 : Square dim) * _ = _ * (1 : Square dim)
      rw [Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
      intro hne
      rw [recProj_succ, Matrix.mul_assoc,
        show proj (rec + k) dim (s.testBit k) * proj q dim b
            = proj q dim b * proj (rec + k) dim (s.testBit k) from
          pad_u_disjoint_comm' dim (rec + k) q _ _ (hne k (by omega)),
        ← Matrix.mul_assoc, ih (fun i hi => hne i (by omega)), Matrix.mul_assoc]

theorem recProj_herm (dim rec s : Nat) : ∀ n, (recProj dim rec n s)ᴴ = recProj dim rec n s := by
  intro n
  induction n with
  | zero => show (1 : Square dim)ᴴ = 1; rw [Matrix.conjTranspose_one]
  | succ k ih =>
      rw [recProj_succ, Matrix.conjTranspose_mul, ih, proj_herm]
      exact (recProj_comm dim rec s (rec + k) (s.testBit k) k (fun i hi => by omega)).symm

theorem recProj_idem (dim rec s : Nat) : ∀ n,
    recProj dim rec n s * recProj dim rec n s = recProj dim rec n s := by
  intro n
  induction n with
  | zero => show (1 : Square dim) * 1 = 1; rw [Matrix.one_mul]
  | succ k ih =>
      have hc := recProj_comm dim rec s (rec + k) (s.testBit k) k (fun i hi => by omega)
      rw [recProj_succ]
      calc recProj dim rec k s * proj (rec + k) dim (s.testBit k)
              * (recProj dim rec k s * proj (rec + k) dim (s.testBit k))
          = recProj dim rec k s * (proj (rec + k) dim (s.testBit k) * recProj dim rec k s)
              * proj (rec + k) dim (s.testBit k) := by
            simp only [Matrix.mul_assoc]
        _ = recProj dim rec k s * recProj dim rec k s
              * (proj (rec + k) dim (s.testBit k) * proj (rec + k) dim (s.testBit k)) := by
            rw [← hc]; simp only [Matrix.mul_assoc]
        _ = recProj dim rec k s * proj (rec + k) dim (s.testBit k) := by
            rw [ih, BaseUCom.proj_mul_proj]

/-! #### §12.3 ★★★★★ THE MERGE — `Tr(P ρ)` and `Tr(P ρ Pᴴ)` ARE THE SAME NUMBER -/

/-- ★★ **ONE READ-OFF, TWO SPELLINGS.**  §2 Grover's `readsProb` is `Tr(P ρ)`; §1 DJ's
    `probAllRecordsZero` is `(Tr(P ρ Pᴴ)).re`.  They are the same object, and this is why: `P` is
    Hermitian and idempotent, so `Pᴴ P = P` and cyclicity collapses the sandwich.

    ⚠ Without this the exercise suite would carry TWO Born read-offs for one quantity — the exact
    shape `NORM.md` forbids ("if two evaluators disagree, that is a defect to close, not a
    distinction to maintain").  Nothing in the tree stated it; the agreement was PROSE. -/
theorem readsProb_eq_born_sandwich (dim rec n s : Nat) (ρ : DensityMat dim) :
    readsProb dim rec n s ρ
      = Matrix.trace (recProj dim rec n s * ρ * (recProj dim rec n s)ᴴ) := by
  show Matrix.trace (recProj dim rec n s * ρ) = _
  rw [Matrix.trace_mul_comm (recProj dim rec n s * ρ) ((recProj dim rec n s)ᴴ),
    ← Matrix.mul_assoc, recProj_herm, recProj_idem]

/-- …and therefore the shipped one-wire read-off `CircBornRail.outcomeProb` agrees with Grover's at
    a single record wire, exactly as `FormalRV.QParamSpec.DJ.probAllRecordsZero_one` does for DJ.  ★ This
    is the evidence that §2's `readsProb` is an EXTENSION of the canonical read-off and not a
    second one. -/
theorem readsProb_one (dim r : Nat) (s : Nat) (ρ : DensityMat dim) :
    (readsProb dim r 1 s ρ).re
      = FormalRV.Shor.ProgramAdapters.CircBornRail.outcomeProb dim ρ r (s.testBit 0) := by
  rw [readsProb_eq_born_sandwich]
  show (Matrix.trace (recProj dim r 1 s * ρ * (recProj dim r 1 s)ᴴ)).re = _
  rw [show recProj dim r 1 s = proj (r + 0) dim (s.testBit 0) from by
    rw [recProj_succ]; show (1 : Square dim) * _ = _; rw [Matrix.one_mul]]
  simp [FormalRV.Shor.ProgramAdapters.CircBornRail.outcomeProb]

#verify_clean FormalRV.QParamSpec.Grover.proj_herm
#verify_clean FormalRV.QParamSpec.Grover.recProj_succ
#verify_clean FormalRV.QParamSpec.Grover.recProj_comm
#verify_clean FormalRV.QParamSpec.Grover.recProj_herm
#verify_clean FormalRV.QParamSpec.Grover.recProj_idem
#verify_clean FormalRV.QParamSpec.Grover.readsProb_eq_born_sandwich
#verify_clean FormalRV.QParamSpec.Grover.readsProb_one



/-! ## §13. `R` — THE COST COLUMN.  ★★★★★ `grover_R_count` IS DISCHARGED (`§13.7`)

★ **The RESOURCE path, and it stays independent**: nothing in this section mentions `BaseCom`,
`c_eval` or a matrix, exactly as §5 requires.  It is `Circ.costN?`, the shipped walk, on the
ELABORATE — the rail §0's residual (a) identifies as the dischargeable one.  The end of it,
`grover_R_count_holds`, is UNCONDITIONAL: no hypothesis beyond `2 ≤ n`, ∀ `k` (including `k = 0`),
∀ marked string `s`, ∀ ancilla and record base.

The pieces that are NOT routine, in the order they compose:

  * `cost_reverse` — ★ **cost is invariant under `Circ.reverse` on the fragment the uncompute lives
    in.**  `elab_inv` is elaborate-THEN-reverse, so `mcz`'s uncompute reaches the cost walk as a
    REVERSED term, and `reverse` swaps `seq` operands — so this is exactly commutativity of `Cost`
    `+`, which is why it is a theorem and not a `rfl`.
  * `cost_unrollAsc_const` / `cost_unrollAsc_maskIf` — the cost of an unrolled loop at abstract trip
    count, in the `unrollAsc` form `elabAt` actually produces: the first for a CONSTANT cell, the
    second for a cell a compile-time predicate switches on and off, whose answer is a `filter`
    length — which is literally `zeroBits`.
  * `andChain_cost` — ★★ **the AND chain costs `n − 2` Toffoli at abstract `n`.**  One `CCX` seed
    plus `n − 3` loop cells.  ⚠ ℕ-truncation is load-bearing: `1 + (n − 3) = n − 2` needs `3 ≤ n`,
    which is exactly the branch `mcz`'s `ite` sends us down.
  * `mcz_cost` — ★★★ **one closed form covers BOTH branches of the compile-time `ite`.**  At
    `n ≥ 3` the chain, the phase kick and the `.inv` are all live; at `n = 2` the `ite` erases the
    chain entirely and `2(n−2) = 0` by the SAME truncation.  That the two meet is a theorem, not a
    convention — and it is why `groverCost`'s `4k(n−2)` needs no side condition at `n = 2`.
  * `costN_env_irrel` — ★★ **the cost walk does not read the environment on a GROUND elaborate.**
    Forced by the `k`-loop, which elaborates its body under `("t", j) :: env` while the cost is read
    at the OUTER `env` — the same two-environment split the `W` column hit at `toBaseCom`.  It is
    not a workaround: it says the RESOURCE reading of an elaborated program is a property of the
    term alone, which is precisely what lets `R` be an independent column.

⚠ §7's five `#guard` pins remain INSTANTIATION, which the norm says is never the claim; they are now
redundant with `grover_R_count_holds` and are kept only as a cheap regression tripwire.
⚠ This section does NOT touch `grover_R_count_symbolic`: the two are different statements about
different objects — the concrete walk on the ELABORATE versus a single `CostExpr` witnessing it
symbolically — and nothing HERE makes the latter true.  ⚠⚠ **BUT THE LATTER IS TRUE AND PROVED**,
in `FormalRV/QParamSpec/GroverSClose.lean` §8 (`grover_R_holds`), by re-walking the SYMBOLIC object with
the same fold lemmas.  This sentence used to end "…which §8 records as FALSE at `rknown := []`",
which was stale from 2026-08-17 (the `.inv` widening) and is now refuted by proof.
-/

/-! #### §13.1 `Cost` arithmetic -/

theorem cost_add_eq (a b : Cost) :
    a + b = { t := a.t + b.t, toff := a.toff + b.toff, cliff := a.cliff + b.cliff,
              rot := a.rot + b.rot, meas := a.meas + b.meas } := rfl

theorem cost_add_comm (a b : Cost) : a + b = b + a := by
  cases a; cases b
  simp only [cost_add_eq, Cost.mk.injEq]
  omega

theorem cost_zero_add (a : Cost) : ({} : Cost) + a = a := by
  cases a
  simp only [cost_add_eq, Cost.mk.injEq]
  omega

/-! #### §13.2 ★ COST IS INVARIANT UNDER `Circ.reverse`, on the fragment the uncompute lives in

⚠ `elab_inv` is elaborate-THEN-reverse, so the `mcz` uncompute reaches `Circ.cost?` as a REVERSED
term.  `reverse` swaps `seq` operands, so cost invariance is exactly commutativity of `Cost` `+` —
which is why it is a theorem and not a `rfl`. -/

/-- The fragment `reverse` acts on by leaf-identity and `seq`-swap (mirrors §11's `revOK`). -/
def cRev : Circ → Bool
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _ => true
  | .seq a b => cRev a && cRev b
  | _ => false

theorem cost_reverse (env : VarEnv) (aenv : ArrEnv) : ∀ (c : Circ) (n : Nat), cRev c = true →
    (c.reverse).costN? n env aenv = c.costN? n env aenv := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ => intro _ _; rfl
  | seq a b iha ihb =>
      intro n h
      simp only [cRev, Bool.and_eq_true] at h
      show (match (b.reverse).costN? n env aenv, (a.reverse).costN? n env aenv with
            | some x, some y => some (x + y) | _, _ => none)
          = (match a.costN? n env aenv, b.costN? n env aenv with
            | some x, some y => some (x + y) | _, _ => none)
      rw [iha n h.1, ihb n h.2]
      cases hA : a.costN? n env aenv <;> cases hB : b.costN? n env aenv <;>
        simp [cost_add_comm]
  | prim _ _ | call _ _ _ | cif _ _ _ | ctrl _ _ _ | embed _ _ _ | ite _ _ _ _ _
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ =>
      intro _ h; simp [cRev] at h

/-- ★ The `cRev` structural column as an instance of the ONE traversal (carrier `Unit`: a
    property, no value) — see `FormalRV/QParamSpec/Core/Ledger.lean`. -/
def cRevLedger : FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp (fun c => cRev c = true) rfl
    (fun ha hb => by simp only [cRev, Bool.and_eq_true]; exact ⟨ha, hb⟩)

theorem cRev_unrollAsc {g : Nat → Circ} (hg : ∀ k, cRev (g k) = true) :
    ∀ n, cRev (FormalRV.QParam.unrollAsc g n) = true :=
  fun n => cRevLedger.unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl) n
    (fun k _ => hg k)

/-! #### §13.3 The AND chain's cost: `n − 2` Toffoli, at abstract `n` -/

/-- Cost is additive along `seq` — the composition step every band below uses.

    ⚠ MOVED UP from §13.4 so that `costLedger` (immediately below) can be stated here: it is the
    `seq` field of the resource column's ledger, and the loop rules must come after it. -/
theorem cost_seq {a b : Circ} {n : Nat} {env : VarEnv} {aenv : ArrEnv} {x y : Cost}
    (ha : a.costN? n env aenv = some x) (hb : b.costN? n env aenv = some y) :
    (a ⨾ b).costN? n env aenv = some (x + y) := by
  show (match a.costN? n env aenv, b.costN? n env aenv with
        | some u, some v => some (u + v) | _, _ => none) = _
  rw [ha, hb]

/-- ★ **THE RESOURCE COLUMN IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`).
    Carrier `Cost`, unit `{}` (`cost_zero_add`), compose `+` (`cost_seq`).  The `unrollAsc` rules
    below — and `MeasAdderResource`'s head/rest variant — are that generic walk, not a second
    induction: the SAME theorem that carries `KZ`'s projector fact and `StL`'s state map. -/
def costLedger (n : Nat) (env : VarEnv) (aenv : ArrEnv) : FormalRV.QParamSpec.Core.Ledger Cost where
  P := fun c x => c.costN? n env aenv = some x
  one := {}
  mul := (· + ·)
  skip := rfl
  seq := fun ha hb => cost_seq ha hb
  one_mul := cost_zero_add

/-- ★★★★★★ **THE LOOP RULE — `m` CELLS WHOSE COST MOVES WITH THE TRIP INDEX.**

⚠⚠ **THIS IS THE GENERAL FORM, AND `cost_unrollAsc_const` BELOW IS ITS CONSTANT INSTANCE — NOT A
SECOND RAIL.**  `cost_unrollAsc_const` demands `∀ k, (g k).costN? … = some c`: ONE cost for every
trip.  A Draper carry-tree round (`⌊n/2ⁱ⌋` Toffolis at round `i`) and `Gidney2025`'s
`gLoop2`/`gUnloop2` (whose step runs at `n = D−1−u`) both have a cell whose cost DEPENDS ON THE
INDEX, and the constant rule cannot see them.  A per-paper agent proving Cain–Xu's QCLA columns
named the absence of this rule as one of exactly two blockers.

★ NOT A NEW INDUCTION.  It is `FormalRV.QParamSpec.Core.Ledger.unrollAsc` at `F := x` and the
componentwise partial sum for `G` — exactly what the constant rule already was, with `F` no longer
forced to ignore its argument.  The `skip`/`⨾`/`unrollAsc` walk is derived ONCE, in `Core/Ledger`. -/
theorem cost_unrollAsc_sum (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some (x k)) :
    ∀ m, (FormalRV.QParam.unrollAsc g m).costN? n env aenv
      = some { t     := ∑ k ∈ Finset.range m, (x k).t
             , toff  := ∑ k ∈ Finset.range m, (x k).toff
             , cliff := ∑ k ∈ Finset.range m, (x k).cliff
             , rot   := ∑ k ∈ Finset.range m, (x k).rot
             , meas  := ∑ k ∈ Finset.range m, (x k).meas } :=
  fun m => (costLedger n env aenv).unrollAsc x
    (fun m => { t     := ∑ k ∈ Finset.range m, (x k).t
              , toff  := ∑ k ∈ Finset.range m, (x k).toff
              , cliff := ∑ k ∈ Finset.range m, (x k).cliff
              , rot   := ∑ k ∈ Finset.range m, (x k).rot
              , meas  := ∑ k ∈ Finset.range m, (x k).meas })
    (by
      show ({ t     := ∑ k ∈ Finset.range 0, (x k).t
            , toff  := ∑ k ∈ Finset.range 0, (x k).toff
            , cliff := ∑ k ∈ Finset.range 0, (x k).cliff
            , rot   := ∑ k ∈ Finset.range 0, (x k).rot
            , meas  := ∑ k ∈ Finset.range 0, (x k).meas } : Cost) = {}
      simp)
    (fun m => by
      show ({ t     := ∑ k ∈ Finset.range (m+1), (x k).t
            , toff  := ∑ k ∈ Finset.range (m+1), (x k).toff
            , cliff := ∑ k ∈ Finset.range (m+1), (x k).cliff
            , rot   := ∑ k ∈ Finset.range (m+1), (x k).rot
            , meas  := ∑ k ∈ Finset.range (m+1), (x k).meas } : Cost)
        = { t     := ∑ k ∈ Finset.range m, (x k).t
          , toff  := ∑ k ∈ Finset.range m, (x k).toff
          , cliff := ∑ k ∈ Finset.range m, (x k).cliff
          , rot   := ∑ k ∈ Finset.range m, (x k).rot
          , meas  := ∑ k ∈ Finset.range m, (x k).meas } + x m
      simp [cost_add_eq, Finset.sum_range_succ])
    m (fun k _ => hg k)

/-- ★ The cost of an unrolled loop whose every cell costs the SAME — the `unrollAsc` form, which
    is what `elabAt` produces (going through the raw `List.range` fold is unnecessary).

    ⚠ **RE-DERIVED 2026-08-24 AS THE CONSTANT INSTANCE OF `cost_unrollAsc_sum`.**  The STATEMENT
    is byte-identical to what it always was — every consumer (`andChain_cost`,
    `MeasAdderResource`, all seven `*_elab_cost` lemmas in `Audit/CainXu2026/ResourceProof.lean`)
    is untouched — but there is now ONE loop induction on this rail instead of two. -/
theorem cost_unrollAsc_const (env : VarEnv) (aenv : ArrEnv) (n : Nat) (c : Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some c) :
    ∀ m, (FormalRV.QParam.unrollAsc g m).costN? n env aenv
      = some { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
               meas := m * c.meas } := by
  intro m
  rw [cost_unrollAsc_sum env aenv n (fun _ => c) hg m]
  simp [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! #### §13.2a′ ★★★★★ THE **DESCENDING** LOOP, AND WHY IT NEEDED ITS OWN WALK

⚠⚠ **`for n > k ≥ 0` IS A DIFFERENT FOLD, NOT A REVERSED ONE.**  `elabAt` sends `forRangeDown` to
`FormalRV.QParam.unrollDown`, whose peel rule changes the **SEED** rather than the tail
(`Elab.lean:404`: *"the descending shape has NO seed-independent peel rule"* —
`unrollDown g (m+1) = downFrom g (skip ⨾ g m) m`).  `Ledger.unrollAsc` cannot be instantiated at it:
that rule's induction keeps the accumulator fixed and appends at the end, which is exactly what a
descending fold does NOT do.

★ SO THE INDUCTION BELOW GENERALISES THE SEED, which is the one thing `Elab.lean`'s own docstring
says any descending induction must do.  It is stated over `downFrom` at an ARBITRARY seed — that is
what makes it provable — and `unrollDown` is the `seed := skip` instance, not a second walk.

⚠ WHY IT WAS WORTH BUILDING.  `Audit/CainXu2026/ResourceProof.lean` §10 names the absence of this
rule as one of exactly two blockers on `qclaFanoutInv`'s column (the other, a varying cell, is
`cost_unrollAsc_sum`'s business and was already discharged).  `FormalRV/Arithmetic/` has descending
uncompute loops in the same shape.  ★ Nothing about `Cost` is re-derived: the step is `cost_seq`
and the arithmetic is `Finset.sum_range_succ`.

⚠ AND THE ANSWER IS THE **SAME** SUM AS THE ASCENDING RULE'S, because `Cost` addition is
commutative — the descending fold visits the same cells in the other order.  That is a fact about
the CARRIER, not about the loop, and stating the answer over `Finset.range m` rather than over a
reversed list is where it is spent. -/

/-- ★★★★★ **A DESCENDING FOLD FROM AN EXPLICIT SEED PRICES AS THE SEED PLUS THE CELL SUM.**
    The seed is universally quantified INSIDE the induction — `downFrom_succ` moves it, so an
    induction that fixed it could not take the step. -/
theorem cost_downFrom_sum (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some (x k)) :
    ∀ (m : Nat) (seed : Circ) (s : Cost), seed.costN? n env aenv = some s →
      (FormalRV.QParam.downFrom g seed m).costN? n env aenv
        = some { t     := s.t     + ∑ k ∈ Finset.range m, (x k).t
               , toff  := s.toff  + ∑ k ∈ Finset.range m, (x k).toff
               , cliff := s.cliff + ∑ k ∈ Finset.range m, (x k).cliff
               , rot   := s.rot   + ∑ k ∈ Finset.range m, (x k).rot
               , meas  := s.meas  + ∑ k ∈ Finset.range m, (x k).meas } := by
  intro m
  induction m with
  | zero =>
      intro seed s hs
      rw [show FormalRV.QParam.downFrom g seed 0 = seed from rfl, hs]
      simp
  | succ p ih =>
      intro seed s hs
      rw [FormalRV.QParam.downFrom_succ,
          ih (seed ⨾ g p) (s + x p) (cost_seq hs (hg p))]
      simp only [Option.some_inj, cost_add_eq, Cost.mk.injEq, Finset.sum_range_succ]
      and_intros <;> omega

/-- ★★★★★ **THE DESCENDING LOOP RULE** — `cost_downFrom_sum` at `seed := skip`.
    `Circ.skip` costs `{}` at every control depth (`GateLang.lean:1998`), which is what makes the
    seed term vanish and the answer coincide with `cost_unrollAsc_sum`'s. -/
theorem cost_unrollDown_sum (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some (x k)) :
    ∀ m, (FormalRV.QParam.unrollDown g m).costN? n env aenv
      = some { t     := ∑ k ∈ Finset.range m, (x k).t
             , toff  := ∑ k ∈ Finset.range m, (x k).toff
             , cliff := ∑ k ∈ Finset.range m, (x k).cliff
             , rot   := ∑ k ∈ Finset.range m, (x k).rot
             , meas  := ∑ k ∈ Finset.range m, (x k).meas } := by
  intro m
  have h := cost_downFrom_sum env aenv n x hg m Circ.skip {} rfl
  simpa [FormalRV.QParam.unrollDown] using h

/-- ⚠⚠ ANTI-VACUITY, AND IT DISTINGUISHES THE TWO FOLDS.  At a cell that costs `k` Cliffords on
    trip `k`, three trips cost `0 + 1 + 2 = 3` — the same TOTAL as ascending, which is the point of
    the commutativity remark above.  ★ What it does NOT show is that the two CIRCUITS are equal;
    they are not, and the rule never claims it. -/
example (env : VarEnv) (aenv : ArrEnv) :
    (FormalRV.QParam.unrollDown
      (fun k => FormalRV.QParam.unrollAsc (fun _ => Circ.X (.lit 0)) k) 3).costN? 0 env aenv
      = some { cliff := 3 } := by
  rw [cost_unrollDown_sum env aenv 0 (fun k => { cliff := k })
    (fun k => by
      simpa using cost_unrollAsc_const env aenv 0 ({ cliff := 1 } : Cost) (fun _ => rfl) k)]
  simp [Finset.sum_range_succ]

/-! #### §13.2b ★★★★ THE BITMASK CELL — `popc`, AND **NO THIRD INDUCTION**

⚠ 14 of the 115 `FormalRV/Arithmetic/` gadgets are a loop whose cell is a BIT TEST ON A CONSTANT
(`maPrepMasked`: `if (N >> k) % 2 = 1: CX(flag, 3*k)`).  `elabAt` decides that `if` at ELABORATION
time (`elab_ite_true`/`elab_ite_false`), so cell `k` is EITHER the body OR `skip` — a VARYING cell,
which is exactly what `cost_unrollAsc_sum` above already walks.

★ SO NOTHING BELOW IS A LOOP RULE.  The first draft of this section proved
`cost_unrollAsc_bitmask` by its own `Ledger.unrollAsc` instance and it type-checked — and it was a
THIRD induction on a rail that had just been consolidated from two to one.  It was deleted.  What
remains is the ARITHMETIC IDENTITY that turns `cost_unrollAsc_sum`'s componentwise answer at a
bitmask cell into the `popc(n, x)` the `.prog` declares, which is the only part that was missing. -/

/-- the `.prog`'s `popc(n, x) = Σ b < n . bit(x, b)`, at the Nat level. -/
def popcN (C n : Nat) : Nat := ∑ k ∈ Finset.range n, (if Nat.testBit C k then 1 else 0)

theorem popcN_succ (C j : Nat) :
    popcN C (j + 1) = popcN C j + (if Nat.testBit C j then 1 else 0) :=
  Finset.sum_range_succ _ _

/-- ★★★★ **THE BRIDGE.**  A bitmask cell's componentwise partial sum IS `popcN * cellCost`.
    Stated per-component because `Cost` has five independent fields and `cost_unrollAsc_sum`
    answers componentwise, so each of the five keys lands on this one lemma. -/
theorem sum_bitmask (C : Nat) (w : Nat) :
    ∀ m, (∑ k ∈ Finset.range m, (if Nat.testBit C k then w else 0)) = popcN C m * w := by
  intro m
  induction m with
  | zero => simp [popcN]
  | succ j ih =>
      rw [Finset.sum_range_succ, ih, popcN_succ, Nat.add_mul]
      by_cases hb : Nat.testBit C j
      · rw [if_pos hb, if_pos hb, Nat.one_mul]
      · rw [if_neg hb, if_neg hb, Nat.zero_mul]

/-- ⚠⚠ ANTI-VACUITY: the bridge really counts bits — `5 = 0b101` over 3 bits is 2, not 3 and not
    0 — and it saturates past the top set bit rather than growing with the trip count. -/
example : popcN 5 3 = 2 := by decide
example : popcN 5 4 = 2 := by decide
example : popcN 0 8 = 0 := by decide

/-- ⚠ AND THE CONSTANT RULE GENUINELY DOES NOT APPLY: at `C = 5` cell 0 costs `w` and cell 1
    costs `0`, so `cost_unrollAsc_const`'s hypothesis `∀ k, … = some c` is unsatisfiable here. -/
example (w : Nat) (hw : w ≠ 0) :
    (if Nat.testBit 5 0 then w else 0) ≠ (if Nat.testBit 5 1 then w else 0) := by
  rw [show Nat.testBit 5 0 = true from by decide, show Nat.testBit 5 1 = false from by decide]
  simpa using hw

/-! #### §13.3a ★★★★★★ THE `call → forRange → leaf` DESCENT, ONCE

⚠⚠ **THE EVIDENCE.**  `FormalRV/Audit/CainXu2026/ResourceProof.lean` carries SEVEN pricing lemmas
(`qclaInitG_elab_cost`, `qclaInitP_`, `hadamards_`, `qclaSumOut_`, `qclaSumIn_`, `qclaNotB_`,
`qclaMask_`) whose proof scripts are IDENTICAL modulo the gadget name, the argument list and the
leaf: `obtain … := *_defines` → `show` at `f + 2 + 1` → `rw [elab_call_idM, hparams, hbody]` →
`simp only [Circ.substE, …, elab_forRange]` → a second `show` transcribing the substituted cell →
`rw [Nat.sub_zero, hnE]` → `cost_unrollAsc_const … (fun k => rfl)` → `and_intros <;> omega`.
About twenty lines, seven times, for one descent.  `MeasAdderResource.lean`'s `*_elab_cost` family
walks the same path.

★ THE RULE BELOW IS THAT DESCENT.  The only lane-specific input left is `hbody` — the SUBSTITUTED
body, which the lane already writes down in its `show` — and `hcell`, which every one of the seven
discharges with `fun k => rfl`.  Nothing is re-derived: the loop step is `cost_unrollAsc_sum`. -/

/-- ★★★★★★ **A GADGET WHOSE BODY IS ONE `for` LOOP PRICES AS THE SUM OF ITS CELLS.**

`hbody` is the gadget's body AFTER parameter substitution — the term `elab_call_idM` hands back —
so it is `rfl` at any literal gadget, and it is the only place a lane transcribes its own circuit.

⚠ `lo`/`hi` are arbitrary `GExpr`s: the trip count is `hi.eval − lo.eval`, ℕ-monus and all, exactly
as `elab_forRange` produces it.  ⚠ `hrev` is explicit because `name` is a VARIABLE here; at a
literal name it is `rfl`. -/
theorem cost_call_forRange_sum {genv : GadgetEnv} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find genv name = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (x : Nat → Cost)
    (hcell : ∀ k, (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
      = some (x k)) :
    (elabAt genv aenv (f + 2) eenv (Circ.call name args m)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).t
             , toff  := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).toff
             , cliff := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).cliff
             , rot   := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).rot
             , meas  := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).meas } := by
  show (elabAt genv aenv (f + 1 + 1) eenv (Circ.call name args m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 1) eenv hfind args hm hrev, hbody,
      FormalRV.QParam.elab_forRange genv aenv f eenv v lo hi cell]
  exact cost_unrollAsc_sum lenv aenv 0 x hcell _

/-- ★★★★★ **THE CONSTANT-CELL INSTANCE** — the shape all seven Cain–Xu pricing lemmas have.
    `hn` names the trip count so the caller never touches `Nat.sub_zero` or the argument's
    evaluation by hand. -/
theorem cost_call_forRange_const {genv : GadgetEnv} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find genv name = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (c : Cost) (nv : Nat) (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
      = some c) :
    (elabAt genv aenv (f + 2) eenv (Circ.call name args m)).costN? 0 lenv aenv
      = some { t := nv * c.t, toff := nv * c.toff, cliff := nv * c.cliff, rot := nv * c.rot,
               meas := nv * c.meas } := by
  rw [cost_call_forRange_sum eenv lenv f hfind args hm hrev hbody (fun _ => c) hcell, hn]
  simp [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- ★★ **THE AND CHAIN COSTS `n − 2` TOFFOLI**, at abstract `n` — one `CCX` seed plus `n − 3` loop
    cells.  ⚠ ℕ-truncation is load-bearing: at `n = 3` the loop is empty and `1 + 0 = n − 2`; the
    identity `1 + (n − 3) = n − 2` needs `3 ≤ n`, which is exactly where `mcz`'s `ite` sends us. -/
theorem andChain_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (hn : 3 ≤ nE.eval env aenv) :
    (elabAt groverGenv aenv (f + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)).costN? 0 env aenv
      = some { t := 7 * (nE.eval env aenv - 2), toff := nE.eval env aenv - 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show (elabAt groverGenv aenv (f + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX, FormalRV.QParam.elab_forRange]
  -- ⚠ `g` must be given EXPLICITLY: `rw` cannot infer the cell family from the hypothesis alone.
  have hloop := cost_unrollAsc_const env aenv 0 ({ t := 7, toff := 1 } : Cost)
    (g := fun k => elabAt groverGenv aenv (f + 1)
      (("j", (GExpr.lit 1).eval env aenv + k) :: env)
      (Circ.CCX ((GExpr.var "j").add (.lit 1))
        (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
        ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))
    (fun k => by simp only []; rw [FormalRV.QParam.elab_CCX]; rfl)
  show (match (Circ.CCX (.lit _) (.lit _) (.lit _)).costN? 0 env aenv,
          (FormalRV.QParam.unrollAsc _ _).costN? 0 env aenv with
        | some x, some y => some (x + y) | _, _ => none) = _
  rw [hloop]
  show (match some ({ t := 7, toff := 1 } : Cost), some _ with
        | some x, some y => some (x + y) | _, _ => none) = _
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq, GExpr.eval]
  omega

#verify_clean FormalRV.QParamSpec.Grover.cost_add_eq
#verify_clean FormalRV.QParamSpec.Grover.cost_add_comm
#verify_clean FormalRV.QParamSpec.Grover.cost_zero_add
#verify_clean FormalRV.QParamSpec.Grover.cost_reverse
#verify_clean FormalRV.QParamSpec.Grover.cRev_unrollAsc
#verify_clean FormalRV.QParamSpec.Grover.cost_unrollAsc_const
#verify_clean FormalRV.QParamSpec.Grover.andChain_cost


/-! #### §13.4 Sequencing, and `mcz`'s cost — the compile-time `ite` and the uncompute -/

/-- The AND chain's elaborate is in the fragment `cost_reverse` covers. -/
theorem andChain_elab_cRev (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr) :
    cRev (elabAt groverGenv aenv (f + 4) env
      (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show cRev (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show cRev (elabAt groverGenv aenv (f + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))) = true
  rw [FormalRV.QParam.elab_seq]
  simp only [cRev, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [FormalRV.QParam.elab_CCX]; rfl
  · rw [FormalRV.QParam.elab_forRange]
    exact cRev_unrollAsc (fun j => by rw [FormalRV.QParam.elab_CCX]; rfl) _

/-- ★★★★ **`mcz`'s COST AT ABSTRACT `n`, UNCOMPUTE INCLUDED — ONE FORMULA FOR `n ≥ 2`.**

    `2(n−2)` Toffoli — the chain and its reverse — and `3` Clifford for the phase kick, which is a
    `ctrl`-`Rz` at `k = 0`, i.e. `crzCost 0 = { cliff := 3 }`.

    ⚠ **The two branches of the compile-time `ite` are proved SEPARATELY and meet in ONE closed
    form.**  At `n = 2` there is no chain, no ancilla and no `.inv` — the `CZ 0 1` branch — and
    `2(n−2) = 0` by the same ℕ-truncation that `groverCost`'s `4k(n−2)` relies on.  At `n ≥ 3` the
    chain, its `.inv`, and the phase kick are all live.  ★ That one expression covers both branches
    is a THEOREM here, not a convention.

    ★ The uncompute costs the same as the chain by `cost_reverse`, NOT by assumption: `elab_inv` is
    elaborate-THEN-reverse, so the uncompute reaches the cost walk as a genuinely reversed term. -/
theorem mcz_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr)
    (hn : 2 ≤ nE.eval env aenv) :
    (elabAt groverGenv aenv (f + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).costN? 0 env aenv
      = some { t := 14 * (nE.eval env aenv - 2), toff := 2 * (nE.eval env aenv - 2),
               cliff := 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show (elabAt groverGenv aenv (f + 8 + 1) env
    (Circ.call "mcz" [nE, ancE] MapExpr.idM)).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show (elabAt groverGenv aenv (f + 7 + 1) env
    (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
      (Circ.CZ (.lit 0) (.lit 1)))).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_ite]
  by_cases hb : (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true
  · -- ── `n ≥ 3`: the chain, the phase kick, and the uncompute ──
    have hn3 : 3 ≤ nE.eval env aenv := by
      have h0 : (nE.eval env aenv - 2) ≠ 0 := by
        simpa [GPred.eval, GExpr.eval] using hb
      omega
    have hlit : (GExpr.lit (nE.eval env aenv)).eval env aenv = nE.eval env aenv := rfl
    rw [if_pos hb, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    -- the chain, at the fuel the two `elab_seq` steps leave it
    have hA : (elabAt groverGenv aenv (f + 6) env
        (Circ.call "andChain" [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)]
          MapExpr.idM)).costN? 0 env aenv
        = some { t := 7 * (nE.eval env aenv - 2), toff := nE.eval env aenv - 2 } := by
      have := andChain_cost aenv env (f + 2) (.lit (nE.eval env aenv))
        (.lit (ancE.eval env aenv)) (by rw [hlit]; exact hn3)
      rw [hlit] at this
      exact this
    -- ★ the uncompute: `cost_reverse` on the elaborate of the FORWARD call, at the SAME fuel.
    -- ⚠ THE FUEL SHIFTED BY ONE WHEN `.inv` WENT AWAY, and the offsets below record it.  The old
    -- `elab_inv` was a CONSTRUCTOR step: it consumed a fuel level (`f+1 ↦ f`) because the node was
    -- a node.  `elab_callRev` peels a NAME, and the call underneath is elaborated at the fuel the
    -- reversed call had — so both helpers are now instantiated one level higher.
    have hC : (elabAt groverGenv aenv (f + 5) env
        (Circ.callRev "andChain"
          [GExpr.lit (nE.eval env aenv), GExpr.lit (ancE.eval env aenv)] MapExpr.idM)).costN? 0
          env aenv
        = some { t := 7 * (nE.eval env aenv - 2), toff := nE.eval env aenv - 2 } := by
      rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl,
        cost_reverse env aenv _ 0 (andChain_elab_cRev aenv env (f + 1) _ _)]
      have := andChain_cost aenv env (f + 1) (.lit (nE.eval env aenv))
        (.lit (ancE.eval env aenv)) (by rw [hlit]; exact hn3)
      rw [hlit] at this
      exact this
    -- the phase kick: a `ctrl` over `Rz _ 0`, i.e. `crzCost 0`
    have hB : (elabAt groverGenv aenv (f + 5) env
        (Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
            (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
          (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1))))).costN? 0 env aenv
        = some ({ cliff := 3 } : Cost) := rfl
    rw [cost_seq hA (cost_seq hB hC)]
    simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
    exact ⟨by omega, by omega, trivial, trivial, trivial⟩
  · -- ── `n = 2`: the `ite` erases the chain, and `2(n−2) = 0` ──
    have hn2 : nE.eval env aenv = 2 := by
      have h0 : (nE.eval env aenv - 2) = 0 := by
        simpa [GPred.eval, GExpr.eval] using hb
      omega
    rw [if_neg hb, hn2]
    rfl

/-! #### §13.5 The bands: uniform, and the `s`-dependent X-mask -/

/-- An `H`-layer over `[0,n)` costs `n` Clifford. -/
theorem hBand_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE : GExpr) :
    (elabAt groverGenv aenv (f + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).costN? 0 env aenv
      = some { cliff := nE.eval env aenv } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_const env aenv 0 ({ cliff := 1 } : Cost)
      (g := fun k => elabAt groverGenv aenv (f + 1)
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) (Circ.H (.var "i")))
      (fun k => rfl)]
  simp [GExpr.eval]

/-- An `X`-layer over `[0,n)` costs `n` Clifford. -/
theorem xBand_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE : GExpr) :
    (elabAt groverGenv aenv (f + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))).costN? 0 env aenv
      = some { cliff := nE.eval env aenv } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_const env aenv 0 ({ cliff := 1 } : Cost)
      (g := fun k => elabAt groverGenv aenv (f + 1)
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) (Circ.X (.var "i")))
      (fun k => rfl)]
  simp [GExpr.eval]

-- ★ The X-mask is the ONE place `R` depends on the marked string.

/-- ★ A band whose cell is present or absent per a compile-time predicate costs the NUMBER OF
    CELLS THE PREDICATE ADMITS — the `filter`-length form, which is exactly `zeroBits`. -/
theorem cost_unrollAsc_maskIf (env : VarEnv) (aenv : ArrEnv) (p : Nat → Bool) {g : Nat → Circ}
    (hg : ∀ k, (g k).costN? 0 env aenv
      = some (if p k then ({} : Cost) else { cliff := 1 })) :
    ∀ m, (FormalRV.QParam.unrollAsc g m).costN? 0 env aenv
      = some { cliff := ((List.range m).filter (fun i => ! p i)).length } := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [FormalRV.QParam.unrollAsc_succ]
      show (match (FormalRV.QParam.unrollAsc g k).costN? 0 env aenv, (g k).costN? 0 env aenv with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [ih, hg k, List.range_succ, List.filter_append]
      by_cases hp : p k = true
      · simp [hp, cost_add_eq]
      · simp [hp, cost_add_eq]

/-- ★★ **THE X-MASK COSTS `zeroBits s n`** — one `X` on every low bit of `s` that is ZERO, and
    nothing on the bits that are one.  ⚠ This is the ONLY point at which Grover's resource line
    depends on the marked string, which is why `groverCost` carries `s` at all. -/
theorem xMask_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE : GExpr) (sv : Nat) :
    (elabAt groverGenv aenv (f + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit (.lit sv) (.var "i")) Circ.skip
            (Circ.X (.var "i"))))).costN? 0 env aenv
      = some { cliff := zeroBits sv (nE.eval env aenv) } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_maskIf env aenv (fun k => sv.testBit k)
      (g := fun k => elabAt groverGenv aenv (f + 2)
        (("i", (GExpr.lit 0).eval env aenv + k) :: env)
        (Circ.ite (GPred.testBit (.lit sv) (.var "i")) Circ.skip (Circ.X (.var "i"))))
      (fun k => by
        simp only []
        rw [FormalRV.QParam.elab_ite]
        by_cases hk : sv.testBit k = true
        · rw [if_pos (show (GPred.testBit (GExpr.lit sv) (GExpr.var "i")).eval
              (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = true from by
              simpa [GPred.eval, GExpr.eval] using hk), if_pos hk]
          rfl
        · rw [if_neg (show ¬ (GPred.testBit (GExpr.lit sv) (GExpr.var "i")).eval
              (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = true from by
              simpa [GPred.eval, GExpr.eval] using hk), if_neg hk]
          rfl)]
  simp [GExpr.eval, zeroBits]

/-! #### §13.6 Oracle and diffusion -/

/-- ★★ **THE ORACLE'S COST**: two X-masks and one `mcz`. -/
theorem groverOracle_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE sE ancE : GExpr)
    (hn : 2 ≤ nE.eval env aenv) :
    (elabAt groverGenv aenv (f + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)).costN? 0 env aenv
      = some { t := 14 * (nE.eval env aenv - 2), toff := 2 * (nE.eval env aenv - 2),
               cliff := 2 * zeroBits (sE.eval env aenv) (nE.eval env aenv) + 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show (elabAt groverGenv aenv (f + 11 + 1) env
    (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show (elabAt groverGenv aenv (f + 10 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i"))))).costN? 0 env aenv = _
  have hlit : (GExpr.lit (nE.eval env aenv)).eval env aenv = nE.eval env aenv := rfl
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hm1 := xMask_cost aenv env (f + 7) (.lit (nE.eval env aenv)) (sE.eval env aenv)
  have hm2 := xMask_cost aenv env (f + 6) (.lit (nE.eval env aenv)) (sE.eval env aenv)
  have hz := mcz_cost aenv env f (.lit (nE.eval env aenv)) (.lit (ancE.eval env aenv))
    (by rw [hlit]; exact hn)
  rw [hlit] at hm1 hm2 hz
  rw [cost_seq hm1 (cost_seq hz hm2)]
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  exact ⟨by omega, by omega, by omega, trivial, trivial⟩

/-- ★★ **THE DIFFUSION'S COST**: four uniform bands and one `mcz`. -/
theorem groverDiffusion_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (hn : 2 ≤ (GExpr.var "n").eval env aenv) :
    (elabAt groverGenv aenv (f + 12) env FormalRV.QParamSpec.Programs.groverDiffusion).costN? 0 env aenv
      = some { t := 14 * ((GExpr.var "n").eval env aenv - 2),
               toff := 2 * ((GExpr.var "n").eval env aenv - 2),
               cliff := 4 * (GExpr.var "n").eval env aenv + 3 } := by
  show (elabAt groverGenv aenv (f + 11 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  rw [cost_seq (hBand_cost aenv env (f + 9) (.var "n"))
      (cost_seq (xBand_cost aenv env (f + 8) (.var "n"))
        (cost_seq (mcz_cost aenv env f (.var "n") (.var "anc") hn)
          (cost_seq (xBand_cost aenv env (f + 6) (.var "n"))
            (hBand_cost aenv env (f + 6) (.var "n")))))]
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  exact ⟨by omega, by omega, by omega, trivial, trivial⟩

/-! #### §13.7 The environment is irrelevant on a ground elaborate, and the assembly -/

/-- ★★ **THE COST WALK DOES NOT READ THE ENVIRONMENT ON A GROUND ELABORATE.**

    ★ Needed because the `k`-loop elaborates its body under `("t", j) :: env` while the cost walk
    runs at the OUTER `env` — the same two-environment split the `W` column hit at `toBaseCom`.
    It is not a workaround: it says the RESOURCE reading of an ELABORATED program is a property of
    the term alone, which is exactly why `R` can be an independent column. -/
theorem costN_env_irrel (aenv : ArrEnv) (env env' : VarEnv) : ∀ (c : Circ),
    FormalRV.QParam.isGround c = true → ∀ n, c.costN? n env aenv = c.costN? n env' aenv := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | prim _ _ => intro _ _; rfl
  | Rz q k =>
      intro h n
      have hk : FormalRV.QParam.isLitE k = true := by
        simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h; exact h.2
      cases k <;> simp [FormalRV.QParam.isLitE] at hk
      rfl
  | call _ _ _ | ite _ _ _ _ _ | forRange _ _ _ _ _ | forRangeH _ _ _ _ _
  | forRangeDown _ _ _ _ => intro h; simp [FormalRV.QParam.isGround] at h
  | cif c b ih =>
      intro h n
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      show (if n == 0 then b.costN? 0 env aenv else none)
        = (if n == 0 then b.costN? 0 env' aenv else none)
      rw [ih h.2 0]
  | ctrl q b ih =>
      intro h n
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      exact ih h.2 (n + 1)
  | embed o b ih =>
      intro h n
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      exact ih h.2 n
  | seq a b iha ihb =>
      intro h n
      simp only [FormalRV.QParam.isGround, Bool.and_eq_true] at h
      show (match a.costN? n env aenv, b.costN? n env aenv with
              | some x, some y => some (x + y) | _, _ => none)
        = (match a.costN? n env' aenv, b.costN? n env' aenv with
              | some x, some y => some (x + y) | _, _ => none)
      rw [iha h.1 n, ihb h.2 n]

/-- ★★ **ONE GROVER ITERATION** — oracle then diffusion.  ⚠ TWO ENVIRONMENTS: the body is
    elaborated under the loop's binder, the cost read at the outer environment. -/
theorem iter_cost (aenv : ArrEnv) (envE envC : VarEnv) (f : Nat)
    (hn : 2 ≤ (GExpr.var "n").eval envE aenv) :
    (elabAt groverGenv aenv (f + 14) envE
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).costN? 0 envC aenv
      = some { t := 28 * ((GExpr.var "n").eval envE aenv - 2),
               toff := 4 * ((GExpr.var "n").eval envE aenv - 2),
               cliff := 4 * (GExpr.var "n").eval envE aenv
                 + 2 * zeroBits ((GExpr.var "s").eval envE aenv)
                     ((GExpr.var "n").eval envE aenv) + 6 } := by
  have hground : FormalRV.QParam.isGround (elabAt groverGenv aenv (f + 13 + 1) envE
      (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
        ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)) = true := by
    rw [FormalRV.QParam.elab_seq]
    simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
    exact ⟨groverOracle_elab_isGround aenv envE (f + 1) _ _ _,
      groverDiffusion_elab_isGround aenv envE f⟩
  rw [costN_env_irrel aenv envC envE _ hground 0]
  show (elabAt groverGenv aenv (f + 13 + 1) envE _).costN? 0 envE aenv = _
  rw [FormalRV.QParam.elab_seq,
    cost_seq (groverOracle_cost aenv envE (f + 1) (.var "n") (.var "s") (.var "anc") hn)
      (groverDiffusion_cost aenv envE (f + 1) hn)]
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  exact ⟨by omega, by omega, by omega, trivial, trivial⟩

/-- ★★ **THE `k`-LOOP** — `k` identical iterations.  ⚠ At `k = 0` this is `some {}`: the closed
    form's `28k(n−2)` is `0`, so the ZERO-TRIP case is covered by the same expression rather than
    excluded by a side condition. -/
theorem kLoop_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (hn : 2 ≤ (GExpr.var "n").eval env aenv) :
    (elabAt groverGenv aenv (f + 15) env
        (Circ.forRange "t" (.lit 0) (.var "k")
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))).costN? 0 env aenv
      = some { t := (GExpr.var "k").eval env aenv * (28 * ((GExpr.var "n").eval env aenv - 2)),
               toff := (GExpr.var "k").eval env aenv * (4 * ((GExpr.var "n").eval env aenv - 2)),
               cliff := (GExpr.var "k").eval env aenv
                 * (4 * (GExpr.var "n").eval env aenv
                     + 2 * zeroBits ((GExpr.var "s").eval env aenv)
                         ((GExpr.var "n").eval env aenv) + 6) } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_const env aenv 0
      ({ t := 28 * ((GExpr.var "n").eval env aenv - 2),
         toff := 4 * ((GExpr.var "n").eval env aenv - 2),
         cliff := 4 * (GExpr.var "n").eval env aenv
           + 2 * zeroBits ((GExpr.var "s").eval env aenv) ((GExpr.var "n").eval env aenv)
           + 6 } : Cost)
      (g := fun j => elabAt groverGenv aenv (f + 14)
        (("t", (GExpr.lit 0).eval env aenv + j) :: env)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))
      (fun j => iter_cost aenv (("t", (GExpr.lit 0).eval env aenv + j) :: env) env f hn)]
  simp [GExpr.eval]

/-- ★ **THE RECORD BAND** — `n` measurements and `n` Clifford (each cell is `measure ⨾ cif (X)`,
    and classical feedback does not raise the gate class).

    ⚠⚠ **THE CLIFFORD FIGURE FELL FROM `2n` TO `n`, AND THAT IS THE CELL, NOT A RELAXED CLAIM.**
    `Circ.mzRecord q r` was `measure q q ⨾ cif q (CX q r ⨾ X q)` — TWO Cliffords per released qubit,
    the `CX` copying the outcome onto a durable wire.  `Circ.mzInto q r` is
    `measure q r ⨾ cif r (X q)`: the measurement writes `r` itself, so only the reset remains. -/
theorem recordBand_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE recE : GExpr) :
    (elabAt groverGenv aenv (f + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))).costN? 0 env aenv
      = some { cliff := nE.eval env aenv, meas := nE.eval env aenv } := by
  rw [FormalRV.QParam.elab_forRange,
    cost_unrollAsc_const env aenv 0 ({ cliff := 1, meas := 1 } : Cost)
      (g := fun k => elabAt groverGenv aenv (f + 4)
        (("i", (GExpr.lit 0).eval env aenv + k) :: env)
        (Circ.mzInto (.var "i") (recE.add (.var "i"))))
      (fun k => rfl)]
  simp [GExpr.eval]

/-- ★★★★ **THE WHOLE PROGRAM'S COST, AT ABSTRACT `n`, `k` AND `s`** — the opening `H`-layer, the
    `k`-loop, the record band. -/
theorem groverProg_cost (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (hn : 2 ≤ (GExpr.var "n").eval env aenv) :
    (elabAt groverGenv aenv (f + 17) env groverProg).costN? 0 env aenv
      = some { t := 28 * (GExpr.var "k").eval env aenv * ((GExpr.var "n").eval env aenv - 2),
               toff := 4 * (GExpr.var "k").eval env aenv * ((GExpr.var "n").eval env aenv - 2),
               cliff := 2 * (GExpr.var "n").eval env aenv
                 + (GExpr.var "k").eval env aenv
                     * (4 * (GExpr.var "n").eval env aenv
                         + 2 * zeroBits ((GExpr.var "s").eval env aenv)
                             ((GExpr.var "n").eval env aenv) + 6),
               meas := (GExpr.var "n").eval env aenv } := by
  show (elabAt groverGenv aenv (f + 15 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "t" (.lit 0) (.var "k")
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
      ⨾ Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.mzInto (.var "i")
            (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).costN? 0 env aenv = _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    cost_seq (hBand_cost aenv env (f + 14) (.var "n"))
      (cost_seq (kLoop_cost aenv env f hn)
        (recordBand_cost aenv env (f + 10) (.var "n") ((GExpr.var "rec").add (.var "n"))))]
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  refine ⟨by ring, by ring, by ring, ?_, ?_⟩ <;> first | trivial | omega

/-- ★★★★★ **`grover_R_count` — DISCHARGED.**  The shipped concrete cost walk on the elaborate
    equals `groverCost n k s` at EVERY parameter point with `n ≥ 2`, for every `k` (including
    `k = 0`), every marked string `s`, and every ancilla / record base.

    ⚠ This is the `R` line the norm asks for and NOT `grover_R_count_symbolic`, which is about the
    SYMBOLIC object and which no amount of work here makes true.  ★ It is nonetheless TRUE and
    PROVED — `GroverSClose.grover_R_holds` — so the two walks agree at every parameter point.
    (This docstring used to call the symbolic line FALSE; that was stale.) -/
theorem grover_R_count_holds : grover_R_count := by
  intro n k s anc rec hn
  show (elabAt groverGenv [] (15 + 17) (groverEnv n k s anc rec) groverProg).costN? 0
    (groverEnv n k s anc rec) [] = some (groverCost n k s)
  rw [groverProg_cost [] (groverEnv n k s anc rec) 15 (by exact hn)]
  rfl


#verify_clean FormalRV.QParamSpec.Grover.cost_seq
#verify_clean FormalRV.QParamSpec.Grover.andChain_elab_cRev
#verify_clean FormalRV.QParamSpec.Grover.mcz_cost
#verify_clean FormalRV.QParamSpec.Grover.hBand_cost
#verify_clean FormalRV.QParamSpec.Grover.xBand_cost
#verify_clean FormalRV.QParamSpec.Grover.cost_unrollAsc_maskIf
#verify_clean FormalRV.QParamSpec.Grover.xMask_cost
#verify_clean FormalRV.QParamSpec.Grover.groverOracle_cost
#verify_clean FormalRV.QParamSpec.Grover.groverDiffusion_cost
#verify_clean FormalRV.QParamSpec.Grover.costN_env_irrel
#verify_clean FormalRV.QParamSpec.Grover.iter_cost
#verify_clean FormalRV.QParamSpec.Grover.kLoop_cost
#verify_clean FormalRV.QParamSpec.Grover.recordBand_cost
#verify_clean FormalRV.QParamSpec.Grover.groverProg_cost
#verify_clean FormalRV.QParamSpec.Grover.grover_R_count_holds




/-! ## §14. `N` — THE REFERENCE VALUES AND THE RESOURCE DISJUNCT.  ⚠ `grover_N` IS NOT DISCHARGED

★ **FOUR of `groverNfalse`'s SIX disjuncts are refuted here**, and the reduction itself is a theorem
(`groverNfalse_reduces_to_the_two_circuit_disjuncts`) rather than prose: what survives is exactly
`groverNfalse_S_shifted` and `groverNfalse_A_band`, the two that need `c_eval` of the `dim = 6`
lowering.  ⚠ `groverNmoves` — `N`'s positive half — is also still open.

★ Disjunct 6 is the first `N` line in this file that CONSUMES a discharged obligation:
`grover_R_count_holds` (§13.7) supplies the cost at `s = 9`, and the two closed forms differ in
`cliff` by `2·(zeroBits 0 4 − zeroBits 9 4) = 4`.  Before §13 that disjunct could only have been
`#guard`ed, which the norm says is never the claim.

⚠ `n = 2, k = 1` is the SHARP point — Grover on four elements is exact, `groverProb 2 1 = 1` — which
is why `N`'s configuration is stated there and nowhere else.
-/

/-- `groverAngle 2 = π/6` — Grover on FOUR elements, where the rotation is exactly a sixth turn. -/
theorem groverAngle_two : groverAngle 2 = Real.pi / 6 := by
  show Real.arcsin (1 / Real.sqrt ((2 : ℝ) ^ 2)) = Real.pi / 6
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    show (1 / 2 : ℝ) = Real.sin (Real.pi / 6) from Real.sin_pi_div_six.symm,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- ★ **GROVER IS EXACT ON FOUR ELEMENTS**: one iteration reaches probability `1`. -/
theorem groverProb_two_one : groverProb 2 1 = 1 := by
  show Real.sin ((2 * ((1 : Nat) : ℝ) + 1) * groverAngle 2) ^ 2 = 1
  rw [groverAngle_two]
  norm_num
  rw [show (3 : ℝ) * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- The `k = 0` value: the uniform state already reads `s` with probability `1/4`. -/
theorem groverProb_two_zero : groverProb 2 0 = 1 / 4 := by
  show Real.sin ((2 * ((0 : Nat) : ℝ) + 1) * groverAngle 2) ^ 2 = 1 / 4
  rw [groverAngle_two]
  norm_num

/-- The two-solution reference value at the same point — `1/4`, not `1`. -/
theorem groverProbTwo_two_one : groverProbTwo 2 1 = 1 / 4 := by
  show Real.sin ((2 * ((1 : Nat) : ℝ) + 1)
      * Real.arcsin (Real.sqrt 2 / Real.sqrt ((2 : ℝ) ^ 2))) ^ 2 / 2 = 1 / 4
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    show Real.sqrt 2 / 2 = Real.sin (Real.pi / 4) from Real.sin_pi_div_four.symm,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  norm_num
  rw [show (3 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- ★ **`N` DISJUNCT 1 REFUTED** — the spec's own value at `k = 1` is not its value at `k = 0`. -/
theorem grover_N_prob_shift_is_false : ¬ (groverProb 2 1 = groverProb 2 0) := by
  rw [groverProb_two_one, groverProb_two_zero]
  norm_num

/-- ★ **`N` DISJUNCT 2 REFUTED** — the one-solution and two-solution reference values differ. -/
theorem grover_N_two_solution_is_false : ¬ (groverProb 2 1 = groverProbTwo 2 1) := by
  rw [groverProb_two_one, groverProbTwo_two_one]
  norm_num

/-- ★★ **`N` DISJUNCT 6 REFUTED — `R` IS NOT BLIND TO THE MARKED STRING.**

    The first `N` disjunct that consumes a DISCHARGED obligation: `grover_R_count_holds` (§13.7)
    supplies the cost at `s = 9`, and the two closed forms differ in `cliff` by
    `2·(zeroBits 0 4 − zeroBits 9 4) = 4`.  ⚠ Before §13 this disjunct could only have been
    `#guard`ed; it is now a theorem about the same walk at an abstract-then-instantiated value. -/
theorem grover_N_R_blind_is_false : ¬ groverNfalse_R_blind := by
  intro hN
  -- ⚠ `groverNfalse_R_blind` is a plain `def`, so `rw` cannot see the pattern under it; the
  -- ascription is what unfolds it, by defeq.
  have h : Circ.cost? (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8)
      = some (groverCost 4 1 0) := hN
  rw [grover_R_count_holds 4 1 9 4 8 (by omega)] at h
  have hc := Option.some.inj h
  simp only [groverCost, Cost.mk.injEq] at hc
  rw [show zeroBits 9 4 = 2 from rfl, show zeroBits 0 4 = 4 from rfl] at hc
  omega

/-- ★★★ **`N`'s FALSIFIER IS NOW DOWN TO THE TWO CIRCUIT-LEVEL DISJUNCTS — AS A THEOREM.**

    Four of `groverNfalse`'s six disjuncts are refuted above (two reference values, the syntactic
    `comReady`, and the resource one).  What survives is exactly `groverNfalse_S_shifted` and
    `groverNfalse_A_band`, both of which need `c_eval` of the `dim = 6` lowering.  ⚠ Stating the
    reduction as an implication is what keeps it honest: `grover_N` is NOT discharged, and this
    theorem says precisely which two things are left. -/
theorem groverNfalse_reduces_to_the_two_circuit_disjuncts :
    groverNfalse → groverNfalse_S_shifted ∨ groverNfalse_A_band := by
  intro h
  rcases h with h | h | h | h | h | h
  · exact absurd h grover_N_prob_shift_is_false
  · exact absurd h grover_N_two_solution_is_false
  · exact absurd h (by rw [grover_prog_is_not_comReady]; exact Bool.false_ne_true)
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h grover_N_R_blind_is_false


#verify_clean FormalRV.QParamSpec.Grover.groverAngle_two
#verify_clean FormalRV.QParamSpec.Grover.groverProb_two_one
#verify_clean FormalRV.QParamSpec.Grover.groverProb_two_zero
#verify_clean FormalRV.QParamSpec.Grover.groverProbTwo_two_one
#verify_clean FormalRV.QParamSpec.Grover.grover_N_prob_shift_is_false
#verify_clean FormalRV.QParamSpec.Grover.grover_N_two_solution_is_false
#verify_clean FormalRV.QParamSpec.Grover.grover_N_R_blind_is_false
#verify_clean FormalRV.QParamSpec.Grover.groverNfalse_reduces_to_the_two_circuit_disjuncts



/-! ## §15. `N` ON THE CIRCUIT — THE REUSABLE DENSITY-RAIL LAYER, AND THE REDUCTION OF `grover_N`.

⚠ `grover_N` IS NOT DISCHARGED, AND NEITHER IS `groverNfalse_S_shifted`'s REFUTATION.  What is
landed below is (a) five ∀-parametric pure-state lemmas for the two `BaseCom` leaves and the whole
`mzInto` cell, (b) the EXPLICIT `k = 0` lowering, (c) both existence facts, (d) the
`ZeroAt ⇒ readsProb = 0` bridge, and (e) the reduction of `grover_N` to TWO record-band marginals.

★ `gN_recCell_pure` matches the real circuit: `gN_lower` shows the `k = 0` record band is exactly
two instances of its LHS, at `(q, r) = (0, 4)` and `(1, 5)`.

⚠ TWO obligations remain, not one: `hk0` (the `k = 0` marginal is `1/4`) is NOT proved here, and
`hk1` (the `k = 1` marginal is `1`) is not either.  `grover_N_of_k0_and_k1` takes both as
hypotheses on purpose. -/

theorem gN_conj_pure {dim : Nat} (M : Square dim) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    M * (v * vᴴ) * Mᴴ = (M * v) * (M * v)ᴴ := by
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem gN_pure_zero {dim : Nat} :
    (0 : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) * (0 : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)ᴴ
      = (0 : DensityMat dim) := by simp

theorem gN_meas_pure {dim : Nat} (q : Nat) (c₁ c₂ : BaseCom dim)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.meas q c₁ c₂) (v * vᴴ)
      = c_eval c₁ ((proj q dim true * v) * (proj q dim true * v)ᴴ)
        + c_eval c₂ ((proj q dim false * v) * (proj q dim false * v)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, gN_conj_pure, gN_conj_pure]

theorem gN_embedU_pure {dim : Nat} (u : BaseUCom dim) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.embedU u) (v * vᴴ) = (uc_eval u * v) * (uc_eval u * v)ᴴ := by
  rw [FormalRV.Framework.BaseCom.c_eval_embedU]; exact gN_conj_pure _ _

/-- ★ `P_r(b) · X_r = X_r · P_r(¬b)` — the ONE new algebraic fact the migrated readout cell needs.
    The record wire is now MEASURED, so the second `Com.meas` guards on `r` and the branch has to be
    pushed past the `X` that wrote it.  (`Circ.mzRecord`'s cell re-measured `q`, so this fact was
    never required.) -/
theorem proj_X_swap (dim r : Nat) (b : Bool) :
    proj r dim b * uc_eval (BaseUCom.X r : BaseUCom dim)
      = uc_eval (BaseUCom.X r : BaseUCom dim) * proj r dim (!b) := by
  show pad_u dim r (BaseUCom.bool_to_matrix b) * pad_u dim r (rotation Real.pi 0 Real.pi)
      = pad_u dim r (rotation Real.pi 0 Real.pi) * pad_u dim r (BaseUCom.bool_to_matrix (!b))
  rw [rotation_X, pad_u_mul_pad_u, pad_u_mul_pad_u]
  congr 1
  cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two])

/-- Projectors at DISTINCT wires commute — the `Matrix.mul_assoc`-free shape the cell proof uses. -/
theorem proj_pair_comm (dim q r : Nat) (hqr : q ≠ r) (b b' : Bool)
    (w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    proj r dim b * (proj q dim b' * w) = proj q dim b' * (proj r dim b * w) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  exact pad_u_disjoint_comm' dim r q _ _ (Ne.symm hqr)

/-- A whole readout cell — measure `q` INTO `r`, then reset `q` on the record's value — on a PURE
state, at arbitrary `dim`, `q`, `r`.  This is the shape `Circ.mzInto` actually lowers to
(`GateLang.lean` `Circ.mzInto` → `GateLangLower.lean`'s `.measure` / `.cif` / `.seq` arms).

⚠⚠ **THE STATEMENT CHANGED, AND SO DID ITS HYPOTHESES — BOTH BECAUSE THE CELL DID.**  It used to be
stated at `Circ.mzRecord`'s lowering, `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip`, and took
NO hypotheses: the second measurement re-read `q`, which the first had already projected, so the
branch was decided by algebra alone.  The cell is now `meas q (X r) cskip ⨾ meas r (X q) cskip` and
the second measurement guards on the RECORD, so:

  * `hv : proj r dim true * v = 0` — **THE RECORD-STARTS-AT-|0⟩ CONTRACT, AS A HYPOTHESIS.**  A write
    is `r := r XOR outcome` (`GateLangLower.lean`, `.measure` arm), so on a state where `r` is
    already set the two cancel: the guard reads `false` on a SET qubit, the reset never fires, and
    the cell does NOT release `q`.  This is a real precondition of the cell that the old shape hid,
    not a convenience added to make a proof go through.  (It is the same contract
    `FormalRV/QParamSpec/Parser.lean`'s `checkFile` enforces syntactically as write-once.)
  * `hqr : q ≠ r` and `hr : r < dim` — the two wires are distinct and the record exists.  `W`'s
    band layout (`n ≤ anc`, `anc + (n−2) ≤ rec`, `rec + n + n ≤ dim`) gives both, now that the
    record wire is `(rec+n)+i` and `hdim` bounds `rec + 2n`. -/
theorem gN_recCell_pure {dim : Nat} (q r : Nat) (hr : r < dim) (hqr : q ≠ r)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (hv : proj r dim true * v = 0) :
    c_eval (Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
        (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip) : BaseCom dim) (v * vᴴ)
      = (uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v)))
          * (uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v)))ᴴ
        + (proj q dim false * v) * (proj q dim false * v)ᴴ := by
  have hv0 : proj r dim false * v = v := by
    conv_rhs => rw [← Matrix.one_mul v, ← BaseUCom.proj_true_add_proj_false r dim hr]
    rw [Matrix.add_mul, hv, zero_add]
  -- outcome 1: the measurement wrote `r`, so the record guard fires and the reset runs
  have hA1 : proj r dim true
      * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v))
      = uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v) := by
    rw [← Matrix.mul_assoc, proj_X_swap, Matrix.mul_assoc]
    show uc_eval (BaseUCom.X r : BaseUCom dim) * (proj r dim false * (proj q dim true * v)) = _
    rw [proj_pair_comm dim q r hqr, hv0]
  have hA0 : proj r dim false
      * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v)) = 0 := by
    rw [← Matrix.mul_assoc, proj_X_swap, Matrix.mul_assoc]
    show uc_eval (BaseUCom.X r : BaseUCom dim) * (proj r dim true * (proj q dim true * v)) = _
    rw [proj_pair_comm dim q r hqr, hv]
    simp
  -- outcome 0: nothing was written, so the record guard does not fire — and this is exactly the
  -- branch `hv` is needed for.
  have hB1 : proj r dim true * (proj q dim false * v) = 0 := by
    rw [proj_pair_comm dim q r hqr, hv]; simp
  have hB0 : proj r dim false * (proj q dim false * v) = proj q dim false * v := by
    rw [proj_pair_comm dim q r hqr, hv0]
  show c_eval (Com.meas r _ Com.cskip) (c_eval (Com.meas q _ Com.cskip) (v * vᴴ)) = _
  rw [gN_meas_pure, gN_embedU_pure]
  show c_eval (Com.meas r _ Com.cskip)
      ((uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v))
          * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v))ᴴ
        + (proj q dim false * v) * (proj q dim false * v)ᴴ) = _
  rw [FormalRV.Framework.BaseCom.c_eval_add, gN_meas_pure, gN_meas_pure,
    hA1, hA0, hB1, hB0, gN_pure_zero,
    FormalRV.Framework.BaseCom.c_eval_zero, FormalRV.Framework.BaseCom.c_eval_zero,
    gN_embedU_pure, FormalRV.Framework.BaseCom.c_eval_skip]
  simp

/-- ★ THE `k = 0` LOWERING, EXPLICITLY.  The `k`-loop makes zero trips and is literally `cskip`:
no oracle, no diffusion, no `CZ`.  The record band is two `gN_recCell_pure` instances.

⚠ **THE TERM CHANGED WITH THE READOUT CELL.**  Each cell used to be
`meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip` — a bare collapse of the qubit, then a
RE-MEASUREMENT of the same wire guarding a `CNOT` that copied the outcome to the record.  The
lowering now honours `measure`'s record index, so the measurement writes `r` itself and the second
`Com.meas` guards on `r`: `meas q (X r) cskip ⨾ meas r (X q) cskip`.  Still two `Com.meas` per
released qubit, but ONE `Com.embedU` where there were two — that is the Clifford `groverCost` lost. -/
theorem gN_lower : groverLower 6 2 0 3 2 2 = some
    (Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1)))
      (Com.useq Com.cskip
        (Com.useq
          (Com.useq Com.cskip
            (Com.useq (Com.meas 0 (Com.embedU (BaseUCom.X 4)) Com.cskip)
              (Com.meas 4 (Com.embedU (BaseUCom.X 0)) Com.cskip)))
          (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 5)) Com.cskip)
            (Com.meas 5 (Com.embedU (BaseUCom.X 1)) Com.cskip))))) := by rfl

/-- ⚠ NON-VACUITY GUARD: neither lowering is `none`, so no `∀ C, … = some C → …` obligation below
is discharged for free. -/
theorem gN_k0_exists : ∃ C, groverLower 6 2 0 3 2 2 = some C := ⟨_, rfl⟩

theorem gN_k1_exists : ∃ C, groverLower 6 2 1 3 2 2 = some C := ⟨_, rfl⟩

/-- ★ THE BRIDGE: if record wire `4` is `|0⟩`, the record band cannot read `s = 3` (whose bit 0 is
set).  `P₄(true)·P₄(false) = 0` after commuting `P₅` past `P₄` (disjoint wires). -/
theorem gN_read_of_zeroAt (ρ : DensityMat 6) (h : ZeroAt 6 4 ρ) :
    readsProb 6 4 2 3 ρ = 0 := by
  have hrec : recProj 6 4 2 3 = proj 4 6 true * proj 5 6 true := by
    show (1 : Square 6) * proj 4 6 true * proj 5 6 true = _
    rw [Matrix.one_mul]
  have hcomm : proj 5 6 true * proj 4 6 false = proj 4 6 false * proj 5 6 true :=
    pad_u_disjoint_comm' 6 5 4 _ _ (by norm_num)
  show Matrix.trace (recProj 6 4 2 3 * ρ) = 0
  rw [hrec, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc (proj 4 6 true), hcomm,
    ← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne 4 6 true false (by simp)]
  simp

/-- ★★ `grover_N` REDUCES TO EXACTLY TWO NUMBERS — as a theorem, not as prose.  Consumes §14's
`groverProb_two_one` and `groverNfalse_reduces_to_the_two_circuit_disjuncts`.

⚠ BOTH hypotheses are open.  `hk0` refutes `groverNfalse_S_shifted`; `hk0`+`hk1` supply
`groverNmoves`; `hk1` refutes `groverNfalse_A_band` through `gN_read_of_zeroAt`. -/
theorem grover_N_of_k0_and_k1
    (hk0 : ∀ C : BaseCom 6, groverLower 6 2 0 3 2 2 = some C →
      readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = (1/4 : ℂ))
    (hk1 : ∀ C : BaseCom 6, groverLower 6 2 1 3 2 2 = some C →
      readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = 1) :
    grover_N := by
  obtain ⟨C0, hC0⟩ := gN_k0_exists
  obtain ⟨C1, hC1⟩ := gN_k1_exists
  have h0 := hk0 C0 hC0
  have h1 := hk1 C1 hC1
  refine ⟨⟨C0, C1, hC0, hC1, ?_⟩, ?_⟩
  · rw [h0, h1]; norm_num
  · intro hN
    rcases groverNfalse_reduces_to_the_two_circuit_disjuncts hN with h | h
    · have hx := h C0 hC0
      rw [h0, groverProb_two_one] at hx
      norm_num at hx
    · have hx := gN_read_of_zeroAt _ (h C1 hC1)
      rw [h1] at hx
      norm_num at hx


#verify_clean FormalRV.QParamSpec.Grover.gN_conj_pure
#verify_clean FormalRV.QParamSpec.Grover.gN_pure_zero
#verify_clean FormalRV.QParamSpec.Grover.gN_meas_pure
#verify_clean FormalRV.QParamSpec.Grover.gN_embedU_pure
-- ★ the two algebraic facts the migrated readout cell added
#verify_clean FormalRV.QParamSpec.Grover.proj_X_swap
#verify_clean FormalRV.QParamSpec.Grover.proj_pair_comm
#verify_clean FormalRV.QParamSpec.Grover.gN_recCell_pure
#verify_clean FormalRV.QParamSpec.Grover.gN_lower
#verify_clean FormalRV.QParamSpec.Grover.gN_k0_exists
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_exists
#verify_clean FormalRV.QParamSpec.Grover.gN_read_of_zeroAt
#verify_clean FormalRV.QParamSpec.Grover.grover_N_of_k0_and_k1


/-! ## §16. THE `A` LANE — a `ZeroAt` TRANSPORT CALCULUS.  ⚠ `grover_A` IS NOT DISCHARGED.

★ `ZeroAt` had NO lemmas anywhere in the repository — it was used three times (its definition, and
inside `groverA` and `groverNfalse_A_band`) and reasoned about zero times.  The nine below give it a
transport calculus on the canonical path: conjugation by a COMMUTING unitary, the two `BaseCom`
leaves, `useq`, `+`, `meas`, and the initial state `pureOf`.

⚠⚠ **WHAT THEY DO NOT DO, AND WHY `grover_A` IS STILL OPEN.**  `zeroAt_conj`'s hypothesis is FULL
commutation — and `mcz`'s phase kick is controlled on wire `anc + n − 3` (`FormalRV/QParamSpec/Oracles.lean:65`),
the LAST ancilla, which is INSIDE the band `groverA` quantifies over (`j < n − 2`).  So at `j = n−3`
the kick does NOT commute past that wire's own projector, and the `mcz` block is exactly where the
obligation remains.  A lane that claims the kick is harmless should be checked against that line.

⚠ A second gap, unlisted by the draft this section came from: `groverA` is a per-wire `ZeroAt`
statement, while the natural invariant is the BAND PRODUCT `∏_{j<n−2} proj (anc+j) dim false`.  All
nine lemmas below are at a SINGLE wire; no bridge between the two shapes exists yet.
-/
-- The `ZeroAt` transport calculus.
-- CORRECTED: 7 shipped theorems (all re-verified, unchanged) + 2 that the submission's own
-- roadmap requires and did not ship (`zeroAt_conj_range`, `zeroAt_cskip`), + honest docstrings.
-- ALL NINE re-verified together by lean_multi_attempt at FormalRV/QParamSpec/Grover.lean:2205
-- (no diagnostic at any snippet line). No new imports. No sorry / decide / native_decide.
-- PLACEMENT: immediately before `end FormalRV.QParamSpec.Grover` (line 2224); must sit after
-- `open Matrix` (line 1429) because `ᴴ` is scoped notation.

/-- ★★★★ **CONJUGATION BY A COMMUTING UNITARY.**  Hypothesis is FULL commutation. -/
theorem zeroAt_conj :
    ∀ (d q : Nat) (U : Square d) (ρ : DensityMat d),
      proj q d false * U = U * proj q d false → ZeroAt d q ρ → ZeroAt d q (U * ρ * Uᴴ) := by
  intro d q U ρ hc h
  show proj q d false * (U * ρ * Uᴴ) = U * ρ * Uᴴ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc U (proj q d false) ρ, h]

/-- ★★★★★ **THE RULE THE `mcz` ENDGAME ACTUALLY NEEDS — MISSING FROM THE SUBMISSION.**
    `U` need only map `range P` into `range P` (`P·U·P = U·P`), which is STRICTLY WEAKER than
    the commutation `zeroAt_conj` demands: `U = X q` satisfies `P·U·P = 0 = ` nothing useful,
    and `P·U ≠ U·P`.  The blocker's stated goal `P * V * P = V * P` feeds THIS lemma, not
    `zeroAt_conj`. -/
theorem zeroAt_conj_range :
    ∀ (d q : Nat) (U : Square d) (ρ : DensityMat d),
      proj q d false * U * proj q d false = U * proj q d false →
        ZeroAt d q ρ → ZeroAt d q (U * ρ * Uᴴ) := by
  intro d q U ρ hc h
  show proj q d false * (U * ρ * Uᴴ) = U * ρ * Uᴴ
  have k1 : proj q d false * U * proj q d false * ρ * Uᴴ = proj q d false * (U * ρ * Uᴴ) := by
    rw [Matrix.mul_assoc (proj q d false * U) (proj q d false) ρ, h,
      Matrix.mul_assoc (proj q d false) U ρ, Matrix.mul_assoc (proj q d false) (U * ρ) Uᴴ]
  have k2 : proj q d false * U * proj q d false * ρ * Uᴴ = U * ρ * Uᴴ := by
    rw [hc, Matrix.mul_assoc U (proj q d false) ρ, h]
  exact k1.symm.trans k2

/-- SKIP — the fold seed of EVERY lowered `forRange` (`GateLangLower.lean:166`) and the false
    branch of every lowered `.cif` (`:86`).  Omitted from the submission; without it the
    calculus cannot traverse one loop. -/
theorem zeroAt_cskip :
    ∀ (d q : Nat) (ρ : DensityMat d), ZeroAt d q ρ → ZeroAt d q (c_eval Com.cskip ρ) :=
  fun _ _ _ h => h

/-- ★★★★ **THE DISJOINT-WIRE LEAF RULE** at an arbitrary `BaseUCom`.  Covers the elaborated
    `.CCX` leaf: `Gate.toUCom d (Gate.CCX a b c) = BaseUCom.CCX a b c` by `rfl` (verified), so
    `BaseUCom.fresh_CCX_mp` feeds it.  ⚠ It does NOT cover the `mcz` phase kick, whose control
    wire `anc+n-3` is itself an ancilla in `A`'s band. -/
theorem zeroAt_embedU_fresh :
    ∀ (d q : Nat) (u : BaseUCom d), BaseUCom.is_fresh q u →
      ∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval (Com.embedU u) ρ) :=
  fun d q u hfr ρ h =>
    zeroAt_conj d q (uc_eval u) ρ (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh q u hfr _) h

/-- SEQ. -/
theorem zeroAt_useq :
    ∀ (d q : Nat) (c1 c2 : BaseCom d),
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c1 ρ)) →
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c2 ρ)) →
        ∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval (Com.useq c1 c2) ρ) :=
  fun d q c1 c2 h1 h2 ρ h => h2 _ (h1 ρ h)

/-- `ZeroAt` is closed under `+` — consumed by `zeroAt_meas` below.  (Contrast "is a pure
    state", which is NOT closed under `+`.)  ⚠ It discharges nothing for `HoareDensity`:
    `HTriple` is not in this file's import closure. -/
theorem zeroAt_add :
    ∀ (d q : Nat) (ρ σ : DensityMat d), ZeroAt d q ρ → ZeroAt d q σ → ZeroAt d q (ρ + σ) := by
  intro d q ρ σ h1 h2
  show proj q d false * (ρ + σ) = ρ + σ
  rw [Matrix.mul_add, h1, h2]

/-- ★★★★★ **THE MEASUREMENT LEAF RULE.**  `Com.meas` at a wire off the band preserves `ZeroAt`.
    This is what carries `A` through the record loop: `Circ.mzInto q rec` is
    `.seq (.measure q rec) (.cif rec (.X q))` (`GateLang.lean`, `Circ.mzInto`) and BOTH lower to
    `Com.meas` (`GateLangLower.lean`'s `.measure` / `.cif` arms).
    ⚠ **THE TWO MEASURED WIRES ARE NO LONGER THE SAME WIRE.**  Under `Circ.mzRecord` both were the
    INPUT wire `q < n ≤ anc`; the migrated cell measures `q` and then the RECORD wire `rec`, and it
    is `W`'s `anc + (n−2) ≤ rec` that keeps the second one off the ancilla band too.  Both
    instantiations of `m` therefore still satisfy `q ≠ m` for `q` in `A`'s band — but that now takes
    two clauses of `W`, not one, and the honest statement of the reason is this one. -/
theorem zeroAt_meas :
    ∀ (d q m : Nat) (c1 c2 : BaseCom d), q ≠ m →
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c1 ρ)) →
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c2 ρ)) →
        ∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval (Com.meas m c1 c2) ρ) := by
  intro d q m c1 c2 hqm h1 h2 ρ h
  show proj q d false
      * (c_eval c1 (proj m d true * ρ * (proj m d true)ᴴ)
          + c_eval c2 (proj m d false * ρ * (proj m d false)ᴴ)) = _
  rw [Matrix.mul_add,
    h1 _ (zeroAt_conj d q (proj m d true) ρ (pad_u_disjoint_comm' d q m _ _ hqm) h),
    h2 _ (zeroAt_conj d q (proj m d false) ρ (pad_u_disjoint_comm' d q m _ _ hqm) h)]
  rfl

/-- ★ **THE BASE CASE.**  `groverA`'s input `pureOf dim (fun _ => false)` is `ZeroAt` at every
    in-range wire. -/
theorem zeroAt_pureOf :
    ∀ (d q : Nat) (f : Nat → Bool), q < d → f q = false → ZeroAt d q (pureOf d f) := by
  intro d q f hq hf
  show proj q d false * (f_to_vec d f * (f_to_vec d f)ᴴ) = _
  rw [← Matrix.mul_assoc, proj_false_on_f_to_vec d q hq f, hf]
  simp only [Bool.false_eq_true, if_false]
  rfl

/-- ★★★ **THE EQUATIONAL LOWERING OF THE CONTROLLED PHASE.**  §11's `lower_ctrl_Rz` (:1055)
    gives only `.isSome = true`; this gives the TERM, by `rfl`.  `mcz`'s kick reaches it because
    `Circ.Z q = Circ.Rz q (lit 0)` (`GateLang.lean:428`), so `Oracles.lean:65`'s
    `Circ.ctrl _ (Circ.Z _)` is in this arm's shape.

    ⚠ WHAT THIS IS NOT.  The emitted term is the FIVE-GATE ABC decomposition
    `Rz(λ/2) cq ⨾ CNOT cq ct ⨾ Rz(-λ/2) ct ⨾ CNOT cq ct ⨾ Rz(λ/2) ct` — the two CNOTs are
    NOT cancelled here.  The collapse to a single controlled-diagonal is the separate SEMANTIC
    theorem `FormalRV.SQIRPort.uc_eval_controlled_Rz_eq_pad_ctrl` (`ControlledGates.lean:269`),
    which does apply to `BaseUCom.controlled_Rz` through defeq (verified) but carries THREE
    UNDISCHARGED side conditions: `cq < dim`, `ct < dim`, `cq ≠ ct`.  At the `mcz` instantiation
    those are `anc+n-3 < dim`, `n-1 < dim`, `anc+n-3 ≠ n-1`, derivable from `GroverW` but not
    yet written.  And even with the collapse, `A` still needs a proj-vs-`pad_ctrl` commutation
    ON THE CONTROL WIRE (`anc+n-3` is an ancilla), which no lemma in the tree supplies. -/
theorem lower_ctrl_Rz_eq :
    ∀ (d : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q t k : GExpr),
      (Circ.ctrl q (Circ.Rz t k)).toBaseCom aenv d env off
        = some (Com.embedU (BaseUCom.controlled_Rz (off + q.eval env aenv) (off + t.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))))) :=
  fun _ _ _ _ _ _ _ => rfl

#verify_clean FormalRV.QParamSpec.Grover.zeroAt_conj
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_conj_range
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_cskip
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_embedU_fresh
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_useq
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_add
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_meas
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_pureOf
#verify_clean FormalRV.QParamSpec.Grover.lower_ctrl_Rz_eq




/-! ## §17. `hk0` IS DISCHARGED — THE `k = 0` RECORD-BAND MARGINAL IS EXACTLY `1/4`.

INDEPENDENT RE-RUN, 2026-08-15.  Every declaration below was re-elaborated VERBATIM, as ONE
snippet, by `lean_multi_attempt` at `FormalRV/QParamSpec/Grover.lean:2517` — i.e. immediately before
`end FormalRV.QParamSpec.Grover` (:2519) and therefore after `open Matrix` (:1429), which the `ᴴ`
notation needs.  Result: zero errors, zero warnings.  `#verify_clean` ACCEPTS both public
theorems, axioms `[propext, Quot.sound, Classical.choice]` — no `sorryAx`.  No `sorry`, no
`decide`, no `native_decide`, no second semantics: the path is
`Circ --elabAt--> Circ --toBaseCom--> BaseCom --c_eval--> DensityMat`, read off with §3's
`readsProb`.

NEGATIVE CONTROL (attributable).  The identical block with the final constant changed
`1/4 → 1/3` FAILS, and it fails at the last step: after `simp only [.., gTrTerm]; norm_num` the
residual goal is literally `⊢ False`.  The value is COMPUTED here, not assumed.

NON-VACUITY.  The hypothesis `groverLower 6 2 0 3 2 2 = some C` is satisfiable and satisfied —
`gN_lower` (§15) exhibits the term, `gN_k0_exists` the existential — so no `∀ C, refused → _`
vacuity.  The record band is genuinely written: if it were not, the marginal would be `0`
(both record projectors would kill every label), not `1/4`.

⚠ SCOPE, STATED HONESTLY.  `(dim, n, k, s, anc, rec) = (6, 2, 0, 3, 2, 2)` is `groverNmoves`'s
own configuration and satisfies `GroverW` (its five fields are `k`-independent; cf.
`grover_W_is_inhabited` at `k = 1`).  It is nevertheless thin in two directions the file already
flags: at `n = 2` the AND chain, the `.inv` and every Toffoli are compiled away, and at `k = 0`
the Grover loop makes ZERO trips.  What is verified is exactly `H 0 ⨾ H 1` followed by the two
`mzInto` cells at `(0,4)` and `(1,5)` — the uniform distribution measured into the record band.
That IS `hk0`, and it does refute `groverNfalse_S_shifted` (`1/4 ≠ 1 = groverProb 2 1`), but it
consumes NO oracle, NO diffusion and NO `mcz`.  All of those live in the surviving obligation
`hk1` (the `k = 1` marginal `= 1`), which is untouched.

⚠ CORRECTION to the draft this section came from.  Its `gF` docstring called wires `2` and `3`
"the two AND-chain ancillas".  They are not: at `n = 2` the ancilla band is
`[anc, anc + (n−2)) = [2, 2)`, EMPTY, and wires `2`, `3` are simply never touched.

⚠ CORRECTION 2.  The draft's `grover_N_of_k1` carried a caveat saying the composition had only
been elaborated with `hk0` supplied as a local hypothesis rather than as the named theorem.  That
caveat is REFUTED and has been deleted: `grover_N_of_k0_and_k1 gN_k0_reads hk1` was elaborated
here with the actual named `gN_k0_reads`, and `#verify_clean` accepts the result.

PLACEMENT: inside `namespace FormalRV.QParamSpec.Grover`, after `open Matrix` (:1429); verified at
:2517.  EXACTLY WHAT WAS RUN, so the lead can audit the claim: (i) the code below, verbatim and
in one snippet, clean; (ii) every comment line below, verbatim, followed by a probe theorem,
clean.  Only `--` and `/-! -/` comments appear and NO doc-comment is attached to any declaration,
so the comments cannot interact with elaboration. -/

-- The only basis labels the `k = 0` run ever visits: inputs `0`, `1` and records `4`, `5`.
-- Wires `2` and `3` stay `false` throughout because nothing in the `k = 0` elaborate touches
-- them (the ancilla band is empty at `n = 2`).
private def gF (a b c d : Bool) : Nat → Bool :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 4 then c else if i = 5 then d else false

private theorem gF0 (a b c d : Bool) : gF a b c d 0 = a := rfl
private theorem gF1 (a b c d : Bool) : gF a b c d 1 = b := rfl
private theorem gF4 (a b c d : Bool) : gF a b c d 4 = c := rfl
private theorem gF5 (a b c d : Bool) : gF a b c d 5 = d := rfl

private theorem gU0 (a b c d x : Bool) : update (gF a b c d) 0 x = gF x b c d := by
  funext i; by_cases h : i = 0 <;> simp [update, gF, h]
private theorem gU1 (a b c d x : Bool) : update (gF a b c d) 1 x = gF a x c d := by
  funext i; by_cases h : i = 1 <;> simp [update, gF, h]
private theorem gU4 (a b c d x : Bool) : update (gF a b c d) 4 x = gF a b x d := by
  funext i; by_cases h : i = 4 <;> simp [update, gF, h]
private theorem gU5 (a b c d x : Bool) : update (gF a b c d) 5 x = gF a b c x := by
  funext i; by_cases h : i = 5 <;> simp [update, gF, h]

private theorem gFzero : (fun (_ : Nat) => false) = gF false false false false := by
  funext i; simp [gF]

-- `groverA`'s / `groverS`'s input state, relabelled into `gF`.
private theorem gPure0 : pureOf 6 (fun _ => false)
    = f_to_vec 6 (gF false false false false) * (f_to_vec 6 (gF false false false false))ᴴ := by
  rw [gFzero]
  rfl

-- SKIP is the identity channel — the fold seed of the lowered `forRange` and the false branch of
-- every lowered `.cif`; it appears THREE times in `gN_lower`'s term.
private theorem gCskip {dim : Nat} (ρ : DensityMat dim) :
    c_eval (Com.cskip : BaseCom dim) ρ = ρ := rfl

-- `(√2/2)² = 1/2` — the only real-analytic fact the section needs.
private theorem gRt : (((Real.sqrt 2 : ℝ) : ℂ) / 2) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) = 1/2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  field_simp
  linear_combination h

-- The `mzInto` cell as the term `gN_lower` actually emits; definitionally equal to the shape
-- `gN_recCell_pure` (§15) is stated at, so `unfold gCell` feeds that lemma directly.
-- ★ It was `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip`; the `CNOT` copy-out is gone
--   because the measurement writes the record slot itself.
private noncomputable def gCell (q r : Nat) : BaseCom 6 :=
  Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
    (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip)

-- `gN_lower` with the two record cells named.  NOT a second lowering: the proof is literally
-- `gN_lower`, accepted at a definitionally equal type.
private theorem gN_lower' : groverLower 6 2 0 3 2 2 = some
    (Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1)))
      (Com.useq Com.cskip (Com.useq (Com.useq Com.cskip (gCell 0 4)) (gCell 1 5)))) :=
  gN_lower

-- ### §17.1 The H band — the state vector after `H 0 ⨾ H 1`, as an explicit linear combination.
-- Derived from `f_to_vec_H_uc_eval` (= `f_to_vec_H_proved`) twice; the `1/2` is `gRt`.
private theorem gHband :
    uc_eval (BaseUCom.H 1 : BaseUCom 6) * (uc_eval (BaseUCom.H 0 : BaseUCom 6)
        * f_to_vec 6 (gF false false false false))
      = (((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
        + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false))) := by
  rw [f_to_vec_H_uc_eval 6 0 (by norm_num), gF0, gU0, gU0]
  norm_num
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    f_to_vec_H_uc_eval 6 1 (by norm_num), f_to_vec_H_uc_eval 6 1 (by norm_num),
    gF1, gF1, gU1, gU1, gU1, gU1]
  norm_num
  simp only [smul_smul, gRt]

-- ### §17.2 The first record cell, at `(q, r) = (0, 4)`.
-- The `1`-outcome branch: project wire `0` onto `|1⟩`, WRITE record `4` (the measurement's own
-- `X r`, where there used to be a `CNOT 0 4` copy), then reset wire `0` with `X`.
private theorem gVA :
    uc_eval (BaseUCom.X 0 : BaseUCom 6) * (uc_eval (BaseUCom.X 4 : BaseUCom 6)
        * (proj 0 6 true *
            (((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
                + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
              + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
                + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false)))))))
      = ((1/2 : ℂ) • f_to_vec 6 (gF false false true false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true true false)) := by
  have hx4 : ∀ f : Nat → Bool, uc_eval (BaseUCom.X 4 : BaseUCom 6) * f_to_vec 6 f
      = f_to_vec 6 (update f 4 (!(f 4))) :=
    fun f => f_to_vec_X_uc_eval 6 4 (by norm_num) f
  have hx : ∀ f : Nat → Bool, uc_eval (BaseUCom.X 0 : BaseUCom 6) * f_to_vec 6 f
      = f_to_vec 6 (update f 0 (!(f 0))) :=
    fun f => f_to_vec_X_uc_eval 6 0 (by norm_num) f
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_true_on_f_to_vec 6 0 (by norm_num), gF0]
  norm_num
  simp only [hx4, hx, gF0, gF4, gU0, gU4]
  norm_num

-- The record slot `4` is still `|0⟩` when cell `(0,4)` runs — `gN_recCell_pure`'s
-- record-starts-at-|0⟩ contract, discharged at this state rather than assumed.
private theorem gVR :
    proj 4 6 true *
        (((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
          + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false))))) = 0 := by
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_true_on_f_to_vec 6 4 (by norm_num), gF4]
  norm_num

-- The `0`-outcome branch of cell `(0,4)`: nothing happens, the other two labels survive.
private theorem gVB :
    proj 0 6 false *
        (((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
          + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false)))))
      = ((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)) := by
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_false_on_f_to_vec 6 0 (by norm_num), gF0]
  norm_num

-- Cell `(0,4)` on the H-band state.  The output is a MIXTURE — a sum of two pure outer products —
-- which is why §17.3 has to be pushed through `BaseCom.c_eval_add`.
private theorem gCellA :
    c_eval (gCell 0 4)
        (((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
            + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false))))
          * ((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
            + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false))))ᴴ)
      = (((1/2 : ℂ) • f_to_vec 6 (gF false false true false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true true false)))
          * (((1/2 : ℂ) • f_to_vec 6 (gF false false true false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true true false)))ᴴ
        + (((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
          * (((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))ᴴ := by
  unfold gCell
  rw [gN_recCell_pure 0 4 (by norm_num) (by norm_num) _ gVR, gVA, gVB]

-- ### §17.3 The second record cell, at `(q, r) = (1, 5)` — ∀-parametric in the record-4 bit `c`,
-- so one lemma serves both branches the first cell produced.
private theorem gStep2 (c : Bool) :
    uc_eval (BaseUCom.X 1 : BaseUCom 6) * (uc_eval (BaseUCom.X 5 : BaseUCom 6)
        * (proj 1 6 true *
            (((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false)))))
      = (1/2 : ℂ) • f_to_vec 6 (gF false false c true) := by
  have hx5 : ∀ f : Nat → Bool, uc_eval (BaseUCom.X 5 : BaseUCom 6) * f_to_vec 6 f
      = f_to_vec 6 (update f 5 (!(f 5))) :=
    fun f => f_to_vec_X_uc_eval 6 5 (by norm_num) f
  have hx : ∀ f : Nat → Bool, uc_eval (BaseUCom.X 1 : BaseUCom 6) * f_to_vec 6 f
      = f_to_vec 6 (update f 1 (!(f 1))) :=
    fun f => f_to_vec_X_uc_eval 6 1 (by norm_num) f
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_true_on_f_to_vec 6 1 (by norm_num), gF1]
  norm_num
  simp only [hx5, hx, gF1, gF5, gU1, gU5]
  norm_num

-- Record slot `5` is still `|0⟩` when cell `(1,5)` runs — the same contract, on either branch the
-- first cell produced (`c` is the record-4 bit and is irrelevant here).
private theorem gStep2R (c : Bool) :
    proj 5 6 true *
        (((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false))) = 0 := by
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_true_on_f_to_vec 6 5 (by norm_num), gF5]
  norm_num

-- The `0`-outcome branch of cell `(1,5)`.
private theorem gStep2' (c : Bool) :
    proj 1 6 false *
        (((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false)))
      = (1/2 : ℂ) • f_to_vec 6 (gF false false c false) := by
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_false_on_f_to_vec 6 1 (by norm_num), gF1]
  norm_num

-- Cell `(1,5)` on either branch.  Each pure input splits into two pure outputs, so the run's final
-- state is a FOUR-term mixture.
private theorem gCell2 (c : Bool) :
    c_eval (gCell 1 5)
        ((((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false)))
          * (((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false)))ᴴ)
      = ((1/2 : ℂ) • f_to_vec 6 (gF false false c true))
            * ((1/2 : ℂ) • f_to_vec 6 (gF false false c true))ᴴ
        + ((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
            * ((1/2 : ℂ) • f_to_vec 6 (gF false false c false))ᴴ := by
  unfold gCell
  rw [gN_recCell_pure 1 5 (by norm_num) (by norm_num) _ (gStep2R c), gStep2, gStep2']

-- ### §17.4 The whole `k = 0` run, as one equation.  An equal mixture of four computational basis
-- states; the record band `(4,5)` carries a faithful copy of the (measured) input band.  This is
-- the program's OWN lowering — `gN_lower'` is `gN_lower`.
private theorem gN_k0_state :
    c_eval (Com.useq
        (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1)))
        (Com.useq Com.cskip (Com.useq (Com.useq Com.cskip (gCell 0 4)) (gCell 1 5))) : BaseCom 6)
      (pureOf 6 (fun _ => false))
      = (((1/2 : ℂ) • f_to_vec 6 (gF false false true true))
              * ((1/2 : ℂ) • f_to_vec 6 (gF false false true true))ᴴ
            + ((1/2 : ℂ) • f_to_vec 6 (gF false false true false))
              * ((1/2 : ℂ) • f_to_vec 6 (gF false false true false))ᴴ)
        + (((1/2 : ℂ) • f_to_vec 6 (gF false false false true))
              * ((1/2 : ℂ) • f_to_vec 6 (gF false false false true))ᴴ
            + ((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
              * ((1/2 : ℂ) • f_to_vec 6 (gF false false false false))ᴴ) := by
  simp only [FormalRV.Framework.BaseCom.c_eval_useq, gCskip]
  rw [gPure0, gN_embedU_pure, gN_embedU_pure, gHband, gCellA,
    FormalRV.Framework.BaseCom.c_eval_add, gCell2, gCell2]

-- ### §17.5 The read-off.  `recProj 6 4 2 3 = P₄(1)·P₅(1)` (both bits of `s = 3` are set), so a
-- label contributes its full weight `1/4` when BOTH record bits are set and `0` otherwise.  `a`
-- and `b` (the input wires) are free: the read-off is blind to them, which is exactly what makes
-- the record band the observable.
private theorem gTrTerm (a b c d : Bool) :
    Matrix.trace ((proj 4 6 true * proj 5 6 true)
        * (((1/2 : ℂ) • f_to_vec 6 (gF a b c d)) * (((1/2 : ℂ) • f_to_vec 6 (gF a b c d))ᴴ)))
      = if (c && d) then (1/4 : ℂ) else 0 := by
  have hsm : ((1/2 : ℂ) • f_to_vec 6 (gF a b c d)) * (((1/2 : ℂ) • f_to_vec 6 (gF a b c d))ᴴ)
      = (1/4 : ℂ) • (f_to_vec 6 (gF a b c d) * (f_to_vec 6 (gF a b c d))ᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  rw [hsm, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_assoc (proj 4 6 true) (proj 5 6 true),
    ← Matrix.mul_assoc (proj 5 6 true), proj_true_on_f_to_vec 6 5 (by norm_num), gF5]
  cases d with
  | false => simp
  | true =>
    simp only [if_pos]
    rw [← Matrix.mul_assoc, proj_true_on_f_to_vec 6 4 (by norm_num), gF4]
    cases c with
    | false => simp
    | true =>
      simp only [if_pos]
      have ht : Matrix.trace (f_to_vec 6 (gF a b true true)
          * (f_to_vec 6 (gF a b true true))ᴴ) = 1 :=
        FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf 6 (gF a b true true)
      rw [ht]
      norm_num

-- ★ `hk0` — the `k = 0` record-band marginal is exactly `1/4`.  This is hypothesis `hk0` of
-- `grover_N_of_k0_and_k1` (§15), character-identical to its binder, discharged.  It is also the
-- refutation of `groverNfalse_S_shifted` at this parameter point: `1/4 ≠ 1 = groverProb 2 1`.
-- It does NOT touch `hk1`, which needs the oracle, the diffusion and the `mcz` phase kick.
theorem gN_k0_reads : ∀ C : BaseCom 6, groverLower 6 2 0 3 2 2 = some C →
    readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = (1/4 : ℂ) := by
  intro C hC
  have hCeq : C = Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1)))
      (Com.useq Com.cskip (Com.useq (Com.useq Com.cskip (gCell 0 4)) (gCell 1 5))) :=
    Option.some.inj (hC.symm.trans gN_lower')
  subst hCeq
  have hrec : recProj 6 4 2 3 = proj 4 6 true * proj 5 6 true := by
    show (1 : Square 6) * proj 4 6 true * proj 5 6 true = _
    rw [Matrix.one_mul]
  show Matrix.trace (recProj 6 4 2 3 * _) = _
  rw [hrec, gN_k0_state]
  simp only [Matrix.mul_add, Matrix.trace_add, gTrTerm]
  norm_num

-- ★ `grover_N` now has exactly ONE open obligation, not two: the `k = 1` marginal alone.
-- Elaborated with the NAMED theorem `gN_k0_reads` (the draft's caveat about a hypothesis stand-in
-- is refuted); `#verify_clean` accepts it.
theorem grover_N_of_k1
    (hk1 : ∀ C : BaseCom 6, groverLower 6 2 1 3 2 2 = some C →
      readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = 1) :
    grover_N :=
  grover_N_of_k0_and_k1 gN_k0_reads hk1

#verify_clean FormalRV.QParamSpec.Grover.gN_k0_reads
#verify_clean FormalRV.QParamSpec.Grover.grover_N_of_k1


/-! ## §17. ★★★★★ `hk1` — THE `k = 1` MARGINAL IS EXACTLY `1`.  `gN_k1_reads` IS DISCHARGED.

★ AT `n = 2`, `s = 3`, `k = 1` GROVER IS EXACT.  The state reaching the record band is `−|11⟩` on
wires `0,1` — a global sign, which `v * vᴴ` cancels — so the record band writes `|11⟩` onto wires
`4,5` and `readsProb 6 4 2 3` is `1` on the nose.

WHAT IS PROVED, AND ON WHICH RAIL.  Nothing here evaluates a circuit by a second route:
`gN_k1_lower` pins the `k = 1` lowering by `rfl` (exactly as §15's `gN_lower` does for `k = 0`),
and every step below is `c_eval` on that `BaseCom`, through §15's `gN_embedU_pure` /
`gN_recCell_pure` and the SHIPPED `f_to_vec_*` basis-action lemmas of `Core/PadAction`.

⚠ THE CIRCUIT IS READ OFF THE LOWERING, NOT ASSUMED.  `gN_k1_lower`'s `rfl` is what says the
`s = 3` X-mask is EMPTY (both bits of `3` are set), that `mcz` at `n = 2` is the bare
`CZ 0 1` branch — i.e. `BaseUCom.controlled_Rz 0 1 (−π/2⁰)`, §16's `lower_ctrl_Rz_eq` arm, with no
AND chain and no ancilla — and that the `k`-loop makes exactly one trip.

⚠ `−π/2⁰ = −π` gives `exp(iλ) = −1`, so the emitted five-gate ABC term is EXACTLY `diag(1,1,1,−1)`
with NO leftover global phase (`gk1_CZ_gen`).  That is a fact about the repo's `Rz θ = diag(1,e^{iθ})`
convention, and it is compiled here rather than asserted.
-/

/-! #### §17.1 The two-qubit basis labels, as functions `Nat → Bool` -/

/-- Basis label: wire `0 ↦ b0`, wire `1 ↦ b1`, every other wire `|0⟩`. -/
def gk1_gb (b0 b1 : Bool) : Nat → Bool :=
  fun i => if i = 0 then b0 else if i = 1 then b1 else false

theorem gk1_gb0 (b0 b1 : Bool) : gk1_gb b0 b1 0 = b0 := rfl

theorem gk1_gb1 (b0 b1 : Bool) : gk1_gb b0 b1 1 = b1 := rfl

theorem gk1_upd0 (b0 b1 x : Bool) : update (gk1_gb b0 b1) 0 x = gk1_gb x b1 := by
  funext i; by_cases h : i = 0 <;> simp [update, gk1_gb, h]

theorem gk1_upd1 (b0 b1 x : Bool) : update (gk1_gb b0 b1) 1 x = gk1_gb b0 x := by
  funext i; by_cases h : i = 1 <;> simp [update, gk1_gb, h]

theorem gk1_gb_ff : (fun _ => false) = gk1_gb false false := by
  funext i; simp [gk1_gb]

/-- After the FIRST record cell: wire `0` reset, wire `1` still set, record wire `4` written. -/
def gk1_g1 : Nat → Bool := fun i => if i = 1 then true else if i = 4 then true else false

/-- After the SECOND record cell: the input band is clean and the record band reads `s = 3`. -/
def gk1_g2 : Nat → Bool := fun i => if i = 4 then true else if i = 5 then true else false

/-! #### §17.2 The Hadamard leaf, with the sign branch already resolved

`f_to_vec_H_uc_eval` carries an `if f n then -1 else 1`; these two split it once so that the
four-term calculus below never has to. -/

theorem gk1_H_false (dim n : Nat) (h : n < dim) (f : Nat → Bool) (hf : f n = false) :
    uc_eval (BaseUCom.H n : BaseUCom dim) * f_to_vec dim f
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f n false)
        + (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f n true) := by
  rw [f_to_vec_H_uc_eval dim n h f, hf]; norm_num

theorem gk1_H_true (dim n : Nat) (h : n < dim) (f : Nat → Bool) (hf : f n = true) :
    uc_eval (BaseUCom.H n : BaseUCom dim) * f_to_vec dim f
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f n false)
        + (-(Real.sqrt 2 / 2 : ℂ)) • f_to_vec dim (update f n true) := by
  rw [f_to_vec_H_uc_eval dim n h f, hf]; norm_num

/-! #### §17.3 ★★★★ A FOUR-COEFFICIENT CALCULUS ON THE TWO-QUBIT SUBSPACE OF `Fin (2^6)`

The whole `n = 2` computation lives in the span of four `f_to_vec 6` labels inside a
64-dimensional space.  `gk1_st a b c d` is that span, written as an explicit combination — never as
a tensor factorisation, which the repo's `pad_u` layer does not offer. -/

/-- `a|00⟩ + b|01⟩ + c|10⟩ + d|11⟩` on wires `0,1`, all other wires `|0⟩`. -/
noncomputable def gk1_st (a b c d : ℂ) : Matrix (Fin (2 ^ 6)) (Fin 1) ℂ :=
  a • f_to_vec 6 (gk1_gb false false) + b • f_to_vec 6 (gk1_gb false true)
    + c • f_to_vec 6 (gk1_gb true false) + d • f_to_vec 6 (gk1_gb true true)

theorem gk1_st_congr {a b c d a' b' c' d' : ℂ}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    gk1_st a b c d = gk1_st a' b' c' d' := by rw [ha, hb, hc, hd]

theorem gk1_stH0 (a b c d : ℂ) :
    uc_eval (BaseUCom.H 0 : BaseUCom 6) * gk1_st a b c d
      = gk1_st ((Real.sqrt 2 / 2 : ℂ) * (a + c)) ((Real.sqrt 2 / 2 : ℂ) * (b + d))
          ((Real.sqrt 2 / 2 : ℂ) * (a - c)) ((Real.sqrt 2 / 2 : ℂ) * (b - d)) := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul,
    gk1_H_false 6 0 (by norm_num) (gk1_gb false false) rfl,
    gk1_H_false 6 0 (by norm_num) (gk1_gb false true) rfl,
    gk1_H_true 6 0 (by norm_num) (gk1_gb true false) rfl,
    gk1_H_true 6 0 (by norm_num) (gk1_gb true true) rfl, gk1_upd0]
  module

theorem gk1_stH1 (a b c d : ℂ) :
    uc_eval (BaseUCom.H 1 : BaseUCom 6) * gk1_st a b c d
      = gk1_st ((Real.sqrt 2 / 2 : ℂ) * (a + b)) ((Real.sqrt 2 / 2 : ℂ) * (a - b))
          ((Real.sqrt 2 / 2 : ℂ) * (c + d)) ((Real.sqrt 2 / 2 : ℂ) * (c - d)) := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul,
    gk1_H_false 6 1 (by norm_num) (gk1_gb false false) rfl,
    gk1_H_true 6 1 (by norm_num) (gk1_gb false true) rfl,
    gk1_H_false 6 1 (by norm_num) (gk1_gb true false) rfl,
    gk1_H_true 6 1 (by norm_num) (gk1_gb true true) rfl, gk1_upd1]
  module

theorem gk1_stX0 (a b c d : ℂ) :
    uc_eval (BaseUCom.X 0 : BaseUCom 6) * gk1_st a b c d = gk1_st c d a b := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_X_uc_eval 6 0 (by norm_num), gk1_gb0, Bool.not_false, Bool.not_true, gk1_upd0]
  module

theorem gk1_stX1 (a b c d : ℂ) :
    uc_eval (BaseUCom.X 1 : BaseUCom 6) * gk1_st a b c d = gk1_st b a d c := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_X_uc_eval 6 1 (by norm_num), gk1_gb1, Bool.not_false, Bool.not_true, gk1_upd1]
  module

/-- ★★ **THE LOWERED `CZ` IS EXACTLY `diag(1,1,1,−1)`.**  The lowering emits
`BaseUCom.controlled_Rz 0 1 (−(π/2⁰))` (§16's `lower_ctrl_Rz_eq` arm); the repo's convention
`Rz θ = diag(1, e^{iθ})` makes the five-gate ABC term a genuine controlled phase `e^{iλ}` with NO
residual global phase, and at `λ = −π` that phase is `−1`. -/
theorem gk1_CZ_gen (f : Nat → Bool) :
    uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom 6)
        * f_to_vec 6 f
      = (if f 0 = true ∧ f 1 = true then (-1 : ℂ) else 1) • f_to_vec 6 f := by
  have key : uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom 6)
        * f_to_vec 6 f
      = (if f 0 = true ∧ f 1 = true then
            Complex.exp (((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I) else 1)
          • f_to_vec 6 f :=
    FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct 6 0 1 (by norm_num) (by norm_num)
      (by norm_num) (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) f
  rw [key]
  congr 2
  have h : ((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I
      = -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem gk1_stCZ (a b c d : ℂ) :
    uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom 6)
        * gk1_st a b c d
      = gk1_st a b c (-d) := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul, gk1_CZ_gen]
  norm_num [gk1_gb]

/-! #### §17.4 The twelve gates, one `gk1_st` step each

⚠ Read against `gN_k1_lower`: `H0 H1` (opening band), `CZ` (the oracle — its two X-masks are EMPTY
at `s = 3`), then the diffusion `H0 H1 X0 X1 CZ X0 X1 H0 H1`.  Twelve unitaries, no ancilla, no
Toffoli — which is exactly what `n = 2` compiles to. -/

theorem gk1_sqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  norm_cast
  exact Real.mul_self_sqrt (by norm_num)

theorem gk1_v1 : uc_eval (BaseUCom.H 0 : BaseUCom 6) * gk1_st 1 0 0 0
    = gk1_st (Real.sqrt 2 / 2 : ℂ) 0 (Real.sqrt 2 / 2 : ℂ) 0 := by
  rw [gk1_stH0]; exact gk1_st_congr (by ring) (by ring) (by ring) (by ring)

theorem gk1_v2 : uc_eval (BaseUCom.H 1 : BaseUCom 6)
      * gk1_st (Real.sqrt 2 / 2 : ℂ) 0 (Real.sqrt 2 / 2 : ℂ) 0
    = gk1_st (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  rw [gk1_stH1]
  exact gk1_st_congr (by linear_combination (1 / 4 : ℂ) * gk1_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * gk1_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * gk1_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * gk1_sqrt2)

theorem gk1_v3 : uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
      : BaseUCom 6) * gk1_st (1 / 2) (1 / 2) (1 / 2) (1 / 2)
    = gk1_st (1 / 2) (1 / 2) (1 / 2) (-(1 / 2)) := by
  rw [gk1_stCZ]

theorem gk1_v4 : uc_eval (BaseUCom.H 0 : BaseUCom 6)
      * gk1_st (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))
    = gk1_st (Real.sqrt 2 / 2 : ℂ) 0 0 (Real.sqrt 2 / 2 : ℂ) := by
  rw [gk1_stH0]; exact gk1_st_congr (by ring) (by ring) (by ring) (by ring)

theorem gk1_v5 : uc_eval (BaseUCom.H 1 : BaseUCom 6)
      * gk1_st (Real.sqrt 2 / 2 : ℂ) 0 0 (Real.sqrt 2 / 2 : ℂ)
    = gk1_st (1 / 2) (1 / 2) (1 / 2) (-(1 / 2)) := by
  rw [gk1_stH1]
  exact gk1_st_congr (by linear_combination (1 / 4 : ℂ) * gk1_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * gk1_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * gk1_sqrt2)
    (by linear_combination (-1 / 4 : ℂ) * gk1_sqrt2)

theorem gk1_v6 : uc_eval (BaseUCom.X 0 : BaseUCom 6)
      * gk1_st (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))
    = gk1_st (1 / 2) (-(1 / 2)) (1 / 2) (1 / 2) := by
  rw [gk1_stX0]

theorem gk1_v7 : uc_eval (BaseUCom.X 1 : BaseUCom 6)
      * gk1_st (1 / 2) (-(1 / 2)) (1 / 2) (1 / 2)
    = gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (1 / 2) := by
  rw [gk1_stX1]

theorem gk1_v8 : uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
      : BaseUCom 6) * gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (1 / 2)
    = gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (-(1 / 2)) := by
  rw [gk1_stCZ]

theorem gk1_v9 : uc_eval (BaseUCom.X 0 : BaseUCom 6)
      * gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (-(1 / 2))
    = gk1_st (1 / 2) (-(1 / 2)) (-(1 / 2)) (1 / 2) := by
  rw [gk1_stX0]

theorem gk1_v10 : uc_eval (BaseUCom.X 1 : BaseUCom 6)
      * gk1_st (1 / 2) (-(1 / 2)) (-(1 / 2)) (1 / 2)
    = gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (-(1 / 2)) := by
  rw [gk1_stX1]

theorem gk1_v11 : uc_eval (BaseUCom.H 0 : BaseUCom 6)
      * gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (-(1 / 2))
    = gk1_st 0 0 (-(Real.sqrt 2 / 2 : ℂ)) (Real.sqrt 2 / 2 : ℂ) := by
  rw [gk1_stH0]; exact gk1_st_congr (by ring) (by ring) (by ring) (by ring)

theorem gk1_v12 : uc_eval (BaseUCom.H 1 : BaseUCom 6)
      * gk1_st 0 0 (-(Real.sqrt 2 / 2 : ℂ)) (Real.sqrt 2 / 2 : ℂ)
    = gk1_st 0 0 0 (-1) := by
  rw [gk1_stH1]
  exact gk1_st_congr (by ring) (by ring) (by ring)
    (by linear_combination (-1 / 2 : ℂ) * gk1_sqrt2)

/-! #### §17.5 The endpoints: `|0…0⟩` in, and the global `−1` that `v * vᴴ` cancels -/

theorem gk1_init : pureOf 6 (fun _ => false) = gk1_st 1 0 0 0 * (gk1_st (1 : ℂ) 0 0 0)ᴴ := by
  have h : gk1_st (1 : ℂ) 0 0 0 = f_to_vec 6 (gk1_gb false false) := by simp [gk1_st]
  rw [h, gk1_gb_ff]
  rfl

/-- ★ **THE GLOBAL SIGN IS HARMLESS — COMPILED, NOT ASSERTED.**  The diffusion is
`−(2|ψ⟩⟨ψ| − I)`, so the state reaching the record band is `−|11⟩`; `v * vᴴ` is blind to it. -/
theorem gk1_final : gk1_st (0 : ℂ) 0 0 (-1) * (gk1_st (0 : ℂ) 0 0 (-1))ᴴ
    = f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ := by
  have h : gk1_st (0 : ℂ) 0 0 (-1) = (-1 : ℂ) • f_to_vec 6 (gk1_gb true true) := by
    simp [gk1_st]
  rw [h, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul]
  norm_num

/-! #### §17.6 ★★★★★ THE `k = 1` LOWERING, EXPLICITLY — the counterpart of §15's `gN_lower`

⚠ Every claim in §17 is about THIS term and nothing else.  `rfl` is what pins it. -/

theorem gk1_useq (c₁ c₂ : BaseCom 6) (ρ : DensityMat 6) :
    c_eval (Com.useq c₁ c₂) ρ = c_eval c₂ (c_eval c₁ ρ) := rfl

theorem gk1_cskip (ρ : DensityMat 6) : c_eval (Com.cskip : BaseCom 6) ρ = ρ := rfl

/-- The opening / diffusion Hadamard band at `n = 2` — `cskip`-seeded, as every lowered
`forRange` is. -/
noncomputable def gN_k1_hband : BaseCom 6 :=
  Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1))

/-- The diffusion X band. -/
noncomputable def gN_k1_xband : BaseCom 6 :=
  Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.X 0))) (Com.embedU (BaseUCom.X 1))

/-- ⚠ **THE ORACLE'S X-MASK AT `s = 3` IS EMPTY.**  Both bits of `3` are set, so
`ite (testBit 3 i) skip (X i)` takes the `skip` branch at `i = 0` and `i = 1`: three `cskip`s, no
`X`.  This is the mask, and it is the identity channel. -/
def gN_k1_mask : BaseCom 6 := Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip

/-- ⚠ **`mcz` AT `n = 2` IS THE BARE `CZ 0 1`** — the `else` branch of its compile-time
`ite (nonzero (n−2))`.  No AND chain, no ancilla, no `.inv`.  `Circ.CZ 0 1 = .ctrl 0 (.Rz 1 0)`
lowers through the DEDICATED controlled-phase arm (§16's `lower_ctrl_Rz_eq`). -/
noncomputable def gN_k1_cz : BaseCom 6 :=
  Com.embedU (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))

noncomputable def gN_k1_oracle : BaseCom 6 :=
  Com.useq gN_k1_mask (Com.useq gN_k1_cz gN_k1_mask)

noncomputable def gN_k1_diff : BaseCom 6 :=
  Com.useq gN_k1_hband
    (Com.useq gN_k1_xband (Com.useq gN_k1_cz (Com.useq gN_k1_xband gN_k1_hband)))

/-- The `k`-loop at `k = 1`: the `cskip` fold seed and EXACTLY ONE trip. -/
noncomputable def gN_k1_kloop : BaseCom 6 :=
  Com.useq Com.cskip (Com.useq gN_k1_oracle gN_k1_diff)

/-- One `Circ.mzInto q r` cell, lowered — the shape §15's `gN_recCell_pure` is stated at.
    ⚠ It was `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip`, the `Circ.mzRecord` shape. -/
noncomputable def gN_k1_reccell (q r : Nat) : BaseCom 6 :=
  Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
    (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip)

noncomputable def gN_k1_recband : BaseCom 6 :=
  Com.useq (Com.useq Com.cskip (gN_k1_reccell 0 4)) (gN_k1_reccell 1 5)

/-- ★★ **THE `k = 1` LOWERING.**  Counterpart of §15's `gN_lower`; `rfl`, so the decomposition
above is the lowering and not a description of it. -/
theorem gN_k1_lower : groverLower 6 2 1 3 2 2
    = some (Com.useq gN_k1_hband (Com.useq gN_k1_kloop gN_k1_recband)) := by rfl

/-! #### §17.7 The unitary prefix, the record band, and the read-off -/

/-- ★★★★ **THE STATE REACHING THE RECORD BAND IS `|11⟩`** (up to the global sign `gk1_final`
cancels).  Grover at `n = 2`, `k = 1` is EXACT — this is that sentence as a theorem on the
program's own lowering. -/
theorem gN_k1_prefix :
    c_eval gN_k1_kloop (c_eval gN_k1_hband (pureOf 6 (fun _ => false)))
      = f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ := by
  rw [gk1_init]
  simp only [gN_k1_kloop, gN_k1_hband, gN_k1_xband, gN_k1_oracle, gN_k1_diff, gN_k1_mask,
    gN_k1_cz, gk1_useq, gk1_cskip, gN_embedU_pure,
    gk1_v1, gk1_v2, gk1_v3, gk1_v4, gk1_v5, gk1_v6, gk1_v7, gk1_v8, gk1_v9, gk1_v10,
    gk1_v11, gk1_v12]
  exact gk1_final

theorem gN_k1_cell0 :
    c_eval (gN_k1_reccell 0 4)
        (f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ)
      = f_to_vec 6 gk1_g1 * (f_to_vec 6 gk1_g1)ᴴ := by
  simp only [gN_k1_reccell]
  -- ★ the record slot `4` is clear on this state, which is `gN_recCell_pure`'s new hypothesis.
  rw [gN_recCell_pure 0 4 (by norm_num) (by norm_num) (f_to_vec 6 (gk1_gb true true))
        (f_to_vec_proj_neq 6 4 (by norm_num) true (gk1_gb true true) (by simp [gk1_gb])),
    f_to_vec_proj_eq 6 0 (by norm_num) true (gk1_gb true true) rfl,
    f_to_vec_proj_neq 6 0 (by norm_num) false (gk1_gb true true) (by simp [gk1_gb]),
    f_to_vec_X_uc_eval 6 4 (by norm_num),
    f_to_vec_X_uc_eval 6 0 (by norm_num)]
  have hu : update (update (gk1_gb true true) 4 (!((gk1_gb true true) 4))) 0
      (!((update (gk1_gb true true) 4 (!((gk1_gb true true) 4))) 0)) = gk1_g1 := by
    funext i
    by_cases h0 : i = 0
    · subst h0; simp [update, gk1_gb, gk1_g1]
    · by_cases h4 : i = 4
      · subst h4; simp [update, gk1_gb, gk1_g1]
      · simp [update, gk1_gb, gk1_g1, h0, h4]
  rw [hu]
  simp

theorem gN_k1_cell1 :
    c_eval (gN_k1_reccell 1 5) (f_to_vec 6 gk1_g1 * (f_to_vec 6 gk1_g1)ᴴ)
      = f_to_vec 6 gk1_g2 * (f_to_vec 6 gk1_g2)ᴴ := by
  simp only [gN_k1_reccell]
  rw [gN_recCell_pure 1 5 (by norm_num) (by norm_num) (f_to_vec 6 gk1_g1)
        (f_to_vec_proj_neq 6 5 (by norm_num) true gk1_g1 (by simp [gk1_g1])),
    f_to_vec_proj_eq 6 1 (by norm_num) true gk1_g1 rfl,
    f_to_vec_proj_neq 6 1 (by norm_num) false gk1_g1 (by simp [gk1_g1]),
    f_to_vec_X_uc_eval 6 5 (by norm_num),
    f_to_vec_X_uc_eval 6 1 (by norm_num)]
  have hu : update (update gk1_g1 5 (!(gk1_g1 5))) 1
      (!((update gk1_g1 5 (!(gk1_g1 5))) 1)) = gk1_g2 := by
    funext i
    by_cases h1 : i = 1
    · subst h1; simp [update, gk1_g1, gk1_g2]
    · by_cases h5 : i = 5
      · subst h5; simp [update, gk1_g1, gk1_g2]
      · simp [update, gk1_g1, gk1_g2, h1, h5]
  rw [hu]
  simp

theorem gN_k1_recband_pure :
    c_eval gN_k1_recband (f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ)
      = f_to_vec 6 gk1_g2 * (f_to_vec 6 gk1_g2)ᴴ := by
  show c_eval (gN_k1_reccell 1 5)
      (c_eval (gN_k1_reccell 0 4)
        (c_eval Com.cskip
          (f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ))) = _
  rw [gk1_cskip, gN_k1_cell0, gN_k1_cell1]

theorem gN_k1_read : readsProb 6 4 2 3 (f_to_vec 6 gk1_g2 * (f_to_vec 6 gk1_g2)ᴴ) = 1 := by
  have hrec : recProj 6 4 2 3 = proj 4 6 true * proj 5 6 true := by
    show (1 : Square 6) * proj 4 6 true * proj 5 6 true = _
    rw [Matrix.one_mul]
  show Matrix.trace (recProj 6 4 2 3 * (f_to_vec 6 gk1_g2 * (f_to_vec 6 gk1_g2)ᴴ)) = 1
  rw [hrec, Matrix.mul_assoc, ← Matrix.mul_assoc (proj 5 6 true),
    f_to_vec_proj_eq 6 5 (by norm_num) true gk1_g2 rfl,
    ← Matrix.mul_assoc (proj 4 6 true),
    f_to_vec_proj_eq 6 4 (by norm_num) true gk1_g2 rfl]
  exact FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf 6 gk1_g2

/-! #### §17.8 ★★★★★ `hk1` — DISCHARGED

This is EXACTLY hypothesis `hk1` of §15's `grover_N_of_k0_and_k1`.  One of the two obligations that
section left open is now closed; `hk0` (the `k = 0` marginal is `1/4`) remains. -/

theorem gN_k1_reads : ∀ C : BaseCom 6, groverLower 6 2 1 3 2 2 = some C →
    readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = 1 := by
  intro C hC
  have hCT : C = Com.useq gN_k1_hband (Com.useq gN_k1_kloop gN_k1_recband) :=
    Option.some.inj (hC.symm.trans gN_k1_lower)
  subst hCT
  show readsProb 6 4 2 3
      (c_eval gN_k1_recband
        (c_eval gN_k1_kloop (c_eval gN_k1_hband (pureOf 6 (fun _ => false))))) = 1
  rw [gN_k1_prefix, gN_k1_recband_pure]
  exact gN_k1_read

/-- ⚠ **WHAT IS LEFT.**  §15's `grover_N_of_k0_and_k1` took TWO hypotheses; one is now a theorem.
`grover_N` is reduced to `hk0` alone — the `k = 0` marginal, which `gN_lower` already exhibits as an
explicit `BaseCom`.  Stated so that the remaining obligation is a TYPE, not a sentence in a
docstring. -/
theorem gN_k1_grover_N_now_needs_only_k0
    (hk0 : ∀ C : BaseCom 6, groverLower 6 2 0 3 2 2 = some C →
      readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = (1/4 : ℂ)) :
    grover_N :=
  grover_N_of_k0_and_k1 hk0 gN_k1_reads

#verify_clean FormalRV.QParamSpec.Grover.gk1_gb0
#verify_clean FormalRV.QParamSpec.Grover.gk1_gb1
#verify_clean FormalRV.QParamSpec.Grover.gk1_upd0
#verify_clean FormalRV.QParamSpec.Grover.gk1_upd1
#verify_clean FormalRV.QParamSpec.Grover.gk1_gb_ff
#verify_clean FormalRV.QParamSpec.Grover.gk1_H_false
#verify_clean FormalRV.QParamSpec.Grover.gk1_H_true
#verify_clean FormalRV.QParamSpec.Grover.gk1_st_congr
#verify_clean FormalRV.QParamSpec.Grover.gk1_stH0
#verify_clean FormalRV.QParamSpec.Grover.gk1_stH1
#verify_clean FormalRV.QParamSpec.Grover.gk1_stX0
#verify_clean FormalRV.QParamSpec.Grover.gk1_stX1
#verify_clean FormalRV.QParamSpec.Grover.gk1_CZ_gen
#verify_clean FormalRV.QParamSpec.Grover.gk1_stCZ
#verify_clean FormalRV.QParamSpec.Grover.gk1_sqrt2
#verify_clean FormalRV.QParamSpec.Grover.gk1_v1
#verify_clean FormalRV.QParamSpec.Grover.gk1_v2
#verify_clean FormalRV.QParamSpec.Grover.gk1_v3
#verify_clean FormalRV.QParamSpec.Grover.gk1_v4
#verify_clean FormalRV.QParamSpec.Grover.gk1_v5
#verify_clean FormalRV.QParamSpec.Grover.gk1_v6
#verify_clean FormalRV.QParamSpec.Grover.gk1_v7
#verify_clean FormalRV.QParamSpec.Grover.gk1_v8
#verify_clean FormalRV.QParamSpec.Grover.gk1_v9
#verify_clean FormalRV.QParamSpec.Grover.gk1_v10
#verify_clean FormalRV.QParamSpec.Grover.gk1_v11
#verify_clean FormalRV.QParamSpec.Grover.gk1_v12
#verify_clean FormalRV.QParamSpec.Grover.gk1_init
#verify_clean FormalRV.QParamSpec.Grover.gk1_final
#verify_clean FormalRV.QParamSpec.Grover.gk1_useq
#verify_clean FormalRV.QParamSpec.Grover.gk1_cskip
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_lower
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_prefix
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_cell0
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_cell1
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_recband_pure
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_read
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_reads
#verify_clean FormalRV.QParamSpec.Grover.gN_k1_grover_N_now_needs_only_k0

/-
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  ASSEMBLY NOTE FOR THE LEAD

  PLACEMENT: paste this block into `FormalRV/QParamSpec/Grover.lean` immediately before
  `end FormalRV.QParamSpec.Grover` (currently line 2519).  It must sit AFTER `open Matrix` (line 1429,
  `ᴴ` is scoped notation) and AFTER §15 (`gN_embedU_pure`, `gN_recCell_pure`,
  `grover_N_of_k0_and_k1`).  NO new imports: everything used is already in the closure —
  `f_to_vec_H_uc_eval` / `f_to_vec_X_uc_eval` / `f_to_vec_CNOT_proved` / `f_to_vec_proj_eq` /
  `f_to_vec_proj_neq` (Core/PadAction + Core/GateDecompositions),
  `FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct` (QPE/ControlledGates), and
  `CircBornRail.trace_pureOf`.

  VERIFIED by `lean_multi_attempt` at `FormalRV/QParamSpec/Grover.lean:2518` — the whole block in ONE
  snippet, zero `diagnostics` of severity error, and all 38 `#verify_clean` reporting
  `✓ verifier ACCEPTS … (axioms: [propext, Quot.sound, Classical.choice])`.  No `sorry`, no
  `decide`, no `native_decide`.  `gN_k1_lower` is `rfl` on `groverLower`, so no second evaluator is
  introduced.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
-/


/-- ★★★★★ **`grover_N` — DISCHARGED**, by feeding both marginals to §15's reduction. -/
theorem grover_N_holds : grover_N := grover_N_of_k0_and_k1 gN_k0_reads gN_k1_reads

#verify_clean FormalRV.QParamSpec.Grover.grover_N_holds




/-! ## §19. ★★★★★ THE LAYERING WALK AND THE COST WALK ARE ONE WALK

`Layering.lean`'s own header claims that `opSupports` "mirrors `GateLang.Circ.costN?` case for case,
and returns `none` in exactly the same places", and that "`layerWidths_sum_eq_toffCount` (checked
per program, not assumed) says the total width equals the Toffoli count".  **Checked per program**
is a `#guard` (`Layering.lean:304`), on three hand-built test circuits, at `env = []`.  §17 turns the
first half of that claim into a THEOREM at every `Circ`, every environment, every control depth.

★ Why this is the lemma the depth line needs, and not a detour: `toffoliDepth` and `maxLayerWidth`
are read off `supportsOf`, which is `(opSupports …).getD []` — a `getD` that reports depth `0` for a
program the walk REFUSED.  So before any depth number means anything, the walk has to succeed; and
the cheapest proof that it succeeds is that the COST walk succeeds, which
`grover_R_count_holds` (§13.7) already gives at every parameter point.  ⇒ the non-vacuity clause
`groverRdepth` is missing costs NOTHING once §17 exists.
-/

/-- The `Cost` monoid on the Toffoli field. -/
theorem costToff_add (x y : Cost) : (x + y).toff = x.toff + y.toff := rfl

/-- `rzCost` never charges a Toffoli — at any index.  (`Z`, `S`, `T`, synthesis.) -/
theorem rzCost_toff_zero (m : Nat) : (rzCost m).toff = 0 := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | (_ + 3) => rfl

/-- Neither does a SINGLY-CONTROLLED `Rz` — `CZ` is three Cliffords and `CRz` is two rotations plus
    two `CX`s.  This is the arm that makes `mcz`'s phase kick Toffoli-free on BOTH walks. -/
theorem crzCost_toff_zero (m : Nat) : (crzCost m).toff = 0 := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | (_ + 2) => rfl

/-- The `seq` step of §17's induction, isolated so the `forRange` fold can reuse it verbatim. -/
theorem opSupports_countP_seq (oa ob : Option (List (Bool × List Nat))) (ca cb : Option Cost)
    (h1 : oa.map (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
            = ca.map (fun (x : Cost) => x.toff))
    (h2 : ob.map (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
            = cb.map (fun (x : Cost) => x.toff)) :
    (match oa, ob with | some x, some y => some (x ++ y) | _, _ => none).map
        (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
      = (match ca, cb with | some x, some y => some (x + y) | _, _ => none).map
          (fun (x : Cost) => x.toff) := by
  revert h1 h2
  rcases oa with _ | x <;> rcases ob with _ | y <;> rcases ca with _ | cx <;>
    rcases cb with _ | cy <;> intro h1 h2 <;> simp_all [List.countP_append] <;> rfl

/-- ★ THE LOOP STEP, at an ARBITRARY starting accumulator — which is what makes the induction go
    through, and what lets ONE lemma serve `forRange`, `forRangeH` and `forRangeDown`.

    ⚠ Note the invariant is an EQUATION between the two `Option.map`s, not two `isSome`s: `none` on
    one side and `some 0` on the other is exactly the shape a weaker invariant would admit, and it
    is the shape in which a refused walk masquerades as a zero count. -/
theorem opSupports_countP_fold :
    ∀ (l : List Nat) (F : Nat → Option (List (Bool × List Nat))) (G : Nat → Option Cost),
      (∀ k, (F k).map (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
            = (G k).map (fun (x : Cost) => x.toff)) →
      ∀ (accS : Option (List (Bool × List Nat))) (accC : Option Cost),
        accS.map (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
            = accC.map (fun (x : Cost) => x.toff) →
        (l.foldl (fun acc k => match acc, F k with
            | some x, some y => some (x ++ y) | _, _ => none) accS).map
              (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
          = (l.foldl (fun acc k => match acc, G k with
              | some x, some y => some (x + y) | _, _ => none) accC).map
                (fun (x : Cost) => x.toff) := by
  intro l
  induction l with
  | nil => intro F G hFG accS accC h; exact h
  | cons k r ih =>
      intro F G hFG accS accC h
      exact ih F G hFG _ _ (opSupports_countP_seq accS (F k) accC (G k) h (hFG k))

/-- ★★★★★ **THE TAGGED-OP COUNT OF THE LAYERING WALK *IS* THE TOFFOLI FIELD OF THE COST WALK.**

    ∀ `Circ`, ∀ `env`, ∀ `aenv`, ∀ embed offset, ∀ accumulated controls, ∀ classical deps.  Nothing
    here is Grover-specific; nothing here is `Exercise`-specific.

    Both sides are `Option`-valued and the statement is an equation between the two `Option.map`s,
    so it says THREE things at once:
      * the two walks refuse on exactly the same circuits (`opSupports_isSome_iff_costN_isSome`);
      * when they succeed, the histogram describes the same gates as the ledger;
      * the control-depth bookkeeping agrees — `opSupports` carries a LIST of controls and
        `costN?` carries their COUNT, and `ctrls.length` is the bridge.

    ⚠ The `Rz` arm is where the two walks could most easily have drifted: `opSupports` tags a
    singly-controlled `Rz` `false` on a `ctrls.length ≤ 1` test, while `costN?` sends it to
    `crzCost`, a five-case function of the ROTATION INDEX.  `crzCost_toff_zero` is what makes them
    agree, and it is a fact about the cost model, not about the extractor.

    ⚠⚠ **2026-08-20 — FIVE ARMS OF THIS PROOF CHANGED AND THE STATEMENT DID NOT.**  The cost model
    was widened to price what `Circ.toBaseCom` actually emits under a quantum control (per-`embedU`
    -leaf `BaseUCom.control`; `GateLang` §9a), so `.X` past 2 controls, `.CX` past 1, `.CCX` past
    0, `.H` past 0 and `.Rz` past 1 all have prices where they used to be `none`.  Those five arms
    used to close by `rfl` on `none = none`; they now close by `Layering.countP_blockSupports`,
    the single lemma saying the tagged-op count of a block census is its `Cost.toff`.

    ★ **THAT THIS THEOREM STILL HOLDS IS THE SAFETY ARGUMENT FOR THE WIDENING.**  Widening
    `costN?` alone would have refuted it at `ctrl w (CCX a b c)` — `none` on the left against
    `some 6` on the right.  Same lockstep the 2026-08-17 `.inv` widening needed. -/
theorem opSupports_countP_eq_costN_toff :
    ∀ (c : Circ) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat),
      (FormalRV.Shor.Program.Layering.opSupports env aenv off ctrls deps c).map
          (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
        = (Circ.costN? ctrls.length env aenv c).map (fun (x : Cost) => x.toff) := by
  intro c
  induction c with
  | skip => intro env aenv off ctrls deps; rfl
  | X qe =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,_|⟨w2,_|⟨w3,t⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | CX ae be =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,_|⟨w2,t⟩⟩
      · rfl
      · rfl
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | CCX ae be ce =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,t⟩
      · rfl
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | H qe =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,_|⟨w2,t⟩⟩
      · rfl
      · rfl
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | Rz qe ke =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,_|⟨w2,t⟩⟩
      · exact congrArg some (rzCost_toff_zero _).symm
      · exact congrArg some (crzCost_toff_zero _).symm
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | measure qe ce => intro env aenv off ctrls deps; rcases ctrls with _|⟨w1,t⟩ <;> rfl
  | cif ce bd ih =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,t⟩
      · exact ih env aenv off [] ((off + ce.eval env aenv) :: deps)
      · rfl
  | prim nm args => intro env aenv off ctrls deps; rfl
  | call nm args pl => intro env aenv off ctrls deps; rfl
  | ctrl qe bd ih =>
      intro env aenv off ctrls deps
      exact ih env aenv off ((off + qe.eval env aenv) :: ctrls) deps
  | embed oe bd ih =>
      intro env aenv off ctrls deps
      exact ih env aenv (off + oe.eval env aenv) ctrls deps
  | ite pe ba bb iha ihb =>
      intro env aenv off ctrls deps
      cases hp : pe.eval env aenv with
      | false =>
          simp only [FormalRV.Shor.Program.Layering.opSupports, Circ.costN?, hp,
            Bool.false_eq_true, if_false]
          exact ihb env aenv off ctrls deps
      | true =>
          simp only [FormalRV.Shor.Program.Layering.opSupports, Circ.costN?, hp, if_true]
          exact iha env aenv off ctrls deps
  | seq ba bb iha ihb =>
      intro env aenv off ctrls deps
      exact opSupports_countP_seq _ _ _ _ (iha env aenv off ctrls deps) (ihb env aenv off ctrls deps)
  | forRange v lo hi bd ih =>
      intro env aenv off ctrls deps
      exact opSupports_countP_fold (List.range (hi.eval env aenv - lo.eval env aenv))
        (fun k => FormalRV.Shor.Program.Layering.opSupports
          ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps bd)
        (fun k => Circ.costN? ctrls.length ((v, lo.eval env aenv + k) :: env) aenv bd)
        (fun k => ih ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps)
        (some []) (some ({} : Cost)) rfl
  | forRangeH v lo hi bd ih =>
      intro env aenv off ctrls deps
      exact opSupports_countP_fold (List.range (hi.eval env aenv - lo.eval env aenv))
        (fun k => FormalRV.Shor.Program.Layering.opSupports
          ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps bd)
        (fun k => Circ.costN? ctrls.length ((v, lo.eval env aenv + k) :: env) aenv bd)
        (fun k => ih ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps)
        (some []) (some ({} : Cost)) rfl
  | forRangeDown v hi bd ih =>
      intro env aenv off ctrls deps
      exact opSupports_countP_fold ((List.range (hi.eval env aenv)).reverse)
        (fun k => FormalRV.Shor.Program.Layering.opSupports ((v, k) :: env) aenv off ctrls deps bd)
        (fun k => Circ.costN? ctrls.length ((v, k) :: env) aenv bd)
        (fun k => ih ((v, k) :: env) aenv off ctrls deps)
        (some []) (some ({} : Cost)) rfl
  -- ⚠ THIS ARM USED TO BE `rfl`, BECAUSE BOTH WALKS RETURNED `none` ON EVERY `.inv`.  Since the
  -- 2026-08-17 widening both RECURSE instead, under the same guard `Circ.revCostOk` — so the arm
  -- is now the induction hypothesis on the guard's true branch and `none = none` on its false one.
  -- That the two walks were widened IN LOCKSTEP is exactly what keeps this theorem true; widening
  -- `costN?` alone would have refuted it at `.inv (.CCX a b d)`.

/-- ★ **THE LAYERING WALK REFUSES EXACTLY WHERE THE COST WALK REFUSES.**  `Layering.lean`'s header
    asserts this in prose ("returns `none` in exactly the same places"); here it is a theorem.

    ⇒ ANY program with a cost has a supports list, and any depth claim about it is a claim about a
    circuit that was actually traversed.  This is the general form of the guard `dj_R_depth` states
    by hand as `∃ sups`. -/
theorem opSupports_isSome_iff_costN_isSome
    (c : Circ) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat) :
    (FormalRV.Shor.Program.Layering.opSupports env aenv off ctrls deps c).isSome
      = (Circ.costN? ctrls.length env aenv c).isSome := by
  have hh := opSupports_countP_eq_costN_toff c env aenv off ctrls deps
  rcases hs : FormalRV.Shor.Program.Layering.opSupports env aenv off ctrls deps c with _ | L <;>
    rcases hcc : Circ.costN? ctrls.length env aenv c with _ | C <;>
    rw [hs, hcc] at hh <;> simp_all

/-! ## §18. ★ THE MISSING NON-VACUITY CLAUSE OF `grover_R_depth`

⚠⚠ **`groverRdepth` (§5, line 352) HAS NO `∃ sups` CLAUSE AND `dj_R_depth` (`DJ.lean:490`) DOES.**
That is not a stylistic difference.  `Layering.supportsOf` is `(opSupports …).getD []`
(`Layering.lean:135`), so on a program the walk refuses BOTH conjuncts of `groverRdepth` are
satisfied for free — `toffoliDepth = 0` and `maxLayerWidth = 0 ≤ 1` — and at `n = 2` the first
conjunct's right-hand side is `4·k·0 = 0` as well, so the whole field is then an identity `0 = 0`
about a circuit nobody analysed.  `grover_R_depth_clause_is_not_decoration` compiles that.

⚠ **AND THE OBVIOUS REPAIR IS ITSELF A TRAP.**  A clause of the shape
`∀ L, opSupports … = some L → Ripple … L` is VACUITY-SHAPED: it is satisfied by a REFUSED walk, and
then `supportsOf = [].getD [] = []`, `toffoliDepth = 0`, and `4·k·(n−2) ≠ 0` for `n ≥ 3, k ≥ 1`, so
the repaired field would be FALSE rather than free.  The clause must be the `∃` witness. -/

/-- ★★★★★ **THE `∃ sups` CLAUSE, DISCHARGED** — ∀ `n`, ∀ `k`, ∀ `s`, ∀ `anc`, ∀ `rec`, at `2 ≤ n`.

    ★ **AND IT COSTS NO NEW ELABORATION INDUCTION.**  §17 says the layering walk succeeds exactly
    where the cost walk does, and `grover_R_count_holds` (§13.7) already proves the cost walk
    succeeds — with a VALUE — at every one of these points.  The resource rail thus discharges the
    depth rail's non-vacuity guard, which is precisely the kind of reuse `SPEC_NORM`'s "`R` is one
    path" is supposed to buy. -/
theorem grover_R_depth_sups (n k s anc rec : Nat) (hn : 2 ≤ n) :
    ∃ sups, FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
      (groverElab n k s anc rec) = some sups := by
  have hk := opSupports_countP_eq_costN_toff (groverElab n k s anc rec)
    (groverEnv n k s anc rec) [] 0 [] []
  have hcst : Circ.costN? ([] : List Nat).length (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) = some (groverCost n k s) :=
    grover_R_count_holds n k s anc rec hn
  rw [hcst] at hk
  cases hS : FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
      (groverElab n k s anc rec) with
  | none => rw [hS] at hk; exact absurd hk (by simp)
  | some L => exact ⟨L, rfl⟩

/-- ★★★★ **THE SUPPORTS LIST CARRIES EXACTLY `4·k·(n−2)` TOFFOLI-TAGGED OPERATIONS**, ∀-parametrically.

    This is the quantity `toffoliDepth` has to spread over layers, and it is now pinned to the SAME
    number `grover_R_count` certifies — so the histogram and the ledger are provably about one
    circuit at every Grover parameter point, not merely on Layering's three `#guard`ed toys. -/
theorem grover_supports_toffCount (n k s anc rec : Nat) (hn : 2 ≤ n) :
    (FormalRV.Shor.Program.Layering.supportsOf (groverEnv n k s anc rec) []
      (groverElab n k s anc rec)).countP (fun (p : Bool × List Nat) => p.1)
      = 4 * k * (n - 2) := by
  have hk := opSupports_countP_eq_costN_toff (groverElab n k s anc rec)
    (groverEnv n k s anc rec) [] 0 [] []
  have hcst : Circ.costN? ([] : List Nat).length (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) = some (groverCost n k s) :=
    grover_R_count_holds n k s anc rec hn
  rw [hcst] at hk
  show (((FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
    (groverElab n k s anc rec)).getD []).countP (fun (p : Bool × List Nat) => p.1)) = _
  cases hS : FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
      (groverElab n k s anc rec) with
  | none => rw [hS] at hk; exact absurd hk (by simp)
  | some L =>
      rw [hS] at hk
      simp only [Option.map_some, Option.getD_some, Option.some_inj] at hk ⊢
      exact hk

/-- ⚠⚠ **THE COMPILED CONTROL THAT MAKES THE MISSING CLAUSE ATTRIBUTABLE.**

    `groverProg` is the SOURCE program — a `.call` tree — so the layering walk refuses it.  Both
    conjuncts of the shipped `groverRdepth` are then satisfied by it at `n = 2` (where
    `4·k·(n−2) = 0`), with no circuit analysed at all.  Same failure mode as
    `DJ.circDepth_is_vacuous_on_an_uninlined_call` (`DJ.lean:785`), reproduced here on Grover so the
    Grover file carries its own evidence.

    ⇒ the `∃ sups` conjunct of `groverRdepthFixed` is load-bearing, and `grover_R_depth_sups` is
    what pays for it. -/
theorem grover_R_depth_clause_is_not_decoration :
    FormalRV.Shor.Program.Layering.opSupports (groverEnv 2 1 3 2 2) [] 0 [] [] groverProg = none
      ∧ FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 2 1 3 2 2) [] groverProg = 0
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 2 1 3 2 2) [] groverProg = 0
      ∧ (4 * 1 * (2 - 2) : Nat) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★ **THE CORRECTED `R_depth` FIELD.**  `groverRdepth` (line 352) plus the clause `dj_R_depth`
    has and it does not.  Conjunct 1 is DISCHARGED (`grover_R_depth_sups`); conjuncts 2 and 3 are
    the residual — see the `-- RESIDUAL` note below. -/
def groverRdepthFixed : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n →
    (∃ sups, FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
        (groverElab n k s anc rec) = some sups)
    ∧ FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) = 4 * k * (n - 2)
    ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

/-- The half of `groverRdepthFixed` that IS discharged, in the field's own shape. -/
theorem groverRdepthFixed_sups_half :
    ∀ n k s anc rec : Nat, 2 ≤ n →
      ∃ sups, FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
        (groverElab n k s anc rec) = some sups :=
  fun n k s anc rec hn => grover_R_depth_sups n k s anc rec hn

#verify_clean FormalRV.QParamSpec.Grover.costToff_add
#verify_clean FormalRV.QParamSpec.Grover.rzCost_toff_zero
#verify_clean FormalRV.QParamSpec.Grover.crzCost_toff_zero
#verify_clean FormalRV.QParamSpec.Grover.opSupports_countP_seq
#verify_clean FormalRV.QParamSpec.Grover.opSupports_countP_fold
#verify_clean FormalRV.QParamSpec.Grover.opSupports_countP_eq_costN_toff
#verify_clean FormalRV.QParamSpec.Grover.opSupports_isSome_iff_costN_isSome
#verify_clean FormalRV.QParamSpec.Grover.grover_R_depth_sups
#verify_clean FormalRV.QParamSpec.Grover.grover_supports_toffCount
#verify_clean FormalRV.QParamSpec.Grover.grover_R_depth_clause_is_not_decoration
#verify_clean FormalRV.QParamSpec.Grover.groverRdepthFixed_sups_half

/-
  -- RESIDUAL ------------------------------------------------------------------------------------

  OPEN, verbatim, after `intro n k s anc rec hn; refine ⟨grover_R_depth_sups n k s anc rec hn, ?_, ?_⟩`:

    ⊢ FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) = 4 * k * (n - 2)

    ⊢ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

  THE TWO SUB-LEMMAS THAT WOULD CLOSE THEM, and why neither is in reach of §17 alone:

  (A) `layerWidths_sum_eq_toffCount` — `Layering.lean:302` states it as a `#guard` on three toy
      circuits.  As a theorem it is:

        ∀ bound sups, ((FormalRV.Shor.Program.Layering.layerWidthsOf bound sups).foldl (· + ·) 0)
          = sups.countP (fun p => p.1)

      Proof shape: induct on `sups` with the invariant `(st.counts.toList).sum = processed.countP`.
      `stepSched` either `Array.modify (t-1) (·+1)` (needs `t ≤ counts.size` and `1 ≤ t`, both true
      because `t = m + 1`) or `Array.push 1`; each raises the sum by exactly 1 on a tagged op and by
      0 otherwise.  The obstruction is Array-level: `(Array.modify a i f).toList` has no convenient
      simp normal form in this toolchain, so the invariant has to be carried on `counts.toList` with
      `List.set` and a `i < length` side condition.  NOT attempted here.

      With (A), `grover_supports_toffCount` gives `∑ w_ℓ = 4·k·(n−2)` immediately.

  (B) `maxLayerWidth ≤ 1` — the genuine parallelism content.  Given (A) and `maxLayerWidth ≤ 1` and
      "every emitted layer width is ≥ 1" (true by construction: `counts` entries are born as `1` and
      only ever incremented), `toffoliDepth = ∑ w_ℓ = 4·k·(n−2)` follows arithmetically.  ⇒ **THE
      DEPTH CONJUNCT REDUCES TO THE WIDTH CONJUNCT**, which is the right decomposition: the number
      `4·k·(n−2)` is already a theorem (§13.7 + §17), and the only remaining content is that no two
      Toffolis ever share a layer.

      For (B) itself the ripple argument is: consecutive Toffoli-tagged ops in Grover's supports
      list always share a wire —
        · inside the AND chain, `CCX(j+1, anc+j-1, anc+j)` shares `anc+j-1` with its predecessor;
        · the `Circ.reverse`d uncompute's first `CCX` shares the last chain ancilla with the
          forward chain's last `CCX`;
        · the oracle's `mcz` uncompute ends on `CCX(0,1,anc)` and the diffusion's `mcz` begins on
          `CCX(0,1,anc)`, so the two `mcz`s in one iteration serialise;
        · consecutive `k`-loop trips serialise for the same reason.
      Formalising it needs an EXPLICIT symbolic `opSupports` of `groverElab` at abstract `n`,`k`
      (the analogue of `DJ.djPeval_opSupports`, but through two nested loops and a `Circ.reverse`),
      plus a multi-wire serialisation lemma for `stepSched`.
      ⚠ `FormalRV.QParam.ExG.layerWidthsOf_serial` (`ExG_NestedShape.lean:1077`) does NOT apply: it
      requires ONE wire in EVERY op and Grover's ops carry three or four.  (Importing
      `FormalRV.QParam.ExG_NestedShape` into `FormalRV/QParamSpec/Grover.lean` IS acyclic — verified: no
      file under `FormalRV/` imports `Exercise` — but it buys nothing for this obligation.)
-/


/-! ## §20. ★★★★ **THE DEPTH CONJUNCT REDUCES TO THE WIDTH CONJUNCT** — and `Layering`'s own
header claim becomes a THEOREM.

⚠ `Layering.lean:35` asserts that `layerWidths_sum_eq_toffCount` says the histogram's total is the
Toffoli count, "(checked per program, not assumed)" — i.e. it existed ONLY as a `#guard`
(`Layering.lean:308`), and the norm says instantiation is never the claim.  `layerWidthsOf_sum`
below proves it, ∀ `bound`, ∀ support list.

★ With `layerWidthsOf_pos` (every layer holds at least one operation) it follows that
`length = sum` EXACTLY when no layer holds two — so `depth_of_width` reduces a depth EQUATION to a
width BOUND at every `Circ`, and `grover_depth_of_width` instantiates it.  ⇒ `groverRdepth`'s two
conjuncts are ONE: prove `maxLayerWidth ≤ 1` and the depth equation follows, because §19's
`grover_supports_toffCount` already pins the count at `4·k·(n−2)`.

⚠ **THE RESIDUAL IS TRUE, NOT MERELY UNPROVED.**  The four `grover_R_depth_at_*` controls compute
`(toffoliDepth, maxLayerWidth)` at `(n,k) = (2,1),(3,1),(3,2),(4,1)` and get `(0,0),(4,1),(8,1),(8,1)`.
So `groverRdepth` is not a false spec; the gap is a proof gap.
⚠ They need `set_option maxRecDepth 100000`: at `n ≥ 3` the concrete walk exceeds the default depth.
That is a COMPUTATION limit, not a counterexample — the same blow-up occurs on a deliberately absurd
target.
-/


/-! ## §19. ★★★★★ SUB-LEMMA (A): THE LAYER-WIDTH HISTOGRAM SUMS TO THE TOFFOLI COUNT.

`Layering.lean:304` states this as a `#guard` on three hand-built circuits at `env = []`, and its
own header calls it "checked per program, not assumed".  §19 makes it a THEOREM at every `bound`
and every supports list.

★ The submission declared this blocked on an Array-level obstruction.  It is not: the two bridge
facts `(a.modify i f).toList = a.toList.modify i f` and `(a.push 1).toList = a.toList ++ [1]` both
close by bare `simp`, and the whole invariant then goes through on `counts.toList`. -/

/-- `List.modify` at the three shapes the induction needs.  All three are `rfl`. -/
theorem listModify_nil : ∀ (i : Nat) (f : Nat → Nat), ([] : List Nat).modify i f = [] := by
  intro i f; cases i <;> rfl

theorem listModify_zero : ∀ (a : Nat) (r : List Nat) (f : Nat → Nat),
    (a :: r).modify 0 f = f a :: r := by
  intro a r f; rfl

theorem listModify_succ : ∀ (a : Nat) (r : List Nat) (j : Nat) (f : Nat → Nat),
    (a :: r).modify (j + 1) f = a :: r.modify j f := by
  intro a r j f; rfl

/-- Incrementing an IN-RANGE entry raises the sum by exactly one.  The `i < l.length` side
    condition is what the `t <= counts.size` test in `stepSched` is there to supply. -/
theorem listModify_sum : ∀ (l : List Nat) (i : Nat), i < l.length →
    (l.modify i (· + 1)).sum = l.sum + 1 := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a r ih =>
      intro i hi
      cases i with
      | zero => simp [List.modify]; omega
      | succ j => simp [List.modify] at *; rw [ih j (by omega)]; omega

/-- ★ The Array bridge the submission called impossible. -/
theorem arrModify_sum : ∀ (a : Array Nat) (i : Nat), i < a.size →
    (a.modify i (· + 1)).toList.sum = a.toList.sum + 1 := by
  intro a i hi
  rw [show (a.modify i (· + 1)).toList = a.toList.modify i (· + 1) by simp]
  exact listModify_sum a.toList i (by simpa using hi)

theorem arrPush_sum : ∀ (a : Array Nat), (a.push 1).toList.sum = a.toList.sum + 1 := by
  intro a; simp

/-- ★ ONE scheduled operation raises the histogram total by `1` if it is Toffoli-tagged and by `0`
    otherwise — whichever of the two `counts` branches it takes.  This is the step that makes the
    `#guard` a theorem: `t = m + 1` is what discharges BOTH `1 <= t` (so `t - 1` does not truncate)
    and `t - 1 < counts.size` (from the branch test `t <= counts.size`). -/
theorem stepSum : ∀ (st : FormalRV.Shor.Program.Layering.SchedSt) (op : Bool × List Nat),
    (FormalRV.Shor.Program.Layering.stepSched st op).counts.toList.sum
      = st.counts.toList.sum + (if op.1 then 1 else 0) := by
  intro st op
  rcases op with ⟨b, s⟩
  cases b
  · simp [FormalRV.Shor.Program.Layering.stepSched]
  · simp only [FormalRV.Shor.Program.Layering.stepSched]
    split
    · split
      · rename_i hle
        have hlt : List.foldl (fun m q => max m (st.ready.getD q 0)) 0 s + 1 - 1
            < st.counts.size := by omega
        rw [arrModify_sum st.counts _ hlt]
      · rw [arrPush_sum]
    · rename_i hbad
      exact absurd trivial hbad

/-- The fold, at an ARBITRARY starting state — which is what makes the induction go through. -/
theorem layerSum : ∀ (sups : List (Bool × List Nat))
    (st : FormalRV.Shor.Program.Layering.SchedSt),
    (sups.foldl FormalRV.Shor.Program.Layering.stepSched st).counts.toList.sum
      = st.counts.toList.sum + sups.countP (fun (p : Bool × List Nat) => p.1) := by
  intro sups
  induction sups with
  | nil => intro st; simp
  | cons op r ih =>
      intro st
      rw [List.foldl_cons, ih (FormalRV.Shor.Program.Layering.stepSched st op), stepSum,
        List.countP_cons]
      split <;> omega

/-- ★★★★★ **SUB-LEMMA (A), DISCHARGED.**  `sum of the layer widths = the tagged-op count`,
    ∀ `bound`, ∀ `sups`.  `Layering.lean`'s `#guard` on three toys is now a theorem. -/
theorem layerWidthsOf_sum : ∀ (bound : Nat) (sups : List (Bool × List Nat)),
    ((FormalRV.Shor.Program.Layering.layerWidthsOf bound sups).foldl (· + ·) 0)
      = sups.countP (fun (p : Bool × List Nat) => p.1) := by
  intro bound sups
  show ((sups.foldl FormalRV.Shor.Program.Layering.stepSched
      { ready := Array.replicate bound 0, counts := #[] }).counts.toList).foldl (· + ·) 0 = _
  rw [← List.sum_eq_foldl,
    layerSum sups { ready := Array.replicate bound 0, counts := #[] }]
  simp

/-! ## §20. EVERY EMITTED LAYER WIDTH IS >= 1.

The submission asserts this parenthetically — "true by construction: `counts` entries are born as
`1` and only ever incremented" — and never proves it.  It is not decoration: without it,
`maxLayerWidth <= 1` would also be satisfied by a histogram containing a `0`, and the sum would
then UNDERCOUNT the layers, so the reduction in §21 would be false. -/

theorem listModify_pos : ∀ (l : List Nat) (i : Nat), (∀ w ∈ l, 1 ≤ w) →
    ∀ w ∈ l.modify i (· + 1), 1 ≤ w := by
  intro l
  induction l with
  | nil => intro i hall w hw; rw [listModify_nil] at hw; cases hw
  | cons a r ih =>
      intro i hall w hw
      cases i with
      | zero =>
          rw [listModify_zero] at hw
          rcases List.mem_cons.mp hw with rfl | hr
          · omega
          · exact hall w (List.mem_cons_of_mem a hr)
      | succ j =>
          rw [listModify_succ] at hw
          rcases List.mem_cons.mp hw with rfl | hr
          · exact hall w (List.mem_cons_self ..)
          · exact ih j (fun x hx => hall x (List.mem_cons_of_mem a hx)) w hr

theorem arrModify_pos : ∀ (a : Array Nat) (i : Nat), (∀ w ∈ a.toList, 1 ≤ w) →
    ∀ w ∈ (a.modify i (· + 1)).toList, 1 ≤ w := by
  intro a i hall w hw
  rw [show (a.modify i (· + 1)).toList = a.toList.modify i (· + 1) by simp] at hw
  exact listModify_pos a.toList i hall w hw

theorem arrPush_pos : ∀ (a : Array Nat), (∀ w ∈ a.toList, 1 ≤ w) →
    ∀ w ∈ (a.push 1).toList, 1 ≤ w := by
  intro a hall w hw
  rw [show (a.push 1).toList = a.toList ++ [1] by simp] at hw
  rcases List.mem_append.mp hw with hl | hr
  · exact hall w hl
  · simp at hr; omega

theorem stepPos : ∀ (st : FormalRV.Shor.Program.Layering.SchedSt) (op : Bool × List Nat),
    (∀ w ∈ st.counts.toList, 1 ≤ w) →
    ∀ w ∈ (FormalRV.Shor.Program.Layering.stepSched st op).counts.toList, 1 ≤ w := by
  intro st op hall
  rcases op with ⟨b, s⟩
  cases b
  · simpa [FormalRV.Shor.Program.Layering.stepSched] using hall
  · simp only [FormalRV.Shor.Program.Layering.stepSched]
    split
    · split
      · exact arrModify_pos st.counts _ hall
      · exact arrPush_pos st.counts hall
    · rename_i hbad
      exact absurd trivial hbad

theorem foldPos : ∀ (sups : List (Bool × List Nat))
    (st : FormalRV.Shor.Program.Layering.SchedSt),
    (∀ w ∈ st.counts.toList, 1 ≤ w) →
    ∀ w ∈ (sups.foldl FormalRV.Shor.Program.Layering.stepSched st).counts.toList, 1 ≤ w := by
  intro sups
  induction sups with
  | nil => intro st hall; exact hall
  | cons op r ih =>
      intro st hall
      exact ih (FormalRV.Shor.Program.Layering.stepSched st op) (stepPos st op hall)

/-- ★ No layer is ever empty.  The `#[]` seed vacuously satisfies the invariant. -/
theorem layerWidthsOf_pos : ∀ (bound : Nat) (sups : List (Bool × List Nat)),
    ∀ w ∈ FormalRV.Shor.Program.Layering.layerWidthsOf bound sups, 1 ≤ w := by
  intro bound sups
  exact foldPos sups { ready := Array.replicate bound 0, counts := #[] } (by simp)

/-! ## §21. ★★★★★ THE COMPILED REDUCTION — THE DEPTH CONJUNCT *IS* THE WIDTH CONJUNCT.

The submission states this in prose and never compiles it.  Here it is.  `maxLayerWidth <= 1`
bounds every width above by `1`, §20 bounds every width below by `1`, so every width IS `1`, so
the SUM (§19, = the tagged-op count) equals the LENGTH (= `toffoliDepth`). -/

theorem foldMaxMono : ∀ (ws : List Nat) (acc : Nat), acc ≤ ws.foldl max acc := by
  intro ws
  induction ws with
  | nil => intro acc; exact Nat.le_refl acc
  | cons a r ih => intro acc; exact Nat.le_trans (Nat.le_max_left acc a) (ih (max acc a))

theorem memLeFoldMax : ∀ (ws : List Nat) (acc w : Nat), w ∈ ws → w ≤ ws.foldl max acc := by
  intro ws
  induction ws with
  | nil => intro acc w hw; cases hw
  | cons a r ih =>
      intro acc w hw
      rcases List.mem_cons.mp hw with rfl | hr
      · exact Nat.le_trans (Nat.le_max_right acc w) (foldMaxMono r (max acc w))
      · exact ih (max acc a) w hr

theorem sumEqLen : ∀ (ws : List Nat), (∀ w ∈ ws, w = 1) → ws.foldl (· + ·) 0 = ws.length := by
  intro ws hall
  rw [← List.sum_eq_foldl]
  induction ws with
  | nil => rfl
  | cons a r ih =>
      rw [List.sum_cons, List.length_cons, hall a (List.mem_cons_self ..),
        ih (fun w hw => hall w (List.mem_cons_of_mem a hw))]
      omega

/-- ★★★★★ **THE REDUCTION, AT EVERY CIRCUIT.**  Nothing Grover-specific, nothing
    `Exercise`-specific: for ANY `Circ` whose schedule never puts two Toffolis in one layer, the
    Toffoli DEPTH is the Toffoli COUNT read off the supports list.

    ⚠ **VACUITY WARNING — THIS LEMMA CERTIFIES NOTHING ON ITS OWN.**  Its hypothesis
    `maxLayerWidth env aenv c ≤ 1` is SATISFIED by a walk that REFUSED (`opSupports = none`, so
    `supportsOf` is `[].getD []` and every reading is `0`) and by a ZERO-TRIP loop, in both cases
    with the conclusion collapsing to `0 = 0`.  A consumer must pair it with a NONZERO count —
    `grover_depth_of_width` does exactly that, via `grover_supports_toffCount`, whose own
    non-vacuity comes from §19's `grover_R_depth_sups` (the `∃ sups` witness). -/
theorem depth_of_width : ∀ (env : VarEnv) (aenv : ArrEnv) (c : Circ),
    FormalRV.Shor.Program.Layering.maxLayerWidth env aenv c ≤ 1 →
    FormalRV.Shor.Program.Layering.toffoliDepth env aenv c
      = (FormalRV.Shor.Program.Layering.supportsOf env aenv c).countP
          (fun (p : Bool × List Nat) => p.1) := by
  intro env aenv c hw
  have hLW : FormalRV.Shor.Program.Layering.layerWidths env aenv c
      = FormalRV.Shor.Program.Layering.layerWidthsOf (Circ.wireBound env aenv c + 1)
          (FormalRV.Shor.Program.Layering.supportsOf env aenv c) := rfl
  have hall : ∀ w ∈ FormalRV.Shor.Program.Layering.layerWidths env aenv c, w = 1 := by
    intro w hwm
    have h1 : 1 ≤ w := by
      rw [hLW] at hwm
      exact layerWidthsOf_pos _ _ w hwm
    have h2 : w ≤ 1 :=
      Nat.le_trans
        (memLeFoldMax (FormalRV.Shor.Program.Layering.layerWidths env aenv c) 0 w hwm) hw
    omega
  have hsum : (FormalRV.Shor.Program.Layering.layerWidths env aenv c).foldl (· + ·) 0
      = (FormalRV.Shor.Program.Layering.supportsOf env aenv c).countP
          (fun (p : Bool × List Nat) => p.1) := by
    rw [hLW]
    exact layerWidthsOf_sum (Circ.wireBound env aenv c + 1)
      (FormalRV.Shor.Program.Layering.supportsOf env aenv c)
  show (FormalRV.Shor.Program.Layering.layerWidths env aenv c).length = _
  rw [← hsum, sumEqLen _ hall]

/-- ★★★★★ **THE RESIDUAL IS NOW ONE CONJUNCT, NOT TWO.**  ∀ `n k s anc rec` with `2 <= n`: GIVEN
    the width bound, the depth number `4*k*(n-2)` is a THEOREM — via §21 + §19 + the already-merged
    `grover_supports_toffCount` (which itself rides on the discharged `grover_R_count_holds`).

    ⇒ whoever closes `groverRdepth` now has to prove `maxLayerWidth <= 1` and NOTHING ELSE.  That
    is the genuine parallelism content (no two Toffolis ever share a layer); the arithmetic is
    done. -/
theorem grover_depth_of_width : ∀ (n k s anc rec : Nat), 2 ≤ n →
    FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) ≤ 1 →
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) = 4 * k * (n - 2) := by
  intro n k s anc rec hn hw
  rw [depth_of_width _ _ _ hw, grover_supports_toffCount n k s anc rec hn]

/-! ## §22. ★★ THE POSITIVE INSTANTIATION CONTROLS — THE THING THE SUBMISSION NEVER CHECKED.

`close_rdepth.lean` shipped ONE control, and it is NEGATIVE
(`grover_R_depth_clause_is_not_decoration`: on a refused walk both conjuncts hold for free).  It
never established that the residual is TRUE.  A residual that is quietly FALSE is the worse
failure — you cannot close it, and the SPEC is the defect.

These four points settle it: `groverRdepth` HOLDS wherever it can be computed.  `n` and `k` are
varied INDEPENDENTLY, and `n=3,k=2` and `n=4,k=1` both give `8` by different routes, so the
formula `4*k*(n-2)` is pinned in BOTH arguments and not just fitted at one point.  Layouts satisfy
`GroverW` (`n <= anc`, `anc + (n-2) <= rec`).

⚠ COST.  Each of these is a kernel `rfl` over a fully elaborated Grover at fuel 32 and needs
`maxRecDepth 100000` — at the DEFAULT limit they die with "maximum recursion depth", which is a
COMPUTATION limit and NOT a refutation (I confirmed the same blow-up on the absurd target
`= 99999` and on `Circ.wireBound ... = 0`).  If they cost too much build time, comment them out —
but then say so, because they are the only positive evidence in the file. -/

set_option maxRecDepth 100000 in
/-- `n = 2`: the AND chain is empty, `mcz` is a bare `CZ`, and `4*k*(n-2) = 0`. -/
theorem grover_R_depth_at_n2 :
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 2 1 3 2 2) []
        (groverElab 2 1 3 2 2) = 0
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 2 1 3 2 2) []
        (groverElab 2 1 3 2 2) = 0 :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `n = 3, k = 1`: `4*1*(3-2) = 4`.  Depth 4, width 1 — the ripple claim, verified. -/
theorem grover_R_depth_at_n3_k1 :
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 3 1 5 3 5) []
        (groverElab 3 1 5 3 5) = 4
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 3 1 5 3 5) []
        (groverElab 3 1 5 3 5) = 1
      ∧ (FormalRV.Shor.Program.Layering.supportsOf (groverEnv 3 1 5 3 5) []
        (groverElab 3 1 5 3 5)).countP (fun (p : Bool × List Nat) => p.1) = 4 :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `n = 3, k = 2`: `4*2*(3-2) = 8`.  Separates the `k` factor. -/
theorem grover_R_depth_at_n3_k2 :
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 3 2 5 3 5) []
        (groverElab 3 2 5 3 5) = 8
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 3 2 5 3 5) []
        (groverElab 3 2 5 3 5) = 1 :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `n = 4, k = 1`: `4*1*(4-2) = 8`.  Separates the `n` factor — same number, different route. -/
theorem grover_R_depth_at_n4_k1 :
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 4 1 9 4 6) []
        (groverElab 4 1 9 4 6) = 8
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 4 1 9 4 6) []
        (groverElab 4 1 9 4 6) = 1
      ∧ (FormalRV.Shor.Program.Layering.supportsOf (groverEnv 4 1 9 4 6) []
        (groverElab 4 1 9 4 6)).countP (fun (p : Bool × List Nat) => p.1) = 8 :=
  ⟨rfl, rfl, rfl⟩

#verify_clean FormalRV.QParamSpec.Grover.listModify_nil
#verify_clean FormalRV.QParamSpec.Grover.listModify_zero
#verify_clean FormalRV.QParamSpec.Grover.listModify_succ
#verify_clean FormalRV.QParamSpec.Grover.listModify_sum
#verify_clean FormalRV.QParamSpec.Grover.arrModify_sum
#verify_clean FormalRV.QParamSpec.Grover.arrPush_sum
#verify_clean FormalRV.QParamSpec.Grover.stepSum
#verify_clean FormalRV.QParamSpec.Grover.layerSum
#verify_clean FormalRV.QParamSpec.Grover.layerWidthsOf_sum
#verify_clean FormalRV.QParamSpec.Grover.listModify_pos
#verify_clean FormalRV.QParamSpec.Grover.arrModify_pos
#verify_clean FormalRV.QParamSpec.Grover.arrPush_pos
#verify_clean FormalRV.QParamSpec.Grover.stepPos
#verify_clean FormalRV.QParamSpec.Grover.foldPos
#verify_clean FormalRV.QParamSpec.Grover.layerWidthsOf_pos
#verify_clean FormalRV.QParamSpec.Grover.foldMaxMono
#verify_clean FormalRV.QParamSpec.Grover.memLeFoldMax
#verify_clean FormalRV.QParamSpec.Grover.sumEqLen
#verify_clean FormalRV.QParamSpec.Grover.depth_of_width
#verify_clean FormalRV.QParamSpec.Grover.grover_depth_of_width
#verify_clean FormalRV.QParamSpec.Grover.grover_R_depth_at_n2
#verify_clean FormalRV.QParamSpec.Grover.grover_R_depth_at_n3_k1
#verify_clean FormalRV.QParamSpec.Grover.grover_R_depth_at_n3_k2
#verify_clean FormalRV.QParamSpec.Grover.grover_R_depth_at_n4_k1

/-
  -- CORRECTED RESIDUAL ---------------------------------------------------------------------------

  The submission's residual was TWO open goals.  It is now ONE.

  OPEN, verbatim, and it is the WHOLE remaining content of `groverRdepthFixed`:

    ⊢ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

  Everything else is discharged:
    * conjunct 1 (`∃ sups`)  — `grover_R_depth_sups`      (merged submission, re-verified by me)
    * conjunct 2 (`= 4k(n−2)`) — `grover_depth_of_width`   (§21, NEW) *given* conjunct 3
    * so `groverRdepthFixed` is now literally
        `fun n k s anc rec hn => ⟨grover_R_depth_sups n k s anc rec hn,
                                  grover_depth_of_width n k s anc rec hn (WIDTH n k s anc rec hn),
                                  WIDTH n k s anc rec hn⟩`
      for any `WIDTH` proving the one goal above.

  WHY THE LAST CONJUNCT IS STILL OPEN, precisely.  `maxLayerWidth <= 1` says no two Toffoli-tagged
  operations are ever scheduled into the same ASAP layer, i.e. consecutive tagged ops always share
  a wire.  §22 confirms it HOLDS at four concrete points, so this is a proof gap and not a false
  claim.  Closing it ∀-parametrically still needs the two things the submission correctly
  identified:
    (i)  an EXPLICIT symbolic `opSupports` of `groverElab` at abstract `n`, `k` — the analogue of
         `DJ.djPeval_opSupports`, but through two nested loops and a `Circ.reverse`; and
    (ii) a serialisation lemma for `stepSched` at MULTI-wire supports.
  ⚠ `FormalRV.QParam.ExG.layerWidthsOf_serial` (`ExG_NestedShape.lean:1077`) still does not apply —
  it wants ONE wire per op and Grover's carry three or four.  I did not re-verify that claim; it is
  the submission's, and it is the one claim of its residual note I left unchecked.

  ⚠ UNRELATED DEFECT SPOTTED WHILE READING, worth a separate fix: `FormalRV/QParamSpec/Grover.lean`
  lines 2499-2507 and 2508-2516 are a DUPLICATED `#verify_clean` block (`zeroAt_conj` ...
  `lower_ctrl_Rz_eq`, nine lines, listed twice).  Harmless but it inflates the ACCEPT count, so a
  census that counts `#verify_clean` lines will over-report this file by nine.
-/


/-! ## §21. ★★★★ **`grover_R_depth` REDUCED TO ONE RIPPLE HYPOTHESIS.**

★ The general rule is `FormalRV.Shor.Program.Layering.Serial` (in `FormalRV/QParam/DepthOne.lean`):
`ExG.layerWidthsOf_serial` needs ONE wire in EVERY operation, which Grover's elaborate does not have
(its opening `H` band contributes pairwise-disjoint singletons).  What the AND chain DOES satisfy is
a RIPPLE — each operation shares a wire with its PREDECESSOR.

⚠ `grover_R_depth` IS STILL NOT DISCHARGED.  `groverRdepthFixed_of_ripple` takes the ripple property
of Grover's own support list as a hypothesis and yields `groverRdepthFixed` OUTRIGHT — both the depth
equation and the width bound.  Establishing that hypothesis at abstract `n` is the residual.
-/


open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.Layering.Serial
open FormalRV.Shor.Program.GateLang

set_option maxRecDepth 40000

/-- ★★★★★ **THE WHOLE RESIDUAL OF `groverRdepthFixed`, REDUCED TO ONE HYPOTHESIS.**

    ⚠ NON-VACUITY.  `grover_supports_toffCount` turns the content-free `toffoliDepth = countP`
    into `toffoliDepth = 4·k·(n−2)`; its proof consumes `grover_R_count_holds`, which needs the
    layering walk to SUCCEED.  A refused walk would force `0 = 4·k·(n−2)`, false at `n ≥ 3, k ≥ 1`.
    ⚠ BUT the `k = 0` slice IS content-free for every `n` — see the header's vacuity audit item 3.
    That is a defect in `groverRdepthFixed`'s own shape, inherited from the shipped `groverRdepth`. -/
theorem groverRdepthFixed_of_ripple
    (hrip : ∀ n k s anc rec : Nat, 2 ≤ n →
      Ripple (Circ.wireBound (groverEnv n k s anc rec) [] (groverElab n k s anc rec) + 1) none
        (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec))) :
    groverRdepthFixed := by
  intro n k s anc rec hn
  obtain ⟨hd, hw⟩ :=
    depth_and_width_of_ripple (groverEnv n k s anc rec) [] (groverElab n k s anc rec)
      (hrip n k s anc rec hn)
  exact ⟨grover_R_depth_sups n k s anc rec hn,
         hd.trans (grover_supports_toffCount n k s anc rec hn), hw⟩

/-! ### §E′. ⚠ INSTANTIATION CONTROLS — EVIDENCE THAT THE TARGET IS TRUE, **NOT** THE TARGET.

`rfl` on closed computable terms.  They do NOT prove the abstract claim (memory: PROVE
PARAMETRICALLY — NEVER INSTANTIATE). -/

/-- The FULL histogram at `n = 4, k = 1`: eight layers of width one, `= 4·1·(4−2) = 8`. -/
theorem grover_widths_4_1 :
    layerWidths (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = List.replicate 8 1 := rfl

theorem grover_maxWidth_4_1 :
    maxLayerWidth (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = 1 := rfl

/-- Two `k`-loop trips, `n = 5`: depth `24 = 4·2·(5−2)`, so consecutive trips DO serialise. -/
theorem grover_depth_5_2 :
    toffoliDepth (groverEnv 5 2 21 5 10) [] (groverElab 5 2 21 5 10) = 4 * 2 * (5 - 2) := rfl

theorem grover_maxWidth_5_2 :
    maxLayerWidth (groverEnv 5 2 21 5 10) [] (groverElab 5 2 21 5 10) = 1 := rfl

/-- `n = 6`: the AND chain is four cells long, so cell `j` and cell `j+2` are wire-DISJOINT here —
    the configuration that refutes `ExG.layerWidthsOf_serial`'s one-shared-wire hypothesis. -/
theorem grover_maxWidth_6_1 :
    maxLayerWidth (groverEnv 6 1 33 6 12) [] (groverElab 6 1 33 6 12) = 1 := rfl

/-- ★ NEW (mine): A DEGENERATE LAYOUT.  `groverRdepthFixed` assumes only `2 ≤ n` — NOT `GroverW` —
    so `hrip` is quantified over layouts violating `n ≤ anc` and `anc + (n−2) ≤ rec`.  Had the
    width blown up here, `hrip` would be UNSATISFIABLE and `groverRdepthFixed_of_ripple` vacuous.
    It does not: `anc = rec = 0` still schedules at width one. -/
theorem grover_maxWidth_4_1_degenerate :
    maxLayerWidth (groverEnv 4 1 9 0 0) [] (groverElab 4 1 9 0 0) = 1 := rfl


/-! ### THE GATE.  19 declarations, 19 ACCEPTs, EXIT=0, no `sorryAx`. -/

#verify_clean FormalRV.Shor.Program.Layering.Serial.stepSched_ripple_toff
#verify_clean FormalRV.Shor.Program.Layering.Serial.stepSched_ripple_cliff
#verify_clean FormalRV.Shor.Program.Layering.Serial.foldl_stepSched_ripple
#verify_clean FormalRV.Shor.Program.Layering.Serial.layerWidthsOf_ripple
#verify_clean FormalRV.Shor.Program.Layering.Serial.depth_and_width_of_ripple
#verify_clean FormalRV.Shor.Program.Layering.Serial.ripple_positive_control
#verify_clean FormalRV.Shor.Program.Layering.Serial.ripple_negative_control
#verify_clean FormalRV.Shor.Program.Layering.Serial.lastTagged_append
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_append
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_of_common_wire
#verify_clean FormalRV.Shor.Program.Layering.Serial.opSupports_seq_eq
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_seq
#verify_clean FormalRV.QParamSpec.Grover.groverRdepthFixed_of_ripple
#verify_clean FormalRV.QParamSpec.Grover.grover_widths_4_1
#verify_clean FormalRV.QParamSpec.Grover.grover_maxWidth_4_1
#verify_clean FormalRV.QParamSpec.Grover.grover_depth_5_2
#verify_clean FormalRV.QParamSpec.Grover.grover_maxWidth_5_2
#verify_clean FormalRV.QParamSpec.Grover.grover_maxWidth_6_1
#verify_clean FormalRV.QParamSpec.Grover.grover_maxWidth_4_1_degenerate

/-
  ════════════════════════════════════════════════════════════════════════════════════════════════
  §H.  THE SURVIVING OBLIGATION, AND THE CHEAPEST ROUTE TO IT
  ════════════════════════════════════════════════════════════════════════════════════════════════

  Via §21 of `Grover.lean` (which post-dates the submission), the WHOLE gap is one goal:

    ⊢ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

  and `grover_depth_of_width` then supplies conjunct 2, `grover_R_depth_sups` conjunct 1.
  Sufficient for it: `hrip` above, through `depth_and_width_of_ripple`.

  STILL MISSING to discharge `hrip`:
    (a) a `forRange` fold lemma for `Ripple` (the `foldl (· ++ ·)` analogue of `Ripple_append`,
        which §F now provides for `.seq`); and
    (b) the per-gadget ledger — `Ripple` + `lastTagged` for `hBand`, `xBand`, `andChain`, `mcz`,
        `groverOracle`, `groverDiffusion`, `kLoop`, `recordBand` — the SAME block decomposition
        §13 uses for cost (`Grover.lean:1600-2095`), and reusable for DJ / Lookup / Shor.
  §19's `opSupports_countP_eq_costN_toff` does NOT shortcut this: it transports the COUNT between
  the two walks and says nothing about WHICH WIRES each operation touches.

  The witnesses the ledger has to certify (`FormalRV/QParamSpec/Oracles.lean:53-57`, `:65-70`) — PROSE, not
  proof: `andChain n anc` emits `CCX 0 1 anc` then `CCX (j+1) (anc+j-1) (anc+j)`, so cell `j` and
  cell `j+1` share `anc+j`; `mcz`'s `ctrl Z` is tagged Clifford and imposes nothing; the `inv`
  chain's first cell IS the forward chain's last cell; and both `mcz`s of an iteration — and
  consecutive `k`-loop trips — begin and end on `CCX 0 1 anc`, sharing wires `0`, `1`, `anc`.
-/


/-! ## §22. ★★★ **`grover_A` REDUCED TO ONE COMMUTATION.**  ⚠ STILL NOT DISCHARGED.

★ **THE BLOCKER MOVED, AND §16'S DIAGNOSIS WAS INCOMPLETE.**  §16 said the obstacle was the `mcz`
phase kick, because `zeroAt_conj` needs FULL commutation and the kick is controlled on a wire INSIDE
the band.  `zeroAt_mcz_kick` below settles that half: the kick is DIAGONAL in the computational
basis, so it preserves `ZeroAt` at every wire with NO commutation hypothesis.  The kick is not the
problem.

⚠ **THE REAL OBSTACLE IS THE AND CHAIN.**  Its `CCX`s have their TARGETS inside the band
(`Circ.CCX 0 1 anc`, then `Circ.CCX (j+1) (anc+j−1) (anc+j)` — `FormalRV/QParamSpec/Oracles.lean:53-57`), so no
per-gate rule can hold there: the chain deliberately DIRTIES the ancillas.  Cleanliness comes only
from the `Circ.inv` uncompute putting them back.  `proj_comm_uncompute` reduces the whole
`andChain ⨾ kick ⨾ inv(andChain)` block to exactly one residual commutation, and that is where
`grover_A` now sits.

⚠ **AND A VACUITY FACT ABOUT THE SPEC ITSELF**: `groverA_band_is_empty_at_n_two` — at `n = 2` the
band `j < n − 2` is `j < 0`, so `groverA` says NOTHING there.  That is not a criticism of the spec
(at `n = 2` `mcz` has no chain and no ancilla, so there is nothing to be clean), but it does mean
`A` carries content only from `n ≥ 3`, and any `#guard` pinned at `n = 2` would be vacuous.
-/


-- ============================================================================================
-- RE-RUN AND REFUTE PASS over close_A.lean  (grover-A lane).
--
-- WHAT I PERSONALLY RE-RAN.  Every declaration below was elaborated by `lean_multi_attempt`
-- against `FormalRV/QParamSpec/Grover.lean` at line 4000 (the blank line before the file's final
-- `end FormalRV.QParamSpec.Grover` at 4001), inside `namespace FormalRV.QParamSpec.Grover`, after
-- `open Matrix` (line 1429).  Runs performed:
--   * chunk A  (5 thms, §21.1)                     -> diagnostics: []
--   * chunk B  (8 thms, §21.1+§21.2)               -> diagnostics: []
--   * chunk C  (7 thms, §21.3+§21.4+§21.5)         -> diagnostics: []
--   * ALL 16 AS ONE BLOCK (15 original + converse) -> diagnostics: []
-- Negative control: `theorem BOGUS (P X : Square d) : P * X = X * P := by rw [← Matrix.mul_assoc]`
-- was ALSO submitted and DID error ("Did not find an occurrence of the pattern ?L * (?M * ?N)"),
-- so the empty-diagnostics results above are real, not a silent accept.
--
-- VERDICT ON THE SUBMISSION: all 15 claimed theorems EXIST in close_A.lean, the file is neither
-- truncated nor malformed, and all 15 RE-RUN GREEN verbatim.  No `sorry`, no `decide`, no
-- `native_decide`, no new imports, no second evaluator/scheduler/depth function.
-- `outcome = partial` is CORRECT: `grover_A` is NOT discharged and no capstone is claimed.
--
-- TWO CORRECTIONS TO THE SUBMISSION'S FRAMING (theorems fine, claims overstated) -- see §21.0.
-- ============================================================================================

/-! ## §21.0 AUDIT FINDINGS (read before reusing anything below)

**FINDING 1 -- `proj_comm_uncompute` IS CIRCULAR; §21.3 IS A RESTATEMENT, NOT PROGRESS.**
The submission says `proj_comm_uncompute` "isolates the ONE remaining algebraic obligation".
It does not *reduce* anything: I proved the CONVERSE (`proj_comm_uncompute_converse`, below,
re-run green).  For a UNITARY `A` -- and `A = uc_eval (andChain ...)` is unitary, so both
`Aᴴ * A = 1` and `A * Aᴴ = 1` hold -- the hypothesis

    hc  :  (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ)

is EQUIVALENT to the conclusion

    proj q d false * (Aᴴ * K * A) = (Aᴴ * K * A) * proj q d false .

So §21.3 is a change of variables on the SAME obligation.  It is still worth keeping (the
conjugated form is the one a permutation/diagonality argument would attack), but it must not be
reported as having advanced the `mcz` block.  The AND-chain obligation is exactly as open as it
was before §21.3.

**FINDING 2 -- `proj_comm_controlled_Rz` DUPLICATES A STRICTLY BETTER EXISTING LEMMA.**
`FormalRV/QFT/SemiClassical/SemiClassicalQFTIQFTIdentify.lean:68` already ships

    theorem proj_comm_controlled_Rz {dim} (t j t' : Nat) (ht : t < dim) (hj : j < dim)
      (ht' : t' < dim) (hjt' : j ≠ t') (b : Bool) (θ : ℝ) :
        BaseUCom.proj t dim b * uc_eval (controlled_Rz j t' θ : BaseUCom dim)
          = uc_eval (controlled_Rz j t' θ : BaseUCom dim) * BaseUCom.proj t dim b

proved by DIAGONALITY (`matrix_eq_of_f_to_vec_action`), and its docstring states it "covers `t`
appearing as the control (`t = j`), target (`t = t'`), or neither" -- i.e. it needs NO `q ≠ ct`
hypothesis at all.  The new lemma's `hqt : q ≠ ct` is therefore not necessary in truth, only for
its `pad_ctrl` proof route.  The two are incomparable in hypotheses (existing: three `< dim`
bounds + `j ≠ t'`; new: none of those, but `q ≠ ct`), so this is not a strict duplicate, but
whoever lands §21 should know the diagonality rail exists.  NOT a name clash: I checked, that
module is NOT in `FormalRV/QParamSpec/Grover.lean`'s import closure.
⚠ Consequence: §16's blocker is refuted TWICE OVER, by two independent proofs.

**§16'S BLOCKER SENTENCE IS GENUINELY FALSE -- CONFIRMED AGAINST THE SOURCE.**
`FormalRV/QParamSpec/Oracles.lean` `mcz` body is
    `Circ.ite (nonzero (n-2)) (andChain ⨾ Circ.ctrl (anc+n-3) (Circ.Z (n-1)) ⨾ inv andChain) (CZ 0 1)`
so the kick's CONTROL is `anc+n-3` (= band wire `j = n-3`, since the band is `j < n-2`) and its
TARGET is `n-1`.  §16's factual premise (control is inside the band) is CORRECT; its conclusion
("the kick does NOT commute past that wire's own projector") is FALSE -- a controlled gate
commutes with the basis projector on its own control wire.  `proj_comm_pad_ctrl_control` is the
counter-theorem and it re-runs green.

**ANTI-VACUITY CHECKS I RAN (all green).**
  * `zeroAt_mcz_kick`'s hypotheses are JOINTLY SATISFIABLE at a real band point:
    `n=3, anc=3, j=0 (=n-3, the wire §16 named), cq=anc+n-3=3, ct=0+(n-1)=2`, giving
    `anc+j = 3 ≠ 2 = ct`.  Verified as an `example`.  So it is NOT vacuous, and `hj` is
    load-bearing only to exclude `n = 0` (where `ct = 0+(0-1) = 0` truncates and could equal
    `anc+j`); at `n ≥ 1` the `hanc`/`hct` pair alone gives `anc+j ≠ ct`.
  * `∀ n anc j ct, n ≤ anc → j < n-2 → ct = 0+(n-1) → anc+j ≠ ct` is provable by `omega`.
  * `recProj dim anc m 0` IS §3's own band product: `recProj` (Grover.lean:278) is
    `(List.range n).foldl (fun M i => M * proj (rec+i) dim (s.testBit i)) 1`, and at `s = 0`
    every `testBit` is `false` (`Nat.zero_testBit`).  §21.4 introduces NO new projector and
    reuses `recProj_succ` / `recProj_comm` verbatim.  NO SECOND RAIL.
  * `groverA_band_is_empty_at_n_two` IS a vacuous statement (`j < 2-2` is `j < 0`) -- but the
    submission labels it as such and states it deliberately.  Honest, not a green-looking
    vacuity.  Note it does not even consume its `groverLower ... = some C` premise, so it is
    also immune to a REFUSED-walk (`none`) reading: it says nothing either way about lowering.

**WHAT IS STILL OPEN (unchanged from the submission, and I confirm it).**
`grover_A` is NOT discharged.  The residual is the AND CHAIN: `andChain`'s CCXs target band
wires (`Circ.CCX n0 n1 (v "anc")`, `Circ.CCX (j+1) (anc+j-1) (anc+j)`, Oracles.lean:53-57), so
no per-gate commutation can hold there, and by FINDING 1 the surviving obligation is literally

    (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ)      -- A = uc_eval(andChain)

with no permutation/diagonality machinery in the tree to discharge it.  Additionally the bridge
from these abstract lemmas to `mcz` itself still needs `lower_ctrl_Rz_eq` instantiated at
`cq = anc+n-3`, `ct = n-1`, `off = 0` -- `zeroAt_mcz_kick` mentions neither `mcz` nor
`groverLower`, so its NAME is ahead of its STATEMENT.
-/

-- PLACEMENT: append inside `namespace FormalRV.QParamSpec.Grover`, immediately before the file's final
-- `end FormalRV.QParamSpec.Grover`.  NO new imports.  Requires `open Matrix` (in force from §1429).

section GroverAncillaDiagonalLane
open FormalRV.Framework.BaseUCom

/-! ### §21.1 The commuting calculus -- three wire classes for one controlled gate -/

/-- If `P` commutes with `X` and with `Y` it commutes with `X * Y`. -/
theorem comm_mul {d : Nat} (P X Y : Square d) (h1 : P * X = X * P) (h2 : P * Y = Y * P) :
    P * (X * Y) = (X * Y) * P := by
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

/-- `rotation 0 0 λ = diag(1, e^{iλ})` commutes with both computational-basis projectors. -/
theorem rotation_comm_bool_to_matrix (lam : ℝ) (b : Bool) :
    rotation 0 0 lam * bool_to_matrix b = bool_to_matrix b * rotation 0 0 lam := by
  cases b
  · show rotation 0 0 lam * proj0 = proj0 * rotation 0 0 lam
    unfold rotation proj0
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · show rotation 0 0 lam * proj1 = proj1 * rotation 0 0 lam
    unfold rotation proj1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- A single-wire `Rz` commutes with a basis projector at ANY wire. -/
theorem proj_comm_pad_u_rotation (dim q p : Nat) (b : Bool) (lam : ℝ) :
    proj q dim b * pad_u dim p (rotation 0 0 lam)
      = pad_u dim p (rotation 0 0 lam) * proj q dim b := by
  by_cases hqp : q = p
  · subst hqp
    unfold proj
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, rotation_comm_bool_to_matrix lam b]
  · exact pad_u_disjoint_comm' dim q p (bool_to_matrix b) (rotation 0 0 lam) hqp

/-- ★ **COUNTER-THEOREM TO §16'S BLOCKER.**  A controlled gate commutes with the basis projector
    on its OWN CONTROL WIRE, for every kernel `M` and label `b`. -/
theorem proj_comm_pad_ctrl_control (dim m n : Nat) (b : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hmn : m ≠ n) :
    proj m dim b * pad_ctrl dim m n M = pad_ctrl dim m n M * proj m dim b := by
  have hbc0 : bool_to_matrix b * proj0 = proj0 * bool_to_matrix b := by
    cases b
    · rfl
    · show proj1 * proj0 = proj0 * proj1
      rw [proj1_mul_proj0, proj0_mul_proj1]
  have hbc1 : bool_to_matrix b * proj1 = proj1 * bool_to_matrix b := by
    cases b
    · show proj0 * proj1 = proj1 * proj0
      rw [proj0_mul_proj1, proj1_mul_proj0]
    · rfl
  unfold proj pad_ctrl
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [pad_u_mul_pad_u, pad_u_mul_pad_u, hbc0]
  · rw [← Matrix.mul_assoc, pad_u_mul_pad_u, hbc1, Matrix.mul_assoc,
        pad_u_disjoint_comm' dim n m M (bool_to_matrix b) (Ne.symm hmn),
        ← Matrix.mul_assoc, pad_u_mul_pad_u]

/-- A `pad_ctrl` commutes with the basis projector at every wire except possibly its target. -/
theorem proj_comm_pad_ctrl_off_target (dim q cq ct : Nat) (b : Bool)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hqt : q ≠ ct) :
    proj q dim b * pad_ctrl dim cq ct M = pad_ctrl dim cq ct M * proj q dim b := by
  by_cases hq : q = cq
  · subst hq
    exact proj_comm_pad_ctrl_control dim q ct b M hqt
  · exact pad_u_pad_ctrl_disjoint_comm dim q cq ct (bool_to_matrix b) M hq hqt

/-! ### §21.2 The emitted five-gate ABC term, gate by gate

⚠ SEE FINDING 2: a stronger diagonality proof of this fact already exists at
`FormalRV/QFT/SemiClassical/SemiClassicalQFTIQFTIdentify.lean:68` (no `q ≠ ct` needed). -/

/-- The kick commutes with the projector at every wire but its target.  No `dim` bound, no
    `cq ≠ ct`.  The `uc_eval` split is `rfl`. -/
theorem proj_comm_controlled_Rz (dim q cq ct : Nat) (b : Bool) (lam : ℝ) (hqt : q ≠ ct) :
    proj q dim b * uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)
      = uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim) * proj q dim b := by
  have hu : uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)
      = pad_u dim ct (rotation 0 0 (lam/2)) * pad_ctrl dim cq ct σx
          * pad_u dim ct (rotation 0 0 (-(lam/2))) * pad_ctrl dim cq ct σx
          * pad_u dim cq (rotation 0 0 (lam/2)) := rfl
  rw [hu]
  have hA := proj_comm_pad_u_rotation dim q ct b (lam/2)
  have hB := proj_comm_pad_ctrl_off_target dim q cq ct b σx hqt
  have hC := proj_comm_pad_u_rotation dim q ct b (-(lam/2))
  have hE := proj_comm_pad_u_rotation dim q cq b (lam/2)
  exact comm_mul _ _ _ (comm_mul _ _ _ (comm_mul _ _ _ (comm_mul _ _ _ hA hB) hC) hB) hE

/-- The `ZeroAt` form, through §16's `zeroAt_conj`. -/
theorem zeroAt_embedU_controlled_Rz (dim q cq ct : Nat) (lam : ℝ) (hqt : q ≠ ct)
    (ρ : DensityMat dim) (h : ZeroAt dim q ρ) :
    ZeroAt dim q (c_eval (Com.embedU (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)) ρ) :=
  zeroAt_conj dim q (uc_eval (BaseUCom.controlled_Rz cq ct lam)) ρ
    (proj_comm_controlled_Rz dim q cq ct false lam hqt) h

/-- `mcz`'s phase kick is clean on the whole ancilla band, including `j = n-3`.
    ⚠ NAME AHEAD OF STATEMENT: this mentions neither `mcz` nor `groverLower`; the link needs
    `lower_ctrl_Rz_eq` instantiated at `cq = anc+n-3`, `ct = n-1`, `off = 0`. -/
theorem zeroAt_mcz_kick (dim n anc j cq ct : Nat) (hanc : n ≤ anc) (hj : j < n - 2)
    (hct : ct = 0 + (n - 1)) (lam : ℝ) (ρ : DensityMat dim) (h : ZeroAt dim (anc + j) ρ) :
    ZeroAt dim (anc + j)
      (c_eval (Com.embedU (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)) ρ) :=
  zeroAt_embedU_controlled_Rz dim (anc + j) cq ct lam (by omega) ρ h

/-! ### §21.3 THE REMAINING OBLIGATION -- ⚠ RESTATED, NOT REDUCED (see FINDING 1) -/

/-- The uncompute rule.  ⚠ Its hypothesis is EQUIVALENT to its conclusion for unitary `A`
    (`proj_comm_uncompute_converse`), so this buys a change of variables, not progress. -/
theorem proj_comm_uncompute (d q : Nat) (A K : Square d) (hA : Aᴴ * A = 1)
    (hc : (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ)) :
    proj q d false * (Aᴴ * K * A) = (Aᴴ * K * A) * proj q d false := by
  calc proj q d false * (Aᴴ * K * A)
      = (Aᴴ * A) * (proj q d false * (Aᴴ * K * A)) := by rw [hA, Matrix.one_mul]
    _ = Aᴴ * ((A * proj q d false * Aᴴ) * K) * A := by simp [Matrix.mul_assoc]
    _ = Aᴴ * (K * (A * proj q d false * Aᴴ)) * A := by rw [hc]
    _ = (Aᴴ * K * A) * proj q d false * (Aᴴ * A) := by simp [Matrix.mul_assoc]
    _ = (Aᴴ * K * A) * proj q d false := by rw [hA, Matrix.mul_one]

/-- ★ **NEW, THIS PASS -- THE CIRCULARITY WITNESS.**  The converse of `proj_comm_uncompute`
    under `A * Aᴴ = 1`.  Together they show hypothesis and conclusion are EQUIVALENT for a
    unitary `A`, which is what pins §21.3 as a restatement of the AND-chain obligation. -/
theorem proj_comm_uncompute_converse (d q : Nat) (A K : Square d) (hA' : A * Aᴴ = 1)
    (hcon : proj q d false * (Aᴴ * K * A) = (Aᴴ * K * A) * proj q d false) :
    (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ) := by
  have h := congrArg (fun M => A * M * Aᴴ) hcon
  simp only at h
  have e1 : A * (proj q d false * (Aᴴ * K * A)) * Aᴴ = (A * proj q d false * Aᴴ) * K := by
    simp [Matrix.mul_assoc, hA']
  have e2 : A * ((Aᴴ * K * A) * proj q d false) * Aᴴ = K * (A * proj q d false * Aᴴ) := by
    simp [← Matrix.mul_assoc, hA']
  rw [← e1, ← e2, h]

/-- The `ZeroAt` form of `proj_comm_uncompute`. -/
theorem zeroAt_uncompute (d q : Nat) (A K : Square d) (hA : Aᴴ * A = 1)
    (hc : (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ))
    (ρ : DensityMat d) (h : ZeroAt d q ρ) :
    ZeroAt d q ((Aᴴ * K * A) * ρ * (Aᴴ * K * A)ᴴ) :=
  zeroAt_conj d q (Aᴴ * K * A) ρ (proj_comm_uncompute d q A K hA hc) h

/-! ### §21.4 THE BAND BRIDGE -- §16's second, unlisted gap, closed in BOTH directions.
★ NO SECOND RAIL: the band product is §3's own `recProj dim anc m 0`. -/

/-- The all-zero band peels one wire. -/
theorem recProj_zero_succ (dim anc m : Nat) :
    recProj dim anc (m + 1) 0 = recProj dim anc m 0 * proj (anc + m) dim false := by
  rw [recProj_succ, Nat.zero_testBit]

/-- The band absorbs each of its own single-wire projectors. -/
theorem proj_mul_recProj_zero (dim anc : Nat) : ∀ m i : Nat, i < m →
    proj (anc + i) dim false * recProj dim anc m 0 = recProj dim anc m 0 := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (by omega)
  | succ k ih =>
      intro i hi
      rw [recProj_zero_succ]
      rcases Nat.lt_or_ge i k with h | h
      · rw [← Matrix.mul_assoc, ih i h]
      · have hik : i = k := by omega
        subst hik
        have hc : recProj dim anc i 0 * proj (anc + i) dim false
            = proj (anc + i) dim false * recProj dim anc i 0 :=
          recProj_comm dim anc 0 (anc + i) false i (fun t ht => by omega)
        rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, proj_mul_proj]

/-- ★ **PER-WIRE ⇒ BAND.** -/
theorem recProj_zero_of_zeroAt_band (dim anc : Nat) : ∀ (m : Nat) (ρ : DensityMat dim),
    (∀ j, j < m → ZeroAt dim (anc + j) ρ) → recProj dim anc m 0 * ρ = ρ := by
  intro m
  induction m with
  | zero => intro ρ _; show (1 : Square dim) * ρ = ρ; rw [Matrix.one_mul]
  | succ k ih =>
      intro ρ h
      rw [recProj_zero_succ, Matrix.mul_assoc, h k (by omega),
        ih ρ (fun j hj => h j (by omega))]

/-- ★ **BAND ⇒ PER-WIRE.** -/
theorem zeroAt_band_of_recProj_zero (dim anc m : Nat) (ρ : DensityMat dim)
    (h : recProj dim anc m 0 * ρ = ρ) : ∀ j, j < m → ZeroAt dim (anc + j) ρ := by
  intro j hj
  show proj (anc + j) dim false * ρ = ρ
  conv_lhs => rw [← h]
  rw [← Matrix.mul_assoc, proj_mul_recProj_zero dim anc m j hj, h]

/-! ### §21.5 The `n = 2` slice of `A` is empty -- stated deliberately, not insinuated -/

/-- ⚠ `groverA`'s body is VACUOUS at `n = 2` (`j < 2-2` is `j < 0`), and `W` admits `n = 2`.
    So the `A` line has content only from `n = 3` up.  Does not consume its `some C` premise. -/
theorem groverA_band_is_empty_at_n_two (dim k s anc rec : Nat) :
    ∀ t : Nat, t ≤ k → ∀ C : BaseCom dim, groverLower dim 2 t s anc rec = some C →
      ∀ j : Nat, j < 2 - 2 → ZeroAt dim (anc + j) (c_eval C (pureOf dim (fun _ => false))) :=
  fun _ _ _ _ j hj => absurd hj (by omega)

end GroverAncillaDiagonalLane

-- ── ANTI-VACUITY witnesses I ran this pass (both green) ──────────────────────────────────────
-- `zeroAt_mcz_kick`'s hypotheses are jointly satisfiable at n=3, anc=3, j=0, cq=3, ct=2:
example : (3:Nat) ≤ 3 ∧ (0:Nat) < 3 - 2 ∧ (2:Nat) = 0 + (3-1) ∧ (3+0 : Nat) ≠ 2 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

example (n anc j ct : Nat) (hanc : n ≤ anc) (hj : j < n - 2) (hct : ct = 0 + (n - 1)) :
    anc + j ≠ ct := by omega

#verify_clean FormalRV.QParamSpec.Grover.comm_mul
#verify_clean FormalRV.QParamSpec.Grover.rotation_comm_bool_to_matrix
#verify_clean FormalRV.QParamSpec.Grover.proj_comm_pad_u_rotation
#verify_clean FormalRV.QParamSpec.Grover.proj_comm_pad_ctrl_control
#verify_clean FormalRV.QParamSpec.Grover.proj_comm_pad_ctrl_off_target
#verify_clean FormalRV.QParamSpec.Grover.proj_comm_controlled_Rz
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_embedU_controlled_Rz
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_mcz_kick
#verify_clean FormalRV.QParamSpec.Grover.proj_comm_uncompute
#verify_clean FormalRV.QParamSpec.Grover.proj_comm_uncompute_converse
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_uncompute
#verify_clean FormalRV.QParamSpec.Grover.recProj_zero_succ
#verify_clean FormalRV.QParamSpec.Grover.proj_mul_recProj_zero
#verify_clean FormalRV.QParamSpec.Grover.recProj_zero_of_zeroAt_band
#verify_clean FormalRV.QParamSpec.Grover.zeroAt_band_of_recProj_zero
#verify_clean FormalRV.QParamSpec.Grover.groverA_band_is_empty_at_n_two

end FormalRV.QParamSpec.Grover
