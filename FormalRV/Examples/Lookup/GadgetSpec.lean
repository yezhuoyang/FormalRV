import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
import FormalRV.Shor.Program.Layering
-- `Circ.measSlots` — the classical slots a program writes, in program order and deliberately not
-- deduplicated.  `Circ.wires` and `Layering.opSupports` merge qubit indices with record slots into
-- one index space, and the lowering honours `Circ.measure`'s record index, so every index-space
-- claim has to name which of the two spaces it is about.  §10a-ter-bis and §10b.
import FormalRV.Shor.Program.Elaborate
-- `outcomeProb` — the shipped single-wire Born read-off; `N` reads ONE target wire, so no band
-- generalisation is needed here (contrast `FormalRV/QParamSpec/DJ.lean` §3, which had to add one).
-- Its closure also supplies `CircTwoRailBridge.pureOf`.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
-- `conj_outer_product` (used by `demoStepU`) lives here.  `measANDUncompute_perfect`, the
-- coherence theorem for Gidney's X-basis measured AND-uncompute, does not apply to the shipped
-- release, which records its outcome (§10a-ter), and nothing below appeals to it.
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
-- `RecordedRelease.pureOf_ne_of_bit`: two basis labels disagreeing on a wire have different
-- density matrices.  §10a-bis uses its contrapositive (`pureOf_bit_eq`) so that every statement
-- there can be phrased on `c_eval` alone.
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordedRelease

/-!
# Windowed table lookup (QROM) as a `GadgetSpec`

This module turns the five lines of `SPECS.md` §4 for the lookup program `lookupProg`
(`FormalRV.QParamSpec.Programs.lookup`) into the obligations of a `FormalRV.QParamSpec.GadgetSpec`:
well-formedness `lookup_W`, the coherent load `lookupS` (`|k⟩|y⟩ ↦ |k⟩|y ⊕ T[k]⟩` for a superposed address) with
its record-sliced reading `lookupS_recorded` and the weaker per-address `lookup_S_classical`, ancilla
cleanliness `lookup_A`, the resource count and depth `lookup_R_count` and `lookup_R_depth`, and non-vacuity
`lookup_N`. `lookupSpec` assembles the record from `LookupObligations`; the obligations are stated here, not
discharged. The proofs in the file are the compiled controls on the cost closed form, the fuel and the
truncation traps, and the comparison with the earlier program `lookupProgOLD`, whose Z-basis release fails the
coherent load (`lookupS_fails_at_the_old_lowering`); the program now uses the X-basis measured AND-uncompute
release of `unaryQROMCoh`. §11 lists what remains open.

That release is Gidney 2018 (arXiv:1709.06648): X-basis measurement plus a classically controlled `CZ`, 7
Cliffords per tree node, fuel `lookupFuel d = 6d + 10`. Its outcomes stay on record wires, so the output is
not rank one and `lookupS` is refuted at `(1, demoTbl)` (`lookupS_holds_is_refuted_at_demoTbl`); the `S` field
is `lookupS_recorded`, unproved. Replacing it by `lookup_S_classical` is what `SPEC_NORM.md` rule 8 forbids.

## Conventions and sharpenings of the prose
Address bit `i` is wire `addrBase + i`; word bit `i` is wire `posBase + posStride·i`; record slot `c[j]` is
wire `ctrl + 1 + j`. Later comments cite the sharpenings by number; 5 is a weakening.
1. `LookupW.hlen`: length exactly `2^d`; `lookupAenv` pads with `0` (`short_table_is_indistinguishable`).
2. `LookupW.hword`: entries below `2^W`; the leaf drops higher bits (`overwide_word_is_indistinguishable`).
3. `LookupW.hstride`: `1 ≤ posStride` (`stride_zero_collides`).
4. `1 ≤ d`, `1 ≤ W`; both degeneracies are real (`d_zero_is_a_real_degeneracy`, `W_zero_is_table_blind`).
5. Ordered bands `addrBase + d ≤ ancBase`, `ancBase + d ≤ posBase`, `posBase + posStride·W ≤ ctrl`,
   `ctrl + 2^d ≤ dim` instead of general disjointness (interleaved or gapped layouts are refused).
6. `cleanInput` (ancillas, `ctrl`, record slots in `|0⟩`) is a hypothesis of `S` and `A`, not of `W`.
7. `A` also states that `ctrl` ends in `|1⟩`, not `|0⟩`: `X(ctrl)` is never undone.
8. `lookupCost`: `2^d − 1` Toffoli and measurements (prose: `2^w − w − 1`); the table enters only Cliffords.
9. Depth: `toffoliDepth = 2^d − 1` and `maxLayerWidth ≤ 1`, no parallelism.

Residual (a): the `d`-recursion is a `Circ.call` the symbolic cost walk cannot sum over, so `rknown` carries `d`
(`rknown_must_carry_d`) and `lookupSpec` is a family over `(d, tbl)` (`lookup_R_count_at_every_d`). Residual (b):
`loopsLive` is vacuous (`lookup_loopsLive_is_vacuous`): `Circ.instantiate` unrolls every loop and `loopsRun`
accepts a `.call`; the real guards are `LookupW.hd` and `LookupW.hW`.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Lookup.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open Matrix

/-! ## §1. The program, its environments, and its fuel — the `GadgetSpec` data fields -/

/-- **THE CIRCUIT.**  Not a copy: the canonical term of `FormalRV/QParamSpec/Programs.lean:81`. -/
def lookupProg : Circ := FormalRV.QParamSpec.Programs.lookup

/-- Where its `call`s resolve.  Closure: `unaryQROM → unaryQROMSeg` (self-recursive), both in the
Gidney library.  `FormalRV.QParamSpec.Oracles.exerciseGadgets` is prepended for uniformity with the other four
lanes; `GadgetEnv.find` takes the first match and the two share no name, so this is the same
environment `FormalRV.QParamSpec.GadgetLibrary.fullEnv` would give — without running `Emit`'s file-writing `#eval`. -/
def lookupGenv : GadgetEnv :=
  FormalRV.QParamSpec.Oracles.exerciseGadgets ++ FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets

/-- **THE TABLE, AND THE ZERO-PADDING TRAP MADE EXPLICIT.**

`ArrEnv` is `List (String × (Nat → Nat))` — a TOTAL function, with no length.  A `List Nat` reaches
the language only through a padding function, and `List.getD` pads with `0`.  Writing it here rather
than hiding it is the point: `LookupW.hlen` is what makes the padding unreachable, and §8's
`short_table_is_indistinguishable` shows that without it the language cannot tell a short table from
a zero-extended one. -/
def lookupAenv (tbl : List Nat) : ArrEnv := [("T", fun k => tbl.getD k 0)]

/-- The parameter point, as the program's SEVEN names.

`cb` is not a parameter.  A program's slot `c[j]` is record wire `qubits + j`, so the record base
a program hands its callee is its own declared `q:` width: `LookupLegacy.prog` declares
`program[q: ctrl + 1, c: 2^d - 1]` and passes the literal `ctrl+1`, and `cb` is bound by
instantiation inside `unaryQROMCoh`, not by this environment.  `Circ.toBaseCom` honours
`Circ.measure`'s record index, so `unaryQROMSegCoh`'s `measure`/`cif` name slot `cb + 2^d − 2` and
`cb` reaches the lowered term.

A binding `("cb", 0)` here would be silent: `GExpr.eval`'s var arm is
`((env.find? …).map (·.2)).getD 0`, so an unbound `"cb"` and a stale binding both evaluate to `0`.
With `cb := 0` at `d = 4, ctrl = 12` the record band would be `[0 .. 14]` while the qubit footprint
is `[0 .. 12]`; under `cb := ctrl + 1` the band is `[ctrl+1, ctrl+2^d)` and is disjoint from every
qubit band (§10b checks this). -/
def lookupEnv (d W addrBase ancBase posBase posStride ctrl : Nat) : VarEnv :=
  [("d", d), ("W", W), ("addrBase", addrBase), ("ancBase", ancBase), ("posBase", posBase),
   ("posStride", posStride), ("ctrl", ctrl)]

/-- Elaboration fuel.  **NOT A CONSTANT, AND IT CANNOT BE.**  `unaryQROMSeg` recurses on `d` via
`Circ.call`, and `Circ.instantiate`'s fuel bounds CALL depth — so the fuel is linear in `d` where
DJ's and Grover's are constant.  `6·d + 10` is the threshold at which the elaborate is `isGround`,
and it is TIGHT at every `d ≥ 1` — §10b's measured minima are `16, 22, 28` at `d = 1, 2, 3`.
**THIS DOCSTRING SAID `6·d + 7`, WHICH IS THE SUPERSEDED PROGRAM'S LAW AND IS FALSE OF THIS
ONE**; the X-basis release is four fuel deeper (§10a-bis).  AND THE `isGround` CLAIM IS NO LONGER
A `#guard`: `FormalRV/QParamSpec/LookupStructure.lean`'s `lookupElab_isGround` proves it ∀ `d`, ∀ `W`,
∀ layout, ∀ table, by INDUCTION on the `unaryQROMSegCoh` recursion — the kernel never has to reduce
`isGround` on a concrete term.  The law does not depend on `W` or on the layout, and that is now
proved rather than measured.  Fuel is the knob that fails SILENTLY (`elab_fuel_zero`); here it cannot,
because too little fuel leaves a `.call` and `Circ.toBaseCom` then returns `none` — a FAILED
`lookup_W`, not a weaker theorem. -/
def lookupFuel (d : Nat) : VarEnv → Nat := fun _ => 6 * d + 10

/-- The elaborate at a parameter point — the ONE object every obligation below is stated about. -/
def lookupElab (tbl : List Nat) (d W addrBase ancBase posBase posStride ctrl : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10)
    (lookupEnv d W addrBase ancBase posBase posStride ctrl) lookupProg

/-- Its lowering into the repo's quantum IR at width `dim`.  `elab → lower`, the canonical path,
no third arrow. -/
noncomputable def lookupLower (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Option (BaseCom dim) :=
  (lookupElab tbl d W addrBase ancBase posBase posStride ctrl).toBaseCom
    (lookupAenv tbl) dim (lookupEnv d W addrBase ancBase posBase posStride ctrl) 0

/-! ## §2. `W` — WELL-FORMEDNESS.  Highest priority: without these the claim is about another
operator (`SPEC_NORM.md` §1).

Eight of the nine clauses are the parse of the `.prog` file.  `FormalRV/Examples/Lookup/LookupLegacy.prog`
has a `spec program:` block whose `requires` line carries `hd`, `hW`, `hstride`, `hanc`, `hpos`,
`hctrl`, `hdim`, `hword`, and `lookup_requires` below is its parse (`spec_def`, the same mechanism
and the same `parseChecked` as `prog_def lookup`), so the precondition and the circuit it is about
come from one text.

One clause is not in the `.prog` file and is Lean-side glue, as `env = groverEnv …` is for Grover.
It is conjoined to the parse in `LookupW` below.

  * `hlen : tbl.length = 2 ^ d` is not expressible, by design.  `FormalRV/QParamSpec/QParam/GRAMMAR.md` §4
    declares array parameters total (*"indexed `T[e]`, total — `T[k]` defined ∀ k"*), and the
    interpreter's `ArrEnv` is `List (String × (Nat → Nat))` with no length at all.  A length
    operator would be a new `GExpr` constructor, which `GRAMMAR.md` deliberately excludes.

`hword` reads the table.  The line `∀ k < 2^d . T[k] < 2^W` parses (`SProp.allLt`, `GExpr.idx`, and
`holdsIn`'s `allLt` arm is literally `∀ x, x < b.eval … → holdsIn ((v,x) :: env) …`).
`FormalRV/QParamSpec/Parser.lean` conditions its `Err.specArrayRead` refusal on the file's `arrays`
line: a read of a declared array is admitted, an undeclared name is refused.  Both directions are
controls in `FormalRV/QParamSpec/ParserCheck.lean` ((ii), (ii-b), (ii-c)), differing in exactly one
header line.  `LookupW` below passes the real supplier `lookupAenv tbl`, not `[]`, since
`GExpr.eval`'s `.idx` arm silently returns `0` for an absent table.

The two names must agree, and nothing errors if they do not.  `LookupLegacy.prog` declares
`arrays  T`; `lookupAenv tbl = [("T", fun k => tbl.getD k 0)]`.  Both are the string `"T"`.  Were
they different, `aenv.find?` would return `none`, `.idx` would evaluate to `0`, and the clause
would read `∀ k < 2^d, 0 < 2^W` — true at every table, asserting nothing about it.
`lookup_requires.holds` at the real `aenv` is `Iff.rfl`-equal to
`… ∧ ∀ k, k < 2^d → tbl.getD k 0 < 2^W`. -/

/-! **`lookup_requires` — THE PARSED `requires` OF `FormalRV/Examples/Lookup/LookupLegacy.prog`**: eight of
the nine `W` clauses, as DATA.  The `Prop` appears only when `SProp.holds` is applied, in `LookupW`.
A `spec_def` cannot carry a `/-- … -/` docstring, hence this `/-! … -/`. -/
spec_def lookup_requires from "FormalRV/Examples/Lookup/LookupLegacy.prog" for "program"

/-- **THE PRECONDITIONS**, on the NUMBERS and on the TABLE.  Nine clauses; sharpenings 1–5 of the
module docstring are `hlen`, `hword`, `hstride`, `hd`/`hW` and the four band clauses.

The first conjunct is the PARSE (`hd`, `hW`, `hstride`, `hanc`, `hpos`, `hctrl`, `hdim`, `hword`,
in that order, the last read against `lookupAenv tbl`); the one that follows is the glue clause the
language cannot state (see §2's block).
Every field name survives as a theorem in §2b, at the SAME bare-variable type it had as a
`structure` field, so `hw.hdim` still elaborates and no consumer moved. -/
def LookupW (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Prop :=
  lookup_requires.holds dim (lookupEnv d W addrBase ancBase posBase posStride ctrl)
      (lookupAenv tbl)
    ∧ tbl.length = 2 ^ d

/-! ### §2b. The pin, and the nine field names the rest of the tree still uses

`LookupW_eq` is `Iff.rfl` — a DEFINITIONAL equality, not an equivalence — so the parsed
precondition is not merely equivalent to the one this lane always proved under, it IS it.

WHY THE ACCESSORS ARE STATED WITH THEIR ARITHMETIC TYPES AND NOT AS `h.1.1`, `h.1.2.1`, …  An
`obtain`/`.1` against `LookupW` takes its hypotheses' STATED types from the whnf of the parse,
which names `GExpr.eval (("dim", dim) :: lookupEnv …) [] …` rather than `d`.  Those are defeq, but
`omega` matches atoms SYNTACTICALLY, so a projection whose result feeds `omega` must go through
`(LookupW_eq …).mp` to recover the bare-variable spelling.  Doing it HERE, once, is what keeps
every downstream `hW.hanc`/`hW.hdim` site — including `FormalRV/QParamSpec/LookupStructure.lean`'s —
untouched.

ONE CONSTRUCTION SHAPE HAD TO MOVE: `{ hd := …, hW := … }` structure-instance syntax does not
apply to a `def`, so the three sites that used it now call `LookupW.mk`, which takes the same nine
proofs in the same order. -/

/-- **THE PIN: THE PARSED PRECONDITION IS THE ONE THIS LANE ALWAYS PROVED UNDER.**  `Iff.rfl`.
    Edit the `.prog` `requires` line and this breaks. -/
theorem LookupW_eq (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) :
    LookupW tbl dim d W addrBase ancBase posBase posStride ctrl ↔
      ((1 ≤ d ∧ 1 ≤ W ∧ 1 ≤ posStride ∧ addrBase + d ≤ ancBase ∧ ancBase + d ≤ posBase
          ∧ posBase + posStride * W ≤ ctrl ∧ ctrl + 2 ^ d ≤ dim
          ∧ ∀ k, k < 2 ^ d → tbl.getD k 0 < 2 ^ W)
        ∧ tbl.length = 2 ^ d) := Iff.rfl

/-- The nine clauses, in the old FIELD order — the `structure`'s constructor, as a theorem. -/
theorem LookupW.mk {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (hd : 1 ≤ d) (hW : 1 ≤ W) (hlen : tbl.length = 2 ^ d)
    (hword : ∀ k, k < 2 ^ d → tbl.getD k 0 < 2 ^ W) (hstride : 1 ≤ posStride)
    (hanc : addrBase + d ≤ ancBase) (hpos : ancBase + d ≤ posBase)
    (hctrl : posBase + posStride * W ≤ ctrl) (hdim : ctrl + 2 ^ d ≤ dim) :
    LookupW tbl dim d W addrBase ancBase posBase posStride ctrl :=
  (LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mpr
    ⟨⟨hd, hW, hstride, hanc, hpos, hctrl, hdim, hword⟩, hlen⟩

/-- `1 ≤ d` — at `d = 0` there is ONE address, no ancilla and no measurement, so the coherent
    claim has no cross-branch content (`d_zero_is_a_real_degeneracy`). -/
theorem LookupW.hd {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : 1 ≤ d :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.1

/-- `1 ≤ W` — at `W = 0` the read writes nothing and the circuit does not depend on the table at
    all (`W_zero_is_table_blind`). -/
theorem LookupW.hW {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : 1 ≤ W :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.1

/-- **THE ARITY REFUSAL.**  A table of length `≠ 2^d` is REFUSED, not zero-padded.
    GLUE — see §2: the grammar declares arrays TOTAL and has no length operator. -/
theorem LookupW.hlen {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : tbl.length = 2 ^ d :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).2

/-- **THE WORD-WIDTH REFUSAL.**  Every entry fits the target band; otherwise `S`'s `y ⊕ T[k]`
    would have to read `y ⊕ (T[k] mod 2^W)`.
    GLUE — see §2: it parses as `∀ k < 2^d . T[k] < 2^W`, and the parser then refuses the array
    read with `Err.specArrayRead`. -/
theorem LookupW.hword {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) :
    ∀ k, k < 2 ^ d → tbl.getD k 0 < 2 ^ W :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.2.2.2.2

/-- The word-bit map `i ↦ posBase + posStride·i` is injective on `[0, W)`. -/
theorem LookupW.hstride {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : 1 ≤ posStride :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.1

/-- Address band `[addrBase, addrBase + d)` below the ancillas. -/
theorem LookupW.hanc {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) :
    addrBase + d ≤ ancBase :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.1

/-- Ancilla band `[ancBase, ancBase + d)` below the target. -/
theorem LookupW.hpos {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) :
    ancBase + d ≤ posBase :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.2.1

/-- The strided target span below the held control wire. -/
theorem LookupW.hctrl {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) :
    posBase + posStride * W ≤ ctrl :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.2.2.1

/-- **…and everything — QUBITS *AND* RECORDS — inside `dim`.**

    The clause covers the record band, not only `ctrl < dim`.  `Circ` keeps record slots and
    qubit wires in one index space, the program's record base is its own qubit width `ctrl + 1`
    (`lookupEnv`), and the release writes `2^d − 1` slots — so the band is `[ctrl+1, ctrl+2^d)`
    and the register must reach `ctrl + 2^d`.  At seven layouts, `d = 1..4`, the required width
    is exactly `dim ≥ ctrl + 2^d`, and at each the record band is disjoint from every qubit band.

    Nothing else catches an undersized `dim`.  `Circ.toBaseCom`'s `.measure` arm emits
    `Com.meas (off + q.eval …) …` with no comparison against `dim`, so a record slot above the
    width does not make the lowering `none` — it silently names an out-of-range wire.

    Hence the demo column is at `dim = 5` (`3 + 2^1`), and `lookupNfalse`'s three refused
    configurations at `dim = 10` (`6 + 2^2`): at smaller widths `LookupW` is not inhabited and
    every `lookupS`-shaped negative control would be vacuously true. -/
theorem LookupW.hdim {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : ctrl + 2 ^ d ≤ dim :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.2.2.2.1

/-- `W` in the record's shape, at a FIXED address width `d` and table `tbl` (residual (a)).  Off the
eight-name shape the predicate is `False`, so no obligation below is ever read at an environment the
program was not written for. -/
def lookupW (d : Nat) (tbl : List Nat) (dim : Nat) (env : VarEnv) : Prop :=
  ∃ W addrBase ancBase posBase posStride ctrl : Nat,
    env = lookupEnv d W addrBase ancBase posBase posStride ctrl
      ∧ LookupW tbl dim d W addrBase ancBase posBase posStride ctrl

/-! ## §3. THE CIRCUIT-FREE OBJECT — the ideal coherent load

`SPEC_NORM.md` rule 2: no spec names a reference CIRCUIT.  Everything below is built from `Nat`
bit operations and the shipped `f_to_vec`; not one line mentions a second circuit. -/

/-- The wire carrying word bit `i` of the loaded word. -/
def posAt (posBase posStride i : Nat) : Nat := posBase + posStride * i

/-- `some i` when wire `w` carries word bit `i`, else `none`.  Well-defined as the load's inverse
only when `posAt` is injective on `[0, W)`, which is `LookupW.hstride`. -/
def wordBitAt (posBase posStride W w : Nat) : Option Nat :=
  (List.range W).find? (fun i => posAt posBase posStride i == w)

/-- XOR the low `W` bits of `x` into the target band, leaving every other wire alone. -/
def xorWord (posBase posStride W x : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun w =>
    match wordBitAt posBase posStride W w with
    | some i => xor (f w) (x.testBit i)
    | none   => f w

/-- Write address `k` into the contiguous band `[addrBase, addrBase + d)`, LITTLE-ENDIAN: wire
`addrBase + i` carries bit `i`.  The endianness is not a convention here — it is forced: the
recursion splits on `addrBase + (d−1)` and adds `2^(d−1)` to the covered constant
(`GidneyPrograms.lean:296-303`). -/
def writeAddr (addrBase d k : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun w => if addrBase ≤ w ∧ w < addrBase + d then k.testBit (w - addrBase) else f w

/-- **ONE ADDRESS BRANCH OF THE IDEAL LOAD.**  The address band still reads `k`, the target band
has been XORed with `T[k]`, the ancillas are untouched, and the held control wire is `|1⟩` — which
it is, because `X(ctrl)` is never undone (sharpening 7). -/
def loadAt (tbl : List Nat) (d W addrBase posBase posStride ctrl k : Nat) (f : Nat → Bool) :
    Nat → Bool :=
  setBit (xorWord posBase posStride W (tbl.getD k 0) (writeAddr addrBase d k f)) ctrl true

/-- The density operator of a pure state given by an amplitude vector.  NOT a second rail:
`pureVec_is_pureOf` proves it IS the shipped `CircTwoRailBridge.pureOf` at a basis vector, by
`rfl`.  It is needed because `pureOf` takes a BASIS STATE, and the whole content of `S` is what
happens to a SUPERPOSITION. -/
noncomputable def pureVec (dim : Nat) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) : DensityMat dim :=
  ψ * ψᴴ

/-- The input: an arbitrary superposition over the `2^d` addresses, on an arbitrary basis state of
every other wire.  No normalisation hypothesis: both sides of `S` are homogeneous of degree two
in `α`, so the normalised and unnormalised readings are equivalent, and the unnormalised one has no
`∑ |α k|² = 1` side condition for a proof to lean on. -/
noncomputable def inVec (dim d addrBase : Nat) (α : Nat → ℂ) (f : Nat → Bool) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range (2 ^ d), α k • f_to_vec dim (writeAddr addrBase d k f)

/-- The ideal output: the SAME amplitudes on the loaded branches.  `α` is untouched — that is
linearity, and it is the content of the line. -/
noncomputable def outVec (tbl : List Nat) (dim d W addrBase posBase posStride ctrl : Nat)
    (α : Nat → ℂ) (f : Nat → Bool) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range (2 ^ d),
    α k • f_to_vec dim (loadAt tbl d W addrBase posBase posStride ctrl k f)

/-- **THE INPUT-STATE PRECONDITION** (sharpening 6): the `d` unary ancillas, the held control wire
AND the `2^d − 1` record slots arrive in `|0⟩`.  A hypothesis of `S` and `A` because `GadgetSpec.W`
has no state argument.

The third clause narrows `lookupS`/`lookupS_recorded`/`lookupA` (none of the three is proved),
and it is needed: the X-basis measured AND-uncompute XORs its outcome into the record slot, so a
slot that does not start at `|0⟩` carries the wrong outcome and the `cif` correction fires on the
wrong branch.  That is the `hclear` hypothesis of `RecordedRelease.ff_mxAtCell_records_and_releases`,
whose docstring marks it load-bearing; without it `S` is false for a reason unrelated to the
algorithm.

The band is `[ctrl+1, ctrl+2^d)` because the record base is the program's qubit width `ctrl + 1`.
`LookupW.hdim` puts that band inside `dim`; this clause puts it in `|0⟩`.  Both are needed —
`hdim` alone leaves the slots defined but arbitrary. -/
def cleanInput (d ancBase ctrl : Nat) (f : Nat → Bool) : Prop :=
  (∀ i, i < d → f (ancBase + i) = false) ∧ f ctrl = false
    ∧ (∀ j, j < 2 ^ d - 1 → f (ctrl + 1 + j) = false)

/-- The state is supported in the `b`-eigenspace of wire `q`: `P ρ Pᴴ = ρ`.  The `outcomeProb`
shape (`CircBornRail.lean:49`), so `A` and the Born read-off speak the same projector. -/
def SupportedAt (dim q : Nat) (b : Bool) (ρ : DensityMat dim) : Prop :=
  proj q dim b * ρ * (proj q dim b)ᴴ = ρ

/-! ## §4. `S` — the semantic action, on the canonical path.

Read §4-bis first: the record's `S` field is `lookupS_recorded`, not the `lookupS` of this
section.  `lookupS` is kept, unweakened, as a refuted statement: it is the target of four
refutations (`lookupS_fails_at_the_old_lowering`, `lookupS_fails_at_the_old_lowering_const`,
`LookupStructure.lookupS_fails_at_the_shipped_lowering`,
`LookupStructure.lookupS_holds_is_refuted_at_demoTbl`).  It is not a field of `lookupSpec`, not a
hypothesis of any slot-pin, and not an alternative `S`. -/

/-- **The coherent load, rank-one — refuted for the shipped program.**
For every amplitude vector `α` over the `2^d` addresses
and every clean surrounding basis state `f`:

    c_eval C ( |ψ⟩⟨ψ| )  =  |φ⟩⟨φ|,    |ψ⟩ = Σ_k α_k |k, y⟩,  |φ⟩ = Σ_k α_k |k, y ⊕ T[k]⟩

∀ `dim`, ∀ the whole layout, ∀ `α`, ∀ `f` — and, through the record's `(d, tbl)` index, ∀ address
width and ∀ table.

**Why this shape and not a per-`k` one.**  Taking `α` supported at a single `k` gives exactly the
prose's per-address statement, which a CLASSICAL loader also satisfies; the content is the
off-diagonal terms, and they appear here because the equation is between two RANK-ONE operators.
A channel that maps this family of pure states to those pure states IS the load unitary — the
statement pins amplitudes, not just probabilities, so a phase-dependent loader does not satisfy it
either.

It is unsatisfiable by the shipped program; read `lookupS_recorded` below before using it.
`Circ.toBaseCom` honours `Circ.measure`'s record index, and `Circ` keeps record slots and qubit
wires in one index space, so Gidney's X-basis release leaves its outcome on a wire of the same
register: the output is a rank-two cq state, two half-weight branches carrying the same data label
and differing exactly on the record wire.  The equation above asks for a rank-one density whose
record wire reads `f`, so no recording release satisfies it.  That is a fact about the spec, not a
defect of the program — the receipt is what Gidney's measured uncompute is for.

It is kept, unweakened, because §10a-bis refutes it of the superseded program (a Z-basis release
fails it for a different reason — it collapses the address), and it is the `dim`-marginal
statement any record-sliced reading must reduce to once the record band is traced out.
`lookupS_recorded` is the reading a correct recording program can satisfy, and the record carries
it: `LookupObligations.S_holds`, `lookupSpec.S`, `lookup_S`, `lookupA_pointwise`,
`lookup_A_holds_of_S`, `lookupSpec_fourSlotsFilled` and `lookupSpec_fiveSlotsFilled` all take
`lookupS_recorded`, since a hypothesis `lookupS_holds_is_refuted_at_demoTbl` proves uninhabited
would make every consequence true for free. -/
def lookupS (d : Nat) (tbl : List Nat) : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C =>
    ∀ W addrBase ancBase posBase posStride ctrl : Nat,
      env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
      LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
      ∀ (α : Nat → ℂ) (f : Nat → Bool), cleanInput d ancBase ctrl f →
        c_eval C (pureVec dim (inVec dim d addrBase α f))
          = pureVec dim (outVec tbl dim d W addrBase posBase posStride ctrl α f)

/-! ### §4-bis. `S`, record-sliced — the reading a recording release can satisfy

`lookupS` above is unsatisfiable by a recording release.  The X-basis measured AND-uncompute
performs `2^d − 1` measurements (one per node of the unary-iteration tree: `Circ.measSlots` of the
elaborate is `[ctrl+1, ctrl+2, …, ctrl+2^d−1]` at `d = 1, 2, 3`; §10b), and each one leaves its
outcome on a wire of the same register.  So the output is not `pureVec (outVec …)`; it is the sum
over the `2^(2^d−1)` record patterns of the coherent load carrying that pattern, each at weight
`2^{−(2^d−1)}`.

The data content is unweakened.  Every summand is a rank-one `pureVec (outVec …)` with the same
`α` — amplitudes, phases and cross-address coherences intact — and the summands differ only on the
record band.  That is `RecordedRelease` §4's shape (*"the DATA label `g` is literally the SAME term
in both summands — the two branches agree everywhere except the record wire, so there is no data
decoherence"*) summed over the band instead of over one wire.  A decoherent loader still fails it:
`oldChannel_is_the_mixture`'s output has two summands differing on the address and target wires,
which no record pattern can produce.

The uniform weight is part of what must be proved, not something this file has measured.  At
`d = 1` there is exactly one measurement and `RecordedRelease.h_branch_density` gives each branch
weight `½` outright.  At `d ≥ 2` the `2^d − 1` X-basis measurements sit on different tree nodes and
the claim that every record pattern carries `2^{−(2^d−1)}` is the natural reading, stated here so a
proof has to hit it; no `#guard` below checks it.

Well-formedness.  The record band is disjoint from the qubit bands structurally (the record base is
the program's qubit width `ctrl + 1`) and inside `dim` by `LookupW.hdim`'s `ctrl + 2^d ≤ dim`;
`cleanInput`'s third clause puts it in `|0⟩`.  The record-pattern write is
`writeAddr (ctrl + 1) (2^d − 1) r f`, at the band the release writes (`[ctrl+1, ctrl+2^d)`, §10b).

This `def` is the record's `S` field — `lookupSpec.S`, `LookupObligations.S_holds`, `lookup_S`, and
the `hS` hypothesis of every slot-pin.  It is open, not proved, and it is not vacuous at `d ≥ 1`:
`lookupS_recorded_fails_at_the_old_lowering` (§10a-bis) proves it false of the superseded Z-basis
release at `(d, tbl) = (1, demoTbl)`, a point where `lookupW` is inhabited (`lookupW_is_inhabited`),
unlike `d = 0` where it is empty (`lookupW_at_d_zero_is_empty`). -/
def lookupS_recorded (d : Nat) (tbl : List Nat) : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C =>
    ∀ W addrBase ancBase posBase posStride ctrl : Nat,
      env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
      LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
      ∀ (α : Nat → ℂ) (f : Nat → Bool), cleanInput d ancBase ctrl f →
        c_eval C (pureVec dim (inVec dim d addrBase α f))
          = ∑ r ∈ Finset.range (2 ^ (2 ^ d - 1)),
              ((1 : ℂ) / 2 ^ (2 ^ d - 1)) •
                pureVec dim (outVec tbl dim d W addrBase posBase posStride ctrl α
                  (writeAddr (ctrl + 1) (2 ^ d - 1) r f))

/-- **THE STRICTLY WEAKER PER-ADDRESS READING, STATED SO THAT IT CANNOT BE SUBSTITUTED SILENTLY.**

This is what a basis-state proof delivers, and what a classical loader satisfies.  It follows from
`lookupS` by taking `α` the indicator of `k`.  It is NOT a field of the record and NOT an
alternative `S`; it is here so that a later hand proving it cannot present it as §4. -/
def lookup_S_classical (d : Nat) (tbl : List Nat) : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C =>
    ∀ W addrBase ancBase posBase posStride ctrl : Nat,
      env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
      LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
      ∀ (k : Nat), k < 2 ^ d → ∀ f : Nat → Bool, cleanInput d ancBase ctrl f →
        c_eval C (pureOf dim (writeAddr addrBase d k f))
          = pureOf dim (loadAt tbl d W addrBase posBase posStride ctrl k f)

/-! ## §5. `A` — ANCILLA CLEANLINESS.  Its own line, never folded into `S` (`SPEC_NORM.md` §3).

THE IRONY WAS THE LESSON, AND IT IS WORTH KEEPING NOW THAT IT NO LONGER BITES.  While the
release was `Circ.mz`, `A` was expected TRUE precisely BECAUSE of the measurement that made `S`
FALSE: a Z-basis reset forces the ancilla to `|0⟩` deterministically.  A gadget can be perfectly
clean and still destroy the interference its caller depends on — which is why `A` is never allowed
to stand in for `S`.  The corrected X-basis release is clean AND coherent
(`demoLab5_released_is_the_load` gives both at once), so on the shipped program `A` is once again a
consequence of `S` rather than an independent guarantee.

BUT THE CONVERSE DOES NOT HOLD HERE, AND THE NORM'S WORDING WOULD MISLEAD.  `S` DOES stand in for
`A` on this gadget: `lookupS` logically implies all three `A` clauses (see `lookupA`'s docstring for
the band argument).  `A` is a separate line because of PLACEMENT — no value proof would detect its
failure IN GENERAL — not because it is independent of the `S` actually written here.  Its content is
real only because `S` is not yet proved in general. -/

/-- **`A` — THREE CLAUSES, AND THE THIRD IS THE HONESTY.**

* `A1` — every unary-iteration ancilla `ancBase + i`, `i < d`, is returned to `|0⟩`, for EVERY input
  of the `S` family (not merely from the all-zero state).
* `A2` — the borrowed control wire ends in `|1⟩`.
* `A3` — **AND IT IS NOT `|0⟩`.**  `X(ctrl)` is never undone, so the caller gets the wire back
  DIRTY.  `SPECS.md` §4's `A` line does not mention this wire at all; `A3` is what makes the
  omission refutable rather than rhetorical.  Its hypothesis `∃ k < 2^d, α k ≠ 0` is not decoration:
  at `α = 0` the state is the zero matrix and every support claim holds trivially.
  **AND `A3` IS NOT AN INDEPENDENT GUARD** — the same honesty `FormalRV/QParamSpec/DJ.lean` records
  about its own `A3`.  Given `A2` and a non-zero state, `A3` follows (a state cannot be supported in
  both eigenspaces of one wire).  It is kept for its documentary role — deleting it is what a
  "tidying" hand would have to do — and must not be counted as a third independent clause.

Support-in-the-eigenspace rather than a partial trace: a state supported in the range of a rank-one
`P` on one wire IS that wire's pure state tensored with the rest.

**The `∃ C` conjunct is not decoration.**  Without it this field is `∀ C, lowering = some C → …`,
which is true the moment the lowering is `none` — `LoweringCert` D1 (`none = none`) on the `A`
line.  Inside the record that hole is plugged from outside, by `GadgetSpec.lowers`; but `lookup_A`
(§10a) is the object `SPEC_NORM.md` §7 names, and it is stated standalone, so it carries its own
witness the way `lookup_W` carries its own.

**AND `A` IS NOT LOGICALLY INDEPENDENT OF `S` — THE HEADER'S "NEVER FOLDED INTO `S`" IS ABOUT
PLACEMENT, NOT ABOUT CONTENT.**  Given `LookupW` (`hanc`, `hpos`, `hctrl`) and `cleanInput`, the
ideal output `loadAt tbl d W addrBase posBase posStride ctrl k f` is `false` at every `ancBase + i`
(`i < d`) and `true` at `ctrl`, FOR EVERY `k` — `writeAddr` touches only `[addrBase, addrBase+d)`,
`xorWord` only the strided target band, and `setBit` only `ctrl`, and the layout clauses put those
three bands strictly below `ancBase`, above `ancBase+d` and at `ctrl` respectively.  So `lookupS`
IMPLIES `A1`, `A2` and (with a non-zero state) `A3`: a discharge of `S_holds` would give `A_holds`
for free.  `A` earns its own line here only because `S` is FALSE for this program — which is the
strongest possible argument for the norm's rule, and the honest way to record it.  Do NOT read the
three clauses as three independent guarantees. -/
def lookupA (d : Nat) (tbl : List Nat) (dim : Nat) (env : VarEnv) : Prop :=
  ∀ W addrBase ancBase posBase posStride ctrl : Nat,
    env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
    LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
    (∃ C : BaseCom dim,
        lookupLower tbl dim d W addrBase ancBase posBase posStride ctrl = some C)
    ∧ (∀ C : BaseCom dim,
        lookupLower tbl dim d W addrBase ancBase posBase posStride ctrl = some C →
        ∀ (α : Nat → ℂ) (f : Nat → Bool), cleanInput d ancBase ctrl f →
          (∀ i, i < d →
              SupportedAt dim (ancBase + i) false
                (c_eval C (pureVec dim (inVec dim d addrBase α f))))
          ∧ SupportedAt dim ctrl true (c_eval C (pureVec dim (inVec dim d addrBase α f)))
          ∧ ((∃ k, k < 2 ^ d ∧ α k ≠ 0) →
              ¬ SupportedAt dim ctrl false (c_eval C (pureVec dim (inVec dim d addrBase α f)))))

/-! ## §6. `R` — RESOURCE.  An INDEPENDENT path: nothing in this section mentions `BaseCom`,
`c_eval` or a matrix, and nothing in §3–§5 mentions `Cost`.  They share `lookupProg` and nothing
else.

`lookupRcount` does not go through `elabAt`.  Its entry point is `Circ.pevalAt`, which inlines the
`call` and leaves loops symbolic; `Circ.instantiate` would unroll the leaf loop and turn the claim
into a measurement at one `W`.  `lookupRdepth` does go through `elabAt`, because the layer model
has no symbolic form; see its own docstring. -/

/-- Compile-time-known parameters for costing.  **`d` IS HERE AND `W` IS NOT**, and that split is
the whole design: `d` is the RECURSION guard (`Norm.lean:168` names this case), `W` is the LOOP
bound.  `rknown_must_carry_d` (§8) compiles the necessity of the first half; the second half is
visible in `lookupRcount`, which quantifies over `W`. -/
def lookupRknown (d : Nat) : VarEnv := [("d", d)]

/-- Call-inlining fuel for `pevalAt`.  Unrelated to `lookupFuel`: that one elaborates, this one does
not.  Same linear law, same reason (the recursion is a `call`). -/
def lookupRfuel (d : Nat) : Nat := 6 * d + 10

/-- Set bits of `x` BELOW `W` — the leaf's own `CX` count for one table row. -/
def wordPop (W x : Nat) : Nat := ((List.range W).filter (fun i => x.testBit i)).length

/-- The table's total set-bit count inside the word window — the ONLY place the cost depends on the
data, and the reason `R` is not table-blind. -/
def tablePop (d W : Nat) (tbl : List Nat) : Nat :=
  ((List.range (2 ^ d)).map (fun k => wordPop W (tbl.getD k 0))).foldl (· + ·) 0

/-- **THE CLOSED FORM**, in the repo's shipped `Cost` vector, and it is NOT the prose's number
(sharpening 8).

The unary tree has `2^d − 1` internal nodes and `2^d` leaves.  Each internal node is one `CCX`
(`{t := 7, toff := 1}`), two `CX` and one measure-and-reset (`measure` + `cif (X)`), i.e. `3`
Clifford and `1` measurement.  Plus the program's own `X(ctrl)`.  Each leaf emits one `CX` per set
bit of its row inside the window.

The `2^d − 1` factors are ℕ-truncated ON PURPOSE: at `d = 0` the same expression gives `0`
Toffoli and `0` measurements, which is exactly the degeneracy `LookupW.hd` excludes — so ONE
expression covers every `d`.  Pinned in §10b by `#guard` at EIGHT points on `Circ.cost?` of the
elaborate and FOUR more on the symbolic rail — evaluator-checked, not kernel-checked.  (The
earlier text said "twelve points in §8"; §8 contains exactly two cost facts,
`d_zero_is_a_real_degeneracy` and `W_zero_is_table_blind`.) -/
def lookupCost (d W : Nat) (tbl : List Nat) : Cost :=
  { t     := 7 * (2 ^ d - 1)
  , toff  := 2 ^ d - 1
  , cliff := 7 * (2 ^ d - 1) + 1 + tablePop d W tbl
  , rot   := 0
  , meas  := 2 ^ d - 1 }

/-- `R_count` in the record's shape: the predicate the symbolic cost expression must satisfy.

∀-parametric in the WORD WIDTH — one `CostExpr` covering every `W`, not a measurement at one
size.  The ∀ over the LAYOUT is a much weaker thing than it looks: `Circ.costN?`/`costSymN` never
read a wire index, so no correct `ce` can fail it.  What it buys is a refusal: a `ce` that read
`posBase` or `ctrl` could not satisfy it.  It is not ∀ in `d`: the environment is `lookupEnv d …`,
which binds `"d"` to the record's own `d`.  That is not cosmetic — the `CostExpr` produced by
`pevalAt` still contains free occurrences of `d` inside the table indices, so evaluating it at an
environment binding a different `d` gives a different and wrong number (`rknown_must_carry_d`,
second conjunct).  The ∀-`d` reading is `lookup_R_count_at_every_d` (§10), proved as
`lookup_R_count_at_every_d_holds` (`Examples/Lookup/Resource.lean`); `lookupRdepth` has a
different obstruction (§11). -/
def lookupRcount (d : Nat) (tbl : List Nat) (ce : CostExpr) : Prop :=
  ∀ W addrBase ancBase posBase posStride ctrl : Nat,
    ce.eval (lookupEnv d W addrBase ancBase posBase posStride ctrl) (lookupAenv tbl)
      = lookupCost d W tbl

/-- **`R` DEPTH IS A PARALLELISM CLAIM**, and here the claim is that there is NONE (sharpening 9):
the Toffoli depth EQUALS the Toffoli count and no layer ever holds two gates, because every `CCX` of
the unary tree is controlled by the ancilla its parent just wrote, and the ancilla at level `j` is
SHARED by every subtree at that level.  Model: `Layering.toffoliDepth` / `maxLayerWidth` (Cliffords
propagate ready-times but occupy no layer) — the same pair as `ExG_NestedShape.nested_R_depth`.

This field goes through `elabAt`.  `lookupElab` is `elabAt`, i.e. `Circ.instantiate`, which
unrolls the leaf `forRange "j" 0 W` at each concrete `W`.  So the depth line is a ∀-quantified
family of measurements on instantiated circuits, not a symbolic walk — what `SPEC_NORM.md`'s `R`
rule and `Norm.lean` forbid, and the opposite of what `lookupRcount` does.  It is a weakening, and
it is structural rather than chosen: `Layering.opSupports` has no symbolic form — it returns `none`
on a `.call` and evaluates every loop bound with `hi.eval env aenv`, so there is no object between
`pevalAt` and a ground circuit for it to consume.  Repointing it at
`Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d) lookupProg` is not
verified.  §11.

The non-vacuity conjunct.  `Layering.supportsOf` is `(opSupports …).getD []`, so a failed walk
yields `layerWidths = []`, hence `toffoliDepth = 0` and `maxLayerWidth = 0` — exactly the pair this
claims at `d = 0` (`2^0 − 1 = 0`), where `lookupRdepth` carries no `LookupW` hypothesis to exclude
it.  So `(opSupports … ).isSome = true` is a conjunct, as in Grover's `groverRdepth` and
MeasAdder's `measAdder_R_depth` — one spelling of the non-vacuity guard across three exercises.  It
strengthens the obligation, which is the permitted direction (`SPEC_NORM.md` rule 8 forbids
weakening).  The walk succeeds on the real elaborate at
`(d,W) ∈ {(1,1),(1,2),(2,1),(2,2),(3,2),(0,2)}` — including `d = 0` — and is refused on the
unelaborated `lookupProg`, so the clause is satisfiable and not free (§10b). -/
def lookupRdepth (d : Nat) (tbl : List Nat) : Prop :=
  ∀ W addrBase ancBase posBase posStride ctrl : Nat,
    (opSupports (lookupEnv d W addrBase ancBase posBase posStride ctrl) (lookupAenv tbl) 0 [] []
        (lookupElab tbl d W addrBase ancBase posBase posStride ctrl)).isSome = true
      ∧ toffoliDepth (lookupEnv d W addrBase ancBase posBase posStride ctrl) (lookupAenv tbl)
          (lookupElab tbl d W addrBase ancBase posBase posStride ctrl) = 2 ^ d - 1
      ∧ maxLayerWidth (lookupEnv d W addrBase ancBase posBase posStride ctrl) (lookupAenv tbl)
          (lookupElab tbl d W addrBase ancBase posBase posStride ctrl) ≤ 1

/-! ## §7. `N` — NON-VACUITY.  Guards everything above. -/

/-- The demo table: `d = 1`, `W = 1`, `T[0] = 0`, `T[1] = 1`.  The smallest table on which the read
is address-DEPENDENT — the two rows differ, so a loader that ignored the address cannot pass. -/
def demoTbl : List Nat := [0, 1]

/-- The demo layout at `dim = 5`: address `0`, ancilla `1`, target `2`, held control `3`, and the
RECORD slot `4 = ctrl + 1`, as `LookupW.hdim`'s `ctrl + 2^d ≤ dim` requires; the fifth wire is the
record, not a qubit, and `Circ` keeps both in one index space. -/
def demoEnv : VarEnv := lookupEnv 1 1 0 1 2 1 3

/-- The demo input at address `k`: everything `|0⟩` except the address band. -/
def demoIn (k : Nat) : Nat → Bool := writeAddr 0 1 k (fun _ => false)

/-- **A STATE THE GADGET MOVES** — and it is an `∃`, so it asserts the lowering EXISTS, and it
names TWO inputs, so it cannot be discharged by a claim about a single point.

At address `0` the target reads `0` (row `T[0] = 0`); at address `1` it reads `1` (row `T[1] = 1`).
That is movement AND address dependence in one statement, on the shipped Born read-off. -/
def lookupNmoves : Prop :=
  ∃ C : BaseCom 5,
    lookupLower demoTbl 5 1 1 0 1 2 1 3 = some C
      ∧ outcomeProb 5 (c_eval C (pureOf 5 (demoIn 0))) 2 true = 0
      ∧ outcomeProb 5 (c_eval C (pureOf 5 (demoIn 1))) 2 true = 1

/-- **FIVE NAMED CONFIGURATIONS WHERE THE SPEC WOULD BE CONTENT-FREE**, as a DISJUNCTION — so
`N_refuted` must refute all five, not merely the easiest.

1. **THE CALLS MUST BE RESOLVED.**  `comReady` of the UNELABORATED program says `Circ.toBaseCom`
   would accept it.  It is false — `lookupProg` is a `.call` tree — which is what makes
   `lookupFuel` load-bearing rather than decorative.
2. **THE ARITY TRAP.**  `W` accepting the three-row table `[1,2,3]` at `d = 2`.  It must not:
   `short_table_is_indistinguishable` shows the language CANNOT tell that table from `[1,2,3,0]`,
   so if `W` admitted it the spec would be provable of the wrong circuit.
3. **THE STRIDE TRAP.**  `W` accepting `posStride = 0`, where every word bit XORs onto one wire.
4. **THE WORD TRAP.**  `W` accepting the over-wide row `5` at `W = 2`, whose bit 2 is dropped.
5. **THE COUNT MUST SEE THE TABLE.**  `lookupCost 1 1 [1,1] = lookupCost 1 1 [0,0]` says the
   resource line is table-blind.  It is false — the two differ by two Cliffords — which is what
   stops `R` from being a claim about the tree alone.

ATTRIBUTABLE: 2, 3 and 4 use ONE configuration each, differing from an admissible one in exactly
the clause named (`lookupW_refusals_are_attributable`). -/
def lookupNfalse : Prop :=
  lookupProg.comReady = true
    ∨ LookupW [1, 2, 3] 10 2 2 0 2 4 1 6
    ∨ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 0 6
    ∨ LookupW [5, 2, 3, 0] 10 2 2 0 2 4 1 6
    ∨ lookupCost 1 1 [1, 1] = lookupCost 1 1 [0, 0]

/-! ## §8. THE COMPILED CONTROLS — the only proofs in this file.

Every one is a fact the statements above depend on, compiled so that the resource closed form, the
fuel law, the three truncation traps, the two degeneracies and the two residuals cannot drift into
prose.

The two censuses below are `Nat`-valued SYNTACTIC walks used ONLY by the `#guard`s and by
`lookup_release_measures_the_address`.  They appear in no obligation, define no semantics and no
cost model, and evaluate index expressions with EMPTY environments — sound because they are only
ever applied to a GROUND elaborate (`lookup_fuel_threshold`). -/

/-- Which wires does a ground program MEASURE (computational basis)? -/
def measuredWires : Circ → List Nat
  | .measure q _ => [q.eval [] []]
  | .seq a b     => measuredWires a ++ measuredWires b
  | .ite _ a b   => measuredWires a ++ measuredWires b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => measuredWires b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measuredWires b
  | _            => []

/-- The control PAIR of every `CCX` whose target is wire `w`, in a ground program. -/
def ccxControlsOn (w : Nat) : Circ → List (Nat × Nat)
  | .CCX a b c   => if c.eval [] [] == w then [(a.eval [] [], b.eval [] [])] else []
  | .seq a b     => ccxControlsOn w a ++ ccxControlsOn w b
  | .ite _ a b   => ccxControlsOn w a ++ ccxControlsOn w b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => ccxControlsOn w b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => ccxControlsOn w b
  | _            => []

/-- **PROVED — `pureVec` IS THE SHIPPED `pureOf`, NOT A SECOND RAIL.**  By `rfl`. -/
theorem pureVec_is_pureOf (dim : Nat) (f : Nat → Bool) :
    pureVec dim (f_to_vec dim f) = pureOf dim f := rfl

/-- **PROVED — THE UNELABORATED PROGRAM IS NOT `comReady`** (disjunct 1 of `lookupNfalse`). -/
theorem lookupProg_is_not_comReady : lookupProg.comReady = false := by rfl

/-- **PROVED — `W` IS SATISFIABLE, AND AT THE POINT `N` USES.**  `LoweringCert`'s lesson: a
precondition nothing can meet blocks every defect by blocking everything.  This is exactly
`lookupNmoves`'s configuration. -/
theorem lookupW_is_inhabited :
    LookupW demoTbl 5 1 1 0 1 2 1 3 ∧ lookupW 1 demoTbl 5 demoEnv :=
  have h : LookupW demoTbl 5 1 1 0 1 2 1 3 :=
    LookupW.mk (by omega) (by omega) (by norm_num [demoTbl])
      (by intro k hk; interval_cases k <;> norm_num [demoTbl])
      (by omega) (by omega) (by omega) (by omega) (by norm_num)
  ⟨h, ⟨1, 0, 1, 2, 1, 3, rfl, h⟩⟩

/-- **PROVED — AND THE THREE REFUSALS ARE ATTRIBUTABLE.**  Each configuration differs from an
admissible one in exactly ONE clause, so `lookupNfalse`'s disjuncts 2–4 are caused by the clause
named and not by a pile-up.  (`negative-control-must-be-attributable`.) -/
theorem lookupW_refusals_are_attributable :
    ¬ LookupW [1, 2, 3] 10 2 2 0 2 4 1 6
      ∧ ¬ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 0 6
      ∧ ¬ LookupW [5, 2, 3, 0] 10 2 2 0 2 4 1 6
      ∧ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 1 6 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have := h.hlen; norm_num at this
  · have := h.hstride; omega
  · have := h.hword 0 (by norm_num); norm_num at this
  · exact LookupW.mk (by omega) (by omega) (by norm_num)
            (by intro k hk; interval_cases k <;> norm_num)
            (by omega) (by omega) (by omega) (by omega) (by norm_num)

/-- **PROVED — THE COUNT SEES THE TABLE** (disjunct 5 of `lookupNfalse`).  Two one-bit tables at
`d = 1, W = 1` differ by two Cliffords, so no table-blind cost expression can satisfy
`lookupRcount`. -/
theorem lookupCost_sees_the_table :
    (lookupCost 1 1 [1, 1]).cliff = 10 ∧ (lookupCost 1 1 [0, 0]).cliff = 8 := by
  constructor <;> rfl

/-- **PROVED — `N_refuted`.  All five named configurations are false, so this is not an
obligation.**

`lookupSpec` supplies `N_refuted` itself from this theorem, so `LookupObligations` has seven
fields (§9: `lowers`, `loopsLive`, `S_holds`, `A_holds`, `R_holds`, `R_depth_holds`,
`N_moves_holds`).  A record that claims to owe more than it does makes `lookupSpec` look further
from applicable than it is.

The five disjuncts are discharged one theorem each, and this assembles them.

* (1) `lookupProg_is_not_comReady` — the unelaborated program is not `comReady`.
* (2)(3)(4) `lookupW_refusals_are_attributable` — the arity, stride and word traps, each refused by
  the one clause it violates.
* (5) `lookupCost_sees_the_table` — `cliff` `10` vs `8`, so the two `Cost` records differ and no
  table-blind cost expression can satisfy `lookupRcount`.

Note (5) is discharged through `congrArg Cost.cliff`: the disjunct is an equation between `Cost`
RECORDS and the control gives one FIELD, so the step that refutes it is projection — not `decide` on
a structure, which is what a `Cost`-level equality invites. -/
theorem lookup_N_refuted : ¬ lookupNfalse := by
  rintro (h | h | h | h | h)
  · rw [lookupProg_is_not_comReady] at h; exact Bool.noConfusion h
  · exact lookupW_refusals_are_attributable.1 h
  · exact lookupW_refusals_are_attributable.2.1 h
  · exact lookupW_refusals_are_attributable.2.2.1 h
  · have hc := congrArg Cost.cliff h
    rw [lookupCost_sees_the_table.1, lookupCost_sees_the_table.2] at hc
    omega

/-- **PROVED — THE RELEASE MEASURES THE ADDRESS.**  On OUR elaborate, at `d = 1`:

* the program measures exactly one wire, `1` — which is `ancBase`;
* the only `CCX` writing wire `1` has controls `(3, 0)` — which are `ctrl` and `addrBase`;
* and `X(ctrl)` holds wire `3` at `|1⟩`.

⇒ the measured wire carries `ctrl ∧ addr₀ = addr₀`.  This is the address-collapse defect of a Z-basis release, as a
fact about the exercise's own circuit rather than about a gadget in another file.  The channel-level
half is `GE2021QROMReleaseDefect.release_hypothesis_fails` and
`…any_two_selected_branches_with_different_addr_decohere`. -/
theorem lookup_release_measures_the_address :
    measuredWires (lookupElab demoTbl 1 1 0 1 2 1 3) = [1]
      ∧ ccxControlsOn 1 (lookupElab demoTbl 1 1 0 1 2 1 3) = [(3, 0)] := by
  constructor <;> rfl

/-- **PROVED — RESIDUAL (b): `GadgetSpec.loopsLive` IS VACUOUS, ON THE ELABORATE *AND* ON THE
SOURCE.**  A third instance of `SPECS.md` (D3).

**THE TWO CONJUNCTS HAVE DIFFERENT CAUSES, AND ONLY ONE OF THEM IS ABOUT `lookup`.**
* Conjuncts 1–2 (SOURCE, at `d = 0` and at `W = 0`): `lookup`'s only loop is inside a gadget BODY,
  and `loopsRun`'s catch-all returns `true` on `.call` — so the source-level repair DJ and Shor use
  cannot see either degenerate point HERE.  This one is lookup-specific.
* Conjunct 3 (ELABORATE): **this is not about `lookup` at all.**  `Circ.instantiate` unrolls
  every loop into a `seq` chain, so a fully-fuelled elaborate has no loop node and
  `loopsRun … (elabAt …)` is `true` for EVERY program — `GadgetSpec.loopsLive` as written can never
  fail for any lane.  Stating it as a lookup finding would be a category error.

The guard that bites here is `W` (`hd`, `hW`). -/
theorem lookup_loopsLive_is_vacuous :
    loopsRun (lookupAenv demoTbl) (lookupEnv 0 0 0 0 0 1 0) lookupProg = true
      ∧ loopsRun (lookupAenv demoTbl) (lookupEnv 2 0 0 2 4 1 6) lookupProg = true
      ∧ loopsRun (lookupAenv demoTbl) (lookupEnv 2 0 0 2 4 1 6)
          (lookupElab demoTbl 2 0 0 2 4 1 6) = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- **PROVED — `d = 0` IS A REAL DEGENERACY, NOT AN ASSUMED ONE.**  The elaborate has ZERO
Toffoli and ZERO measurements: no unary tree, no ancilla, no release.  There is ONE address, so `S`
is a claim about a single branch and its coherence content is empty.  This is why `LookupW.hd` is
a clause and not a convenience — the standing rule that a zero-trip witness must be SHOWN to
degenerate. -/
theorem d_zero_is_a_real_degeneracy :
    (Circ.cost? (lookupEnv 0 2 0 0 0 1 2) (lookupAenv demoTbl)
        (lookupElab demoTbl 0 2 0 0 0 1 2)).map (fun c => (c.toff, c.meas)) = some (0, 0) := by
  rfl

/-- **PROVED — `W = 0` IS A REAL DEGENERACY TOO.**  At `W = 0` the elaborate is the SAME TERM for
two tables with nothing in common, and the cost agrees: the read writes nothing, so every `S` would
hold of a circuit that never touched the data.  At `W = 1` the same two tables already cost
DIFFERENTLY (`24` vs `22` Cliffords), so the degeneracy is exactly at `W = 0` and not a general
insensitivity.  Hence `LookupW.hW`. -/
theorem W_zero_is_table_blind :
    lookupElab [1, 2, 3, 0] 2 0 0 2 4 1 6 = lookupElab [0, 0, 0, 0] 2 0 0 2 4 1 6
      ∧ (lookupCost 2 0 [1, 2, 3, 0]).cliff = (lookupCost 2 0 [0, 0, 0, 0]).cliff
      ∧ (lookupCost 2 1 [1, 2, 3, 0]).cliff = 24
      ∧ (lookupCost 2 1 [0, 0, 0, 0]).cliff = 22 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **PROVED — SHARPENING 1: THE LANGUAGE CANNOT SEE A SHORT TABLE.**  `[1,2,3]` and
`[1,2,3,0]` elaborate to the SAME TERM at `d = 2`, because `List.getD` pads with `0`.  So
`LookupW.hlen` is refusing something that is genuinely invisible downstream — the arity-truncation
class, on this program. -/
theorem short_table_is_indistinguishable :
    lookupElab [1, 2, 3] 2 2 0 2 4 1 6 = lookupElab [1, 2, 3, 0] 2 2 0 2 4 1 6 := by rfl

/-- **PROVED — SHARPENING 2: THE SECOND TRUNCATION TRAP.**  `T[0] = 5` and `T[0] = 1` elaborate
to the SAME TERM at `W = 2`: bit 2 of `5` is silently dropped.  Hence `LookupW.hword`. -/
theorem overwide_word_is_indistinguishable :
    lookupElab [5, 2, 3, 0] 2 2 0 2 4 1 6 = lookupElab [1, 2, 3, 0] 2 2 0 2 4 1 6 := by rfl

/-- **PROVED — SHARPENING 3: `posStride = 0` COLLAPSES THE TARGET BAND.**  At stride `0` the wire
`posBase + 1` is never touched, so both word bits land on `posBase` and cancel.  Hence
`LookupW.hstride`. -/
theorem stride_zero_collides :
    ((Circ.wires (lookupEnv 2 2 0 2 4 0 6) (lookupAenv [3, 3, 3, 3])
        (lookupElab [3, 3, 3, 3] 2 2 0 2 4 0 6)).contains 5 = false)
      ∧ ((Circ.wires (lookupEnv 2 2 0 2 4 1 6) (lookupAenv [3, 3, 3, 3])
          (lookupElab [3, 3, 3, 3] 2 2 0 2 4 1 6)).contains 5 = true) := by
  refine ⟨by rfl, by rfl⟩

/-- **PROVED — THE FUEL IS NOT ARBITRARY, AND IT IS LINEAR IN `d`.**

The threshold `Circ.toBaseCom` actually needs is `comReady` (no `.call`, no `.inv`, no `.prim` —
`GateLangLower.lean:49`); the elaborate at `6d + 10` is additionally `isGround`, and that stronger
margin is what `lookupFuel` takes.  Below: at `6d + 3` the program is NOT `comReady` — an
under-fuelled elaboration would make `lookup_W` FAIL, not weaken it.

What this theorem does not say.  It brackets the `comReady` threshold between `6d + 3`
(insufficient) and `6d + 10` (sufficient) at two widths, and nothing more; the exact threshold is
not pinned here or in §10b.  The `isGround` half is a theorem, ∀-parametric:
`Examples/Lookup/Structure.lean`'s `segCall_OKb` / `lookupElab_isGround` prove it by induction on
the recursion at abstract `d`, `W`, layout and table.  This theorem is the kernel-checked negative
control (`comReady` fails at `6d + 3`), which `lookupElab_isGround` does not give. -/
theorem lookup_fuel_threshold :
    (Circ.instantiate lookupGenv (lookupAenv demoTbl) 3
        (lookupEnv 0 2 0 0 0 1 2) lookupProg).comReady = false
      ∧ (lookupElab demoTbl 0 2 0 0 0 1 2).comReady = true
      ∧ (Circ.instantiate lookupGenv (lookupAenv demoTbl) 9
          (lookupEnv 1 1 0 1 2 1 3) lookupProg).comReady = false
      ∧ (lookupElab demoTbl 1 1 0 1 2 1 3).comReady = true := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- **PROVED — RESIDUAL (a): `rknown` MUST CARRY `d`, AND `W` MUST NOT BE IN IT.**

* With `rknown = []` the partial evaluation still contains a `.call` (the recursion cannot unfold)
  and `Circ.costSym` is therefore `none` — `R_holds` would be unsatisfiable.
* With `rknown = [("d", d)]` it is call-free and the symbolic cost EXISTS.
* And the resulting `CostExpr` is NOT `d`-independent: evaluated at an environment binding a
  different `d` it gives a different number.  That is why `lookupRcount` fixes the environment's
  `"d"` instead of quantifying over it. -/
theorem rknown_must_carry_d :
    (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv demoTbl) [] (lookupRfuel 1) lookupProg)).isNone
        = true
      ∧ (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv demoTbl) (lookupRknown 1)
          (lookupRfuel 1) lookupProg)).isSome = true := by
  refine ⟨by rfl, by rfl⟩

/-! ## §9. The obligations and the assembler

The assembler compiles with no `sorry`: the obligations are hypotheses, not axioms, and their types
are the record's field types at Lookup's field values.  A missing or mis-quantified line would be a
type error here.

It is not applied: `S_holds` is the record-sliced load ∀ `dim`, ∀ layout, ∀ `W`, and not one point
is proved.  `lookupS` itself is unsatisfiable by any recording release, and `lookupS_recorded`
(§4-bis) is the line a proof should aim at. -/

/-- **THE OBLIGATION BUNDLE** — the honest ledger of what is NOT proved.  One field per PROOF field
of `GadgetSpec`, and nothing else.  There is deliberately NO `loopsLiveSource` field: DJ and Shor
add one because their source-level guard bites, and §8 proves that here it does not. -/
structure LookupObligations (d : Nat) (tbl : List Nat) : Prop where
  /-- `GadgetSpec.lowers` — the program LOWERS at every `W`-admitted point, and does ≥ 1 operation. -/
  lowers : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    ∃ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
        (lookupAenv tbl) dim env 0 = some C ∧ 0 < comOps C
  /-- `GadgetSpec.loopsLive`.  VACUOUS — `lookup_loopsLive_is_vacuous`. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    loopsRun (lookupAenv tbl) env
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg) = true
  /-- `GadgetSpec.S_holds` — §4-bis's RECORD-SLICED coherent load.  OPEN, and NOT PROVED AT ANY
      POINT.

      The field is `lookupS_recorded`, not `lookupS`.  `lookupS_fails_at_the_shipped_lowering` and
      `lookupS_holds_is_refuted_at_demoTbl` (`Examples/Lookup/Structure.lean`) prove `lookupS`
      uninhabited at `(d, tbl) = (1, demoTbl)`, and the reason is structural — Gidney's X-basis
      measured AND-uncompute performs `2^d − 1` measurements, `Circ` keeps record slots and qubit
      wires in one index space, so the output is rank `≥ 2` on the record band while `lookupS`
      demands a rank-one density whose record wires read `f`.  `lookupS_recorded` is the reading a
      recording release can meet, at the band the release writes.  It is not a weakening: the
      data content — same `α`, same phases, same cross-address coherences, one rank-one `outVec`
      per record pattern — is the same, and §4-bis says why a decoherent loader still fails it. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C
  /-- `GadgetSpec.A_holds` — §5, all three clauses including the not-clean one. -/
  A_holds : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → lookupA d tbl dim env
  /-- `GadgetSpec.R_holds` — the symbolic cost exists and is §6's closed form.  Unlike Grover and
      Shor, this one is SATISFIABLE: `rknown_must_carry_d` shows the walk succeeds. -/
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
      lookupProg) = some ce ∧ lookupRcount d tbl ce
  /-- `GadgetSpec.R_depth_holds` — §6's no-parallelism claim. -/
  R_depth_holds : lookupRdepth d tbl
  /-- `GadgetSpec.N_moves_holds` — §7's address-dependent movement.

  There is no `N_refuted` field: it is the theorem `lookup_N_refuted` (§8) and `lookupSpec`
  supplies it directly, so the bundle is seven fields.

  Discharged elsewhere: `lowers` and `loopsLive` ∀-parametrically (`Examples/Lookup/Structure.lean`,
  off an induction on the `unaryQROMSegCoh` recursion), `N_moves_holds` outright (which closes
  `lookup_N`), `A_holds` given `S_holds` (`lookup_A_holds_of_S`), and `R_holds`
  (`Examples/Lookup/Resource.lean`, `lookup_R_holds`).  `loopsLive` is bookkeeping (§8 proves the
  field cannot fail) and `A_holds` is a corollary.  Open: `S_holds` and `R_depth_holds`. -/
  N_moves_holds : lookupNmoves

/-- **THE DELIVERABLE.**  `FormalRV/QParamSpec/SPECS.md` §4 as an inhabitant of the spec record —
modulo exactly the obligations above, and nothing else.  A FAMILY indexed by the address width and
the table (residual (a)); every one of the five categories is a FIELD. -/
noncomputable def lookupSpec (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    GadgetSpec where
  name          := "lookup"
  prog          := lookupProg
  genv          := lookupGenv
  aenv          := lookupAenv tbl
  fuel          := lookupFuel d
  W             := lookupW d tbl
  -- the `S` column is `lookupS_recorded`, not `lookupS`; see `LookupObligations.S_holds` for the
  -- refutation of `lookupS`, which is kept in §4 with its four refutations attached.
  S             := lookupS_recorded d tbl
  lowers        := h.lowers
  loopsLive     := h.loopsLive
  S_holds       := h.S_holds
  A             := lookupA d tbl
  A_holds       := h.A_holds
  rknown        := lookupRknown d
  rfuel         := lookupRfuel d
  R_count       := lookupRcount d tbl
  R_holds       := h.R_holds
  R_depth       := lookupRdepth d tbl
  R_depth_holds := h.R_depth_holds
  N_moves       := lookupNmoves
  N_moves_holds := h.N_moves_holds
  N_false_at    := lookupNfalse
  N_refuted     := lookup_N_refuted

/-- **PROVED — THE SPEC CARRIES *THIS* CIRCUIT.**  By `rfl`, so no restatement can drift. -/
theorem lookupSpec_prog (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    (lookupSpec d tbl h).prog = FormalRV.QParamSpec.Programs.lookup := rfl

/-- **PROVED — AND *THIS* TABLE.**  `aenv` is a field, so the table is part of the spec rather than
an assumption about an unnamed environment — the field `CircuitCert` has and `LoweringCert` needed
(`Norm.lean:127`). -/
theorem lookupSpec_aenv (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    (lookupSpec d tbl h).aenv = lookupAenv tbl := rfl

/-- **Not a payoff — a conditional whose antecedent is unproved.**

At every `W`-admitted point the elaboration of `FormalRV.QParamSpec.Programs.lookup` lowers, does
at least one operation, and satisfies `lookupS_recorded` — *given* `h : LookupObligations d tbl`.
`LookupObligations` contains `S_holds`, which is unproved, so `h` cannot be supplied and this
theorem (like `lookupSpec_prog` and `lookupSpec_aenv`) says nothing about the program.  It is kept
because it type-checks the record's field shapes; it is not evidence.  Three of the
`#verify_clean` accepts below are these three conditionals
(`bundle-inhabited-but-step-unsatisfiable`). -/
theorem lookupSpec_S_on_the_circuit (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl)
    (dim : Nat) (env : VarEnv) (hw : lookupW d tbl dim env) :
    ∃ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
          (lookupAenv tbl) dim env 0 = some C
        ∧ 0 < comOps C ∧ lookupS_recorded d tbl dim env C :=
  GadgetSpec.S_on_the_circuit (lookupSpec d tbl h) dim env hw

/-! ## §10. The ∀-`d` reading, and the `#guard` sanity checks

`#guard` at small scale is the sanity check the spec is NOT stated as (`SPEC_NORM.md` rule 1); the
`def`s of §2–§7 are the claim. -/

/-- **THE ∀-`d` RESOURCE READING, RECOVERED BY QUANTIFYING OVER THE FAMILY.**  Residual (a) fixes
`d` inside one record; this states what the family says.  Its hypothesis is the whole family of
`R_holds`, so it is not free — it is the shape a ∀-`d` proof must deliver.

It is proved: `Examples/Lookup/Resource.lean`'s `lookup_R_count_at_every_d_holds`.  The two
hypotheses (`1 ≤ d`, `tbl.length = 2^d`) are not used: the proof holds at every `d` including `0`
and at every `tbl` including a short one, because `R` reads the table only through `lookupAenv`'s
total padding function.  They are kept in the statement, unweakened. -/
def lookup_R_count_at_every_d : Prop :=
  ∀ (d : Nat) (tbl : List Nat), 1 ≤ d → tbl.length = 2 ^ d →
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
        lookupProg) = some ce ∧ lookupRcount d tbl ce

/-! ### §10a. The five obligations, named per `SPEC_NORM.md` §7.

Each is the record's field type at Lookup's field values; a proof lane turns each `def … : Prop`
into a `theorem` of the same name-stem. -/

/-- **`lookup_W`** — the program lowers and does something at every `W`-admitted point, and no loop
is empty.  The second conjunct is vacuous here (residual (b)). -/
def lookup_W (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    (∃ C : BaseCom dim,
        (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
          (lookupAenv tbl) dim env 0 = some C ∧ 0 < comOps C)
      ∧ loopsRun (lookupAenv tbl) env
          (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg) = true

/-- **`lookup_S`** — the RECORD-SLICED coherent load, on the program's own lowering.  OPEN AT
EVERY POINT.

It targets `lookupS_recorded` (§4-bis), not `lookupS`.  `lookupS` is refuted at `(1, demoTbl)` on
the shipped lowering (`LookupStructure.lookupS_fails_at_the_shipped_lowering`) and on the
superseded one (`lookupOLD_S_false_at_demo`), for two different reasons; the first is structural
and no layout repairs it.  `lookupS_recorded` is false of the superseded Z-basis program —
`lookupS_recorded_fails_at_the_old_lowering` (§10a-bis) is the attributable negative control that
this `def` has content at `d = 1`, and `lookupW_is_inhabited` stops that control from being read
at an empty premise. -/
def lookup_S (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C

/-- **`lookup_A`** — the unary ancillas are clean, and the held control wire is honestly NOT. -/
def lookup_A (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → lookupA d tbl dim env

/-- **`lookup_R_count`** — the record's `R_holds` shape: one symbolic expression, the closed form of
§6 at every word width and every layout.

It is proved, ∀ `d` and ∀ `tbl`: `lookup_R_count_holds` (`Examples/Lookup/Resource.lean`).  The
`CostExpr` is the output of `Circ.costSym` on
`Circ.pevalAt … (lookupRknown d) (lookupRfuel d) lookupProg`; nothing here is pinned, sliced or
restated.  `lookupSpec_fiveSlotsFilled` (same file) uses it and owes `hS` and `hRdepth` only. -/
def lookup_R_count (d : Nat) (tbl : List Nat) : Prop :=
  ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
      lookupProg) = some ce ∧ lookupRcount d tbl ce

/-- **`lookup_R_depth`** — depth equals the Toffoli count; no layer holds two gates. -/
def lookup_R_depth (d : Nat) (tbl : List Nat) : Prop := lookupRdepth d tbl

/-- **`lookup_N`** — a state the gadget moves, AND all five named configurations are false. -/
def lookup_N : Prop := lookupNmoves ∧ ¬ lookupNfalse

/-- **PROVED — HALF OF `lookup_N` IS CLOSED, AND THE OTHER HALF IS NAMED.**

`lookup_N` is a conjunction and exactly one conjunct is still owed.  Stating that as an `Iff` rather
than leaving it to be re-derived is what stops the `N` line from reading as one undifferentiated
obligation: `lookup_N_refuted` (§8) discharges the whole `N_false_at` half outright, so `lookup_N` is
`lookupNmoves` and nothing else.

This does NOT make `N` cheap.  `lookupNmoves` is the semantic half — it asserts an `outcomeProb` of
`0` on one input and `1` on another, on the real lowering — and it is the half that needs `c_eval`.
The point of the `Iff` is that the two halves have completely different costs and the conjunction hid
that. -/
theorem lookup_N_iff_moves : lookup_N ↔ lookupNmoves :=
  ⟨fun h => h.1, fun h => ⟨h, lookup_N_refuted⟩⟩

/-! ### §10a-bis. The release, and its attributable negative control

This section is the negative control that makes the X-basis release attributable.  It is about
`lookupProgOLD`, the program with the Z-basis release `unaryQROM`, not about the shipped one.

## Which is right, the spec or the program

`lookupS` (§4) is the coherent load, and it is the right specification:

* A QROM read that is only correct per-address is a classical table lookup, and the
  unary-iteration construction of Babbush et al. / GE2021 exists to make the read coherent — the
  address register is in superposition at every call site in `Gidney2025Paper.lean` and
  `GE2021Paper.lean`.  A spec that dropped the cross terms would be satisfied by a loader that
  measured the address first.  `lookup_S_classical` (§4) is that weaker reading, kept unproved and
  unused so the substitution cannot happen silently.
* The Z-basis `Circ.mz` release is not paper-faithful.  The paper GE2021 cites for the
  AND-uncompute is Gidney 2018 (arXiv:1709.06648), whose release is the X-basis measurement plus a
  classically-controlled `CZ` — exactly `unaryQROMSegCoh`.
* `measAdder`'s release is `measANDNRelease` for the same reason, and its Z-basis form survives
  only as `zBasisReleaseControl`.

So the program is what differs: `LookupLegacy.prog` calls `unaryQROMCoh` / `unaryQROMSegCoh` — the
same recursion, the same leaf, the same twelve parameters, and Gidney's X-basis measured
AND-uncompute in place of `Circ.mz`.  Both gadgets are in
`FormalRV/Shor/Program/GidneyPrograms.lean`.

The X-basis release `H ; measure ; cif (H ; CX ; H ; X)` costs 5 Clifford where the Z-basis
`measure ; cif (X)` costs 1, so the per-node Clifford tally is `7` and `lookupCost.cliff` is
`7(2^d − 1) + 1 + Σ popcount`; `t`, `toff`, `rot`, `meas`, `toffoliDepth` and
`maxLayerWidth ≤ 1` are the same for both (§10b).  The elaboration fuel is `6d + 10` because the
release body is longer; §10b pins the minima (`6, 16, 22, 28`) from both sides.

## What this section proves

The superseded object is kept, by name, and the refutation runs against it:

1. `demoComOLD_is_the_lowering` (`rfl`) — the old canonical path's own output.
2. `oldRelease_reads_the_address` — its reversible prefix's own `c_eval` leaves wire `1` holding the
   address bit.  `dSem` occurs only as the label on the RHS of `demoPreOLD_channel` /
   `constPreOLD_channel`, the sanctioned label-function pattern, so this section asserts no second
   semantics.
3. `oldCross_block_dies` — ∀ two labels disagreeing there, the old channel sends `|g⟩⟨h|` to `0`.
4. `oldChannel_is_the_mixture` — so the old program outputs a rank-two mixture.
5. `lookupOLD_S_false_at_demo` / `lookupOLD_S_false_at_a_constant_table` — so `lookup_S_OLD` is
   false, at the file's own admissible configuration and at a constant table, so the defect is the
   release and not the data.

This section says the superseded program fails `lookupS`, and says nothing about the shipped one;
`lookup_S_stands_open` carries exactly that much.  `lookup_S d tbl` in full (∀ `dim`, ∀ layout,
∀ `W`, ∀ `d`) is not proved, and `LookupObligations` is not inhabited (§11).
-/

section ReleaseControl

open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf dRev_pair_channel
  mzChan_kills_disagreeing_blocks)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dRev dFrag dSem dSafeB dSafe_of_dSafeB
  dFrag_channel_dSem)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (mzChan)
open FormalRV.Framework.BaseCom (c_eval_add c_eval_smul)

/-- **THE SUPERSEDED PROGRAM.**  `FormalRV.QParamSpec.Programs.lookup` with the Z-basis release:
the same `X(ctrl)` and the same ten arguments, calling the Z-basis-release gadget
`unaryQROM` instead of `unaryQROMCoh`.  Written out here rather than cited, so the negative control
below is a theorem about an object that exists in this file.

Its last argument is `GExpr.add (GExpr.var "ctrl") (GExpr.lit 1)`, as in the shipped program.
`cb` is dead in `unaryQROM` (the Z-basis release's record slot is the measured wire), so
`lookupElabOLD` is the same term at every record base; the argument matches so that
`lookupProg_is_lookupProgOLD_with_the_coherent_release`'s "differ in exactly one token" is
literally true and the control stays attributable to the release. -/
def lookupProgOLD : Circ :=
  Circ.seq (Circ.X (GExpr.var "ctrl"))
    (Circ.call "unaryQROM"
      [GExpr.var "d", GExpr.var "W", GExpr.var "addrBase", GExpr.var "ancBase",
       GExpr.var "posBase", GExpr.var "posStride", GExpr.var "ctrl", GExpr.lit 0, GExpr.lit 0,
       GExpr.add (GExpr.var "ctrl") (GExpr.lit 1)] MapExpr.idM)

/-- **PROVED — THE TWO PROGRAMS DIFFER IN EXACTLY ONE TOKEN, THE GADGET NAME.**  `rfl` on the
shipped side, so this is not a description of the repair — it IS the repair, and a drift in
`LookupLegacy.prog` breaks it.  ⇒ every difference the theorems below detect is attributable to the
ancilla release and to nothing else.

It is also the file's pin on the record base.  The tenth argument is the literal `ctrl + 1` —
the program's own declared qubit width — not a free parameter.  This `rfl` is the one site that
fails loudly if `FormalRV/Examples/Lookup/LookupLegacy.prog` and this file disagree about that;
every other consequence of a mismatch is silent, because an unbound `GExpr.var` evaluates to `0`. -/
theorem lookupProg_is_lookupProgOLD_with_the_coherent_release :
    lookupProg = Circ.seq (Circ.X (GExpr.var "ctrl"))
        (Circ.call "unaryQROMCoh"
          [GExpr.var "d", GExpr.var "W", GExpr.var "addrBase", GExpr.var "ancBase",
           GExpr.var "posBase", GExpr.var "posStride", GExpr.var "ctrl", GExpr.lit 0, GExpr.lit 0,
           GExpr.add (GExpr.var "ctrl") (GExpr.lit 1)] MapExpr.idM)
      ∧ lookupProgOLD ≠ lookupProg := by
  refine ⟨rfl, ?_⟩
  intro h
  exact absurd (congrArg (fun c => decide (c = lookupProgOLD)) h) (by decide)

/-- The OLD elaborate, at the same fuel law as the shipped one. -/
def lookupElabOLD (tbl : List Nat) (d W addrBase ancBase posBase posStride ctrl : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10)
    (lookupEnv d W addrBase ancBase posBase posStride ctrl) lookupProgOLD

/-- …and its lowering. -/
noncomputable def lookupLowerOLD (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Option (BaseCom dim) :=
  (lookupElabOLD tbl d W addrBase ancBase posBase posStride ctrl).toBaseCom
    (lookupAenv tbl) dim (lookupEnv d W addrBase ancBase posBase posStride ctrl) 0

/-- **`lookup_S` READ AT THE OLD PROGRAM** — the shipped `def` of §10a with `lookupProg` replaced by
`lookupProgOLD` and NOTHING else changed.  `lookupS` itself is untouched: the spec is the same
object on both sides of the control. -/
def lookup_S_OLD (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProgOLD).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS d tbl dim env C


/-! #### The `d = 1`, `tbl = demoTbl` configuration -/

/-- The demo elaborate's REVERSIBLE PREFIX — everything up to the release's `measure`.  Written out
rather than cited, and pinned to the elaborator by `demoPreComOLD_is_the_lowering`.  It is the term
`FormalRV/QParamSpec/Lookup.lean`'s own `#eval` of `lookupElabOLD demoTbl 1 1 0 1 2 1 3` prints, minus its
last two nodes: `X ctrl ; CCX ctrl addr anc ; (skip ; CX anc pos) ; CX ctrl anc ; (skip ; skip) ;
CX ctrl anc`. -/
def demoPreOLD : Circ :=
  Circ.seq (Circ.X (GExpr.lit 3))
    (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
      (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
        (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
          (Circ.seq (Circ.seq Circ.skip Circ.skip)
            (Circ.CX (GExpr.lit 3) (GExpr.lit 1))))))

/-- Its lowering. -/
noncomputable def demoPreComOLD : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.embedU (BaseUCom.CNOT 3 1))))))

/-- **THE WHOLE LOWERED PROGRAM AT THE DEMO POINT.**  The last two nodes are the release, both on
wire `1 = ancBase`.

The lowering honours the record slot: `Circ.toBaseCom`'s `.measure q c` arm emits
`Com.meas q (embedU (X c)) cskip` — measure the qubit, XOR the outcome into record slot `c`.  The
superseded program's release is `Circ.mz (ancBase)` = `measure 1 1 ⨾ cif 1 (X 1)`, whose record
slot is the measured wire, so both nodes are `CircMeasuredRailBridge.resetCell 5 1` and the pair
is exactly `mzChan 5 1`, the channel the refutation below is about. -/
noncomputable def demoComOLD : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)
                (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)))))))

/-- **PROVED — `demoComOLD` IS THE CANONICAL PATH'S OWN OUTPUT.**  By `rfl` on `elab → lower`, so the
refutation below is about the shipped lowering and not a transcription of it. -/
theorem demoComOLD_is_the_lowering : lookupLowerOLD demoTbl 5 1 1 0 1 2 1 3 = some demoComOLD := rfl

/-- **PROVED — and so is the prefix.** -/
theorem demoPreComOLD_is_the_lowering :
    demoPreOLD.toBaseCom (lookupAenv demoTbl) 5 demoEnv 0 = some demoPreComOLD := rfl

/-- **PROVED — THE SPLIT IS DEFINITIONAL.**  `c_eval` of a `useq` is composition, so the program's
channel IS the release cell after the prefix's.  No associativity lemma and no re-bracketing of the
lowered term: `rfl`. -/
theorem demoComOLD_splits (ρ : DensityMat 5) :
    c_eval demoComOLD ρ = c_eval (mzChan 5 1) (c_eval demoPreComOLD ρ) := rfl

/-- **BIT-LEVEL INJECTIVITY OF `pureOf`, BELOW THE WIDTH.**  The contrapositive of the shipped
`RecordedRelease.pureOf_ne_of_bit`, which is why it is four lines and not a re-proof.  ⇒ a `c_eval`
equation `c_eval C (pureOf dim f) = pureOf dim φ` PINS `φ` on every wire the register has, so a
statement about `φ` is a statement about the channel and not about a label function. -/
theorem pureOf_bit_eq {dim w : Nat} (hw : w < dim) {φ ψ : Nat → Bool}
    (h : pureOf dim φ = pureOf dim ψ) : φ w = ψ w := by
  cases hφ : φ w <;> cases hψ : ψ w
  · rfl
  · exact absurd h.symm
      (FormalRV.Shor.ProgramAdapters.RecordedRelease.pureOf_ne_of_bit dim w hw φ ψ hφ hψ)
  · exact absurd h
      (FormalRV.Shor.ProgramAdapters.RecordedRelease.pureOf_ne_of_bit dim w hw ψ φ hψ hφ)
  · rfl

/-- **THE PREFIX'S CHANNEL, WITH ITS OUTPUT LABEL ON THE RIGHT-HAND SIDE.**  `dFrag_channel_dSem`
instantiated at `demoPreOLD` and transported along `demoPreComOLD_is_the_lowering`.

THIS IS THE ONLY PLACE `dSem` MAY APPEAR: as the label function on the RHS of a `c_eval` equation,
exactly the sanctioned pattern (`applyNat` is used the same way everywhere else in this tree).  Every
statement below is phrased on `c_eval` and quantifies its label, so no second semantics is asserted
about the superseded program — the refutation lives entirely on `elabAt → toBaseCom → c_eval`. -/
theorem demoPreOLD_channel (f : Nat → Bool) :
    c_eval demoPreComOLD (pureOf 5 f)
      = pureOf 5 (dSem (lookupAenv demoTbl) 0 demoPreOLD demoEnv f) := by
  obtain ⟨C, hC, hd⟩ :=
    dFrag_channel_dSem 5 (by norm_num) demoPreOLD rfl (lookupAenv demoTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCe : C = demoPreComOLD := Option.some.inj (hC.symm.trans demoPreComOLD_is_the_lowering)
  subst hCe
  exact hd f

/-- **PROVED — THE MEASURED WIRE HOLDS THE ADDRESS BIT, SEMANTICALLY.**

`lookup_release_measures_the_address` (§8) showed the measured wire is the target of a `CCX` whose
controls are `(ctrl, addrBase)`.  This is the other half: the reversible prefix's own CHANNEL, on the
two address branches, lands on a basis state whose wire `1` is `false` on `|addr = 0⟩` and `true` on
`|addr = 1⟩`.  ⇒ what the `Circ.mz` measures is the address.

Stated on `c_eval` with the output label EXISTENTIALLY quantified: `pureOf_bit_eq` shows the
equation pins `φ 1`, so this is neither weaker nor a claim on a second rail.  (It used to read
`dSem … 1 = false ∧ dSem … 1 = true`, a bare label equation with no `c_eval` in it.) -/
theorem oldRelease_reads_the_address :
    (∃ φ : Nat → Bool, c_eval demoPreComOLD (pureOf 5 (demoIn 0)) = pureOf 5 φ ∧ φ 1 = false)
      ∧ (∃ φ : Nat → Bool,
            c_eval demoPreComOLD (pureOf 5 (demoIn 1)) = pureOf 5 φ ∧ φ 1 = true) :=
  ⟨⟨_, demoPreOLD_channel (demoIn 0), rfl⟩, ⟨_, demoPreOLD_channel (demoIn 1), rfl⟩⟩

/-- **PROVED — THE PROGRAM ANNIHILATES EVERY CROSS-BRANCH BLOCK THAT DISAGREES ON THE
RELEASED WIRE.**  ∀ two labels `g`, `h`: if the prefix leaves them differing on wire `1`, the whole
channel sends `|g⟩⟨h|` to `0`.

Assembled from two shipped theorems, no new induction: `dRev_pair_channel` (the prefix is `dRev`,
so it carries a pair to a pair with a unit phase) and `mzChan_kills_disagreeing_blocks` (the release
cell kills a disagreeing block).  Not vacuous: `oldRelease_reads_the_address` exhibits a pair
satisfying the hypothesis, and it is the pair the coherent load is about.

The disagreement hypothesis is stated on the PREFIX'S OWN `c_eval` EQUATION — `φg`/`φh` are the
labels that equation produces, and `pureOf_bit_eq` pins them — so the statement never leaves
`elabAt → toBaseCom → c_eval`.  Equivalent to the old `dSem …  ≠ dSem …` form (`demoPreOLD_channel`
supplies the two equations for EVERY `g`, `h`), so nothing is weakened. -/
theorem oldCross_block_dies (g h φg φh : Nat → Bool)
    (hg : c_eval demoPreComOLD (pureOf 5 g) = pureOf 5 φg)
    (hh : c_eval demoPreComOLD (pureOf 5 h) = pureOf 5 φh)
    (hne : φg 1 ≠ φh 1) :
    c_eval demoComOLD (f_to_vec 5 g * (f_to_vec 5 h)ᴴ) = 0 := by
  rw [pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hg.symm.trans (demoPreOLD_channel g)),
    pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hh.symm.trans (demoPreOLD_channel h))] at hne
  obtain ⟨Cp, ω, hCp, _hmod, hEq⟩ :=
    dRev_pair_channel 5 (by norm_num) demoPreOLD rfl (lookupAenv demoTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCpe : Cp = demoPreComOLD := Option.some.inj (hCp.symm.trans demoPreComOLD_is_the_lowering)
  subst hCpe
  show c_eval demoComOLD (outerOf 5 g h) = 0
  rw [demoComOLD_splits, hEq g h, c_eval_smul,
    mzChan_kills_disagreeing_blocks 5 1 (by norm_num) _ _ hne, smul_zero]

/-- The ideal load at address `k`, at the demo point — `lookupS`'s own `loadAt`, named. -/
def demoLoad (k : Nat) : Nat → Bool := loadAt demoTbl 1 1 0 2 1 3 k (fun _ => false)

/-- The two ideal outputs are DIFFERENT basis states — the address band still reads `k`.  MEASURED
at `dim = 5` (`funbool_to_nat` is BIG-ENDIAN, wire `0` most significant): `2` is `|00010⟩` = `ctrl`
alone; `22` is `|10110⟩` = `addr`, `pos`, `ctrl`.  They were `1` and `11` at `dim = 4`; the
labels did not change, the WIDTH did, and every index doubles because the record wire `4` joins the
register at the least-significant end reading `false`. -/
theorem demoLoad_indices :
    funbool_to_nat 5 (demoLoad 0) = 2 ∧ funbool_to_nat 5 (demoLoad 1) = 22 := ⟨rfl, rfl⟩

/-- **PROVED — WHAT THE PROGRAM ACTUALLY DOES TO THE TWO-ADDRESS SUPERPOSITION: IT OUTPUTS
THE MIXTURE.**

On `|0,y⟩ + |1,y⟩` the channel gives `|0, y⊕T[0]⟩⟨0, y⊕T[0]| + |1, y⊕T[1]⟩⟨1, y⊕T[1]|` — the two
loaded branches with the RIGHT labels and the RIGHT weights, and with the two cross terms GONE.

⇒ The gadget is not wrong about the DATA; it is wrong about the COHERENCE, which is the whole
content of §4's `S`.  This is the first statement in this file that is about the program's
semantics rather than about the shape of an obligation (§11 item 5).

The diagonal half is `CircMzFragment.dFrag_channel_dSem` (the whole elaborate is `dFrag`, release
included); the off-diagonal half is `oldCross_block_dies`; linearity is `c_eval_add`. -/
theorem oldChannel_is_the_mixture :
    c_eval demoComOLD (pureVec 5 (inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)))
      = pureOf 5 (demoLoad 0) + pureOf 5 (demoLoad 1) := by
  obtain ⟨C, hC, hdiag⟩ :=
    dFrag_channel_dSem 5 (by norm_num) (lookupElabOLD demoTbl 1 1 0 1 2 1 3) rfl
      (lookupAenv demoTbl) demoEnv 0 (dSafe_of_dSafeB rfl)
  have hCe : C = demoComOLD := Option.some.inj (hC.symm.trans demoComOLD_is_the_lowering)
  subst hCe
  have hin : inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoIn k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have hexp : pureVec 5 (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
      = (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ)
        + (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ) := by
    show (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
        * (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have hd0 : c_eval demoComOLD (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ)
      = pureOf 5 (demoLoad 0) := hdiag (demoIn 0)
  have hd1 : c_eval demoComOLD (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ)
      = pureOf 5 (demoLoad 1) := hdiag (demoIn 1)
  obtain ⟨φ0, hφ0, hb0⟩ := oldRelease_reads_the_address.1
  obtain ⟨φ1, hφ1, hb1⟩ := oldRelease_reads_the_address.2
  have hc1 : c_eval demoComOLD (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ) = 0 :=
    oldCross_block_dies _ _ φ0 φ1 hφ0 hφ1 (by simp [hb0, hb1])
  have hc2 : c_eval demoComOLD (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ) = 0 :=
    oldCross_block_dies _ _ φ1 φ0 hφ1 hφ0 (by simp [hb0, hb1])
  rw [hin, hexp, c_eval_add, c_eval_add, c_eval_add, hd0, hd1, hc1, hc2, add_zero, zero_add]

/-- **PROVED — THE SUPERSEDED LOWERING FAILS `lookupS`.**

The shipped `def` of §10a, negated, at the file's own admissible configuration
(`lookupW_is_inhabited`).  Nothing is weakened: `lookupS` is applied at `α ≡ 1` — the two-address
superposition — and its right-hand side is `pureVec` of a SUM, a rank-one operator whose `(1, 11)`
entry is `1`.  `oldChannel_is_the_mixture` says the left-hand side is the mixture, whose `(1, 11)`
entry is `0`.

So with `unaryQROM` as the gadget, `S_holds` stated with `lookupS` would be undischargeable at
this `(d, tbl)`.  `lookup_S_stands_open` carries this refutation. -/
theorem lookupS_fails_at_the_old_lowering : ¬ lookupS 1 demoTbl 5 demoEnv demoComOLD := by
  intro hS
  have hspec := hS 1 0 1 2 1 3 rfl lookupW_is_inhabited.1
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have hout : outVec demoTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoLoad 0) + f_to_vec 5 (demoLoad 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoLoad k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have e := hspec (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [oldChannel_is_the_mixture, hout] at e
  have hentry := congrFun (congrFun e (⟨2, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, f_to_vec_apply, demoLoad_indices.1, demoLoad_indices.2] at hentry
  norm_num at hentry

/-- **PROVED — …and therefore the OLD PROGRAM fails `lookup_S`'s own shape.**  One line, because the
work is in `lookupS_fails_at_the_old_lowering`: the OLD lowering at the demo point is
`demoComOLD_is_the_lowering`, so the `∀ C` of `lookup_S_OLD` is instantiated at it. -/
theorem lookupOLD_S_false_at_demo : ¬ lookup_S_OLD 1 demoTbl :=
  fun hS => lookupS_fails_at_the_old_lowering
    (hS 5 demoEnv lookupW_is_inhabited.2 demoComOLD rfl)

/-- **PROVED — …and therefore the FAMILY reading is false too.**  Residual (a) makes `lookupSpec` a
family indexed by `(d, tbl)`; one false member refutes the family. -/
theorem lookupOLD_S_not_universal :
    ¬ ∀ (d : Nat) (tbl : List Nat), 1 ≤ d → tbl.length = 2 ^ d → lookup_S_OLD d tbl :=
  fun h => lookupOLD_S_false_at_demo (h 1 demoTbl (le_refl 1) rfl)

/-! #### The attributable negative control for the record-sliced `S` line

`lookupS_recorded` (§4-bis) is the record's `S` field because `lookupS` is refuted of the shipped
lowering.  A replacement clause that no program can fail would be worse than the clause it
replaced, so the replacement is controlled here, at the one index where this file can
compute a channel: the SUPERSEDED Z-basis release still FAILS it, at `d = 1`, at a configuration
`lookupW_is_inhabited` shows is admissible.

WHY THE CONTROL IS ATTRIBUTABLE.  The two lowerings differ ONLY in the release
(`lookup_S_stands_open`'s second conjunct: `demoCom ≠ demoComOLD`), and the failure is located: the
Z-basis release DECOHERES, so `oldChannel_is_the_mixture`'s output has a ZERO `(2, 22)` entry, while
every record pattern of `lookupS_recorded`'s right-hand side keeps that cross-address block — the
`r = 0` summand carries it at weight `½`.  ⇒ the corrected line still separates a coherent loader
from a decoherent one, which is the entire content of `S`, and it is NOT weakened into
`lookup_S_classical` (which the mixture DOES satisfy). -/

/-- The `d = 1` ideal loads AT A RECORD PATTERN — `lookupS_recorded`'s own `loadAt`, with record
slot `ctrl + 1 = 4` carrying bit `r`.  Not a second rail and not a new spec object:
`demoRec 0 k` IS `demoLoad k` (`demoRec_zero_is_demoLoad`, by `rfl`). -/
def demoRec (r k : Nat) : Nat → Bool :=
  loadAt demoTbl 1 1 0 2 1 3 k (writeAddr 4 1 r (fun _ => false))

theorem demoRec_zero_is_demoLoad (k : Nat) : demoRec 0 k = demoLoad k := by
  have h : writeAddr 4 1 0 (fun _ => false) = (fun _ => false) := by
    funext w; simp [writeAddr]
  rw [demoRec, h, demoLoad]

/-- The four labels of the `d = 1` recorded reading.  MEASURED at `dim = 5`: `funbool_to_nat` is
BIG-ENDIAN and wire `4` is its LEAST significant bit, so the `r = 1` patterns are the `r = 0` ones
plus one.  `loadAt` never touches wire `4` — `writeAddr` writes `[0,1)`, `xorWord` writes `{2}`
and `setBit` writes `{3}` — which is the structural disjointness `LookupW.hdim` buys. -/
theorem demoRec_indices :
    funbool_to_nat 5 (demoRec 0 0) = 2 ∧ funbool_to_nat 5 (demoRec 0 1) = 22
      ∧ funbool_to_nat 5 (demoRec 1 0) = 3 ∧ funbool_to_nat 5 (demoRec 1 1) = 23 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **PROVED — THE CORRECTED `S` LINE IS FALSE OF THE SUPERSEDED LOWERING.**

`lookupS_recorded`'s right-hand side at `α ≡ 1` is `½·|φ₀⟩⟨φ₀| + ½·|φ₁⟩⟨φ₁|`, where `φ_r` is the
two-address SUPERPOSITION carrying record bit `r`; its `(2, 22)` entry is `½`, because the `r = 0`
summand is exactly `pureVec (demoLoad 0 + demoLoad 1)`.  `oldChannel_is_the_mixture` says the
Z-basis channel outputs `|demoLoad 0⟩⟨demoLoad 0| + |demoLoad 1⟩⟨demoLoad 1|`, whose `(2, 22)`
entry is `0`.  ⇒ the record slice did NOT absorb the decoherence, and the `S` obligation retains
its content at `d = 1`. -/
theorem lookupS_recorded_fails_at_the_old_lowering :
    ¬ lookupS_recorded 1 demoTbl 5 demoEnv demoComOLD := by
  intro hS
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have e := hS 1 0 1 2 1 3 rfl lookupW_is_inhabited.1 (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [oldChannel_is_the_mixture] at e
  have hv : ∀ r : Nat,
      pureVec 5 (outVec demoTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ))
          (writeAddr (3 + 1) (2 ^ 1 - 1) r (fun _ => false)))
        = pureVec 5 (f_to_vec 5 (demoRec r 0) + f_to_vec 5 (demoRec r 1)) := by
    intro r
    congr 1
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoRec r k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  rw [show (2:Nat) ^ (2 ^ 1 - 1) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
    hv 0, hv 1] at e
  have hentry := congrFun (congrFun e (⟨2, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one, f_to_vec_apply,
    demoLoad_indices.1, demoLoad_indices.2, demoRec_indices.1, demoRec_indices.2.1,
    demoRec_indices.2.2.1, demoRec_indices.2.2.2] at hentry
  norm_num at hentry

/-! #### AND IT IS NOT THE TABLE'S FAULT — the same refutation at a CONSTANT table -/

/-- `T[0] = T[1] = 1`: the loaded WORD does not depend on the address at all. -/
def constTbl : List Nat := [1, 1]

/-- The constant table is `W`-admissible at the same layout, so the refutation below is not
reached through a refused configuration. -/
theorem constW_is_inhabited :
    LookupW constTbl 5 1 1 0 1 2 1 3 ∧ lookupW 1 constTbl 5 demoEnv :=
  have h : LookupW constTbl 5 1 1 0 1 2 1 3 :=
    LookupW.mk (by omega) (by omega) (by norm_num [constTbl])
      (by intro k hk; interval_cases k <;> norm_num [constTbl])
      (by omega) (by omega) (by omega) (by omega) (by norm_num)
  ⟨h, ⟨1, 0, 1, 2, 1, 3, rfl, h⟩⟩

/-- The constant table's prefix — the `k = 0` leaf now emits a `CX` too, and that is the only
difference from `demoPreOLD`. -/
def constPreOLD : Circ :=
  Circ.seq (Circ.X (GExpr.lit 3))
    (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
      (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
        (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
          (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
            (Circ.CX (GExpr.lit 3) (GExpr.lit 1))))))

noncomputable def constPreComOLD : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (Com.embedU (BaseUCom.CNOT 3 1))))))

noncomputable def constComOLD : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              -- same restatement as `demoComOLD`: the first release node is now
              -- `Com.meas 1 (embedU (X 1)) cskip`, i.e. `resetCell 5 1`, not a bare collapse.
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)
                (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)))))))

theorem constComOLD_is_the_lowering : lookupLowerOLD constTbl 5 1 1 0 1 2 1 3 = some constComOLD := rfl

theorem constPreComOLD_is_the_lowering :
    constPreOLD.toBaseCom (lookupAenv constTbl) 5 demoEnv 0 = some constPreComOLD := rfl

theorem constComOLD_splits (ρ : DensityMat 5) :
    c_eval constComOLD ρ = c_eval (mzChan 5 1) (c_eval constPreComOLD ρ) := rfl

/-- The constant-table prefix's channel, with its output label on the RHS — the `constTbl` twin of
`demoPreOLD_channel`, and the only `dSem` occurrence on this arm. -/
theorem constPreOLD_channel (f : Nat → Bool) :
    c_eval constPreComOLD (pureOf 5 f)
      = pureOf 5 (dSem (lookupAenv constTbl) 0 constPreOLD demoEnv f) := by
  obtain ⟨C, hC, hd⟩ :=
    dFrag_channel_dSem 5 (by norm_num) constPreOLD rfl (lookupAenv constTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCe : C = constPreComOLD := Option.some.inj (hC.symm.trans constPreComOLD_is_the_lowering)
  subst hCe
  exact hd f

/-- **THE RELEASE STILL READS THE ADDRESS** — with a constant table the WORD is address-blind and
the released ANCILLA is not, which is the whole point.  Stated on `c_eval`, as its demo twin. -/
theorem oldConstRelease_reads_the_address :
    (∃ φ : Nat → Bool, c_eval constPreComOLD (pureOf 5 (demoIn 0)) = pureOf 5 φ ∧ φ 1 = false)
      ∧ (∃ φ : Nat → Bool,
            c_eval constPreComOLD (pureOf 5 (demoIn 1)) = pureOf 5 φ ∧ φ 1 = true) :=
  ⟨⟨_, constPreOLD_channel (demoIn 0), rfl⟩, ⟨_, constPreOLD_channel (demoIn 1), rfl⟩⟩

theorem oldConstCross_block_dies (g h φg φh : Nat → Bool)
    (hg : c_eval constPreComOLD (pureOf 5 g) = pureOf 5 φg)
    (hh : c_eval constPreComOLD (pureOf 5 h) = pureOf 5 φh)
    (hne : φg 1 ≠ φh 1) :
    c_eval constComOLD (f_to_vec 5 g * (f_to_vec 5 h)ᴴ) = 0 := by
  rw [pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hg.symm.trans (constPreOLD_channel g)),
    pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hh.symm.trans (constPreOLD_channel h))] at hne
  obtain ⟨Cp, ω, hCp, _hmod, hEq⟩ :=
    dRev_pair_channel 5 (by norm_num) constPreOLD rfl (lookupAenv constTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCpe : Cp = constPreComOLD := Option.some.inj (hCp.symm.trans constPreComOLD_is_the_lowering)
  subst hCpe
  show c_eval constComOLD (outerOf 5 g h) = 0
  rw [constComOLD_splits, hEq g h, c_eval_smul,
    mzChan_kills_disagreeing_blocks 5 1 (by norm_num) _ _ hne, smul_zero]

def constLoad (k : Nat) : Nat → Bool := loadAt constTbl 1 1 0 2 1 3 k (fun _ => false)

/-- The two ideal outputs STILL differ — at the ADDRESS wire, not at the word wire.  MEASURED at
`dim = 5`: `6` and `22` (they were `3` and `11` at `dim = 4`). -/
theorem constLoad_indices :
    funbool_to_nat 5 (constLoad 0) = 6 ∧ funbool_to_nat 5 (constLoad 1) = 22 := ⟨rfl, rfl⟩

theorem oldConstChannel_is_the_mixture :
    c_eval constComOLD (pureVec 5 (inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)))
      = pureOf 5 (constLoad 0) + pureOf 5 (constLoad 1) := by
  obtain ⟨C, hC, hdiag⟩ :=
    dFrag_channel_dSem 5 (by norm_num) (lookupElabOLD constTbl 1 1 0 1 2 1 3) rfl
      (lookupAenv constTbl) demoEnv 0 (dSafe_of_dSafeB rfl)
  have hCe : C = constComOLD := Option.some.inj (hC.symm.trans constComOLD_is_the_lowering)
  subst hCe
  have hin : inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoIn k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have hexp : pureVec 5 (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
      = (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ)
        + (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ) := by
    show (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
        * (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have hd0 : c_eval constComOLD (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ)
      = pureOf 5 (constLoad 0) := hdiag (demoIn 0)
  have hd1 : c_eval constComOLD (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ)
      = pureOf 5 (constLoad 1) := hdiag (demoIn 1)
  obtain ⟨φ0, hφ0, hb0⟩ := oldConstRelease_reads_the_address.1
  obtain ⟨φ1, hφ1, hb1⟩ := oldConstRelease_reads_the_address.2
  have hc1 : c_eval constComOLD (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ) = 0 :=
    oldConstCross_block_dies _ _ φ0 φ1 hφ0 hφ1 (by simp [hb0, hb1])
  have hc2 : c_eval constComOLD (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ) = 0 :=
    oldConstCross_block_dies _ _ φ1 φ0 hφ1 hφ0 (by simp [hb0, hb1])
  rw [hin, hexp, c_eval_add, c_eval_add, c_eval_add, hd0, hd1, hc1, hc2, add_zero, zero_add]

/-- **PROVED — `S` FAILS EVEN WHEN THE TABLE IS CONSTANT.**  `constTbl`'s two rows are
equal, so the loaded word carries NO address information; the read is still address-DEPENDENT
because the unary ancilla is, and it is the ancilla that is measured.

⇒ The defect is the Z-basis release, not the data — and `lookupNmoves`' address-dependence is not
what makes `S` fail. -/
theorem lookupS_fails_at_the_old_lowering_const :
    ¬ lookupS 1 constTbl 5 demoEnv constComOLD := by
  intro hS
  have hspec := hS 1 0 1 2 1 3 rfl constW_is_inhabited.1
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have hout : outVec constTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (constLoad 0) + f_to_vec 5 (constLoad 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (constLoad k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have e := hspec (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [oldConstChannel_is_the_mixture, hout] at e
  have hentry := congrFun (congrFun e (⟨6, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, f_to_vec_apply, constLoad_indices.1, constLoad_indices.2] at hentry
  norm_num at hentry

/-- **PROVED — the OLD program fails `lookup_S_OLD` at the CONSTANT table too.** -/
theorem lookupOLD_S_false_at_a_constant_table : ¬ lookup_S_OLD 1 constTbl :=
  fun hS => lookupS_fails_at_the_old_lowering_const
    (hS 5 demoEnv constW_is_inhabited.2 constComOLD rfl)

end ReleaseControl

/-! ### §10a-ter. The X-basis release under the record-index lowering

This section proves the parts of the coherent-load argument that hold of the shipped program at
the demo point; `lookupS` itself does not hold there (§10a-ter-bis).

**The release leaves a receipt, so `lookupS`'s rank-one equation is unsatisfiable.**
`Circ.toBaseCom` honours `Circ.measure`'s record index, so the release is

    H q ⨾ meas q (X s) cskip ⨾ meas s (P ⨾ X q) cskip

— `MeasuredLookupUncompute.measBitUncompute` plus a recorded outcome on wire `s`, which differs
from `MeasuredANDUncompute.measANDUncompute` in a way no `c_equiv` can absorb: wire `s` is set
when the outcome is 1.  `Circ`'s record slots and its qubit wires are one index space, so the
receipt is a wire of the same register, and the output of the release is a rank-two cq state: two
half-weight branches carrying the same data label and differing exactly on `s`.  `RecordedRelease`
says this in its own words (§5, on `mxAtCell`): *"`c_eval` of a `Com.meas` returns the SUM of the
two branches, so the output of §4 is a rank-2 cq state.  A postcondition of the form
`BranchOnRecord …` is therefore FALSE for every `A`, `B` … The record-branch content is recovered
by CONDITIONING on the record wire"*.  `lookupS` (§4) asks for `c_eval C ρ_in = pureVec (outVec …)`,
a rank-one density in which the record wire reads `f`'s value, so no recording release satisfies
it, at any layout.  The record-sliced reading that can be satisfied is `lookupS_recorded` (§4-bis).

**The record slot is private.**  The record base is the program's own qubit width
`ctrl + 1 = 4`; the recording `X` targets wire `4` and the guard measures wire `4`, both above the
qubit footprint `[0,3]`; `LookupW.hdim` demands `ctrl + 2^d ≤ dim` and `cleanInput` puts the band
in `|0⟩`.  `demoRelease_records_into_a_private_slot` states this shape on the elaborate by `rfl`,
and `LookupW_constrains_the_record_band` states the clause.  `lookupS_recorded` is not refuted at
the demo point by the layout; it is unproved.

## What is proved

1. `demoCom_is_the_lowering` (`rfl`) — the canonical path's own output.  Its last three nodes are
   `H 1`, `meas 1 (X 4) cskip` (the recording measurement) and
   `meas 4 (H 0 ; CNOT 3 0 ; H 0 ; X 1) cskip` (the guard, on the record slot).
2. `demo_release_is_measStep` (`rfl`) — that release is
   `MeasuredRelease.measStep (lit 1) (lit 4) (czBody (lit 3) (lit 0))`, the term the adapter
   column reasons about, record slot included.  This is the anti-lookalike anchor: `⨾` is
   `infixr`, so the parenthesisation is load-bearing and `rfl` pins it, and it pins the slot.
   `czBody`'s `lit 0` is `addrBase`.
3. `demoPrefix_transports_the_superposition` — the reversible prefix (`X 3`, `CCX 3 0 1`, the two
   leaves, the two `CNOT 3 1`) carries `Σ_k α_k |g_k⟩` to `Σ_k α_k |π g_k⟩` with no phase at all:
   each factor is `Com.embedU` of a permutation, so `f_to_vec_X_uc_eval` / `f_to_vec_CNOT_proved` /
   `f_to_vec_CCX_proved` apply branch by branch and `conj_outer_product` lifts to the density.
   Deliberately not via `CircPairRail.dRev_superposition`: that theorem's per-branch coefficient
   is an existential unit phase `ω (F x)`, and a phase that differs between the two address
   branches would break exactly the equation being proved here.
4. `demoLab5_is_the_AND` — at the release the ancilla holds `ctrl ∧ addr` on every branch.  This
   is what makes the X-basis release legal, and it is a statement about the prefix.
5. `demoLab5_released_is_the_load` — the released label is `loadAt`, §3's circuit-free ideal.

Not proved: a channel theorem for the recorded release.  The template is
`RecordedRelease.ff_mxAtCell_records_and_releases` (§4) and `ff_mxAtCell_branchOnRecord` (§5),
which do this for the correction-free cell `X q`.
-/

section CoherentRelease

open FormalRV.Framework.BaseCom (c_equiv)
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease (measStep czBody)

/-- **THE SHIPPED LOWERING AT THE DEMO POINT.**  Compare `demoComOLD`: the last three nodes are
`H 1 ; meas 1 (X 4) cskip ; meas 4 (H 0 ; CNOT 3 0 ; H 0 ; X 1) cskip` where the old one had two
`resetCell`s on wire `1`.  Everything before the release is IDENTICAL — literally `demoPreComOLD`.

The record base is the program's own qubit width `ctrl + 1 = 4`, so

* the recording node is `Com.meas 1 (embedU (X 4)) cskip` — it flips wire 4, a private record
  slot, on outcome `1`;
* the guard node is `Com.meas 4 … cskip` — it measures wire 4;
* the correction body `H 0 ; CNOT 3 0 ; H 0` is `czBody (lit 3) (lit 0)`, whose `0` is
  `addrBase`.

`demoRelease_records_into_a_private_slot` states this shape from the elaborate. -/
noncomputable def demoCom : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              (Com.useq (Com.embedU (BaseUCom.H 1))
                (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
                  (Com.meas 4
                    (Com.useq
                      (Com.useq (Com.embedU (BaseUCom.H 0))
                        (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
                      (Com.embedU (BaseUCom.X 1)))
                    Com.cskip))))))))

/-- **PROVED — `demoCom` IS THE CANONICAL PATH'S OWN OUTPUT.**  `rfl` on `elab → lower`. -/
theorem demoCom_is_the_lowering : lookupLower demoTbl 5 1 1 0 1 2 1 3 = some demoCom := rfl

/-- **PROVED — THE ANTI-LOOKALIKE ANCHOR.**  The elaborate's release is EXACTLY the term the
frozen adapter column reasons about, parentheses included.  `MeasuredRelease.lean` §4 records that
this is the check a previous lane got wrong. -/
theorem demo_release_is_measStep :
    lookupElab demoTbl 1 1 0 1 2 1 3
      = Circ.seq (Circ.X (GExpr.lit 3))
          (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
            (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
              (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                (Circ.seq (Circ.seq Circ.skip Circ.skip)
                  (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                    (measStep (GExpr.lit 1) (GExpr.lit 4)
                      (czBody (GExpr.lit 3) (GExpr.lit 0)))))))) := rfl

/-- The release cell, as a `BaseCom` subterm of `demoCom`. -/
noncomputable def demoRelease : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.H 1))
    (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
      (Com.meas 4
        (Com.useq
          (Com.useq (Com.embedU (BaseUCom.H 0))
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
          (Com.embedU (BaseUCom.X 1)))
        Com.cskip))

theorem demoRelease_is_the_lowering :
    (measStep (GExpr.lit 1) (GExpr.lit 4) (czBody (GExpr.lit 3) (GExpr.lit 0))).toBaseCom
      (lookupAenv demoTbl) 5 demoEnv 0 = some demoRelease := rfl

/-- **PROVED — AT THE SHIPPED DEMO CONFIGURATION THE RELEASE RECORDS INTO A PRIVATE SLOT,
ABOVE EVERY QUBIT BAND.**

**THIS THEOREM WAS `demoRelease_records_into_the_address_band`, AND IT IS NOT MERELY RENAMED —
IT IS REFUTED BY THE REPAIR.**  It read, and PROVED, this conjunction:

    lookupElab demoTbl 1 1 0 1 2 1 3 = … (measStep (lit 1) (lit 0) (czBody (lit 3) (lit 0))) …
      ∧ (0 ≤ 0 ∧ (0:Nat) < 0 + 1)                       -- slot `0` is in the address band [0,1)
      ∧ demoRelease = … (meas 1 (embedU (X 0))) ; (meas 0 …) …

Its second conjunct said the record slot lay INSIDE the address band, and its third exhibited the
lowered nodes that flipped and then measured wire `0` = `addrBase`.  Both are now FALSE: the record
base is `ctrl + 1 = 4` and `measStep`'s second argument is `GExpr.lit 4`.  The statement is
therefore replaced, in place, by the fact that the aliasing is GONE — same three-part shape, so the
two can be diffed:

* the elaborate's release names record slot `4` (`demo_release_is_measStep`, whose `measStep`'s
  second argument is `GExpr.lit 4`);
* `4` is ABOVE the whole qubit footprint `[0, ctrl] = [0, 3]` — that is the arithmetic conjunct,
  and it is what the old one denied;
* consequently the lowered recording node is `Com.meas 1 (embedU (X 4)) cskip` and the guard node
  is `Com.meas 4 … cskip`.  The correction body still names wire `0`, because that `0` is
  `addrBase` and always was.

It never WAS a defect of the gadget.  `unaryQROMSegCoh` records into `cb + 2^d − 2`, correct
relative to a record base that misses the qubit bands; the demo point used to inherit `cb = 0` from
`lookupEnv`, where it was pinned BECAUSE IT USED TO BE DEAD.  The repair was to the record-base
CONVENTION (`c[j]` is wire `qubits + j`), not to a frozen gadget — exactly as the old docstring
predicted. -/
theorem demoRelease_records_into_a_private_slot :
    lookupElab demoTbl 1 1 0 1 2 1 3
        = Circ.seq (Circ.X (GExpr.lit 3))
            (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
              (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
                (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                  (Circ.seq (Circ.seq Circ.skip Circ.skip)
                    (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                      (measStep (GExpr.lit 1) (GExpr.lit 4)
                        (czBody (GExpr.lit 3) (GExpr.lit 0))))))))
      ∧ ¬ (0 ≤ 4 ∧ (4:Nat) < 0 + 1)
      ∧ (3 : Nat) < 4
      ∧ demoRelease
          = Com.useq (Com.embedU (BaseUCom.H 1))
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
                (Com.meas 4
                  (Com.useq
                    (Com.useq (Com.embedU (BaseUCom.H 0))
                      (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
                    (Com.embedU (BaseUCom.X 1)))
                  Com.cskip)) :=
  ⟨demo_release_is_measStep, by omega, by omega, rfl⟩

/-- **PROVED — `LookupW` NOW CONSTRAINS THE RECORD BAND, AND THE GAP IS CLOSED.**

**THIS THEOREM WAS `LookupW_says_nothing_about_the_record_band`, AND IT ASSERTED A GAP.**  It
read, and PROVED,

    LookupW demoTbl 4 1 1 0 1 2 1 3
      ∧ Circ.measSlots (lookupElab demoTbl 1 1 0 1 2 1 3) demoEnv (lookupAenv demoTbl) = [0]
      ∧ (0 ≤ 0 ∧ (0:Nat) < 0 + 1)

— *"the demo configuration IS `LookupW`-well-formed and its record slot `0` IS inside the address
band, so the two are jointly satisfiable and the missing clause is real rather than
hypothetical"*.  Its docstring proposed a `posBase + posStride·W + 1 ≤ cb`-style disjointness
clause and deferred it, because `lookupW`/`cleanInput` are read by
`FormalRV/QParamSpec/LookupStructure.lean` too.

**ALL THREE CONJUNCTS ARE NOW FALSE, and each for a different reason** — which is why this is a
restatement and not a repoint:
1. `LookupW demoTbl 4 …` is false: `hdim` now demands `ctrl + 2^d = 3 + 2 ≤ dim`, so the demo
   width is `5`.
2. `measSlots … = [0]` is false: MEASURED, it is `[4]` — the record base is `ctrl + 1`.
3. `0 ≤ 0 ∧ 0 < 1` is still true of `0`, but `0` is no longer the slot.

What replaces it is the CLOSURE, in the same inhabitation shape: the demo point is admissible, its
record band is exactly the singleton `[4]`, that slot is above the qubit footprint, and `hdim`
is what forces the register to be wide enough to hold it.  The disjointness the old docstring
asked for is now STRUCTURAL, not a hypothesis: the record base IS the qubit width, so no layout can
produce an overlap.  What `LookupW` still has to SAY is only that `dim` reaches the top of the
band — and that is `hdim`. -/
theorem LookupW_constrains_the_record_band :
    LookupW demoTbl 5 1 1 0 1 2 1 3
      ∧ Circ.measSlots (lookupElab demoTbl 1 1 0 1 2 1 3) demoEnv (lookupAenv demoTbl) = [4]
      ∧ ¬ (0 ≤ 4 ∧ (4:Nat) < 0 + 1)
      ∧ (∀ (tbl : List Nat) (dim d W ab nb pb ps ctrl : Nat),
          LookupW tbl dim d W ab nb pb ps ctrl → ctrl + 2 ^ d ≤ dim) :=
  ⟨lookupW_is_inhabited.1, rfl, by omega, fun _ _ _ _ _ _ _ _ _ h => h.hdim⟩

/-- **PROVED — THE SPLIT IS DEFINITIONAL**, and the prefix is the OLD one verbatim. -/
theorem demoCom_splits (ρ : DensityMat 5) :
    c_eval demoCom ρ = c_eval demoRelease (c_eval demoPreComOLD ρ) := rfl

/-! #### The six branch labels the reversible prefix walks through -/

/-- The input label on address branch `k`. -/
def demoLab0 (f : Nat → Bool) (k : Nat) : Nat → Bool := writeAddr 0 1 k f
/-- …after `X 3` (the program's `X(ctrl)`). -/
def demoLab1 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab0 f k) 3 (!(demoLab0 f k) 3)
/-- …after `CCX 3 0 1` (the unary node). -/
def demoLab2 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab1 f k) 1 (xor (demoLab1 f k 1) (demoLab1 f k 3 && demoLab1 f k 0))
/-- …after the `T[1] = 1` leaf's `CX 1 2`. -/
def demoLab3 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab2 f k) 2 (xor (demoLab2 f k 2) (demoLab2 f k 1))
/-- …after the first `CX 3 1`. -/
def demoLab4 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab3 f k) 1 (xor (demoLab3 f k 1) (demoLab3 f k 3))
/-- …after the second `CX 3 1` — the label the release sees. -/
def demoLab5 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab4 f k) 1 (xor (demoLab4 f k 1) (demoLab4 f k 3))

/-- The two-branch superposition carried by a label family. -/
noncomputable def demoVec (h : Nat → (Nat → Bool)) (α : Nat → ℂ) :
    Matrix (Fin (2 ^ 5)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range 2, α k • f_to_vec 5 (h k)

/-- A PERMUTATION moves every branch and touches no amplitude. -/
private theorem demoPush (U : BaseUCom 5) (h h' : Nat → (Nat → Bool)) (α : Nat → ℂ)
    (hU : ∀ k, uc_eval U * f_to_vec 5 (h k) = f_to_vec 5 (h' k)) :
    uc_eval U * demoVec h α = demoVec h' α := by
  show uc_eval U * (∑ k ∈ Finset.range 2, α k • f_to_vec 5 (h k)) = _
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.mul_smul, hU k])

/-- …and conjugation by it keeps the state PURE. -/
private theorem demoStepU (U : BaseUCom 5) (ψ ψ' : Matrix (Fin (2 ^ 5)) (Fin 1) ℂ)
    (h : uc_eval U * ψ = ψ') :
    c_eval (Com.embedU U) (ψ * ψᴴ) = ψ' * ψ'ᴴ := by
  show uc_eval U * (ψ * ψᴴ) * (uc_eval U)ᴴ = _
  rw [conj_outer_product, h]

/-- **PROVED — THE REVERSIBLE PREFIX TRANSPORTS THE SUPERPOSITION, WITH ITS AMPLITUDES AND
WITHOUT A PHASE.**  Not `dRev_superposition`: that gives an EXISTENTIAL per-branch unit phase
`ω (F x)`, and a phase differing between the two address branches would falsify the capstone.  Every
factor here is `embedU` of a permutation, so the coefficient is `1` by construction. -/
theorem demoPrefix_transports_the_superposition (α : Nat → ℂ) (f : Nat → Bool) :
    c_eval demoPreComOLD (demoVec (demoLab0 f) α * (demoVec (demoLab0 f) α)ᴴ)
      = demoVec (demoLab5 f) α * (demoVec (demoLab5 f) α)ᴴ := by
  have h1 : uc_eval (BaseUCom.X 3 : BaseUCom 5) * demoVec (demoLab0 f) α
      = demoVec (demoLab1 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_X_uc_eval 5 3 (by norm_num) _)
  have h2 : uc_eval (BaseUCom.CCX 3 0 1 : BaseUCom 5) * demoVec (demoLab1 f) α
      = demoVec (demoLab2 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CCX_proved 5 3 0 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _)
  have h3 : uc_eval (BaseUCom.CNOT 1 2 : BaseUCom 5) * demoVec (demoLab2 f) α
      = demoVec (demoLab3 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 1 2 _ (by norm_num) (by norm_num)
      (by norm_num))
  have h4 : uc_eval (BaseUCom.CNOT 3 1 : BaseUCom 5) * demoVec (demoLab3 f) α
      = demoVec (demoLab4 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 3 1 _ (by norm_num) (by norm_num)
      (by norm_num))
  have h5 : uc_eval (BaseUCom.CNOT 3 1 : BaseUCom 5) * demoVec (demoLab4 f) α
      = demoVec (demoLab5 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 3 1 _ (by norm_num) (by norm_num)
      (by norm_num))
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.useq Com.cskip Com.cskip)
        (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
          (c_eval (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (c_eval (Com.embedU (BaseUCom.CCX 3 0 1))
              (c_eval (Com.embedU (BaseUCom.X 3))
                (demoVec (demoLab0 f) α * (demoVec (demoLab0 f) α)ᴴ)))))) = _
  rw [demoStepU _ _ _ h1, demoStepU _ _ _ h2]
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.useq Com.cskip Com.cskip)
        (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
          (c_eval (Com.embedU (BaseUCom.CNOT 1 2))
            (demoVec (demoLab2 f) α * (demoVec (demoLab2 f) α)ᴴ)))) = _
  rw [demoStepU _ _ _ h3]
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
        (demoVec (demoLab3 f) α * (demoVec (demoLab3 f) α)ᴴ)) = _
  rw [demoStepU _ _ _ h4, demoStepU _ _ _ h5]

/-- **PROVED — THE RELEASE IS LEGAL: the ancilla holds `ctrl ∧ addr` on EVERY branch.**  This is
`measANDUncompute_perfect`'s hypothesis, and it is the reason a Z-basis reset is tempting and
wrong: the wire is a genuine AND of two wires the state is superposed over.
`measANDUncompute_perfect` does not apply to the recorded release (§10a-ter), but this statement is
about the prefix, and it is the hypothesis any channel theorem for the recorded cell needs in
exactly this form. -/
theorem demoLab5_is_the_AND (f : Nat → Bool) (hf1 : f 1 = false) (hf3 : f 3 = false) (k : Nat) :
    demoLab5 f k 1 = (demoLab5 f k 3 && demoLab5 f k 0) := by
  simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update, hf1, hf3]

/-- **PROVED — AND THE RELEASED LABEL IS §3's CIRCUIT-FREE IDEAL**, on both address branches:
address band still `k`, target band XORed with `T[k]`, ancilla back to `|0⟩`, held control `|1⟩`. -/
theorem demoLab5_released_is_the_load (f : Nat → Bool) (hf1 : f 1 = false) (hf3 : f 3 = false)
    (k : Nat) (hk : k < 2) :
    update (demoLab5 f k) 1 false = loadAt demoTbl 1 1 0 2 1 3 k f := by
  interval_cases k <;>
  · funext w
    match w with
    | 0 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 1 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 2 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 3 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | (n+4) => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]

/-! #### §10a-ter-bis. `S` at the demo point: what is claimed and what is missing

This file does not claim `c_eval demoCom (pureVec 5 (inVec …)) = pureVec 5 (outVec …)` or
`lookupS 1 demoTbl 4 demoEnv demoCom`.  Both are false: `Circ` puts record slots and qubit wires in
one index space, so the receipt is a wire of the same register, and the release's output is a
rank-two cq state (two half-weight branches on the same data label, differing exactly on the
record wire), while `lookupS` demands the rank-one `pureVec (outVec …)` in which that wire reads
`f`'s value.  The release is `measBitUncompute` plus a recorded outcome, and no `c_equiv` absorbs
the set wire, so `measANDUncompute_perfect` gives no route either.  `lookupS_recorded` (§4-bis) is
the record-sliced reading that a recording release can satisfy.

At the demo point: the refutation of the superseded program (§10a-bis) is proved; the shipped
program's `lookupS` is refuted by `LookupStructure.lookupS_fails_at_the_shipped_lowering`, on the
record, not on the layout; there is no positive result.  `lookup_S_stands_open` below records this
as a theorem.

Toward `lookupS_recorded`:

* The well-formedness it needs is in place: the record band is in `LookupW`
  (`hdim : ctrl + 2^d ≤ dim`) and record cleanliness in `cleanInput` (third conjunct) —
  `RecordedRelease.ff_mxAtCell_records_and_releases`'s `hclear`/`hne`, both load-bearing; `hne`
  is structural here, since the record base is the qubit width.  The demo layout is
  `addrBase = 0, ancBase = 1, posBase = 2, ctrl = 3`, at `dim = 5`.
* Not proved: the recorded release's channel on the two-branch superposition, following
  `RecordedRelease` §3–§5 (`h_branch_density`, then `recSlice`), with `czBody_c_equiv_embedU_CZ`
  collapsing the `H ; CX ; H` correction to one `embedU (CZ 3 0)`.  The `d = 1` basis-state half is
  `LookupStructure.demoRelease_on_basis`, and it has the shape `ff_mxAtCell_records_and_releases`
  wants — the two branches share their data label and differ only on wire `4`.  The superposition
  version and every `d ≥ 2` are missing.

The missing object is an off-diagonal (pair-strength) channel theorem for the recorded release,
carrying `outerOf g h` and not only `pureOf g`: `lookupS_recorded`'s content is the cross-address
coherences, and even the `d = 1` demo instance needs it, because the two address branches differ on
the ancilla wire the release measures.  A unitary-conjugation result for a release that writes no
private record wire would be a statement about a different circuit. -/

/-- **The `S` column at the demo point: refutations, and no positive result.**

The first conjunct: the superseded lowering fails `lookupS`.  The second: the two lowerings are
different objects, so that refutation is not a statement about the shipped one.  The third: the
superseded lowering fails `lookupS_recorded` too — the negative control that keeps the record's
`S` field from being satisfiable for free.

The shipped lowering's `lookupS` is refuted downstream, by
`LookupStructure.lookupS_fails_at_the_shipped_lowering` (and `lookupS_holds_is_refuted_at_demoTbl`
reads `¬ S_holds` off it); "stands open" refers to `lookupS_recorded`, which is unproved at every
point, of the shipped lowering and in general. -/
theorem lookup_S_stands_open :
    ¬ lookupS 1 demoTbl 5 demoEnv demoComOLD ∧ demoCom ≠ demoComOLD
      ∧ ¬ lookupS_recorded 1 demoTbl 5 demoEnv demoComOLD :=
  ⟨lookupS_fails_at_the_old_lowering, by simp [demoCom, demoComOLD],
    lookupS_recorded_fails_at_the_old_lowering⟩

end CoherentRelease


/-! ### §10b. `#guard` — small scale, untrusted evaluator, NEVER the claim -/

-- The record base is not a parameter: `FormalRV/Examples/Lookup/LookupLegacy.prog` passes the
-- literal `ctrl+1` (the program's own declared qubit width, since slot `c[j]` is wire
-- `qubits + j`), and `lookupEnv` has no `"cb"`.  So an environment's `"cb"` entry is unread and
-- the elaborate is `cb`-blind.  The hazard is silence: `GExpr.eval`'s var arm returns `0` for an
-- unbound name, so a stale `("cb", v)` binding and a missing one are indistinguishable to the
-- evaluator, and nothing fails loudly except
-- `lookupProg_is_lookupProgOLD_with_the_coherent_release`'s `rfl`.  The first guard below is the
-- compiled statement of that blindness; the second is its attributability control.
--
-- Also checked here:
--   * The space column.  `Circ.measSlots` (deliberately not deduplicated, so a double write would
--     be visible) is exactly `[ctrl+1, ctrl+2, …, ctrl + 2^d − 1]` — `2^d − 1` slots, each written
--     once.  That is the write-once discipline the lowering's arm depends on, and the reason
--     `unaryQROMSegCoh`'s second sub-call takes record base `cb + 2^(d−1) − 1`.
--   * The band is disjoint from the qubits.  `Circ.qubitFootprint ∩ measSlots = []`, and the
--     footprint's maximum is `ctrl` — which is what makes `ctrl + 1` the right base and
--     `LookupW.hdim`'s `ctrl + 2^d ≤ dim` the right width.
--   * The cost column is record-blind.  `Circ.costN?` does not move with `ctrl`'s record band; the
--     eight `Circ.cost?` guards further down are the closed-form check.
private def lookupEnvCb (d W addrBase ancBase posBase posStride ctrl cb : Nat) : VarEnv :=
  [("d", d), ("W", W), ("addrBase", addrBase), ("ancBase", ancBase), ("posBase", posBase),
   ("posStride", posStride), ("ctrl", ctrl), ("cb", cb)]
private def lookupElabCb (tbl : List Nat) (d W ab nb pb ps c cb : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10) (lookupEnvCb d W ab nb pb ps c cb) lookupProg
private def lookupSlots (tbl : List Nat) (d W ab nb pb ps c : Nat) : List Nat :=
  Circ.measSlots (lookupElab tbl d W ab nb pb ps c) (lookupEnv d W ab nb pb ps c) (lookupAenv tbl)
private def lookupFootprint (tbl : List Nat) (d W ab nb pb ps c : Nat) : List Nat :=
  Circ.qubitFootprint (lookupEnv d W ab nb pb ps c) (lookupAenv tbl)
    (lookupElab tbl d W ab nb pb ps c)
-- THE ELABORATE IS BLIND TO A STALE `"cb"` BINDING.
#guard lookupElabCb demoTbl 1 1 0 1 2 1 3 7 == lookupElabCb demoTbl 1 1 0 1 2 1 3 0
#guard lookupElabCb [0,1,2,3] 2 2 0 2 4 1 6 37 == lookupElabCb [0,1,2,3] 2 2 0 2 4 1 6 0
-- ATTRIBUTABLE, and that is the half an equality guard usually omits: varying `ctrl` instead
-- DOES move the term, so the blindness above is a fact about `"cb"` and not about an evaluator
-- that ignores its environment.
#guard lookupElabCb demoTbl 1 1 0 1 2 1 3 0 != lookupElabCb demoTbl 1 1 0 1 2 1 4 0
-- THE SPACE COLUMN, AT THE NEW BASE: exactly `2^d − 1` slots, contiguous from `ctrl + 1`,
-- no repeats, and MOVING WITH `ctrl` (two `ctrl`s per depth, so the base is pinned from both
-- sides rather than fitted at one point).
#guard lookupSlots demoTbl 1 1 0 1 2 1 3 == [4]
#guard lookupSlots demoTbl 1 1 0 1 2 1 9 == [10]
#guard lookupSlots [0,1,2,3] 2 2 0 2 4 1 6 == [7, 8, 9]
#guard lookupSlots [0,1,2,3] 2 2 0 2 4 1 11 == [12, 13, 14]
#guard lookupSlots [1,2,3,0,1,2,3,0] 3 2 0 3 6 1 9 == [10, 11, 12, 13, 14, 15, 16]
#guard lookupSlots [1,2,3,0,1,2,3,0] 3 2 0 3 6 1 11 == [12, 13, 14, 15, 16, 17, 18]
-- …and the count is `2^d − 1` with no repeat, checked as such rather than read off the lists.
#guard [(1,1,0,1,2,1,3), (2,2,0,2,4,1,6), (3,2,0,3,6,1,9)].all (fun p =>
  let s := lookupSlots [1,2,3,0,1,2,3,0] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
             p.2.2.2.2.2.2
  s.length == 2 ^ p.1 - 1 && s.eraseDups.length == s.length)
-- THE RECORD BAND MISSES EVERY QUBIT BAND, and the footprint tops out at `ctrl`.
#guard [(1,1,0,1,2,1,3), (1,2,0,1,2,1,4), (2,2,0,2,4,1,6), (2,2,0,2,4,1,11), (3,2,0,3,6,1,9),
        (3,3,2,5,8,1,11)].all (fun p =>
  let e := lookupElab [1,2,3,0,1,2,3,0] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
             p.2.2.2.2.2.2
  let v := lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  let s := Circ.measSlots e v (lookupAenv [1,2,3,0,1,2,3,0])
  let q := Circ.qubitFootprint v (lookupAenv [1,2,3,0,1,2,3,0]) e
  q.all (fun w => !(s.contains w)) && q.all (fun w => w ≤ p.2.2.2.2.2.2))
-- NOT FREE: the footprint is NON-EMPTY and does reach `ctrl`, so the bound above is tight and
-- not satisfied by refusal.
#guard (lookupFootprint [1,2,3,0,1,2,3,0] 2 2 0 2 4 1 6).contains 6

-- THE FOOTPRINT'S MAXIMUM IS `ctrl`, PINNED FROM BOTH SIDES.  MEASURED (`Circ.qubitFootprint`,
-- the record-blind walk): `d=2 W=2 ab=0 nb=2 pb=4 ps=1 ctrl=6 ⟶ [0,1,2,3,4,5,6]`;
-- `d=3 W=3 ab=2 nb=5 pb=8 ps=1 ctrl=11 ⟶ [2,3,4,5,6,7,8,9,11]`;
-- `d=1 W=2 ab=0 nb=1 pb=2 ps=1 ctrl=4 ⟶ [0,1,2,3,4]`.  ⇒ qubit width `ctrl + 1`, which is what the
-- program declares and therefore what its record base is.

-- `lookupRdepth`'s NEW NON-VACUITY CONJUNCT, pinned from both sides (§11 item 7, closed).
-- The layering walk SUCCEEDS on the real elaborate at six points INCLUDING `d = 0`, which is the
-- point at which the old two-conjunct form was content-free (a refused walk and a real one both
-- report `(toffoliDepth, maxLayerWidth) = (0,0)` there).
#guard [(1,1,0,1,2,1,4), (1,2,0,1,2,1,5), (2,1,0,2,4,1,6), (2,2,0,2,4,1,7), (3,2,0,3,6,1,9),
        (0,2,0,0,0,1,3)].all (fun p =>
  (opSupports (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (lookupAenv [1,2,3,0,3,1,2,2]) 0 [] []
      (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2)).isSome)
-- AND IT IS NOT FREE: the UNELABORATED program fails it, so the conjunct discriminates.
#guard !((opSupports (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2]) 0 [] []
  lookupProg).isSome)
-- …and where the walk succeeds the other two conjuncts hold, at `d = 0,1,2,3`.
#guard [(1,1,0,1,2,1,4), (2,1,0,2,4,1,6), (3,2,0,3,6,1,9), (0,2,0,0,0,1,3)].all (fun p =>
  toffoliDepth (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (lookupAenv [1,2,3,0,3,1,2,2])
      (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2) == 2 ^ p.1 - 1
    && maxLayerWidth (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
        (lookupAenv [1,2,3,0,3,1,2,2])
        (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2) ≤ 1)

-- THE CLOSED FORM, PINNED ON THE REAL ELABORATE AT EIGHT POINTS:
--   `(d,W) ∈ {(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,2),(0,2)}`.
-- This is not the full `d = 0,1,2,3` × `W = 1,2,3` grid — `(0,1)`, `(0,3)`, `(2,·)` at other
-- layouts, `(3,1)` and `(3,3)` are not covered.  The table `[1,2,3,0,3,1,2,2]` has rows with 0, 1
-- and 2 set bits in the window, so `tablePop` is exercised in every arm.
#guard Circ.cost? (lookupEnv 1 1 0 1 2 1 4) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 1 0 1 2 1 4) = some (lookupCost 1 1 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) = some (lookupCost 1 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 1 3 0 1 2 1 6) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 3 0 1 2 1 6) = some (lookupCost 1 3 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 1 0 2 4 1 6) = some (lookupCost 2 1 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = some (lookupCost 2 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 3 0 2 4 2 11) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 3 0 2 4 2 11) = some (lookupCost 2 3 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = some (lookupCost 3 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 0 2 0 0 0 1 3) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 0 2 0 0 0 1 3) = some (lookupCost 0 2 [1,2,3,0,3,1,2,2])

-- AND THE SYMBOLIC RAIL AGREES WITH THE CLOSED FORM — `lookupRcount`'s own statement, at four
-- points.  This is the field the record actually carries (`R_holds`), and unlike Grover's and
-- Shor's it is SATISFIABLE.
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 2 1 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 3 7 30 40 4 99) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 2 3 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 3)
         (lookupRfuel 3) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 3 5 0 3 6 1 12) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 3 5 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [7,0,0,5]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 3 0 2 4 1 8) (lookupAenv [7,0,0,5]))
       = some (lookupCost 2 3 [7,0,0,5])

-- THE DEPTH CLAIM, AT THREE WIDTHS: depth = Toffoli count, and no layer holds two gates.
#guard toffoliDepth (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) = 2 ^ 1 - 1
#guard maxLayerWidth (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) ≤ 1
#guard toffoliDepth (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = 2 ^ 2 - 1
#guard maxLayerWidth (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) ≤ 1
#guard toffoliDepth (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = 2 ^ 3 - 1
#guard maxLayerWidth (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) ≤ 1


-- THE `isGround` HALF OF THE FUEL LAW — evaluator-checked at `d = 0, 1, 2, 3`.
--
-- The minimum ground fuels of the program are
--
--        d = 0 → 6      d = 1 → 16      d = 2 → 22      d = 3 → 28
--
-- against `lookupFuel d = 6d + 10 = 10, 16, 22, 28`.  So the law is loose at `d = 0` (where there
-- is no recursion at all) and exact at every `d ≥ 1`, which is why `Examples/Lookup/Structure.lean`'s
-- induction closes only in its extra-fuel-quantified form.  The positive half (`isGround` at
-- `6d + 10`) is the theorem `LookupStructure.lookupElab_isGround`, ∀ `d`, ∀ `W`, ∀ layout, ∀ table;
-- the `= false` guards below are the negative half, by evaluation, not proof.
#guard FormalRV.QParam.isGround (lookupElab demoTbl 0 2 0 0 0 1 2) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 6
         (lookupEnv 0 2 0 0 0 1 2) lookupProg) = true      -- the measured minimum at d = 0
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 5
         (lookupEnv 0 2 0 0 0 1 2) lookupProg) = false     -- …and one below it

#guard FormalRV.QParam.isGround (lookupElab demoTbl 1 1 0 1 2 1 3) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 16
         (lookupEnv 1 1 0 1 2 1 3) lookupProg) = true      -- the measured minimum at d = 1
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 15
         (lookupEnv 1 1 0 1 2 1 3) lookupProg) = false     -- …and one below it
#guard FormalRV.QParam.isGround (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 22
         (lookupEnv 2 2 0 2 4 1 7) lookupProg) = true      -- the measured minimum at d = 2
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 21
         (lookupEnv 2 2 0 2 4 1 7) lookupProg) = false
#guard FormalRV.QParam.isGround (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 28
         (lookupEnv 3 2 0 3 6 1 9) lookupProg) = true      -- the measured minimum at d = 3
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 27
         (lookupEnv 3 2 0 3 6 1 9) lookupProg) = false

-- THE `d = 2` RELEASE SITES: three measurements, one per internal node, and the TOP one measures
-- `ancBase + 1`, written by a `CCX` controlled by `(ctrl, addrBase + 1)`.  The defect is not a
-- `d = 1` artifact.
#guard measuredWires (lookupElab [1,2,3,0] 2 2 0 2 4 1 6) = [2, 2, 3]
#guard ccxControlsOn 3 (lookupElab [1,2,3,0] 2 2 0 2 4 1 6) = [(6, 1)]

-- THE TABLE CENSUS, PINNED.  `tablePop` is the only place `R` depends on the data, so a wrong
-- reading of it would silently shift every Clifford count.
#guard wordPop 2 3 = 2
#guard wordPop 2 5 = 1
#guard wordPop 1 2 = 0
#guard tablePop 2 2 [1,2,3,0] = 4
#guard tablePop 2 0 [1,2,3,0] = 0
#guard tablePop 1 1 [1,1] = 2

-- THE IDEAL LOAD IS THE RIGHT FUNCTION, at the demo point: address 1, row `T[1] = 1`, so the
-- target wire 2 flips and the control wire 3 is left high.
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 2 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 0 (demoIn 0)) 2 = false
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 3 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 0 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 1 = false

/-! ### §10c. VERIFIER GATE — every theorem this file STATES AS PROVED -/

#verify_clean FormalRV.Examples.Lookup.Spec.lookupProg_is_lookupProgOLD_with_the_coherent_release
#verify_clean FormalRV.Examples.Lookup.Spec.demoComOLD_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoPreComOLD_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoComOLD_splits
#verify_clean FormalRV.Examples.Lookup.Spec.pureOf_bit_eq
#verify_clean FormalRV.Examples.Lookup.Spec.demoPreOLD_channel
#verify_clean FormalRV.Examples.Lookup.Spec.constPreOLD_channel
#verify_clean FormalRV.Examples.Lookup.Spec.oldRelease_reads_the_address
#verify_clean FormalRV.Examples.Lookup.Spec.oldChannel_is_the_mixture
#verify_clean FormalRV.Examples.Lookup.Spec.lookupOLD_S_false_at_demo
#verify_clean FormalRV.Examples.Lookup.Spec.lookupOLD_S_false_at_a_constant_table
-- THE NEGATIVE CONTROL FOR THE CORRECTED `S` FIELD — the corrected line is not satisfiable for
-- free: the superseded Z-basis release fails it at an INHABITED `W` point (`d = 1`).
#verify_clean FormalRV.Examples.Lookup.Spec.demoRec_zero_is_demoLoad
#verify_clean FormalRV.Examples.Lookup.Spec.demoRec_indices
#verify_clean FormalRV.Examples.Lookup.Spec.lookupS_recorded_fails_at_the_old_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.oldConstChannel_is_the_mixture
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demo_release_is_measStep
#verify_clean FormalRV.Examples.Lookup.Spec.demoRelease_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoRelease_records_into_a_private_slot
#verify_clean FormalRV.Examples.Lookup.Spec.LookupW_constrains_the_record_band
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_splits
#verify_clean FormalRV.Examples.Lookup.Spec.demoPrefix_transports_the_superposition
#verify_clean FormalRV.Examples.Lookup.Spec.demoLab5_is_the_AND
#verify_clean FormalRV.Examples.Lookup.Spec.demoLab5_released_is_the_load
-- §10a-ter-bis states what this file does not claim about `S` at the demo point;
-- `lookup_S_stands_open` is what it does claim.
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_S_stands_open
#verify_clean FormalRV.Examples.Lookup.Spec.pureVec_is_pureOf
#verify_clean FormalRV.Examples.Lookup.Spec.lookupProg_is_not_comReady
#verify_clean FormalRV.Examples.Lookup.Spec.lookupW_is_inhabited
#verify_clean FormalRV.Examples.Lookup.Spec.lookupW_refusals_are_attributable
#verify_clean FormalRV.Examples.Lookup.Spec.lookupCost_sees_the_table
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_N_refuted
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_N_iff_moves
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_release_measures_the_address
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_loopsLive_is_vacuous
#verify_clean FormalRV.Examples.Lookup.Spec.d_zero_is_a_real_degeneracy
#verify_clean FormalRV.Examples.Lookup.Spec.W_zero_is_table_blind
#verify_clean FormalRV.Examples.Lookup.Spec.short_table_is_indistinguishable
#verify_clean FormalRV.Examples.Lookup.Spec.overwide_word_is_indistinguishable
#verify_clean FormalRV.Examples.Lookup.Spec.stride_zero_collides
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_fuel_threshold
#verify_clean FormalRV.Examples.Lookup.Spec.rknown_must_carry_d
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_prog
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_aenv
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_S_on_the_circuit

end FormalRV.Examples.Lookup.Spec

/-! ## §11. What is open, and what a reviewer must not assume

Proved elsewhere: `lowers`, `loopsLive`, `N_moves_holds` (so `lookup_N_holds : lookup_N`) and
`A_holds` given `S_holds` (`Examples/Lookup/Structure.lean`); `R_holds` and its ∀-`d` reading
`lookup_R_count_at_every_d_holds` (`Examples/Lookup/Resource.lean`).  `N_refuted` is
`lookup_N_refuted` (§8).

1. `S` is open.  The record's `S` field is `lookupS_recorded`, unproved at every point.  `lookupS`
   is refuted at the demo point (`LookupStructure.lookupS_fails_at_the_shipped_lowering`), for the
   structural reason that a recording release cannot meet a rank-one postcondition, which no
   layout clause can repair.  `LookupObligations.S_holds` needs ∀ `dim`, ∀ layout, ∀ `W` and (via
   the family) ∀ `d`; `Circ.instantiate` cannot unroll `unaryQROMSegCoh` at symbolic `d`, and
   unrolls the leaf `forRange "j" 0 W` only at concrete `W`.  At `d ≥ 2` the release cells are
   interleaved with the reversible blocks, so §10a-ter's `prefix ; release` split does not exist.
   The missing object is named at the end of §10a-ter-bis.  It must not be closed by weakening to
   `lookup_S_classical`, the substitution `SPEC_NORM.md` rule 8 forbids.  `segCall_OKb`'s
   induction on the recursion is syntactic (`isGround && comReady && ctrlFree` at every `d`); it
   carries `lowers`, `loopsLive` and (via `S`) `A`, not `S`.
2. `A` at the demo point is open: the ancilla comes back clean, and `A_holds` is proved only given
   `S_holds`.
3. `GadgetSpec.loopsLive` is vacuous at both levels (residual (b)) — the third instance of
   `SPECS.md` (D3).  The elaborate-level vacuity is universal, because `Circ.instantiate` unrolls
   every loop, so the record's `loopsLive` can never fail for any lane.  Moving the field onto
   `prog` and flipping `loopsRun`'s `.call` arm to `false` would make it bite; both are outside
   this file.
4. `lookupRdepth` is on `elabAt`, not on `pevalAt`, contrary to `SPEC_NORM.md` and `Norm.lean`.
   Structural: `Layering.opSupports` has no symbolic form.  Repointing it at `Circ.pevalAt` is not
   verified, and `R_depth_holds` is open.
5. `N` has no negative control on the `S` line.  All five `lookupNfalse` disjuncts test `comReady`,
   three `W` clauses and the cost's table-sensitivity; nothing in `N` fires if `lookupS_recorded` is
   swapped for `lookup_S_classical`.  A checkable disjunct would need a channel-level separation of
   the coherent and per-address readings, which is a proof, not a statement.
6. `lookupNmoves` is a closed proposition naming `demoTbl`, `dim = 5` and one layout, so
   discharging it settles the field at every `(d, tbl)` because of how the field is stated, not
   because anything general about the program is proved.
7. `lookupSpec_prog`, `lookupSpec_aenv` and `lookupSpec_S_on_the_circuit` are conditionals on the
   uninhabited `LookupObligations` and are not evidence.  The other declarations are controls on
   the statements (fuel, cost census, traps, degeneracies, refusals).
8. `GExpr.eval`'s var arm returns `0` for an unbound name, so a stale binding and a missing one are
   indistinguishable to the evaluator; if `LookupLegacy.prog` and this file disagree about the
   record base, the only loud failure is `lookupProg_is_lookupProgOLD_with_the_coherent_release`'s
   `rfl`.
-/
