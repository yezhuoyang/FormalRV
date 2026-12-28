import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
import FormalRV.Shor.Program.Layering
-- `Circ.measSlots` — the classical slots a program writes, in program order and deliberately not
-- deduplicated.  `Circ.wires` and `Layering.opSupports` merge qubit indices with record slots into
-- one index space, and the lowering honours `Circ.measure`'s record index, so every index-space
-- claim has to name which of the two spaces it is about.  §10a-ter-bis and §10b.
import FormalRV.Shor.Program.Elaborate
-- `outcomeProb` — the shipped single-wire Born read-off; `N` reads one target wire, so no band
-- generalisation is needed here (contrast `FormalRV/Examples/DJ/GadgetSpec.lean` §3, which had to
-- add one). Its closure also supplies `CircTwoRailBridge.pureOf`.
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
# Lookup spec: the program and the spec fields

This part fixes `lookupProg`, its table environment `lookupAenv`, environment `lookupEnv`, fuel
`lookupFuel` and lowering `lookupLower`, and defines the `GadgetSpec` fields: the layout
precondition `LookupW`, the circuit-free ideal load `loadAt` with the states `inVec` and `outVec`,
the coherent load `lookupS` with its record-sliced reading `lookupS_recorded` and the weaker
per-address `lookup_S_classical`, ancilla cleanliness `lookupA` under `cleanInput`, the cost closed
form `lookupCost` behind `lookupRcount` and `lookupRdepth`, and the non-vacuity clauses
`lookupNmoves` and `lookupNfalse` at the demo point `demoTbl`.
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

/-- **The circuit.**  Not a copy: the canonical term of `lookup` in
`FormalRV/QParamSpec/Programs.lean`. -/
def lookupProg : Circ := FormalRV.QParamSpec.Programs.lookup

/-- Where its `call`s resolve.  Closure: `unaryQROM → unaryQROMSeg` (self-recursive), both in the
Gidney library.  `FormalRV.QParamSpec.Oracles.exerciseGadgets` is prepended for uniformity with the
other four lanes; `GadgetEnv.find` takes the first match and the two share no name, so this is the
same environment `FormalRV.QParamSpec.GadgetLibrary.fullEnv` would give — without running `Emit`'s
file-writing `#eval`. -/
def lookupGenv : GadgetEnv :=
  FormalRV.QParamSpec.Oracles.exerciseGadgets ++ FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets

/-- **The table, and the zero-padding trap made explicit.**

`ArrEnv` is `List (String × (Nat → Nat))` — a total function, with no length.  A `List Nat` reaches
the language only through a padding function, and `List.getD` pads with `0`.  Writing it here rather
than hiding it is the point: `LookupW.hlen` is what makes the padding unreachable, and §8's
`short_table_is_indistinguishable` shows that without it the language cannot tell a short table from
a zero-extended one. -/
def lookupAenv (tbl : List Nat) : ArrEnv := [("T", fun k => tbl.getD k 0)]

/-- The parameter point, as the program's seven names.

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

/-- Elaboration fuel.  **Not a constant, and it cannot be.**  `unaryQROMSeg` recurses on `d` via
`Circ.call`, and `Circ.instantiate`'s fuel bounds call depth — so the fuel is linear in `d` where
DJ's and Grover's are constant.  `6·d + 10` is the threshold at which the elaborate is `isGround`,
and it is tight at every `d ≥ 1` — §10b's measured minima are `16, 22, 28` at `d = 1, 2, 3`.
`6·d + 7`, the law of a Z-basis release, is false of this program; the X-basis release is four
fuel deeper (§10a-bis).  The `isGround` claim is not a `#guard`:
`FormalRV/Examples/Lookup/Structure.lean`'s `lookupElab_isGround` proves it ∀ `d`, ∀ `W`, ∀ layout,
∀ table, by induction on the `unaryQROMSegCoh` recursion — the kernel never has to reduce
`isGround` on a concrete term.  The law does not depend on `W` or on the layout, and that is
proved rather than measured.  Fuel is the knob that fails silently (`elab_fuel_zero`); here it
cannot, because too little fuel leaves a `.call` and `Circ.toBaseCom` then returns `none` — a failed
`lookup_W`, not a weaker theorem. -/
def lookupFuel (d : Nat) : VarEnv → Nat := fun _ => 6 * d + 10

/-- The elaborate at a parameter point — the one object every obligation below is stated about. -/
def lookupElab (tbl : List Nat) (d W addrBase ancBase posBase posStride ctrl : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10)
    (lookupEnv d W addrBase ancBase posBase posStride ctrl) lookupProg

/-- Its lowering into the repo's quantum IR at width `dim`.  `elab → lower`, the canonical path,
no third arrow. -/
noncomputable def lookupLower (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Option (BaseCom dim) :=
  (lookupElab tbl d W addrBase ancBase posBase posStride ctrl).toBaseCom
    (lookupAenv tbl) dim (lookupEnv d W addrBase ancBase posBase posStride ctrl) 0

/-! ## §2. `W` — well-formedness.  Highest priority: without these the claim is about another
operator (`SPEC_NORM.md` §1).

Eight of the nine clauses are the parse of the `.prog` file.
`FormalRV/Examples/Lookup/LookupLegacy.prog` has a `spec program:` block whose `requires` line
carries `hd`, `hW`, `hstride`, `hanc`, `hpos`, `hctrl`, `hdim`, `hword`, and `lookup_requires` below
is its parse (`spec_def`, the same mechanism and the same `parseChecked` as `prog_def lookup`), so
the precondition and the circuit it is about come from one text.

One clause is not in the `.prog` file and is Lean-side glue, as `env = groverEnv …` is for Grover.
It is conjoined to the parse in `LookupW` below.

  * `hlen : tbl.length = 2 ^ d` is not expressible, by design.
    `FormalRV/QParamSpec/QParam/GRAMMAR.md` §4 declares array parameters total (*"indexed `T[e]`,
    total — `T[k]` defined ∀ k"*), and the interpreter's `ArrEnv` is `List (String × (Nat → Nat))`
    with no length at all.  A length operator would be a new `GExpr` constructor, which `GRAMMAR.md`
    deliberately excludes.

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

/-! **`lookup_requires` — the parsed `requires` of `FormalRV/Examples/Lookup/LookupLegacy.prog`**:
eight of the nine `W` clauses, as data.  The `Prop` appears only when `SProp.holds` is applied, in
`LookupW`. A `spec_def` cannot carry a `/-- … -/` docstring, hence this `/-! … -/`. -/
spec_def lookup_requires from "FormalRV/Examples/Lookup/LookupLegacy.prog" for "program"

/-- **The preconditions**, on the numbers and on the table.  Nine clauses; sharpenings 1–5 of the
module docstring are `hlen`, `hword`, `hstride`, `hd`/`hW` and the four band clauses.

The first conjunct is the parse (`hd`, `hW`, `hstride`, `hanc`, `hpos`, `hctrl`, `hdim`, `hword`,
in that order, the last read against `lookupAenv tbl`); the one that follows is the glue clause the
language cannot state (see §2's block).
Every field name survives as a theorem in §2b, at the same bare-variable type it had as a
`structure` field, so `hw.hdim` still elaborates and no consumer moved. -/
def LookupW (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Prop :=
  lookup_requires.holds dim (lookupEnv d W addrBase ancBase posBase posStride ctrl)
      (lookupAenv tbl)
    ∧ tbl.length = 2 ^ d

/-! ### §2b. The pin, and the nine field names the rest of the tree still uses

`LookupW_eq` is `Iff.rfl` — a definitional equality, not an equivalence — so the parsed
precondition is not merely equivalent to the arithmetic one the proofs use, it is it.

Why the accessors are stated with their arithmetic types and not as `h.1.1`, `h.1.2.1`, …  An
`obtain`/`.1` against `LookupW` takes its hypotheses' stated types from the whnf of the parse,
which names `GExpr.eval (("dim", dim) :: lookupEnv …) [] …` rather than `d`.  Those are defeq, but
`omega` matches atoms syntactically, so a projection whose result feeds `omega` must go through
`(LookupW_eq …).mp` to recover the bare-variable spelling.  Doing it here, once, is what lets
every downstream `hW.hanc`/`hW.hdim` site — including `FormalRV/Examples/Lookup/Structure.lean`'s —
use the bare-variable spelling.

`{ hd := …, hW := … }` structure-instance syntax does not apply to a `def`, so construction sites
call `LookupW.mk`, which takes the nine proofs in field order. -/

/-- **The pin: the parsed precondition is the arithmetic one the proofs use.**  `Iff.rfl`.
    Edit the `.prog` `requires` line and this breaks. -/
theorem LookupW_eq (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) :
    LookupW tbl dim d W addrBase ancBase posBase posStride ctrl ↔
      ((1 ≤ d ∧ 1 ≤ W ∧ 1 ≤ posStride ∧ addrBase + d ≤ ancBase ∧ ancBase + d ≤ posBase
          ∧ posBase + posStride * W ≤ ctrl ∧ ctrl + 2 ^ d ≤ dim
          ∧ ∀ k, k < 2 ^ d → tbl.getD k 0 < 2 ^ W)
        ∧ tbl.length = 2 ^ d) := Iff.rfl

/-- The nine clauses, in field order — the `structure`'s constructor, as a theorem. -/
theorem LookupW.mk {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (hd : 1 ≤ d) (hW : 1 ≤ W) (hlen : tbl.length = 2 ^ d)
    (hword : ∀ k, k < 2 ^ d → tbl.getD k 0 < 2 ^ W) (hstride : 1 ≤ posStride)
    (hanc : addrBase + d ≤ ancBase) (hpos : ancBase + d ≤ posBase)
    (hctrl : posBase + posStride * W ≤ ctrl) (hdim : ctrl + 2 ^ d ≤ dim) :
    LookupW tbl dim d W addrBase ancBase posBase posStride ctrl :=
  (LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mpr
    ⟨⟨hd, hW, hstride, hanc, hpos, hctrl, hdim, hword⟩, hlen⟩

/-- `1 ≤ d` — at `d = 0` there is one address, no ancilla and no measurement, so the coherent
    claim has no cross-branch content (`d_zero_is_a_real_degeneracy`). -/
theorem LookupW.hd {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : 1 ≤ d :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.1

/-- `1 ≤ W` — at `W = 0` the read writes nothing and the circuit does not depend on the table at
    all (`W_zero_is_table_blind`). -/
theorem LookupW.hW {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : 1 ≤ W :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.1

/-- **The arity refusal.**  A table of length `≠ 2^d` is refused, not zero-padded.
    Glue — see §2: the grammar declares arrays total and has no length operator. -/
theorem LookupW.hlen {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : tbl.length = 2 ^ d :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).2

/-- **The word-width refusal.**  Every entry fits the target band; otherwise `S`'s `y ⊕ T[k]`
    would have to read `y ⊕ (T[k] mod 2^W)`.
    Glue — see §2: it parses as `∀ k < 2^d . T[k] < 2^W`, and the parser then refuses the array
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

/-- **…and everything — qubits *and* records — inside `dim`.**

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

/-- `W` in the record's shape, at a fixed address width `d` and table `tbl` (residual (a)).  Off the
eight-name shape the predicate is `False`, so no obligation below is ever read at an environment the
program was not written for. -/
def lookupW (d : Nat) (tbl : List Nat) (dim : Nat) (env : VarEnv) : Prop :=
  ∃ W addrBase ancBase posBase posStride ctrl : Nat,
    env = lookupEnv d W addrBase ancBase posBase posStride ctrl
      ∧ LookupW tbl dim d W addrBase ancBase posBase posStride ctrl

/-! ## §3. The circuit-free object — the ideal coherent load

`SPEC_NORM.md` rule 2: no spec names a reference circuit.  Everything below is built from `Nat`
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

/-- Write address `k` into the contiguous band `[addrBase, addrBase + d)`, little-endian: wire
`addrBase + i` carries bit `i`.  The endianness is not a convention here — it is forced: the
recursion splits on `addrBase + (d−1)` and adds `2^(d−1)` to the covered constant
(`gidneyGadgets` in `FormalRV/Shor/Program/GidneyPrograms/GadgetLibrary.lean`). -/
def writeAddr (addrBase d k : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun w => if addrBase ≤ w ∧ w < addrBase + d then k.testBit (w - addrBase) else f w

/-- **One address branch of the ideal load.**  The address band still reads `k`, the target band
has been XORed with `T[k]`, the ancillas are untouched, and the held control wire is `|1⟩` — which
it is, because `X(ctrl)` is never undone (sharpening 7). -/
def loadAt (tbl : List Nat) (d W addrBase posBase posStride ctrl k : Nat) (f : Nat → Bool) :
    Nat → Bool :=
  setBit (xorWord posBase posStride W (tbl.getD k 0) (writeAddr addrBase d k f)) ctrl true

/-- The density operator of a pure state given by an amplitude vector.  Not a second rail:
`pureVec_is_pureOf` proves it is the shipped `CircTwoRailBridge.pureOf` at a basis vector, by
`rfl`.  It is needed because `pureOf` takes a basis state, and the whole content of `S` is what
happens to a superposition. -/
noncomputable def pureVec (dim : Nat) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) : DensityMat dim :=
  ψ * ψᴴ

/-- The input: an arbitrary superposition over the `2^d` addresses, on an arbitrary basis state of
every other wire.  No normalisation hypothesis: both sides of `S` are homogeneous of degree two
in `α`, so the normalised and unnormalised readings are equivalent, and the unnormalised one has no
`∑ |α k|² = 1` side condition for a proof to lean on. -/
noncomputable def inVec (dim d addrBase : Nat) (α : Nat → ℂ) (f : Nat → Bool) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range (2 ^ d), α k • f_to_vec dim (writeAddr addrBase d k f)

/-- The ideal output: the same amplitudes on the loaded branches.  `α` is untouched — that is
linearity, and it is the content of the line. -/
noncomputable def outVec (tbl : List Nat) (dim d W addrBase posBase posStride ctrl : Nat)
    (α : Nat → ℂ) (f : Nat → Bool) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range (2 ^ d),
    α k • f_to_vec dim (loadAt tbl d W addrBase posBase posStride ctrl k f)

/-- **The input-state precondition** (sharpening 6): the `d` unary ancillas, the held control wire
and the `2^d − 1` record slots arrive in `|0⟩`.  A hypothesis of `S` and `A` because `GadgetSpec.W`
has no state argument.

The third clause narrows `lookupS`/`lookupS_recorded`/`lookupA` (none of the three is proved),
and it is needed: the X-basis measured AND-uncompute XORs its outcome into the record slot, so a
slot that does not start at `|0⟩` carries the wrong outcome and the `cif` correction fires on the
wrong branch.  That is the `hclear` hypothesis of
`RecordedRelease.ff_mxAtCell_records_and_releases`, whose docstring marks it load-bearing; without
it `S` is false for a reason unrelated to the algorithm.

The band is `[ctrl+1, ctrl+2^d)` because the record base is the program's qubit width `ctrl + 1`.
`LookupW.hdim` puts that band inside `dim`; this clause puts it in `|0⟩`.  Both are needed —
`hdim` alone leaves the slots defined but arbitrary. -/
def cleanInput (d ancBase ctrl : Nat) (f : Nat → Bool) : Prop :=
  (∀ i, i < d → f (ancBase + i) = false) ∧ f ctrl = false
    ∧ (∀ j, j < 2 ^ d - 1 → f (ctrl + 1 + j) = false)

/-- The state is supported in the `b`-eigenspace of wire `q`: `P ρ Pᴴ = ρ`.  The `outcomeProb`
shape (`outcomeProb` in `FormalRV/Shor/ProgramAdapters/Semantics/Measured/CircBornRail.lean`), so
`A` and the Born read-off speak the same projector. -/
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
prose's per-address statement, which a classical loader also satisfies; the content is the
off-diagonal terms, and they appear here because the equation is between two rank-one operators.
A channel that maps this family of pure states to those pure states is the load unitary — the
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
record band.  That is `RecordedRelease` §4's shape (*"the data label `g` is literally the same term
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

/-- **The strictly weaker per-address reading, stated so that it cannot be substituted silently.**

This is what a basis-state proof delivers, and what a classical loader satisfies.  It follows from
`lookupS` by taking `α` the indicator of `k`.  It is not a field of the record and not an
alternative `S`; it is here so that a later hand proving it cannot present it as §4. -/
def lookup_S_classical (d : Nat) (tbl : List Nat) : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C =>
    ∀ W addrBase ancBase posBase posStride ctrl : Nat,
      env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
      LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
      ∀ (k : Nat), k < 2 ^ d → ∀ f : Nat → Bool, cleanInput d ancBase ctrl f →
        c_eval C (pureOf dim (writeAddr addrBase d k f))
          = pureOf dim (loadAt tbl d W addrBase posBase posStride ctrl k f)

/-! ## §5. `A` — ancilla cleanliness.  Its own line, never folded into `S` (`SPEC_NORM.md` §3).

A Z-basis release (`Circ.mz`) would make `A` true precisely because of the measurement that makes
`S` false: a Z-basis reset forces the ancilla to `|0⟩` deterministically.  A gadget can be perfectly
clean and still destroy the interference its caller depends on — which is why `A` is never allowed
to stand in for `S`.  The X-basis release is clean and coherent (`demoLab5_released_is_the_load`
gives both at once), so on the shipped program `A` is a consequence of `S` rather than an
independent guarantee.

But the converse does not hold here, and the norm's wording would mislead.  `S` does stand in for
`A` on this gadget: `lookupS` logically implies all three `A` clauses (see `lookupA`'s docstring for
the band argument).  `A` is a separate line because of placement — no value proof would detect its
failure in general — not because it is independent of the `S` actually written here.  Its content is
real only because `S` is not yet proved in general. -/

/-- **`A` — three clauses, and the third is the honesty.**

* `A1` — every unary-iteration ancilla `ancBase + i`, `i < d`, is returned to `|0⟩`, for every input
  of the `S` family (not merely from the all-zero state).
* `A2` — the borrowed control wire ends in `|1⟩`.
* `A3` — **and it is not `|0⟩`.**  `X(ctrl)` is never undone, so the caller gets the wire back
  dirty.  `SPECS.md` §4's `A` line does not mention this wire at all; `A3` is what makes the
  omission refutable rather than rhetorical.  Its hypothesis `∃ k < 2^d, α k ≠ 0` is not decoration:
  at `α = 0` the state is the zero matrix and every support claim holds trivially.
  **And `A3` is not an independent guard** — the same honesty `FormalRV/Examples/DJ/GadgetSpec.lean`
  records about its own `A3`.  Given `A2` and a non-zero state, `A3` follows (a state cannot be
  supported in both eigenspaces of one wire).  It is kept for its documentary role — deleting it is
  what a "tidying" hand would have to do — and must not be counted as a third independent clause.

Support-in-the-eigenspace rather than a partial trace: a state supported in the range of a rank-one
`P` on one wire is that wire's pure state tensored with the rest.

**The `∃ C` conjunct is not decoration.**  Without it this field is `∀ C, lowering = some C → …`,
which is true the moment the lowering is `none` — `LoweringCert` D1 (`none = none`) on the `A`
line.  Inside the record that hole is plugged from outside, by `GadgetSpec.lowers`; but `lookup_A`
(§10a) is the object `SPEC_NORM.md` §7 names, and it is stated standalone, so it carries its own
witness the way `lookup_W` carries its own.

**And `A` is not logically independent of `S` — the header's "never folded into `S`" is about
placement, not about content.**  Given `LookupW` (`hanc`, `hpos`, `hctrl`) and `cleanInput`, the
ideal output `loadAt tbl d W addrBase posBase posStride ctrl k f` is `false` at every `ancBase + i`
(`i < d`) and `true` at `ctrl`, for every `k` — `writeAddr` touches only `[addrBase, addrBase+d)`,
`xorWord` only the strided target band, and `setBit` only `ctrl`, and the layout clauses put those
three bands strictly below `ancBase`, above `ancBase+d` and at `ctrl` respectively.  So `lookupS`
implies `A1`, `A2` and (with a non-zero state) `A3`: a discharge of `S_holds` would give `A_holds`
for free.  `A` earns its own line here only because `S` is false for this program — which is the
strongest possible argument for the norm's rule, and the honest way to record it.  Do not read the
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

/-! ## §6. `R` — resource.  An independent path: nothing in this section mentions `BaseCom`,
`c_eval` or a matrix, and nothing in §3–§5 mentions `Cost`.  They share `lookupProg` and nothing
else.

`lookupRcount` does not go through `elabAt`.  Its entry point is `Circ.pevalAt`, which inlines the
`call` and leaves loops symbolic; `Circ.instantiate` would unroll the leaf loop and turn the claim
into a measurement at one `W`.  `lookupRdepth` does go through `elabAt`, because the layer model
has no symbolic form; see its own docstring. -/

/-- Compile-time-known parameters for costing.  **`d` is here and `W` is not**, and that split is
the whole design: `d` is the recursion guard (`Norm.lean:168` names this case), `W` is the loop
bound.  `rknown_must_carry_d` (§8) compiles the necessity of the first half; the second half is
visible in `lookupRcount`, which quantifies over `W`. -/
def lookupRknown (d : Nat) : VarEnv := [("d", d)]

/-- Call-inlining fuel for `pevalAt`.  Unrelated to `lookupFuel`: that one elaborates, this one does
not.  Same linear law, same reason (the recursion is a `call`). -/
def lookupRfuel (d : Nat) : Nat := 6 * d + 10

/-- Set bits of `x` below `W` — the leaf's own `CX` count for one table row. -/
def wordPop (W x : Nat) : Nat := ((List.range W).filter (fun i => x.testBit i)).length

/-- The table's total set-bit count inside the word window — the only place the cost depends on the
data, and the reason `R` is not table-blind. -/
def tablePop (d W : Nat) (tbl : List Nat) : Nat :=
  ((List.range (2 ^ d)).map (fun k => wordPop W (tbl.getD k 0))).foldl (· + ·) 0

/-- **The closed form**, in the repo's shipped `Cost` vector, and it is not the prose's number
(sharpening 8).

The unary tree has `2^d − 1` internal nodes and `2^d` leaves.  Each internal node is one `CCX`
(`{t := 7, toff := 1}`), two `CX` and one measure-and-reset (`measure` + `cif (X)`), i.e. `3`
Clifford and `1` measurement.  Plus the program's own `X(ctrl)`.  Each leaf emits one `CX` per set
bit of its row inside the window.

The `2^d − 1` factors are ℕ-truncated on purpose: at `d = 0` the same expression gives `0`
Toffoli and `0` measurements, which is exactly the degeneracy `LookupW.hd` excludes — so one
expression covers every `d`.  Pinned in §10b by `#guard` at eight points on `Circ.cost?` of the
elaborate and four more on the symbolic rail — evaluator-checked, not kernel-checked.  (The
earlier text said "twelve points in §8"; §8 contains exactly two cost facts,
`d_zero_is_a_real_degeneracy` and `W_zero_is_table_blind`.) -/
def lookupCost (d W : Nat) (tbl : List Nat) : Cost :=
  { t     := 7 * (2 ^ d - 1)
  , toff  := 2 ^ d - 1
  , cliff := 7 * (2 ^ d - 1) + 1 + tablePop d W tbl
  , rot   := 0
  , meas  := 2 ^ d - 1 }

/-- `R_count` in the record's shape: the predicate the symbolic cost expression must satisfy.

∀-parametric in the word width — one `CostExpr` covering every `W`, not a measurement at one
size.  The ∀ over the layout is a much weaker thing than it looks: `Circ.costN?`/`costSymN` never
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

/-- **`R` depth is a parallelism claim**, and here the claim is that there is none (sharpening 9):
the Toffoli depth equals the Toffoli count and no layer ever holds two gates, because every `CCX` of
the unary tree is controlled by the ancilla its parent just wrote, and the ancilla at level `j` is
shared by every subtree at that level.  Model: `Layering.toffoliDepth` / `maxLayerWidth` (Cliffords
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

/-! ## §7. `N` — non-vacuity.  Guards everything above. -/

/-- The demo table: `d = 1`, `W = 1`, `T[0] = 0`, `T[1] = 1`.  The smallest table on which the read
is address-dependent — the two rows differ, so a loader that ignored the address cannot pass. -/
def demoTbl : List Nat := [0, 1]

/-- The demo layout at `dim = 5`: address `0`, ancilla `1`, target `2`, held control `3`, and the
record slot `4 = ctrl + 1`, as `LookupW.hdim`'s `ctrl + 2^d ≤ dim` requires; the fifth wire is the
record, not a qubit, and `Circ` keeps both in one index space. -/
def demoEnv : VarEnv := lookupEnv 1 1 0 1 2 1 3

/-- The demo input at address `k`: everything `|0⟩` except the address band. -/
def demoIn (k : Nat) : Nat → Bool := writeAddr 0 1 k (fun _ => false)

/-- **A state the gadget moves** — and it is an `∃`, so it asserts the lowering exists, and it
names two inputs, so it cannot be discharged by a claim about a single point.

At address `0` the target reads `0` (row `T[0] = 0`); at address `1` it reads `1` (row `T[1] = 1`).
That is movement and address dependence in one statement, on the shipped Born read-off. -/
def lookupNmoves : Prop :=
  ∃ C : BaseCom 5,
    lookupLower demoTbl 5 1 1 0 1 2 1 3 = some C
      ∧ outcomeProb 5 (c_eval C (pureOf 5 (demoIn 0))) 2 true = 0
      ∧ outcomeProb 5 (c_eval C (pureOf 5 (demoIn 1))) 2 true = 1

/-- **Five named configurations where the spec would be content-free**, as a disjunction — so
`N_refuted` must refute all five, not merely the easiest.

1. **The calls must be resolved.**  `comReady` of the unelaborated program says `Circ.toBaseCom`
   would accept it.  It is false — `lookupProg` is a `.call` tree — which is what makes
   `lookupFuel` load-bearing rather than decorative.
2. **The arity trap.**  `W` accepting the three-row table `[1,2,3]` at `d = 2`.  It must not:
   `short_table_is_indistinguishable` shows the language cannot tell that table from `[1,2,3,0]`,
   so if `W` admitted it the spec would be provable of the wrong circuit.
3. **The stride trap.**  `W` accepting `posStride = 0`, where every word bit XORs onto one wire.
4. **The word trap.**  `W` accepting the over-wide row `5` at `W = 2`, whose bit 2 is dropped.
5. **The count must see the table.**  `lookupCost 1 1 [1,1] = lookupCost 1 1 [0,0]` says the
   resource line is table-blind.  It is false — the two differ by two Cliffords — which is what
   stops `R` from being a claim about the tree alone.

Attributable: 2, 3 and 4 use one configuration each, differing from an admissible one in exactly
the clause named (`lookupW_refusals_are_attributable`). -/
def lookupNfalse : Prop :=
  lookupProg.comReady = true
    ∨ LookupW [1, 2, 3] 10 2 2 0 2 4 1 6
    ∨ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 0 6
    ∨ LookupW [5, 2, 3, 0] 10 2 2 0 2 4 1 6
    ∨ lookupCost 1 1 [1, 1] = lookupCost 1 1 [0, 0]

end FormalRV.Examples.Lookup.Spec
