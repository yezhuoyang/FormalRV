import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Basis.MeasChainBasis
import FormalRV.QParamSpec.Programs
-- For `Circ.measSlots`, the record-slot analysis: `Circ.wires` merges qubit indices and record
-- slots into one list, so a `Circ.wires`-based space line would be a claim about two index spaces
-- at once.  See `measAdder_R_space`.
import FormalRV.Shor.Program.Elaborate
import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderSpec
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
import FormalRV.QParam.ExH_QFT

/-!
# Gadget spec of the measured Gidney adder

This module states the `GadgetSpec` record for `measAdder`, the call `gidneyAddMeasured [n, 3·n]`
that resolves in `gidneyGadgets` to the forward sweep, the final CX cascade and the X-basis measured
reverse sweep of Gidney's temporary-AND adder (arXiv:1709.06648), on the interleaved layout
`read_idx`, `target_idx`, `carry_idx`. It fixes the data `genv`, `elabFuel`, `nOf`, `cbOf` (the
record base `3n`, `cbOf_eq`), `elabProg` and `lowerProg`, and states each spec line as its own
definition: `measAdder_W` (proved inhabited and not everywhere true), `measAdder_S` on
computational-basis inputs with the output as the record mixture `bandMix`, `measAdder_A` in a
per-branch and an outcome-averaged form, the resource lines `measAdder_R_count`,
`measAdder_R_depth`, `measAdder_R_space` and `measAdder_R_same_object`, and the non-vacuity lines
`measAdder_N_moves` and `measAdder_N_false_at`. It proves `measAdder_N_refuted_holds` by closed
computations at `n = 1`, builds `measAdderSpec` with every remaining obligation as a named
hypothesis, and ends with small-scale `#guard` instantiation checks.

## Conventions

The layout is interleaved at base 0: `read_idx i = 3i`, `target_idx i = 3i+1`, `carry_idx i = 3i+2`.
A program's record slot `c[j]` is wire `qubits + j`, so the record base is `cbOf env = 3n`. Each
release cell is Gidney's X-basis measured AND-uncompute with its phase fixup,
`H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)` (also the measurement-based uncomputation
of GE2021, main.tex line 595). `gidneyMeasReverse` allocates slots in time order: `Circ.measSlots`
is ascending `[3n, 4n)` and slot `3n + k` holds the outcome of cell `n − 1 − k`. Among the spec
lines, only the clause `A2` of `measAdder_A` names the slot of a given carry; the §7 `#guard`s check
the allocation.

## The two paths

`S`, `A` and `N` speak of `BaseCom` and `c_eval`, never of `Cost`; `R` speaks of `CostExpr`, `Cost`
and `circDepth`, never of `BaseCom`. `R` itself has two objects: `measAdder_R_count` is proved on
`Circ.pevalAt` (loops symbolic), while `measAdder_R_depth` is measured on `elabProg` (loops
unrolled), because `Layering.opSupports` unrolls `forRange`; `measAdder_R_same_object` is the
obligation that relates them.

## Scope

This file is the statement: every obligation except the `N` line is an explicit hypothesis of
`measAdderSpec`. The other files of this folder prove them, and `measAdderSpecProved`
(`Ancilla.lean`) is the record with all of them supplied. `measAdder_S` is stated on
computational-basis inputs; the coherent statement `measAdder_coherence_at_n2` is open. Three limits
belong to the `GadgetSpec` record, not to this gadget: `loopsLive` is structurally vacuous after
elaboration (no `forRange` survives); there is no `R_space` field, so `measAdder_R_space` and
`measAdder_R_same_object` ride in the `R_depth` slot; and `W : Nat → VarEnv → Prop` cannot carry an
input-state precondition, so "carries and records start `|0⟩`" lives in `Encodes`.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.MeasAdder.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth opWires)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Arithmetic
  (read_idx target_idx carry_idx adder_input_F gidney_read_val gidney_target_val)
open FormalRV.QParamSpec.Programs (measAdder)
open Matrix

/-! ## §0. The fixed data — environment, fuel, and the parameter reader

Everything below is a function of these four constants, so the spec cannot silently be about a
different elaboration than the one the guards measure. -/

/-- **Where `measAdder`'s one `call` resolves.**  The minimal environment that resolves it — the
`FormalRV/Examples/DJ/GadgetSpec.lean` house convention (`exerciseGadgets` there, the Gidney library
here).

`FormalRV.QParamSpec.GadgetLibrary.fullEnv` is `exerciseGadgets ++ gidneyGadgets ++ shorGadgets`.
`GadgetEnv.find` takes the first match, so the `shorGadgets` suffix can never shadow, and the
`exerciseGadgets` prefix defines none of the eleven names in `measAdder`'s closure.  `#guard` §7
checks the two elaborations agree, so this is a measured claim rather than an assumed one.
`FormalRV.QParamSpec.GadgetLibrary` is not imported: it writes files at elaboration time and a spec
file must have no side effects. -/
def genv : GadgetEnv := gidneyGadgets

/-- **Elaboration fuel.**  `Circ.instantiate` spends one unit per constructor level, and a loop's
trips are unrolled by a `foldl` that passes the same `fuel` to every cell
(`FormalRV/QParam/GateLang.lean`), so the floor is the nesting depth of the inlined tree and is
independent of `n` once the interior loop is non-empty.

A fuel below the floor fails silently: `elabProg` returns a half-elaborated term, and
`measAdder_S`, `measAdder_A`, `measAdder_R_depth`, `measAdder_R_space` and `measAdder_R_same_object`
are all statements about `elabProg`.  The floor, measured — minimal `f` with
`elabAt genv [] f (E n) measAdder = elabAt genv [] 64 …`, with `64` itself stable against `200`:

| `n` | 1 | 2 | 3 | 4 | 5 | 6 | 8 |
|---|---|---|---|---|---|---|---|
| floor | 15 | 15 | 19 | 19 | 19 | 19 | 19 |

At `n ≤ 2` the interior loop has zero trips, so the deepest path (`gidneyMeasReverse` → `forRange`
→ `gidneyMeasInteriorRev` → the release → `cif` → the fixup body) does not exist: the floor is
`n`-independent on `n ≥ 3` but not uniform across the widths `W` admits.  `24` is the floor `19`
plus a margin, in `rFuel`'s style.  `#guard` §7 pins both sides — `24` agrees with `64` at seven
widths, and `18` does not at `n = 3`.

`hasCall = false` is not an elaboration guard.  At fuel `8` this program is call-free and still not
elaborated: it prints `measure(3·0+2)`, an unliteralised index.  `#guard` §7 pins both facts. -/
def elabFuel : Nat := 24

/-- Call-inlining fuel for the `R` path. `Circ.pevalAt` needs 4 passes here: 3 leave a `.call`, on
which `Circ.costSymN` returns `none`. It is unrelated to `elabFuel`, because the resource path does
not elaborate the program. -/
def rFuel : Nat := 8

/-- The width parameter, read out of the environment exactly as the program reads it. -/
def nOf (env : VarEnv) : Nat := (GExpr.var "n").eval env []

/-- **The record base, `3n`, derived from the program.**

`measANDNRelease r t c s` writes an outcome to record slot `s`, and a program's slot `c[j]` is
record wire `qubits + j`, so the base a program hands its callee is that program's own declared
qubit width.  `MeasAdderLegacy.prog` reads `params n` / `program[q: 3·n, c: n]:` with body
`gidneyAddMeasured(n, 3·n) @ id()`, and the shipped `FormalRV.QParamSpec.Programs.measAdder` is

  `Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM`.

The definition below is literally the expression the program passes, which is why it is written in
`GExpr` and not as `3 * nOf env`; `cbOf_eq` is the `rfl` bridge to the arithmetic form.

`GExpr.eval`'s var arm returns `0` for an unbound variable (`FormalRV/QParam/GateLang.lean`), so
reading the base as `(GExpr.var "cb").eval env []` would give `cbOf env = 0` at every environment,
`measAdder_W` would have no inhabitant, and every line stated under it would hold vacuously.
`measAdder_W_at` and `measAdder_W_inhabited` below rule that out. -/
def cbOf (env : VarEnv) : Nat :=
  (GExpr.mul (GExpr.lit 3) (GExpr.var "n")).eval env []

/-- **The bridge, by `rfl`: the record base is three times the width.**  Every site that needs
`3 * nOf env ≤ cbOf env` discharges it from `measAdder_recSep` below, and every site that has to
compute with the base uses this. -/
theorem cbOf_eq (env : VarEnv) : cbOf env = 3 * nOf env := rfl

/-- The elaborated program — the canonical path's first arrow, at a fixed fuel. -/
def elabProg (env : VarEnv) : Circ := elabAt genv [] elabFuel env measAdder

/-- The lowered program — the canonical path's second arrow.  `S`, `A` and `N` are statements about
this, and about nothing that merely resembles it. -/
noncomputable def lowerProg (dim : Nat) (env : VarEnv) : Option (BaseCom dim) :=
  (elabProg env).toBaseCom [] dim env 0

/-- The abbreviation is the record's own expression, so no field can drift from it. -/
theorem lowerProg_def (dim : Nat) (env : VarEnv) :
    lowerProg dim env = (elabAt genv [] elabFuel env measAdder).toBaseCom [] dim env 0 := rfl

/-! ## §1. `W` — well-formedness.  Highest priority: without it the claim is about another
operator. -/

/-! ### `W`: `2 ≤ n`, `3n ≤ dim` and `3n + n ≤ dim`.  ∀-parametric in `dim` and `env`.

This is a module doc, not a docstring: it ends at a `spec_def` command, which is not a declaration
and cannot carry a doc comment.  Nothing in it may spell a comment opener, even inside backticks:
Lean block comments nest.

`2 ≤ n` is this gadget's wire-distinctness condition, and `FormalRV/QParam/SPEC_NORM.md`'s opening
example is the failure it prevents.  `gidneyLast i` and `gidneyMeasLastRev i` read the previous
carry at `3(i−1)+2`; at `i = 0` ℕ-subtraction truncates and that is `3·0+2`, so the gate is
`CX 2 2`, a self-controlled CNOT, whose `uc_eval` is `pad_ctrl dim 2 2 σx` and is not a permutation
(it annihilates the `f 2 = true` half of the basis and doubles the other).
`measAdder_n_one_is_degenerate` (§5c) carries the transcribed witness.

`3n ≤ dim` is the band bound: for `n ≥ 2` the qubit footprint is exactly `[0, 3n)` (`#guard` §7).
At `n = 1` the same program writes wires `3` and `4`, outside the band its own `n` licenses — a
third degeneracy at `n = 1`, on top of the two self-controlled CNOTs and the doubled release.

`3n + n ≤ dim` is containment: the record band `[cbOf env, cbOf env + n)` lies inside the register,
since a release into a slot `≥ dim` is not a wire.  Separation (`3n ≤ cb`: the record band sits
above the qubit band, so no slot aliases a data wire) holds at every environment because the
program passes `cb = 3n`, so it is the theorem `measAdder_recSep` rather than a clause of `W`.
`3n ≤ dim` is implied by containment and is kept because it is the clause naming the qubit band,
which `measAdder_R_space`'s upper bound and `measAdder_S_at_width_one`'s band clause are stated
against.

`W`'s type is `Nat → VarEnv → Prop`: it sees the parameters, never the state.  The input-state
precondition (carries and records start `|0⟩`) therefore lives inside `S` and `A`, as `Encodes`.

The three clauses are the `requires` line of the `spec program:` block in
`FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec`, and `measAdder_requires` below is that line's
parse (`spec_def`, the same file read and the same `parseChecked` as `prog_def measAdder`);
`measAdder_W` is its `holds`.  The parser refuses any free name in a `requires` other than `dim`
and a declared parameter, and the program declares only `n`, so containment is written
`3·n + n ≤ dim`, spelling the base as the expression the program passes.  `cbOf` is defined as
`GExpr.mul (GExpr.lit 3) (GExpr.var "n")`, the sub-tree the parser produces for `3·n`, which is why
`measAdder_W_eq` is an `Iff.rfl`. -/
spec_def measAdder_requires from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "program"

/-- **`measAdder_W dim env` — the precondition, as the record's `W` field.**  The `holds` of the
parsed `requires`; see the three clauses above and in the `.prog` file. -/
def measAdder_W (dim : Nat) (env : VarEnv) : Prop :=
  measAdder_requires.holds dim env []

/-- **The pin: the parsed precondition is the one this file always proved under.**

`Iff.rfl` — a defeq, not an equivalence, so every consumer that projects `measAdder_W`
(`hw.1`, `hw.2.2`) or `rintro`s it keeps working untouched.

Where it is needed explicitly.  An `obtain ⟨…⟩ := hw` takes its hypotheses' stated types from
whnf of `measAdder_W dim env`, which names `GExpr.eval (("dim", dim) :: env) …` rather than
`nOf env` / `cbOf env`.  Those are defeq, but `omega` matches atoms syntactically, so an `obtain`
whose results feed `omega` (or `simp`/`linarith`) must go through `(measAdder_W_eq _ _).mp` to
recover the `nOf`/`cbOf` spelling. -/
theorem measAdder_W_eq (dim : Nat) (env : VarEnv) :
    measAdder_W dim env ↔
      (2 ≤ nOf env ∧ 3 * nOf env ≤ dim ∧ cbOf env + nOf env ≤ dim) := Iff.rfl

/-- **Separation: the record band sits exactly on top of the qubit band, unconditionally.**

A theorem at every environment, because the program passes its own qubit width `3·n` as the record
base.  It is an equality, not an inequality with slack: `cbOf env = 3 * nOf env` exactly
(`cbOf_eq`), so strict separation `3 * nOf env < cbOf env` is false. -/
theorem measAdder_recSep (env : VarEnv) : 3 * nOf env ≤ cbOf env :=
  Nat.le_of_eq (cbOf_eq env).symm

/-- **`W` is inhabited, parametrically, and here is the point.**

The anti-vacuity obligation `cbOf`'s docstring names.  At the canonical environment `[("n", n)]`
the three conjuncts are `2 ≤ n`, `3n ≤ dim` and `4n ≤ dim`, so any device of `4n` wires or more
admits the program — measured (`Circ.wires` of the elaborate is exactly `[0, 4n)`), so `4n` is not
a margin, it is the footprint.

Without this theorem the whole file is one typo away from silence: see `cbOf`.

The proof goes through `(measAdder_W_eq _ _).mpr`: building the triple directly type-checks (it
is a defeq), but the `rw [hn']` steps do not, since the goal names
`GExpr.eval (("dim", dim) :: env) …` and `rw` is syntactic. -/
theorem measAdder_W_at (n dim : Nat) (hn : 2 ≤ n) (hd : 4 * n ≤ dim) :
    measAdder_W dim [("n", n)] := by
  have hn' : nOf [("n", n)] = n := rfl
  have hc' : cbOf [("n", n)] = 3 * n := rfl
  exact (measAdder_W_eq dim [("n", n)]).mpr
    ⟨by rw [hn']; exact hn, by rw [hn']; omega, by rw [hn', hc']; omega⟩

/-- The smallest admitted point, exhibited: `n = 2` on a `dim = 8` device. -/
theorem measAdder_W_inhabited : measAdder_W 8 [("n", 2)] := measAdder_W_at 2 8 (by omega) (by omega)

/-- `measAdder_W` excludes `n = 1` at every `dim`, through its clause `2 ≤ n`.
`measAdder_N_refuted_holds` (§5c) shows that the resource lines are false at that width. -/
theorem measAdder_W_false_at_width_one (dim : Nat) : ¬ measAdder_W dim [("n", 1)] := by
  intro hw
  obtain ⟨h, -, -⟩ := (measAdder_W_eq dim [("n", 1)]).mp hw
  rw [show nOf [("n", 1)] = 1 from rfl] at h
  omega

/-- **And a device of `3n` wires is excluded too** — the qubit band alone is not enough now that
the record band is real and sits above it.  `dim = 7` at `n = 2` fails containment (`6 + 2 ≤ 7` is
false) while passing the old band bound `3n = 6 ≤ 7`, so this control separates the two clauses
instead of restating one of them. -/
theorem measAdder_W_false_at_dim_seven : ¬ measAdder_W 7 [("n", 2)] := by
  intro hw
  obtain ⟨-, -, h⟩ := (measAdder_W_eq 7 [("n", 2)]).mp hw
  rw [show nOf [("n", 2)] = 2 from rfl, show cbOf [("n", 2)] = 6 from rfl] at h
  omega

/-- The input encoding, a precondition of `S` and `A`: `|a⟩` on the read wires, `|b⟩` on the target
wires, `|0⟩` on the carries and on the record slots. On every other wire `f` is arbitrary, so that
the gadget can be used inside a larger register; an equation `f = adder_input_F n a b` would forbid
that.

The sixth clause is the record contract, which `measAdder_W` cannot carry because it does not see
the state. A record write is `r := r XOR outcome`, so on a slot that already holds `1` the `cif`
guard reads the opposite of the outcome and the carry ends at `|1⟩`. It is the hypothesis `hf` of
`mxInto_chan_mixture` (`State.lean`). The slots `[3n, 4n)` lie above the data band, so the clause
does not conflict with the three before it.

`measAdder_Encodes_at_the_encoder` below shows that the encoder `adder_input_F` satisfies all
six. -/
def Encodes (env : VarEnv) (a b : Nat) (f : Nat → Bool) : Prop :=
  a < 2 ^ nOf env ∧ b < 2 ^ nOf env
    ∧ (∀ i, i < nOf env → f (read_idx i) = a.testBit i)
    ∧ (∀ i, i < nOf env → f (target_idx i) = b.testBit i)
    ∧ (∀ i, i < nOf env → f (carry_idx i) = false)
    ∧ (∀ i, i < nOf env → f (cbOf env + i) = false)

/-- **`S`'s and `A1`'s precondition is inhabited — by the file's own encoder.**

The anti-vacuity companion to `measAdder_W_inhabited`: `W` having a point is worthless if
`Encodes` has none at that point, since `measAdder_S` is `∀ a b f, Encodes … → …`.

Clause 6 asks for `f (cbOf env + i) = false`. At `cbOf = 3n` those indices are `≥ 3n`, where
`adder_input_F` is `false`. At a record base of `0` the clause would demand
`adder_input_F n a b i = false` for every `i < n`, which contradicts clause 3 at `i = 0` for any odd
`a` (`read_idx 0 = 0`). -/
theorem measAdder_Encodes_at_the_encoder (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Encodes [("n", n)] a b (adder_input_F n a b) := by
  have hn : nOf [("n", n)] = n := rfl
  have hc : cbOf [("n", n)] = 3 * n := rfl
  refine ⟨by rw [hn]; exact ha, by rw [hn]; exact hb, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hn] at hi; simp [adder_input_F, read_idx, Nat.mul_comm 3 i, hi]
  · intro i hi; rw [hn] at hi
    have h1 : (i * 3 + 1) % 3 = 1 := by omega
    have h2 : (i * 3 + 1) / 3 = i := by omega
    simp [adder_input_F, target_idx, Nat.mul_comm 3 i, h1, h2, hi]
  · intro i hi; simp [adder_input_F, carry_idx]
  · intro i hi
    rw [hn] at hi; rw [hc]
    exact FormalRV.Arithmetic.adder_input_F_at_high n a b (3 * n + i) (by omega)

/-! ## §2. `S` — semantic action, on the canonical path, ∀-parametric

The output of a measured-uncompute adder is classical-quantum.  The release keeps its outcome in a
record slot, so a pure output `c_eval C (pureOf dim f) = pureOf dim g` is unsatisfiable:
`State.lean` proves that one release gives
`½ • pureOf (update (relA c f) s true) + ½ • pureOf (relA c f)` (`release_channel`) and
`mxInto_output_not_pureOf` shows no `pureOf` equals it.

The two branches of a release differ in the record slot only; the qubit content is identical in
both.  Under write-once, records-start-`0` and explicit slots, with the record band above the qubit
band, the whole `n`-release program's output is the uniform mixture over the record band
`[cb, cb+n)` with one qubit content, and that content is the answer.  So `S` says the channel output
is `bandMix dim cb n g`: the qubits hold `a+b` in every branch, and the record holds the outcomes.
`bandMix dim cb 0` is `pureOf dim`, so the pure-output statement is the `n = 0` special case. -/

/- `bandMix` lives on the rail — `FormalRV/QParamSpec/Basis/MeasChainBasis.lean` §1, namespace
`FormalRV.QParamSpec.BasisMeasChain` — because `MxLC`, the mixture ledger a measuring callee
satisfies, is stated with it and `FormalRV/QParamSpec/Basis/Arithmetic/MxLCFold.lean` and
`Basis/ForgetMix.lean` use it.  The `export` below keeps `FormalRV.Examples.MeasAdder.Spec.bandMix`
resolving to that one constant. The note is here because it is about `measAdder_S`, which is stated
in this file.

**The uniform mixture over the record band `[cb, cb+m)`, with one qubit content `g`.**  The output
shape of a program whose only measurements are `m` X-basis releases writing `m` distinct,
initially-`|0⟩` record slots: `2^m` equally weighted branches that differ only in which slots read
`1`.  The peel is at the top slot `cb + m − 1`.

The peel agrees with the program's release order.  `gidneyMeasReverse` allocates its slots in time
order: the `k`-th measurement in time writes slot `cb + k`, so `gidneyMeasLastRev` (which runs
first, on cell `n−1`) writes the bottom slot `cb`, and `gidneyMeasFirstRev` (which runs last, on
cell `0`) writes the top slot `cb + n − 1`.  Measured, `Circ.measSlots` in program order:

  `n = 2 → [6, 7]`   `n = 3 → [9, 10, 11]`   `n = 4 → [12, 13, 14, 15]`   (ascending)

So the last statement of the sequence writes the top slot, which is the slot `bandMix` peels — the
direction `MxL_seq` (`State.lean`) induces in.

`bandMix dim cb m g` depends on the program through `cb` and `m` only.  Its recursion generates all
`2^m` assignments of the slots `[cb, cb+m)` with equal weight, so it is a symmetric function of that
slot set and does not say which release wrote which slot.  That its value does not depend on the
order the slots are peeled is `bandMix_succ_low`, at every `m` (peel the bottom, re-base upward,
land on the same matrix); `bandMix_two_peels_agree` is the `m = 2` instance.  `Encodes`' sixth
clause and `measAdder_R_space`'s membership pair (a set statement plus a length) are symmetric
too, each being a `∀` over the band.  The one clause that pins which carry's outcome lands in which
slot is `measAdder_A`'s `A2`, which names the slot the release of carry `i` writes.

`bandMix dim cb 1` is exactly the proved channel of the shipped release cell, slot and all
(`bandMix_one_is_the_release` and `release_channel` in `State.lean`). -/
export FormalRV.QParamSpec.BasisMeasChain (bandMix bandMix_succ_low bandMix_zero)

/- `bandMix_succ_low` lives with `bandMix` in `Basis/MeasChainBasis.lean` §1; exported above.

**The band peels from the bottom too, at every width.**  `bandMix` is defined peeling the top slot
`cb + m`.  `bandMix_succ_low` says the bottom slot `cb` may be peeled instead, re-basing the
residual band to `[cb+1, cb+1+m)`, and the two land on the same matrix — ∀ `m`, `g`, `cb`, `dim`.

This is the order-blindness statement.  The program's release order is not the definition's peel
order: `gidneyMeasReverse` writes the bottom slot `cb` first in time (`gidneyMeasLastRev`) and the
top slot `cb+n−1` last (`gidneyMeasFirstRev`), while `bandMix` peels the top first.  The lemma lets
the ledger be composed in the program's direction: it carries `MxL_push'` and hence `MxL_seq'`
(`State.lean`), the ascending composition rule ("first in time writes the bottom slots"), so
`MxL_seq` and `MxL_seq'` — opposite slot conventions — have the same conclusion
`MxL … base (m+k) (a ⨾ b) (Fb ∘ Fa)`. -/
/-- The `m = 2` instance of `bandMix_succ_low`: peeling `cb` first and `cb + 1` second gives what
the definition reaches by peeling `cb + 1` first, at the width the file's own `#guard`s run at.
It is two rewrites, not a second proof. -/
theorem bandMix_two_peels_agree (dim cb : Nat) (g : Nat → Bool) :
    bandMix dim cb 2 g
      = ((1 : ℂ) / 2) • (((1 : ℂ) / 2) • (pureOf dim g + pureOf dim (update g (cb + 1) true))
          + ((1 : ℂ) / 2) • (pureOf dim (update g cb true)
              + pureOf dim (update (update g cb true) (cb + 1) true))) := by
  rw [bandMix_succ_low dim cb 1 g]
  show ((1 : ℂ) / 2) • (((1 : ℂ) / 2) • (pureOf dim g + pureOf dim (update g (cb + 1 + 0) true))
      + ((1 : ℂ) / 2) • (pureOf dim (update g cb true)
          + pureOf dim (update (update g cb true) (cb + 1 + 0) true))) = _
  rw [Nat.add_zero]

/- At zero releases the mixture is the pure state, so the pure-output statement is the `m = 0`
instance of `measAdder_S`.  `bandMix_zero` lives in `Basis/MeasChainBasis.lean` §1 with `bandMix`;
exported above. -/

/-- `S`: `|a⟩|b⟩ ↦ |a⟩|(a+b) mod 2ⁿ⟩` for the lowered program `C`, for all `a`, `b` and every
encoded basis input `f`. The registers are read with `gidney_read_val` and `gidney_target_val`
(`FormalRV/Arithmetic/RippleCarryAdder/RippleCarryAdderSpec.lean`). There is one qubit content `g`
with four properties:
* the output density is `bandMix dim cb n g`, the uniform mixture over the record band. The release
  keeps its outcome, so the output is classical-quantum, and the same `g` describes the qubits in
  each of the `2^n` measurement branches;
* `gidney_target_val n g = (a+b) % 2^n`, the sum;
* `gidney_read_val n g = a`, the unchanged addend;
* `∀ k ≥ 3n, g k = f k`, the frame: `g` agrees with the input outside the qubit band. The contents
  of the record slots are given by the mixture.

This is a statement about computational-basis inputs. The statement for a superposition of two
inputs, at `n = 2`, is `measAdder_coherence_at_n2`, which is open. `S` says nothing about the carry
wires; that is `measAdder_A` (`SPEC_NORM.md` §3). -/
def measAdder_S (dim : Nat) (env : VarEnv) (C : BaseCom dim) : Prop :=
  ∀ (a b : Nat) (f : Nat → Bool), Encodes env a b f →
    ∃ g : Nat → Bool,
      c_eval C (pureOf dim f) = bandMix dim (cbOf env) (nOf env) g
        ∧ gidney_target_val (nOf env) g = (a + b) % 2 ^ nOf env
        ∧ gidney_read_val (nOf env) g = a
        ∧ ∀ k, 3 * nOf env ≤ k → g k = f k

/-! ## §3. `A` — ancilla cleanliness.  Mandatory, never folded into `S`, and stated twice. -/

/-- **`A`: every carry ancilla comes back to `|0⟩` — per branch *and* on average.**

`SPECS.md` §3's `A` line demands both readings — per-branch on a basis input, and outcome-averaged
as a channel.  Both are stated here, as `A1` and `A2`, and neither implies the other.

**`A1` — per branch, after its fixup.**  On a basis input the output density is
`bandMix dim cb n g`: the `2^n` measurement branches differ only in the record slots, they share
the single qubit content `g`, and `g (carry i) = false` is therefore the carry's state in every one
of them.  This is the `n`-fold release, all of it: `∀ i < n`.

A pure-output reading of "per branch" is unsatisfiable for a release that keeps its outcome.  The
mixture form does not need the branches to collapse to one; it asserts the carry is clean in all of
them, which is what "the ancilla is returned" means for a measured release.

**`A2` — outcome-averaged, i.e. the channel.**  ∀ `ρ` whose record slot `cb + (n − 1 − i)` starts at
`|0⟩`, written as `proj (cb + (n−1−i)) dim false * ρ = ρ`.  `ρ` is otherwise arbitrary — not a
basis state, not a pure state, not even normalised — so this is a channel claim, strictly stronger
than `A1`.

The slot index is the one the release of carry `i` writes.  `gidneyMeasReverse` allocates record
slots in time order and releases carry `n−1` first, so the cell that releases carry `i` writes slot
`cb + (n − 1 − i)` (`FormalRV.Examples.MeasAdder.Ancilla.cz_gidneyMeasReverse`;
`FormalRV/Shor/Program/GidneyPrograms.lean`).  At the index `cb + i` the clause is false: on a
dirty slot the release inverts — the outcome-`0` branch leaves the guard set and `X` drives the
carry to `|1⟩` in all of the weight — so the conclusion fails at every `i` with `2i ≠ n − 1`
(`Ancilla.lean` §8a: `n = 2`, `dim = 8`, `cb = 6`, `i = 0`, `ρ` reading `0` at slot `6` and `1` at
slot `7`).  The clause assumes one slot clean rather than the whole band, and it is the one clause
in this spec that pins the record's slot allocation.
`FormalRV.Examples.MeasAdder.Ancilla.measAdder_A2_holds` discharges it, and
`measAdder_A2_slot_map_is_not_the_identity` proves the two index maps disagree somewhere `W` admits.

The `∀ ρ` needs the clean-slot precondition.  The reset is conditioned on the slot, and on a state
whose slot already reads `1` the write XORs back to `0`, the `cif` guard selects the other branch,
and the carry ends at `|1⟩` in all of the weight
(`FormalRV.Examples.MeasAdder.Ancilla.zeroAt_release_into`'s docstring is the mechanism).  The
precondition is the language's own contract, records default to `0`.
`FormalRV.Examples.MeasAdder.Ancilla.measAdder_A2_precondition_holds_at_the_encoder` shows the
hypothesis does not empty the claim — the canonical input satisfies it at every `W`-admitted point.

A proof of `A` is not evidence for `S`: a Z-basis measure-and-reset cleans the wire and destroys the
coherence. This is the reason `SPEC_NORM.md` §3 gives for a separate category.

Written as `proj ... * ρ_out * proj ...ᴴ = 0` (the shipped `BaseUCom.proj`, `DensitySem`'s own
projector): the outcome-1 component has zero weight.  `measAdder_A2_gives_zero_born_probability`
below turns that into the Born-rule reading, so the form cannot be dismissed as bookkeeping. -/
def measAdder_A (dim : Nat) (env : VarEnv) : Prop :=
  ∀ C : BaseCom dim, lowerProg dim env = some C →
    -- A1: per branch (one qubit content across every measurement outcome, after its fixup)
    (∀ (a b : Nat) (f : Nat → Bool), Encodes env a b f →
        ∃ g : Nat → Bool, c_eval C (pureOf dim f) = bandMix dim (cbOf env) (nOf env) g
          ∧ ∀ i, i < nOf env → g (carry_idx i) = false)
    -- A2: outcome-averaged (the channel), for every input state clean at the slot the release
    --     of carry `i` actually writes — `cb + (n − 1 − i)`, not `cb + i`
    ∧ (∀ (ρ : DensityMat dim) (i : Nat), i < nOf env →
        proj (cbOf env + (nOf env - 1 - i)) dim false * ρ = ρ →
          proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0)

/-- **`A2` has the physical reading it claims.**  From the projector clause, the Born probability of
reading `1` on carry `i` is exactly `0` — `CircBornRail.outcomeProb`, the repo's own definition, so
this is not a private notion of "clean".  Proved, unconditionally on the shape of `ρ`. -/
theorem measAdder_A2_gives_zero_born_probability {dim : Nat} (q : Nat) (ρ' : DensityMat dim)
    (h : proj q dim true * ρ' * (proj q dim true)ᴴ = 0) :
    outcomeProb dim ρ' q true = 0 := by
  show (Matrix.trace (proj q dim true * ρ' * (proj q dim true)ᴴ)).re = 0
  rw [h, Matrix.trace_zero, Complex.zero_re]

/-! ## §4. `R` — resource.  An independent path: nothing below mentions a state or a matrix. -/

/-- **`R` count: `n` Toffoli, `14n−6` Clifford, `n` measurement, `0` rotation, `7n` T — ∀ n ≥ 2.**

Each carry release is Gidney's X-basis measured AND-uncompute
`H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)` (`meas 1`, `cliff 7`;
`crzCost 0 = {cliff := 3}` because `CZ` is `H·CX·H`), against `meas 1`, `cliff 1` for a
computational-basis `Circ.mz`: `+6` Clifford per cell, and the adder releases `n` carries, so the
Clifford count is `14n−6` rather than `8n−6`.  The other four columns are `t = 7n`, `toff = n`,
`rot = 0`, `meas = n`; the release is Clifford-only, so the Toffoli headline is that of the
papers.  `FormalRV/Shor/Program/GidneyPrograms.lean`, section "The re-derived cost column for the
corrected adder", pins the column on the shipped object at `n ∈ {2,3,5,8,16}`, with a per-cell
attribution guard separating the `H` from the fixup.

The record slot costs nothing: `Circ.costN?` prices `measure` and `cif` by constructor, not by
index.  The program passes `cb = 3·n` and has no free `cb`, so `#guard` §7 sweeps
`cb ∈ {0,1,5,37}` on the gadget `gidneyAddMeasured n cb` at `n ∈ {2,…,8}`, where the base is a
caller-supplied parameter; `R_count` is not quantified over `cb`.

`14n−6` is measured on both `R`-side objects at `n ∈ {2,…,8}`, agreeing everywhere:

`Circ.costN? 0 (E n) [] (elabProg (E n))`
  `= Circ.costN? 0 (E n) [] (Circ.pevalAt genv [] [] rFuel measAdder)`
  `= some { t := 7n, toff := n, cliff := 14n−6, rot := 0, meas := n }`

These are seven instances. The equation at every admitted width is `measAdder_R_same_object`, proved
in `Resource.lean`.

The depth line below is `12n−5` ASAP depth against `14n−6` operations; see `measAdder_R_depth`.

`n` Toffoli over `n` carry ancillas, not `n−1`: `gidneyAddMeasured n` spends a Toffoli on the final
carry and then discards it (`Gidney2025PaperCost.lean`: "Our `gidneyAddMeasured n`: `n` Toffoli.
The paper's `n − 1` drops the final carry.").  `n` is half the reversible Gidney adder's `2n`,
which is the paper's claim.  The `n` fixups are counted unconditionally — `Circ.costN?` costs a
`cif` body at face value, so the count is a worst case, not an expectation; `Cost` has no
probabilistic field.

Stated on the symbolic cost, ∀ n ≥ 2 — not measured at one size.  Via
`GadgetSpec.R_holds_at_every_env` this delivers `Circ.costN?` at every environment, from
`costSymN_sound`, with nothing elaborated.  The program does not read an environment binding
`"cb"` (`elabAt genv [] 24 [("n", n)] measAdder` and `elabAt genv [] 24 [("n", n), ("cb", 37)]
measAdder` are the same term at `n = 1, 2, 3, 4`), so the line quantifies over `n` only. -/
def measAdder_R_count (ce : CostExpr) : Prop :=
  ∀ n : Nat, 2 ≤ n →
    ce.eval [("n", n)] []
      = { t := 7 * n, toff := n, cliff := 14 * n - 6, rot := 0, meas := n }

/-- **`R` depth: exactly `12n − 5`, against `14n − 6` operations — ∀ n ≥ 2.**

At `14n−6` operations, "depth `O(n)`" is not a parallelism claim — it is implied by the count and
cannot fail.  So the line states the exact ASAP depth of the shipped scheduler
(`FormalRV.QParam.ExH.circDepth`, the object `qft_R_depth` in `ExH_QFT.lean` is stated on), and
carries the operation count alongside so that `depth < count` is visible and falsifiable.
Measured on the elaborate at `elabFuel = 24`:

| `n` | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| `circDepth` | 19 | 31 | 43 | 55 | 67 |
| `opWires.length` | 22 | 36 | 50 | 64 | 78 |

The ASAP histogram has maximum layer width 2 at every width: exactly `2n−1` layers hold two
operations — `n` in the forward sweep and `n−1` in the measured reverse sweep — and every other
layer holds one.  `(14n−6) − (12n−5) = 2n−1` is the whole of the gap; the final cascade's CNOTs do
not share a layer, because the carry chain releases their wires at staggered ticks.  So `measAdder`
is essentially sequential: the ASAP schedule saves `2n−1` ticks out of `14n−6` operations and never
runs three gates at once.

**The vacuity guard is part of the obligation.**  `circDepth` is built on
`Layering.supportsOf = (opSupports …).getD []`, so on a program it cannot analyse it returns depth
`0`.  The `isSome` clause rules that out; `#guard` §7 shows the guard is not free (the
un-elaborated `measAdder` fails it). -/
-- `Layering.opSupports` puts qubits and record slots in one index space, so at an aliasing record
-- base a slot lands on a data wire, the ASAP walk serialises against it, and the depth grows.
-- Measured (`ExH.circDepth`, on `gidneyAddMeasured n cb` at literal `cb`, rows `n`, columns
-- `cb = 0..7`; `12n−5` is the aliasing-free value):
--     n = 2:  19  19  20  19  20  19  19  19        12n-5 = 19   (cb = 8..11: 19 19 19 19)
--     n = 3:  31  32  31  32  31  32  31  32        12n-5 = 31   (cb = 8..11: 31 31 31 31)
--     n = 4:  44  43  44  43  44  43   -   -        12n-5 = 43
-- The aliases occur for `cb < 3n` (at `n = 3`, `cb = 7` the depth is `32`), i.e. when the record
-- band overlaps the qubit band, and parity does not decide them.  The program passes `cb = 3n`
-- (depth 19 / 31 / 43 at `n = 2, 3, 4`, i.e. `12n−5`), and `measAdder_recSep` states the
-- separation, so the line carries no guard.
--
-- The other two conjuncts are unconditional: the walk succeeds at every `cb`, and the operation
-- count is `cb`-blind — 22 and 36 on the gadget at `cb = 0..5`, `n = 2, 3`, and 22 / 36 / 50 on
-- the program at `n = 2, 3, 4`.
def measAdder_R_depth : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    (opSupports env [] 0 [] [] (elabProg env)).isSome = true
      ∧ circDepth env [] (elabProg env) = 12 * nOf env - 5
      ∧ (opWires env [] (elabProg env)).length = 14 * nOf env - 6

/-- **`R` space: the qubit footprint is exactly `[0, 3n)` — `2n` operand wires and `n` carry
ancillas — and the record footprint is exactly `[cb, cb+n)`, ∀ n ≥ 2.**

`GadgetSpec` has no field for a space line, so `measAdderSpec` carries this Prop as a conjunct of
`R_depth`.

**Two-sided.**  The upper bound alone (`every wire < 3n`) is satisfied by a gadget that touches one
wire.  The lower bound (`every w < 3n is touched`) is what makes "`3n` qubits" a claim: a variant
that reused a single carry wire would use `2n + 1` wires and falsify it.  Together they say the `W`
band bound `3n ≤ dim` is tight.

Which wires are ancillas, and that they are released, is not restated here: the `n` carries
`carry_idx i = 3i+2` are borrowed and returned, which is `measAdder_A` (`SPEC_NORM.md` rule 4).
There is no reuse: the `n` carries are `n` distinct wires, one per bit position, all live across
the forward sweep.  The measured release saves Toffolis (`n` instead of `2n`), not space.

**Two index spaces.**  `Circ.wires` merges qubit indices and classical record slots into one list
(`FormalRV/QParam/GateLang.lean` says so in its docstring), so a `Circ.wires`-based line would be
false at any record base outside `[0, 3n)`.  The line therefore pins both spaces two-sidedly:
* `Circ.qubitWires` — the qubit footprint is exactly `[0, 3n)`, measured two-sidedly on the
  program at `n ∈ {2,…,8}`; its independence of the record base is measured on the gadget at
  `cb ∈ {0,1,5,37}`;
* `Circ.measSlots` (`Elaborate.lean`) — the record footprint is exactly `[cb, cb+n)`, and its
  length is `n`, i.e. `n` writes for `n` slots.  Records start at `0` and a write is an XOR, so a
  slot written twice is a defect, and at `n = 1` this program writes slot `cb` twice
  (`measAdder_slots_at_width_one`, §5c); the length clause therefore needs `2 ≤ n`. -/
def measAdder_R_space : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    -- the qubit band, two-sided
    (∀ w ∈ Circ.qubitWires env [] (elabProg env), w < 3 * nOf env)
      ∧ (∀ w, w < 3 * nOf env → w ∈ Circ.qubitWires env [] (elabProg env))
    -- the record band, two-sided, plus write-once
      ∧ (Circ.measSlots (elabProg env) env []).length = nOf env
      ∧ (∀ s ∈ Circ.measSlots (elabProg env) env [],
          cbOf env ≤ s ∧ s < cbOf env + nOf env)
      ∧ (∀ k, k < nOf env → cbOf env + k ∈ Circ.measSlots (elabProg env) env [])

/-- The count line and the depth line are about the same circuit. `measAdder_R_count` speaks of
`Circ.pevalAt genv [] [] rFuel measAdder`, whose loops stay symbolic. `measAdder_R_depth` speaks of
`elabProg`, whose loops are unrolled, because `Layering.opSupports` has to unroll a `forRange`. This
Prop says that the two objects have the same concrete cost at every admitted point; without it
"`14n−6` Cliffords" and "depth `12n−5`" would be statements about two unrelated objects. -/
def measAdder_R_same_object : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    Circ.costN? 0 env [] (elabProg env)
      = Circ.costN? 0 env [] (Circ.pevalAt genv [] [] rFuel measAdder)

/-! ## §5. `N` — non-vacuity.  a state the gadget moves, and a named configuration where it is
false. -/

/-- **`N` moves.**  At every `W`-admitted point, `1 + 1 = 2` moves target wire 1 from `0` to `1`.
Attributable: the input bit is exhibited alongside the output bit, so this cannot be satisfied by a
gadget that does nothing.  ∀-parametric — `n` is abstract; only the operands are named.

The output density is `bandMix dim cb n g`, as in `measAdder_S`: this Prop is an instance of `S`
(`measAdder_N_moves_of_S`, `Space.lean`).  The moved bit `g (target 1)` is the same in every
branch. -/
def measAdder_N_moves : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    ∃ (C : BaseCom dim) (g : Nat → Bool),
      lowerProg dim env = some C
        ∧ c_eval C (pureOf dim (adder_input_F (nOf env) 1 1))
            = bandMix dim (cbOf env) (nOf env) g
        ∧ adder_input_F (nOf env) 1 1 (target_idx 1) = false
        ∧ g (target_idx 1) = true

/-- The first named configuration's environment: `n = 2`, `dim = 6`.  The program reads no
`"cb"` binding, so `cbOf env2 = 6`: there is no `cb = 0` configuration of `measAdder`.  See
`measAdder_coherence_at_n2`. -/
def env2 : VarEnv := [("n", 2)]

/-- The second named configuration's environment: `n = 1` — the width `W` excludes.
`cbOf envOne = 3`.  The five `measAdder_N_false_at` limbs measure cost
`{t := 7, toff := 1, cliff := 17, meas := 2}`, depth `15`, ops `16`, qubit footprint `[0, 4]`, and
`measSlots = [3, 3]`. -/
def envOne : VarEnv := [("n", 1)]

/-! ### §5a. Two open properties at named configurations

Neither of these is refuted in this file, so neither is a limb of `measAdder_N_false_at`.
`measAdder_N_retired` carries their disjunction, and §5b states the `N` line on configurations that
are false.

* **`measAdder_coherence_at_n2`.**  A computational-basis release (`Circ.mz`) sends a disagreeing
  off-diagonal to `0`; Gidney's X-basis measured AND-uncompute
  `H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)` keeps that off-diagonal, and the
  annihilation is a Z-basis fact that does not apply to the shipped cells.
* **`measAdder_S_at_width_one`.**  The route "at `dim = 3` or `4` the program writes wires `3`/`4`
  and `pad_u` off the register is the zero matrix" fails:
  `pad_ctrl dim m n M = pad_u dim m proj0 + pad_u dim m proj1 * pad_u dim n M`, so an out-of-band
  target kills only the second summand.  `measAdder_cx24_at_dim3_is_proj0` (`Space.lean` §N1)
  proves `uc_eval (CNOT 2 4 : BaseUCom 3) = pad_u 3 2 proj0`, a projector, and
  `cx_out_of_band_channel_is_identity` (§N3) proves it is the identity on the state the program is
  in there (carry wire `2` has just been released to `|0⟩`). -/

/-- **The superposition reading of `S` at `n = 2`, open.**

The superposition reading of `S` at `n = 2`, `dim = 6`, operands `(2,2)` (ket) and `(0,0)` (bra):
the channel carries `|in₁⟩⟨in₂|` to `|out₁⟩⟨out₂|`, i.e. it acts on a superposition of the two
inputs the way it acts on each.  That is what "the adder is correct" means for an adder used
inside Shor, and it is what `measAdder_S` does not say.

On the qubits it is not a falsifier: both branches satisfy the ANDN invariant `c = r ∧ ¬t` at every
release (see `measAdder_N_false_at_coherence_width_one` for the release-cell algebra), so the
X-basis release's outcome-`1` sign `(-1)^(c ⊕ r∧¬t)` is `+1` on both sides of the outer product
and the two measurement branches add instead of cancelling.  That is what Gidney's fixup is for.
`(2,2)` reads `1` on `carry_idx 1` at its release and `(0,0)` reads `0` (`#guard` §7 measures both
read-offs).  Its right-hand side is `adder_input_F n a ((a+b) % 2^n)` on each side of the outer
product: the encoder reused as the ideal output, since `adder_input_F` puts the value on the
target wires and `false` on the carries.

As written the equation is believed false.  `cbOf env2 = 6`, so the two record writes land at wires
`6` and `7` of a `BaseCom 6`; `Circ.toBaseCom`'s `.measure` arm does not range-check its record
index (`GateLangLower.lean`), so `lowerProg 6 env2` is still `some C` with the writes off the
register, and `dim = 6` is not a `measAdder_W`-admitted point (`W` asks `cbOf + nOf ≤ dim`, i.e.
`8 ≤ dim`).  Independently, the right-hand side is a pure outer product with no record content.
A true statement needs a different `dim`, a right-hand side with the record mixture, or both. -/
def measAdder_coherence_at_n2 : Prop :=
  ∀ C : BaseCom 6, lowerProg 6 env2 = some C →
    c_eval C (outerOf 6 (adder_input_F 2 2 2) (adder_input_F 2 0 0))
      = outerOf 6 (adder_input_F 2 2 0) (adder_input_F 2 0 0)

/-- An open property at `n = 1`.

`measAdder_S` at `n = 1`, with `W` weakened to its band clause alone (`3 * nOf envOne ≤ dim`, i.e.
`3 ≤ dim`).  `measAdder_W` may not appear here: `2 ≤ 1` is false, the hypothesis would be
unsatisfiable and the whole statement vacuously true.

This file neither proves nor refutes it. From the term in `measAdder_n_one_is_degenerate`:
* `CCX 0 1 2` then `CX 0 1` leave `(r, t, c) = (a, a ⊕ b, a ∧ b)`, and `a ∧ b = a ∧ ¬(a ⊕ b)`, so
  the ANDN invariant holds at the first release; that release returns the carry to `|0⟩` and, on a
  basis input, leaves a pure state;
* the two out-of-band writes `CX 2 4` and `CX 2 3` then fire with control wire `2` equal to `0`,
  so they are the identity at every `dim` — at `dim ≤ 4` because the emitted operator is
  `pad_u dim 2 proj0` (`measAdder_cx24_at_dim3_is_proj0`, `cx_out_of_band_channel_is_identity` in
  `Space.lean`), and at `dim ≥ 5` because a `CX` with a `|0⟩` control is the identity; so the frame
  clause `∀ k, 3 ≤ k → g k = f k` holds;
* the second release writes the slot that the first one wrote, so its `cif` reads the XOR of the two
  outcomes. The argument that a release returns its carry to `|0⟩` needs a clean slot and does not
  apply to it, while `measAdder_S` asks for one carry value in all branches.

The resource lines at `n = 1` are refuted by `measAdder_N_refuted_holds`, and the coherence at
`n = 1` is the open `measAdder_N_false_at_coherence_width_one`.

The band clause `3 * nOf envOne ≤ dim` does not cover the record: `cbOf envOne = 3`, so at
`dim = 3` — the smallest `dim` this Prop admits — the single record slot is off the register and
both releases write and read outside it, and the third bullet does not describe that `dim`.  A
containment clause would be `cbOf envOne + nOf envOne ≤ dim` (`4 ≤ dim`), which changes the named
configuration.  `measAdder_cx24_at_dim3_is_proj0` (`Space.lean`) is about the qubit write
`CX 2 4` and is unaffected by this. -/
def measAdder_S_at_width_one : Prop :=
  ∀ (dim : Nat) (C : BaseCom dim), 3 * nOf envOne ≤ dim →
    lowerProg dim envOne = some C → measAdder_S dim envOne C

/-- **The disjunction of the two §5a properties.**  It is not the record's `N_false_at` and no
theorem refutes it (§5a); it names the pair so that a proof of either limb has an object to point
at. -/
def measAdder_N_retired : Prop :=
  measAdder_coherence_at_n2 ∨ measAdder_S_at_width_one

/-- **A falsifier candidate: coherence fails at `n = 1`.  Stated, not proved.**

The equation below is the superposition reading of `S` at `n = 1`, `dim = 3`, ket `(a,b) = (1,1)`,
bra `(0,0)`.  It is believed false, and the mechanism is the second release.

**The release cell as an algebraic rule.**  Write the X-basis release on `(r, t, c)`:
`H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)`.  The `cif` body is diagonal: it
multiplies `|r, t⟩` by `(-1)^(r ∧ ¬t)` and returns the carry to `|0⟩`.  On the off-diagonal
`|r₁,t₁,c₁⟩⟨r₂,t₂,c₂|` the `H`, the dephasing at `measure`, and the fixup give

  `½ · [1 + (-1)^(c₁ ⊕ c₂ ⊕ (r₁ ∧ ¬t₁) ⊕ (r₂ ∧ ¬t₂))] · |r₁,t₁,0⟩⟨r₂,t₂,0|`.

So the release is coherent exactly when the two branches agree on `c ⊕ (r ∧ ¬t)`, and annihilates
the off-diagonal when they disagree.  Both branches satisfying the ANDN invariant `c = r ∧ ¬t` is
the sufficient condition, and it holds at every release of every `n ≥ 2` instance.

**At `n = 1` the invariant breaks at the second release.**  The single carry is released twice —
`gidneyMeasLastRev 0` and `gidneyMeasFirstRev` are the same cell at `n = 1`, and
`measAdder_n_one_is_degenerate` shows both `measure 2`s in the transcribed term.  The first
release respects the invariant and clears wire `2` to `|0⟩`.  At the second release the state is
`(r, t, c) = (1, 0, 0)` on the ket and `(0, 0, 0)` on the bra, so `c ⊕ (r ∧ ¬t)` is `1` on the ket
and `0` on the bra: the fixup signs are `−1` and `+1`, and the off-diagonal is annihilated.  So the
left-hand side below should be `0` while the right-hand side is a nonzero outer product of basis
vectors.

It is not a limb of `measAdder_N_false_at`, because it is not proved: refuting it means pushing
`c_eval` through a `CCX`, a `CX`, two `H`s, two `measure`s, two `cif`s and a `CZ` on an `8 × 8`
complex matrix, and an unproved limb would make `N_refuted` unprovable.  The name follows
`N_false_at`'s convention: the Prop is the claim and a theorem is its refutation.

The record base is `cbOf envOne = 3`, so at `dim = 3` the slot both releases write is off the
register: the `cif` guard reads a wire outside the `BaseCom 3`, and the sign argument above, which
is about the fixup firing, cannot be run there as written.  A refutation also has to settle the
`dim`. -/
def measAdder_N_false_at_coherence_width_one : Prop :=
  ∀ C : BaseCom 3, lowerProg 3 envOne = some C →
    c_eval C (outerOf 3 (adder_input_F 1 1 1) (adder_input_F 1 0 0))
      = outerOf 3 (adder_input_F 1 1 0) (adder_input_F 1 0 0)

/-! ### §5b. `measAdder_N_false_at`: five resource lines at `n = 1`, all proved false in §5c -/

/-- The `R`-space qubit line at `n = 1`: "every qubit the program touches is `< 3n`".

Stated on `Circ.qubitWires`, as `measAdder_R_space` is, so the `N` limb and the `R` line it
falsifies speak of the same analysis.  The record base `cbOf envOne = 3` lies outside `[0, 3·1)`,
and the qubit footprint at `n = 1` is `[0, 1, 2, 3, 4]`, so wire `4` refutes the limb with no help
from the record (`measAdder_wires_at_width_one_escape`). -/
def measAdder_N_false_at_width_one_space : Prop :=
  ∀ w ∈ Circ.qubitWires envOne [] (elabProg envOne), w < 3 * nOf envOne

/-- **The `R`-space record line at `n = 1`**: "`n` writes for `n` slots".

`gidneyMeasReverse` allocates slots in time order: it hands `gidneyMeasLastRev (n−1)` the slot `cb`
and `gidneyMeasFirstRev` the slot `cb + n − 1`.  At `n = 1` those are the same slot, so the single
record cell is written twice.  Records start at `0` and a write is an XOR, so a double write is not
a harmless duplicate — it XORs the two outcomes together and the second `cif` reads the XOR.  The
`n = 1` release degeneracy is therefore a measurable violation of the record discipline. -/
def measAdder_N_false_at_width_one_slots : Prop :=
  (Circ.measSlots (elabProg envOne) envOne []).length = nOf envOne

/-- The named configuration at which the spec fails: the resource lines at `n = 1`. The five limbs
are the count, the ASAP depth, the operation count, the qubit space and the record space. They are
joined by `∨`, so `N_refuted` has to refute all five.

At `n = 1` the forward loop has zero trips, both incoming-carry guards give `skip`, and the single
carry is released twice. So `meas = 2` against `toff = 1`, the depth is `15` and not `12·1 − 5 = 7`,
there are `16` operations and not `14·1 − 6 = 8`, wire `4` lies outside the qubit band, and slot
`cb` is written twice. The clause `2 ≤ n` of `measAdder_W` is therefore needed by each of the five
lines. -/
def measAdder_N_false_at : Prop :=
  (Circ.costN? 0 envOne [] (elabProg envOne)
      = some { t := 7 * nOf envOne, toff := nOf envOne, cliff := 14 * nOf envOne - 6, rot := 0,
               meas := nOf envOne })
  ∨ (circDepth envOne [] (elabProg envOne) = 12 * nOf envOne - 5)
  ∨ ((opWires envOne [] (elabProg envOne)).length = 14 * nOf envOne - 6)
  ∨ measAdder_N_false_at_width_one_space
  ∨ measAdder_N_false_at_width_one_slots

/-! ### §5c. `N_refuted`, discharged — closed `Circ` computations at `envOne`

These live here, upstream of `measAdderSpec`, so the record discharges its `N_refuted` field
instead of taking it as a hypothesis.  Each is a closed evaluation of the shipped `elabProg` at
`envOne`, by `rfl`; nothing is `decide`d. -/

/-- The concrete cost at `n = 1`.  `meas := 2` against `toff := 1` is the whole degeneracy. -/
theorem measAdder_cost_at_width_one :
    Circ.costN? 0 envOne [] (elabProg envOne)
      = some ({ t := 7, toff := 1, cliff := 17, rot := 0, meas := 2 } : Cost) := rfl

/-- Limb 1 refuted — the `R_count` vector is false at `n = 1`: `meas` and `toff` disagree. -/
theorem measAdder_R_count_is_false_at_width_one :
    Circ.costN? 0 envOne [] (elabProg envOne)
      ≠ some { t := 7 * nOf envOne, toff := nOf envOne, cliff := 14 * nOf envOne - 6, rot := 0,
               meas := nOf envOne } := by
  intro h
  rw [measAdder_cost_at_width_one, show nOf envOne = 1 from rfl] at h
  simp [Cost.mk.injEq] at h

/-- The concrete ASAP depth at `n = 1`. -/
theorem measAdder_depth_at_width_one : circDepth envOne [] (elabProg envOne) = 15 := rfl

/-- Limb 2 refuted — `15 ≠ 12·1 − 5 = 7`. -/
theorem measAdder_depth_false_at_width_one :
    circDepth envOne [] (elabProg envOne) ≠ 12 * nOf envOne - 5 := by
  rw [measAdder_depth_at_width_one, show nOf envOne = 1 from rfl]
  omega

/-- The concrete operation count at `n = 1`. -/
theorem measAdder_ops_at_width_one : (opWires envOne [] (elabProg envOne)).length = 16 := rfl

/-- Limb 3 refuted — `16 ≠ 14·1 − 6 = 8`. -/
theorem measAdder_ops_false_at_width_one :
    (opWires envOne [] (elabProg envOne)).length ≠ 14 * nOf envOne - 6 := by
  rw [measAdder_ops_at_width_one, show nOf envOne = 1 from rfl]
  omega

/-- The escaping qubit, exhibited: `gidneyMeasFirstRev` reads `read 1 = 4`, which at `n = 1` does
not exist.  The whole `Circ.qubitWires` list at `envOne`, by `rfl` inside the `show`.

The list is `Circ.qubitWires`, which drops the record positions of `Circ.wires` (the four record
writes of the two releases) and leaves 23 entries; it is the list `measAdder_R_space`'s qubit
clause is about, so the `N` limb and the `R` line speak of the same object. -/
theorem measAdder_wires_at_width_one_escape :
    4 ∈ Circ.qubitWires envOne [] (elabProg envOne) := by
  show 4 ∈ ([0, 1, 2, 0, 1, 2, 2, 1, 0, 1, 1, 2, 2, 4, 2, 3, 2, 2, 1, 0, 1, 1, 2] : List Nat)
  simp

/-- Limb 4 refuted — the qubit footprint escapes `[0, 3·1)`. -/
theorem measAdder_space_false_at_width_one : ¬ measAdder_N_false_at_width_one_space := by
  intro h
  have := h 4 measAdder_wires_at_width_one_escape
  rw [show nOf envOne = 1 from rfl] at this
  omega

/-- **The record column at `n = 1`, measured: slot `3` is written twice.**  `gidneyMeasReverse`
hands `gidneyMeasLastRev (n−1)` the slot `cb` and `gidneyMeasFirstRev` the slot `cb + n − 1`; at
`n = 1` those are one and the same slot, and `cb = cbOf envOne = 3·1 = 3`.  `Circ.measSlots` is
not deduplicated (`Elaborate.lean`) so that this is visible.  By `rfl` on the shipped
elaboration. -/
theorem measAdder_slots_at_width_one :
    Circ.measSlots (elabProg envOne) envOne [] = [3, 3] := rfl

/-- Limb 5 refuted — `2` writes for `1` slot: the record write-once discipline fails at `n = 1`.
This is the same underlying degeneracy as `meas = 2 > toff = 1`, seen in the record column
instead of the cost column. -/
theorem measAdder_slots_false_at_width_one : ¬ measAdder_N_false_at_width_one_slots := by
  intro h
  rw [measAdder_N_false_at_width_one_slots, measAdder_slots_at_width_one,
    show nOf envOne = 1 from rfl] at h
  simp at h

/-- All five limbs of `measAdder_N_false_at` are false. `measAdderSpec` uses this theorem for its
field `N_refuted`, so that field is not a hypothesis. -/
theorem measAdder_N_refuted_holds : ¬ measAdder_N_false_at := by
  rintro (h | h | h | h | h)
  · exact measAdder_R_count_is_false_at_width_one h
  · exact measAdder_depth_false_at_width_one h
  · exact measAdder_ops_false_at_width_one h
  · exact measAdder_space_false_at_width_one h
  · exact measAdder_slots_false_at_width_one h

/-- The elaborated program at `n = 1`, in full, by `rfl` at `elabFuel = 24`. It shows two facts that
`measAdder_N_false_at` uses:
* The cell `H 2 ⨾ measure 2 3 ⨾ cif 3 …` occurs twice. `gidneyMeasLastRev 0` and
  `gidneyMeasFirstRev` are the same cell at `n = 1`, so the single carry is released twice, and both
  releases write slot `cbOf = 3`. A record write is an XOR, so the second `cif 3` reads the XOR of
  the two outcomes.
* `CX 2 4` and `CX 2 3` write wires `3` and `4`, outside the band `[0, 3)`. They come from
  `gidneyMeasFirstRev`, which addresses bit `1`, and bit `1` does not exist at `n = 1`.

`Circ.skip` stands where `gidneyLast 0` and `gidneyMeasLastRev 0` would apply the incoming-carry
`CX`. Their guard is false at `i = 0`, so there is no self-controlled `CX 2 2`.

This is an equality of `Circ` terms. It mentions no state, so by itself it says nothing about
`measAdder_S` at `n = 1`; see `measAdder_S_at_width_one` and
`measAdder_N_false_at_coherence_width_one`. -/
theorem measAdder_n_one_is_degenerate :
    elabProg [("n", 1)]
      = ((Circ.skip ⨾ (Circ.CCX (.lit 0) (.lit 1) (.lit 2) ⨾ Circ.skip))
         ⨾ ((Circ.skip ⨾ Circ.CX (.lit 0) (.lit 1))
            ⨾ ((Circ.skip
                  ⨾ (Circ.H (.lit 2)
                     ⨾ (Circ.measure (.lit 2) (.lit 3)
                        ⨾ Circ.cif (.lit 3)
                            ((Circ.X (.lit 1)
                                ⨾ (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))
                                   ⨾ Circ.X (.lit 1)))
                             ⨾ Circ.X (.lit 2)))))
               ⨾ (Circ.skip
                  ⨾ (Circ.CX (.lit 2) (.lit 4)
                     ⨾ (Circ.CX (.lit 2) (.lit 3)
                        ⨾ (Circ.H (.lit 2)
                           ⨾ (Circ.measure (.lit 2) (.lit 3)
                              ⨾ Circ.cif (.lit 3)
                                  ((Circ.X (.lit 1)
                                      ⨾ (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))
                                         ⨾ Circ.X (.lit 1)))
                                   ⨾ Circ.X (.lit 2)))))))))) := by
  rfl

/-! ## §6. The record

Each spec line is a field of `measAdderSpec`, and each obligation except `N_refuted` is a hypothesis
with a name. A weaker statement would change a type in this file (`SPEC_NORM.md` rule 8). -/

/-- **`SPECS.md` §3, as a `GadgetSpec`.**

The nine hypotheses are the obligations, in `SPEC_NORM.md`'s priority order. `measAdderSpecProved`
(`Ancilla.lean`) supplies all nine.

**`N_refuted` is not a hypothesis: it is discharged.**  `measAdder_N_refuted_holds` (§5c)
supplies it — the field is filled by a theorem in this file, so the `N` line of `SPECS.md` §3 is
closed.  `N_false_at` names only configurations that are false of the program; the two §5a
properties are not falsifiers and are not limbs of it, since a disjunction true of the program
would have an unprovable refutation.

Two of the remaining nine are the record's own anti-vacuity guards and are named for what they
rule out:

* `hLowers` — the lowering succeeds and does at least one operation (`0 < comOps`), which `cskip`
  and any `useq` chain of `cskip`s cannot supply.  It is also what closes the one vacuity channel
  the fuel constant opens: `measAdder_S` and `measAdder_A` are both `∀ C, lowerProg … = some C → …`,
  so if `elabFuel = 16` were ever insufficient at some large `n`, `lowerProg` would be `none` and
  both would be vacuously true at that point.  `hLowers` forbids it at every `W`-admitted point.
* `hLoopsLive` — no loop is empty in the elaborated program.  This is vacuous here: `elabAt` unrolls every loop, so the elaborated term
  has no `forRange` at all and `loopsRun` returns `true` structurally.  The non-vacuous reading is
  on the `R`-path object, which keeps loops symbolic — and there `loopsRun` is `false` at `n = 2`
  and `true` at `n ≥ 3` (`#guard` §7).  That is not a defect: at `n = 2` the adder genuinely has no
  interior cell, so its interior loop is genuinely empty.  `S`, `A` and `R` are stated at `n = 2` as
  well, so nothing depends on this field.  The field is still a dead guard, and repairing that is a
  change to `FormalRV/QParamSpec/Norm.lean`, not to this file.

**The `R_depth` slot carries three named props**, because `GadgetSpec` has `R_count` and
`R_depth` and no `R_space`: `measAdder_R_depth ∧ measAdder_R_space ∧ measAdder_R_same_object`.
Each is a separate `def` with its own name, so none can be dropped or silently weakened; the record
should grow an `R_space` field and a bridging field, and until it does this is where they live. -/
noncomputable def measAdderSpec
    (hLowers : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C)
    (hLoopsLive : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      loopsRun [] env (elabProg env) = true)
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (hR : ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce)
    (hRdepth : measAdder_R_depth)
    (hRspace : measAdder_R_space)
    (hRsame : measAdder_R_same_object)
    (hNmoves : measAdder_N_moves) :
    GadgetSpec where
  name := "measAdder"
  prog := measAdder
  genv := genv
  aenv := []
  fuel := fun _ => elabFuel
  W := measAdder_W
  S := measAdder_S
  lowers := hLowers
  loopsLive := hLoopsLive
  S_holds := hS
  A := measAdder_A
  A_holds := hA
  rknown := []
  rfuel := rFuel
  R_count := measAdder_R_count
  R_holds := hR
  R_depth := measAdder_R_depth ∧ measAdder_R_space ∧ measAdder_R_same_object
  R_depth_holds := ⟨hRdepth, hRspace, hRsame⟩
  N_moves := measAdder_N_moves
  N_moves_holds := hNmoves
  N_false_at := measAdder_N_false_at
  N_refuted := measAdder_N_refuted_holds

section Consequences
variable
  (h1 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C)
  (h2 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    loopsRun [] env (elabProg env) = true)
  (h3 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
  (h4 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
  (h5 : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce)
  (h6 : measAdder_R_depth) (h6b : measAdder_R_space) (h6c : measAdder_R_same_object)
  (h7 : measAdder_N_moves)

/-- **The spec is about `FormalRV.QParamSpec.Programs.measAdder`** — the circuit is a field, and it
is this circuit.  `rfl`, so it breaks loudly if the program is repointed. -/
theorem measAdderSpec_prog :
    (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).prog = measAdder := rfl

/-- …resolved in the environment this file names, and elaborated at the fuel it names. -/
theorem measAdderSpec_genv_and_fuel :
    (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).genv = gidneyGadgets
      ∧ (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).aenv = []
      ∧ (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).fuel [] = 24 :=
  ⟨rfl, rfl, rfl⟩

include h1 h2 h3 h4 h5 h6 h6b h6c h7 in
/-- **What the record then delivers.**  `GadgetSpec.S_on_the_circuit`, instantiated: at every
`W`-admitted parameter point the program's own lowering exists, performs at least one operation, and
satisfies `S`.  No extra hypothesis — this is the record's whole purpose, and it is why `S` had to
be a field of an object carrying the circuit rather than a free-standing theorem. -/
theorem measAdder_S_on_the_circuit (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C ∧ measAdder_S dim env C :=
  (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).S_on_the_circuit dim env hw

include h1 h2 h3 h4 h5 h6 h6b h6c h7 in
/-- **And the `R` line is ∀-parametric by construction.**  One symbolic cost expression
satisfies `measAdder_R_count`, and it computes the shipped concrete count at every environment.
Nothing here elaborates: the resource path never meets `BaseCom`. -/
theorem measAdder_R_at_every_env :
    ∃ ce : CostExpr, measAdder_R_count ce ∧
      ∀ (env' : VarEnv) (aenv' : ArrEnv),
        Circ.costN? 0 env' aenv' (Circ.pevalAt genv [] [] rFuel measAdder)
          = some (ce.eval env' aenv') :=
  (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).R_holds_at_every_env

include h6 h6b h6c in
/-- **The depth, the space and the count are about one circuit.**  The three `R` lines
that `GadgetSpec` carries in its single `R_depth` slot, unpacked: exact ASAP depth `12n−5` against
`14n−6` operations, qubit footprint exactly `[0, 3n)` and record footprint exactly `[cb, cb+n)`,
and the elaborated object costed identically to the loops-symbolic object `measAdder_R_count` is
proved on.  Without the third the first two are claims about circuits nothing relates. -/
theorem measAdder_R_lines_are_one_circuit :
    measAdder_R_depth ∧ measAdder_R_space ∧ measAdder_R_same_object := ⟨h6, h6b, h6c⟩

end Consequences

/-! ## §7. Instantiation checks — `#guard`, small scale, never the claim

`SPEC_NORM.md` rule 3.  These run the shipped evaluators (`Circ.instantiate`, `Circ.cost`,
`circDepth`, `Circ.denote`) at concrete `n`; they are evidence that the ∀-statements above are not
false for a stupid reason, and they are not proofs of anything. -/

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

-- The program passes its own qubit width `3·n` as the record base and reads no `"cb"` binding:
-- `elabProg [("n",n)]` and `elabProg [("n",n),("cb",37)]` are the same term at n = 1,2,3,4, so a
-- `#guard` that sweeps such a binding would repeat one measurement.  Every `cb` sweep below runs
-- on `gadgetAt`, where `cb` is a caller-supplied parameter, or at the single base the program uses.
private def E (n : Nat) : VarEnv := [("n", n)]
private def sizes : List Nat := [2, 3, 4, 5, 6, 7, 8]

-- The gadget, at a literal base — the one place `cb` is still free, and therefore the only place
-- a `cb` sweep measures anything.  `measAdder = call "gidneyAddMeasured" [n, 3·n]` (measured), so
-- `gadgetAt n (3 * n)` is the program's own callee at the program's own base.
private def gadgetAt (n cb : Nat) : Circ :=
  elabAt genv [] elabFuel []
    (Circ.call "gidneyAddMeasured" [GExpr.lit n, GExpr.lit cb] MapExpr.idM)
private def cbs : List Nat := [0, 1, 5, 37]

-- the environment: no shadowing, so `genv` and `FormalRV.QParamSpec.GadgetLibrary.fullEnv`
-- elaborate the same term
#guard rep "measAdder: exerciseGadgets prefix does not shadow the Gidney library"
  (elabAt (FormalRV.QParamSpec.Oracles.exerciseGadgets ++ gidneyGadgets) [] elabFuel (E 4) measAdder
    == elabAt gidneyGadgets [] elabFuel (E 4) measAdder)

-- the fuel: 24 is stable across widths; 18 is not; and `hasCall` is not a guard
#guard rep "measAdder: elabFuel is stable and n-independent"
  (sizes.all (fun n => elabProg (E n) == elabAt genv [] 256 (E n) measAdder))
-- The floor is 15 at n ≤ 2 and 19 at n ≥ 3 (table in `elabFuel`'s docstring), because at n ≤ 2
-- the interior loop has zero trips and the deepest path through `gidneyMeasInteriorRev` does not
-- exist.  A lower bound at one width says nothing about a floor that is not width-uniform, so the
-- floor is pinned from both sides.
#guard rep "measAdder: fuel 18 is NOT enough at n = 3 (the floor is real, and it is 19)"
  (elabAt genv [] 18 (E 3) measAdder != elabAt genv [] 256 (E 3) measAdder)
-- Attributable: the floor really does step at n = 3, which is the fact 16 fell through.  14 fails
-- at n = 2 and 15 succeeds there, while 18 fails at n = 3 — two different plateaus, both exhibited.
#guard rep "measAdder: the floor STEPS at n = 3 (15 suffices at n = 2, 18 does not at n = 3)"
  (elabAt genv [] 15 (E 2) measAdder == elabAt genv [] 256 (E 2) measAdder
    && elabAt genv [] 14 (E 2) measAdder != elabAt genv [] 256 (E 2) measAdder)
-- At fuel 8 the term is call-free and still not elaborated.
#guard rep "measAdder: hasCall = false does NOT mean elaborated"
  (!(elabAt genv [] 8 (E 1) measAdder).hasCall
    && elabAt genv [] 8 (E 1) measAdder != elabProg (E 1))

-- `W`: the band bound is exact for n ≥ 2 and false at n = 1
-- `Circ.qubitWires`, not `Circ.wires`: the releases write record slots and `Circ.wires` merges
-- those into the qubit index space (its own docstring, `FormalRV/QParam/GateLang.lean`).  `W`'s
-- band bound is a qubit claim, so it is measured on the qubit analysis; the record side is
-- measured separately below.
#guard rep "measAdder W: qubit footprint ⊆ [0, 3n) for n ≥ 2"
  (sizes.all (fun n => (Circ.qubitWires (E n) [] (elabProg (E n))).all (fun w => w < 3 * n)))
#guard rep "measAdder W: n = 1 writes OUTSIDE its own band (2 ≤ n is load-bearing)"
  (!((Circ.qubitWires (E 1) [] (elabProg (E 1))).all (fun w => w < 3 * 1)))

-- `R`: the count and the depth, at seven sizes
-- `Circ.costN?`, not `Circ.cost`: the latter is `(cost? …).getD {}`
-- (`FormalRV/QParam/GateLang/CostAndInstantiation.lean`), so a refused tally would read as the
-- all-zero vector.
#guard rep "measAdder R_count: n Toffoli, 14n-6 Clifford, n measurements"
  (sizes.all (fun n => Circ.costN? 0 (E n) [] (elabProg (E n))
    == some ({ t := 7 * n, toff := n, cliff := 14 * n - 6, meas := n } : Cost)))
-- This guard is capped at n ≤ 4, and the cap is not silent.  `ExH.circDepth` carries its
-- scheduler state as a `ready : Nat → Nat` closure that is rebuilt per operation, so a lookup costs
-- O(#ops already scheduled) and the walk is quadratic with a large constant: n ≤ 4 runs in seconds,
-- n = 5 did not finish in ten minutes.  The figures are measured at n = 5 (depth 55, ops 64) and
-- n = 6 (67, 78) — by replaying ExH's own ASAP rule with an accumulator instead of a closure — and
-- both match `12n−5` / `14n−6`.  They are not pinned here because the guard would dominate the
-- build.  ⇒ the formula is fitted at n ∈ {2,3,4,5,6} and pinned at n ∈ {2,3,4}.
#guard rep "measAdder R_depth: ASAP depth = 12n-5, operations = 14n-6 (n <= 4; see note)"
  ([2, 3, 4].all (fun n => circDepth (E n) [] (elabProg (E n)) == 12 * n - 5
    && (opWires (E n) [] (elabProg (E n))).length == 14 * n - 6))
-- Negative control: `7n−4` and `10n−6` are not the depth and the operation count of this program.
#guard rep "measAdder R_depth: the OLD 7n-4 / 10n-6 figures are FALSE on this program"
  ([2, 3, 4].all (fun n => circDepth (E n) [] (elabProg (E n)) != 7 * n - 4
    && (opWires (E n) [] (elabProg (E n))).length != 10 * n - 6))
-- No layer holds three gates, and exactly `2n−1` hold two.  So `finalCxCascade` does not collapse
-- into one layer, which would have width `n`.  `(14n−6) − (12n−5) = 2n−1` is the whole of the gap.
#guard rep "measAdder R_depth: ops - depth = 2n-1 (max layer width 2, never n)"
  ([2, 3, 4].all (fun n =>
    (opWires (E n) [] (elabProg (E n))).length - circDepth (E n) [] (elabProg (E n)) == 2 * n - 1))
#guard rep "measAdder R_depth: the isSome guard is not free (the un-elaborated program fails it)"
  ((opSupports (E 3) [] 0 [] [] (elabProg (E 3))).isSome
    && !(opSupports (E 3) [] 0 [] [] measAdder).isSome)
#guard rep "measAdder R: the symbolic cost exists on the pevalAt object and NOT on the program"
  ((Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder)).isSome
    && !(Circ.costSym measAdder).isSome)
#guard rep "measAdder R_count: the symbolic cost evaluates to the claimed vector"
  (sizes.all (fun n => Circ.costN? 0 (E n) [] (Circ.pevalAt genv [] [] rFuel measAdder)
    == some ({ t := 7 * n, toff := n, cliff := 14 * n - 6, meas := n } : Cost)))
-- The program reads no `"cb"` binding, so the cb-independence of the cost is measured on
-- `gidneyAddMeasured`, where `cb` is a parameter — on the elaborate and on the loops-symbolic
-- object, at four bases including one far outside the register.
#guard rep "measAdder R_count: the gadget's cost does not depend on its record base cb"
  (sizes.all (fun n => cbs.all (fun cb => Circ.costN? 0 [] [] (gadgetAt n cb)
      == some ({ t := 7 * n, toff := n, cliff := 14 * n - 6, meas := n } : Cost))))
#guard rep "measAdder R_count: cb-independence holds on the loops-SYMBOLIC object too"
  ([2, 3, 4].all (fun n => cbs.all (fun cb =>
    Circ.costN? 0 [] [] (Circ.pevalAt genv [] []
        rFuel (Circ.call "gidneyAddMeasured" [GExpr.lit n, GExpr.lit cb] MapExpr.idM))
      == some ({ t := 7 * n, toff := n, cliff := 14 * n - 6, meas := n } : Cost))))

-- `R` space: the qubit footprint is exactly [0, 3n) — both directions, at every cb
-- The upper bound alone is satisfied by a gadget touching one wire; the lower bound is what
-- makes "3n qubits" a claim and what a carry-recycling variant would falsify.
-- On the program there is exactly one base now, so the claim is measured at it, two-sided.
#guard rep "measAdder R_space: the qubit footprint is EXACTLY [0, 3n) on the shipped program"
  (sizes.all (fun n => (Circ.qubitWires (E n) [] (elabProg (E n))).all (fun w => w < 3 * n)
    && (List.range (3 * n)).all
         (fun w => List.contains (Circ.qubitWires (E n) [] (elabProg (E n))) w)))
-- …and the cb-independence of the qubit footprint is measured where cb is a parameter: on the
-- gadget.
#guard rep "measAdder R_space: the gadget's qubit footprint is [0, 3n) at EVERY record base cb"
  (sizes.all (fun n => cbs.all (fun cb =>
    (Circ.qubitWires [] [] (gadgetAt n cb)).all (fun w => w < 3 * n)
      && (List.range (3 * n)).all
           (fun w => List.contains (Circ.qubitWires [] [] (gadgetAt n cb)) w))))
-- The `Circ.wires` form is false: `Circ.wires` merges record slots into the qubit index space,
-- so "footprint ⊆ [0, 3n)" fails, which is why `measAdder_R_space` is stated on `Circ.qubitWires`.
-- A negative control, so a regression to the merged analysis cannot pass silently, measured
--   (a) on the program, at every admitted width — the records sit at [3n, 4n), adjacent to the
--       band, and the merged form fails at all seven sizes;
--   (b) on the gadget at cb = 37, a base far outside the register.
#guard rep "measAdder R_space: the OLD Circ.wires form is FALSE at EVERY width (records escape [0,3n))"
  (sizes.all (fun n => !((Circ.wires (E n) [] (elabProg (E n))).all (fun w => w < 3 * n))))
#guard rep "measAdder R_space: …and on the gadget at the original far base cb = 37, n = 2"
  (!((Circ.wires [] [] (gadgetAt 2 37)).all (fun w => w < 6)))

-- `R` space, record side: the slots are exactly [cb, cb+n), each written once
#guard rep "measAdder R_space: record slots are exactly [3n, 4n), n writes for n slots"
  (sizes.all (fun n =>
    (Circ.measSlots (elabProg (E n)) (E n) []).length == n
      && (Circ.measSlots (elabProg (E n)) (E n) []).all (fun s => 3 * n ≤ s && s < 4 * n)
      && (List.range n).all
           (fun k => (Circ.measSlots (elabProg (E n)) (E n) []).contains (3 * n + k))))
-- …and the same claim on the gadget, at every cb in the sweep.
#guard rep "measAdder R_space: the gadget's record slots are exactly [cb, cb+n) at EVERY cb"
  (sizes.all (fun n => cbs.all (fun cb =>
    (Circ.measSlots (gadgetAt n cb) [] []).length == n
      && (Circ.measSlots (gadgetAt n cb) [] []).all (fun s => cb ≤ s && s < cb + n)
      && (List.range n).all (fun k => (Circ.measSlots (gadgetAt n cb) [] []).contains (cb + k)))))
-- The slots come out in time order, ascending: `gidneyMeasReverse` hands the k-th release in
-- time the slot `cb + k`, so `Circ.measSlots` (a program-order list) is ascending.  A set-valued
-- guard cannot see this, so this one compares the list to `[3n, 3n+1, …, 4n−1]` positionally.
#guard rep "measAdder R_space: measSlots is ASCENDING [3n, 4n) in PROGRAM order (time-order alloc)"
  (sizes.all (fun n => Circ.measSlots (elabProg (E n)) (E n) []
    == (List.range n).map (fun k => 3 * n + k)))
-- …and the write-once discipline fails at n = 1: the slot is written twice.  That is the fifth
-- limb of `measAdder_N_false_at`, and it is proved by `measAdder_slots_at_width_one`, not sampled.
-- The address is `3` (= 3·1), not `0`, since the base is the program's own qubit width.
#guard rep "measAdder N_false_at (n=1, LIVE): the record slot is written TWICE"
  (Circ.measSlots (elabProg envOne) envOne [] == [3, 3])

-- `R` same object: the depth-side (elaborated) and count-side (loops-symbolic) circuits agree
#guard rep "measAdder R_same_object: costN? agrees on elabProg and on the pevalAt object"
  (sizes.all (fun n => Circ.costN? 0 (E n) [] (elabProg (E n))
    == Circ.costN? 0 (E n) [] (Circ.pevalAt genv [] [] rFuel measAdder)))

-- `loopsLive`: vacuous after elaboration, and genuinely false at n = 2 on the R-object
#guard rep "measAdder: loopsRun is vacuously true after elaboration (no loops survive)"
  (sizes.all (fun n => loopsRun [] (E n) (elabProg (E n))))
#guard rep "measAdder: on the R-object the interior loop is EMPTY at n = 2, live at n ≥ 3"
  (!loopsRun [] (E 2) (Circ.pevalAt genv [] [] rFuel measAdder)
    && [3, 4, 5].all (fun n => loopsRun [] (E n) (Circ.pevalAt genv [] [] rFuel measAdder)))

-- `S` / `A1`: the value action and the released carries, exhaustively at n = 2, 3
-- `Circ.denote` is the (classical record × register) rail, an untrusted evaluator here: it is
-- the only shipped Boolean semantics that handles `measure`/`cif`.  It is used to check that the
-- ∀-statements are not false at small n; it proves nothing, and §5 records where it lies (n = 1).
private def runOut (n a b : Nat) : Nat → Bool :=
  (Circ.denote (E n) [] (elabProg (E n)) (adder_input_F n a b, fun _ => false)).1
#guard rep "measAdder S+A1: output = |a⟩|(a+b) mod 2ⁿ⟩|0…0⟩, all a b, n = 2 and 3"
  ([2, 3].all (fun n => (List.range (2 ^ n)).all (fun a => (List.range (2 ^ n)).all (fun b =>
    (List.range (3 * n)).all (fun k => runOut n a b k == adder_input_F n a ((a + b) % 2 ^ n) k)))))

-- `N`: the two branches of the falsifying configuration disagree on a measured wire
private def runRec (n a b : Nat) : Nat → Bool :=
  (Circ.denote (E n) [] (elabProg (E n)) (adder_input_F n a b, fun _ => false)).2
-- Orientation: the branch `(2,2)` reads `1` and the branch `(0,0)` reads `0`; `(2,2)` is the ket of
-- `measAdder_coherence_at_n2` (§5a).  `gidneyMeasReverse` hands out slots in time order, so slot
-- `cb + k` carries the outcome of cell `n − 1 − k`.  Carry `1` at `n = 2` is released first (it is
-- `gidneyMeasLastRev 1`) and lands in slot `cb + 0 = 6`.  Measured, `Circ.denote`'s record at
-- `n = 2`, slots (6, 7):
--     (a,b) = (2,2) → (true, false)      (a,b) = (0,0) → (false, false)
-- The guard below reads `3 * 2 + 0`, and the two guards after it pin the allocation itself.
#guard rep "measAdder coherence_at_n2 (RETIRED, §5a): the KET branch (2,2) reads 1 and the BRA branch (0,0) reads 0"
  (runRec 2 2 2 (3 * 2 + 0) == true && runRec 2 0 0 (3 * 2 + 0) == false)
-- Which slot carries which cell, exhibited.  At `n = 3`,
-- `a = b = 4 = 0b100` only the top cell (index 2) has a carry, and at `a = b = 1` only the bottom
-- cell (index 0) starts one.  The two read-offs are complementary ends of the band, so neither can
-- pass by accident of the other.
--   Measured  (4,4) → slots (9,10,11) = (true, false, false)   ⇒ cell 2 lands in slot 3n + 0
--             (1,1) → slots (9,10,11) = (false, true,  true )  ⇒ cell 0 lands in slot 3n + 2
#guard rep "measAdder record: slot 3n+0 carries the TOP cell (n-1), n = 3, operands (4,4)"
  (runRec 3 4 4 9 == true && runRec 3 4 4 10 == false && runRec 3 4 4 11 == false)
#guard rep "measAdder record: slot 3n+(n-1) carries the BOTTOM cell (0), n = 3, operands (1,1)"
  (runRec 3 1 1 11 == true && runRec 3 1 1 9 == false)
#guard rep "measAdder coherence_at_n2 (RETIRED, §5a): the right-hand side is a genuine OFF-diagonal"
  ((List.range 6).any (fun k => adder_input_F 2 2 0 k != adder_input_F 2 0 0 k))
-- …and both operand pairs are inside `S`'s own domain, which is what makes it a failure of the
-- spec rather than a remark about states the spec never claimed.
#guard rep "measAdder coherence_at_n2 (RETIRED, §5a): both branches satisfy Encodes (0,0 and 2,2 at n = 2)"
  ([(0, 0), (2, 2)].all (fun p => (List.range 2).all (fun i =>
    adder_input_F 2 p.1 p.2 (read_idx i) == p.1.testBit i
      && adder_input_F 2 p.1 p.2 (target_idx i) == p.2.testBit i
      && adder_input_F 2 p.1 p.2 (carry_idx i) == false)))
-- `N` false at, second configuration: `n = 1` really is a different program, semantically
-- These are the two facts the live `n = 1` `N` line reads off
-- the term; the refutation itself is `c_eval`-level and cannot be `#guard`ed (`toBaseCom` is
-- noncomputable).  `Circ.denote` is the rail that misses this, so it is not consulted.  Each guard
-- is stated so that only its own fact can make it fail.  The absence of a self-controlled `CX 2 2`
-- needs no guard: `measAdder_n_one_is_degenerate` is the whole term by `rfl`.
#guard rep "measAdder N_false_at (n=1, LIVE): ONE carry, TWO measurements — the release runs twice"
  (Circ.costN? 0 envOne [] (elabProg envOne)
    == some ({ t := 7, toff := 1, cliff := 17, meas := 2 } : Cost))
-- The degeneracy, isolated: at n = 1 there are two measurements against one Toffoli, and at every
-- width `W` admits the two counts are equal.  That inequality is the whole content of the `n = 1`
-- disjunct on the `R` side, and it is stated as a comparison rather than as two magic numbers.
#guard rep "measAdder N_false_at (n=1, LIVE): meas > toff at n = 1, meas = toff at every n >= 2"
  (match Circ.costN? 0 envOne [] (elabProg envOne) with
   | some c => c.toff < c.meas
   | none => false)
#guard rep "measAdder R: one release per Toffoli at every W-admitted width"
  (sizes.all (fun n => match Circ.costN? 0 (E n) [] (elabProg (E n)) with
    | some c => c.toff == c.meas
    | none => false))
#guard rep "measAdder N_moves: 1 + 1 moves target wire 1"
  (adder_input_F 2 1 1 (target_idx 1) == false && runOut 2 1 1 (target_idx 1) == true)

/-! ## §8. The verifier gate -/

-- The anti-vacuity column is gated too: `cbOf`'s docstring explains why a silently-uninhabited
-- `W` is the largest failure mode this file has, and these theorems rule it out.
#verify_clean FormalRV.Examples.MeasAdder.Spec.cbOf_eq
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_recSep
-- The pin that `W`, read out of `FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec`, is the
-- precondition this file proves under.
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_W_eq
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_W_at
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_W_inhabited
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_W_false_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_W_false_at_dim_seven
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_Encodes_at_the_encoder
#verify_clean FormalRV.QParamSpec.BasisMeasChain.bandMix_succ_low
#verify_clean FormalRV.Examples.MeasAdder.Spec.bandMix_two_peels_agree
#verify_clean FormalRV.Examples.MeasAdder.Spec.lowerProg_def
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_A2_gives_zero_born_probability
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_n_one_is_degenerate
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_cost_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_count_is_false_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_depth_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_depth_false_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_ops_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_ops_false_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_wires_at_width_one_escape
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_space_false_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_slots_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_slots_false_at_width_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_N_refuted_holds
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec_prog
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec_genv_and_fuel
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_S_on_the_circuit
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_at_every_env
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_lines_are_one_circuit

end FormalRV.Examples.MeasAdder.Spec
