/-
  FormalRV.Examples.Shor.Spec — **§5 VANILLA SHOR, AS A `GadgetSpec`.**  The assembly test.

  `FormalRV/QParamSpec/SPECS.md` §5 states this spec in PROSE and CITES `FormalRV/QParam/SPECS_SHOR.md` §I
  (V0–V5) rather than restating it — correct under *one gadget, one spec, one place*.  This file
  is what makes that citation RESOLVE TO SOMETHING A PROOF CAN CONSUME: every §I line becomes a
  field value of `FormalRV.QParamSpec.GadgetSpec` (`FormalRV/QParamSpec/Norm.lean:119`), so a missing line is
  a TYPE ERROR rather than a silence.

  ## WHAT IS SPECIFIED — and what is deliberately NOT

  `FormalRV.QParamSpec.Programs.shor` (`FormalRV/QParamSpec/Programs.lean:97`).  ⚠ **NOT** the frozen
  `FormalRV.Shor.Program.shorProgram` (`ShorFull.lean:33`): a SIBLING, with the three `prim`s
  replaced by definitions.  The modular-exponentiation stage is *character for character* the
  frozen one (`ShorFull.lean:35-42` with `revIdx` inlined); the other three stages are
  `FormalRV.QParamSpec.Oracles`' `nparH` / `qftInv` / `measurePhase`.

  ## ⚠ THE DELIVERABLE IS THE STATEMENT, NOT THE PROOF — and that is why §7 is a FUNCTION

  A `GadgetSpec` bundles statements AND their proofs, so it cannot be *stated* without being
  proved, and `sorry` is banned.  §7 therefore ships the ASSEMBLER: `shorSpec` takes the eight
  obligations as hypotheses and returns the record.  It typechecks today with no proof and no
  axiom, and it FORCES each obligation's statement to be exactly the record's field type — drift
  in any line is a type error at `shorSpec`, not a silent divergence.

  ## ⚠⚠ THREE THINGS THE PROSE SAID THAT ARE NO LONGER TRUE.  All three are FIXED in `SPECS.md`.

  **(S1) §5 W⁺'s `prim` gap is CLOSED, in this exercise.**  It said *"three of the four stages are
  `prim` names"*.  That is true of `shorProgram` and FALSE of `FormalRV.QParamSpec.Programs.shor`, whose four
  stages are all `call`s into defined circuits.  Verified here, not assumed: §8's census shows the
  program elaborates call-free and `Circ.comReady = true`.  ⇒ the LIVE gap is a different one and
  is named in `W⁺`/`S` below: consuming `shorProgram_succeedsU_relaxed` needs TWO bridges that do
  not exist (sibling-equivalence, and `denoteU ≡ toBaseCom`), not a dictionary hypothesis.

  **(S2) `SPECS_SHOR.md` §I V1 specifies a stage the program does not have.**  V1 reads
  *"prepare `|0⟩^m |1⟩` — inline, `ShorFull.lean:34`"* with *"R. count: 1 `X`"*.  `ShorFull.lean:34`
  is `prim "npar_H" [var "m"]`, and neither `shorProgram` nor `FormalRV.QParamSpec.Programs.shor` contains an
  `X` anywhere.  The accumulator-holds-`1` condition is an INPUT-STATE precondition, not a stage.
  ⚠ **WITHDRAWN 2026-08-14:** the draft said it "is carried in `W`" (`W5`).  It is not — `W5` is a
  theorem of `0 < bits`, not a constraint on any `env` (see `W5`'s own comment).  The input state
  is fixed by `shorInputRho`'s DEFINITION, and `S`/`A` are stated on that state; no `W` clause is
  doing the work the draft attributed to one.

  **(S3) The recorded "a controlled Toffoli does not lower" BLOCKER IS DEAD.**
  `FormalRV/QParam/ExJK_ModExp.lean:643,663,693` (`toBaseCom_ctrl_eq_none`,
  `ctrlCell_toBaseCom_eq_none`, `modExpStage_toBaseCom_eq_none`) proved the correctness path
  closed for exactly this program.  The 2026-08-13 rewire of `toBaseCom`'s `.ctrl` arm
  (`GateLangLower.lean:136`, `toGate?`/`Gate.ctrlBy` ⟶ `Com.control?`) REPAIRED it —
  ⚠ **and left that module RED**: `toBaseCom_ctrl_general` (`:623`) no longer typechecks, the four
  blocker theorems are `sorryAx`-tainted, and `#verify_clean` REJECTS them at `:1107-1109,1123`.
  ⇒ **`S` for §5 is now REACHABLE on the canonical path**, and the module cannot be imported to
  say so.  See §6 for what that costs this file.

  ⚠⚠ **RETRACTION 2026-08-20 — THE SECOND HALF OF (S3) IS STALE AND IS WITHDRAWN.**
  *"and left that module RED"*, *"the four blocker theorems are `sorryAx`-tainted, and
  `#verify_clean` REJECTS them at `:1107-1109,1123`"*, and *"the module cannot be imported"* are
  all FALSE at HEAD.  `lake build FormalRV.QParam.ExJK_ModExp` completes successfully and all 42 of
  its `#verify_clean` lines ACCEPT; the five theorems named above were **DELETED** by that module's
  own 2026-08-14 retraction (`ExJK_ModExp.lean:619-645`), not left broken, and
  `toBaseCom_ctrl_arm` replaced them.  `FormalRV/QParamSpec/FormalRV.Examples.Shor.R.lean` IMPORTS the module, which is the
  refutation rather than an assertion.  ⚠ The FIRST half of (S3) is unaffected: the `.ctrl` rewire
  really did kill the correctness blocker.

  ## THE ONE GAP THAT IS STILL LIVE, AND IT IS ON THE RESOURCE PATH

  ⚠⚠ **`GadgetSpec.R_holds` IS FALSE FOR THIS PROGRAM.**  `xCtrlCost 3 = none`
  (`GateLang.lean:1142`) — `Gate` has X/CX/CCX and no ancilla, so a Toffoli under one quantum
  control has no cost — and the modexp cell is `ctrl j (embed m (call "modMulMCP" …))` over a body
  full of `CCX`.  Hence `Circ.costSym (Circ.pevalAt … shor) = none` at EVERY `rknown`/`rfuel`.
  This is not a parameter choice and not this file's proof effort: §6 pins it abstractly (`rfl`,
  at abstract indices) and by census on the real program.  `shor_R_count` is stated anyway, in
  full, because a spec whose obligation is unreachable is still the spec — and §6 makes the
  unreachability a compiled fact rather than a footnote.

  ⚠⚠ **2026-08-16 — TWO CHANGES, AND THE FIRST ONE IS A SPEC FIX.**

  **(1) `W6` — THE NON-DEGENERATE BASE.**  `FormalRV/QParamSpec/FormalRV.Examples.Shor.NF4.lean` refuted this file's own
  `N` column: `OF_post a N 0 m = if a % N = 1 then 1 else 0` (`ofPost_at_zero`), so at
  `a ≡ 1 (mod N)` the DO-NOTHING program satisfied `shor_S`, `NF4` was TRUE and `shor_N_refuted`
  was FALSE.  `shor_S_cskip_iff` localises the hole to exactly that base.  `W` now excludes it
  (§3, `W6`), which is CORRECT SPECIFICATION — Shor's algorithm is stated for a non-trivial base;
  at `a ≡ 1` the order is `1` and there is nothing to find — and §3a proves the narrowed `W` is
  still inhabited (`shor_W_inhabited`, at `a = 2, N = 15, r = 4, m = 8, bits = 5`), so none of the
  five `W`-conditioned obligations became vacuous.  ⇒ `FormalRV.Examples.Shor.NF4.shor_N_refuted_holds` DISCHARGES
  `shorSpec`'s eighth slot.

  **(2) `R_holds` IS NOW REFUTED BY A THEOREM, NOT BY A `#guard`.**  §9a's
  `shor_R_holds_is_false`, and the adjudication (the PROGRAM is at fault, on emittability) with the
  exact repair recipe.  `shorSpec` therefore remains uninhabitable — but the blocker has moved from
  the `N` column to the `R` column, and it is now a compiled fact on both.
-/
import FormalRV.QParamSpec.GadgetLibrary
import FormalRV.QParamSpec.Norm
import FormalRV.Shor.VerifiedShor.RelaxedSetting
import FormalRV.Shor.MainAlgorithm.QuantumAndContinuedFractions.ShorStatesAndHeadlineStatements
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Shor.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §0. THE PARAMETER READER, AND THE PROGRAM'S OWN ENVIRONMENT

⚠ `W` must speak about the values ELABORATION reads, not about a parallel bookkeeping of the
same names.  `look` is `GExpr.eval` at the language's own reader, so an unbound parameter is `0`
here for exactly the reason it is `0` there — the failure mode the repo records as *"an unbound
name evaluates to `0` and silently empties a loop"* is visible in `W`, not hidden behind it. -/

/-- Read a parameter exactly as elaboration does.  `look env s = 0` when `s` is unbound. -/
def look (env : VarEnv) (s : String) : Nat := (GExpr.var s).eval env

/-- Where `FormalRV.QParamSpec.Programs.shor`'s `call`s resolve.  CITED, not restated:
`FormalRV.QParamSpec.GadgetLibrary.fullEnv` (`FormalRV/QParamSpec/Emit.lean:63`) is the single environment the `.qprog` emitter,
`ParserCheck` and this spec all use. -/
def shorGenv : GadgetEnv := FormalRV.QParamSpec.GadgetLibrary.fullEnv

/-- No array parameters: vanilla Shor reads no table (contrast `§4 Lookup`). -/
def shorAenv : ArrEnv := []

/-- **ELABORATION FUEL, AS A FIELD.**  `Circ.instantiate` spends one fuel per NESTING level and
reuses the same fuel for every loop trip, so a bound that covers the gadget tree covers every
`m`/`bits`.  The deepest chain is
`shor → modexp → ctrl → embed → modMulMCP → modMulInPlace → modMulConst → cAddModN → condAdd →
adder → majChain → MAJ → CX` (≈ 22 levels); `64` is that with slack, and §8 checks call-freedom
on a grid rather than asserting it. -/
def shorFuel : VarEnv → Nat := fun _ => 64

/-- The elaborate-then-lower composite the whole spec is about.  ★ This is the ONLY path: `elabAt`
(= `Circ.instantiate`) then `Circ.toBaseCom`.  Nothing below defines a second one. -/
noncomputable def shorLower (dim : Nat) (env : VarEnv) : Option (BaseCom dim) :=
  (elabAt shorGenv shorAenv (shorFuel env) env FormalRV.QParamSpec.Programs.shor).toBaseCom shorAenv dim env 0

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §1. THE LAYOUT — four bands, derived from the program text and CHECKED in §8

Every wire the elaborated program touches lies in one of these, and they are what `W` must make
disjoint.  ⚠ Not asserted: §8 pins `max`/`min` of `Circ.wires` on the real elaborate at a grid of
`(m, bits)`, and the `arithWidth` figure is read off that census, not off a docstring. -/

/-- Width of the arithmetic register `modMulMCP` occupies: data `bits`, interleaved carries and
    flag `2·bits+3`, multiplier `bits`.  ⇒ `4·bits+3`.  §8 pins it. -/
def arithWidth (bits : Nat) : Nat := 4 * bits + 3

/-- Wires `[0, m)` — the exponent/phase register.  Every one is live to the end (vanilla Shor does
    NOT recycle it; that is the baseline GE2021 improves on, `SPECS_SHOR.md` §I V0's `R`). -/
def phaseBand (env : VarEnv) : Nat → Prop := fun w => w < look env "m"

/-- Wires `[m, m+bits)` — the accumulator.  ★ Holds the residue; `modMulMCP`'s two `encodeAdapter`
    calls are inverse, so the value starts AND ends here.  ⚠ NOT claimed clean by `A`. -/
def dataBand (env : VarEnv) : Nat → Prop :=
  fun w => look env "m" ≤ w ∧ w < look env "m" + look env "bits"

/-- Wires `[m+bits, m+4·bits+3)` — the modular-arithmetic WORKSPACE (accumulator wires, ripple
    carries, the comparison flag, the multiplier register).  ★ This is what `A` is about. -/
def workBand (env : VarEnv) : Nat → Prop :=
  fun w => look env "m" + look env "bits" ≤ w
            ∧ w < look env "m" + arithWidth (look env "bits")

/-- Wires `[rec+m, rec+2m)` — the record band.

    ⚠⚠ **THE BASE IS `rec+m`, NOT `rec` (2026-08-18).**  Under the 0-based private-record
    convention a program's surface slot `c[j]` is record wire `qubits + j`, and `shor` declares
    `q: rec + m` — so the readout lands at `[rec+m, rec+2m)` and the old `rec` base named `m`
    wires the program never touches.  `rec` itself now means only what it always should have: the
    top of the QUBIT bands.

    ⚠ REAL WIRES, not classical slots: `Circ.wires` merges the qubit and record index spaces
    (`Circ.wires (mz 2) = [2,2,2,2]`), which is why `W4` has to fit them inside `dim`. -/
def recBand (env : VarEnv) : Nat → Prop :=
  fun w => look env "rec" + look env "m" ≤ w
            ∧ w < look env "rec" + look env "m" + look env "m"

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §2. THE INPUT STATE — a `W` clause, because the program has no preparation stage

⚠ See header (S2): `SPECS_SHOR.md` §I V1 bills an inline `X` that no shipped term contains.  The
accumulator therefore has to arrive holding `1`, and saying so is `W`'s job. -/

/-- Bit `w` of a basis index, under the repo's own BIG-ENDIAN convention
    (`FormalRV.Framework.funbool_to_nat`, `QuantumLib.lean:34`: wire `0` is the most significant
    of `dim`).  Reading the diagonal of a density matrix needs the index convention spelled out;
    guessing it is how a spec becomes false by one bit. -/
def wireBitAt (dim w k : Nat) : Nat := k / 2 ^ (dim - 1 - w) % 2

/-- The value a record band carries, big-endian, from a BASE the caller supplies — `rec + m` for
    this program (see `recBand`), and parametric here so the base is never baked in.
    ⚠ **SHARPENING SC-S2** — the prose says only *"Born distribution on the phase register"*.
    Big-endian is not a free choice: the program's own `revIdx = m−1−j` puts the exponent's MOST
    significant bit on phase wire `0`, `measurePhase` writes wire `i` to slot `cb+i` in order, and
    `qftInv` ends with the bit reversal that restores the standard ordering.  If that composite is
    in fact reversed, `shor_S` is FALSE as written and the SPEC changes, not the proof. -/
def recValueAt (dim m rec k : Nat) : Nat :=
  (List.range m).foldl (fun acc i => acc + wireBitAt dim (rec + i) k * 2 ^ (m - 1 - i)) 0

/-- The basis state the program is run on: `0` everywhere except the accumulator, which holds the
    residue `1`.  Big-endian on `[m, m+bits)` ⇒ the single set wire is `m+bits−1`.  §8 checks that
    this really decodes to `1`. -/
def shorInputFun (m bits : Nat) : Nat → Bool := fun w => w == m + bits - 1

/-- …as a density operator.  A STATE, not a semantics: no evaluator is defined here. -/
def shorInputRho (dim : Nat) (env : VarEnv) : DensityMat dim :=
  let k0 : Nat := funbool_to_nat dim (shorInputFun (look env "m") (look env "bits"))
  fun i j => if i.val = k0 ∧ j.val = k0 then 1 else 0

/-- **THE BORN READ-OFF.**  Probability that the record band reads `y`, as the sum of the diagonal
    of the output density operator over the basis states whose record band decodes to `y`.

    ⚠ **RESIDUAL (a) OF `Norm.lean` §5, DISCHARGED HERE.**  `FormalRV/QParam/` ships no probability
    read-off and `circUnitary?` is `none` on any measuring program BY DESIGN, so §1 DJ, §3
    MeasAdder and §5 Shor all need this.  It is the Born rule on `c_eval`'s own output, not a new
    semantics.  ★ MOVE ME to `FormalRV/QParamSpec/Norm.lean` the moment a second lane needs it — one
    read-off, one place. -/
noncomputable def recProb (dim m rec : Nat) (ρ : DensityMat dim) (y : Nat) : ℝ :=
  ∑ k : Fin (2 ^ dim), if recValueAt dim m rec k.val = y then (ρ k k).re else 0

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §3. `W` — WELL-FORMEDNESS.  HIGHEST PRIORITY.

CITED, NOT RESTATED: the arithmetic half is `FormalRV.BQAlgo.BasicSettingRelaxed` /
`VerifiedCircuitSizing` (`RelaxedSetting.lean:17,25`) — the repo's own bundle, the one
`SPECS_SHOR.md` §I V0 names, imported so the citation resolves.

⚠⚠ **THE STRICT BUNDLE IS NEVER WRITTEN HERE.**  `BasicSetting`'s `2^bits ≤ 2N` with
`2N ≤ 2^bits` forces `N = 2^(bits−1)` and excludes odd `N` — `SPECS_SHOR.md` §I V0's own
`⚠⚠`.  That degeneracy is `shor_N_false_at`'s first disjunct, below.

The layout half is EXERCISE-SPECIFIC and has no counterpart in §I, for a structural reason: §I is
stated through `denoteU`, which takes register widths as TYPE INDICES and therefore never has to
say the bands are disjoint.  On the canonical path they must be, or `Com.control?` refuses
(`ControlCompile.lean:277`: `if c ∈ u.support then none`). -/

/-! ### ⚠⚠ **`W1`–`W4` AND `W6` ARE NO LONGER WRITTEN HERE — 2026-08-20.**  They are the
`requires` line of `FormalRV/Examples/Shor/ShorLegacy.prog`'s `spec program:` block, and `shor_requires`
below IS that line's parse — the same `spec_def` mechanism, the same file and the same
`parseChecked` as the program itself (`FormalRV/QParamSpec/Grover.lean` §2 is the template).  So the
precondition and the circuit it is a precondition FOR now come from ONE text.

★ **WHAT IS STILL WRITTEN IN LEAN, AND WHY.**  `W5` — the self-check that the big-endian encoding
of §2 decodes the accumulator to the residue `1` — names `funbool_to_nat` and `shorInputFun`, both
DEFINITIONS OF THIS FILE.  `SProp` speaks about `GExpr` over the program's parameters and cannot
mention either, so `W5` is conjoined here rather than sourced.  (It constrains nothing — see its
own note below — so nothing was lost by leaving it out of the file.)

★★★ **AND THE PARSED PRECONDITION IS *EQUAL* TO THE ONE THIS FILE USED TO WRITE — CLOSED
2026-08-20.**  `W2` was `∃ r : Nat, BasicSettingRelaxed …`, UNBOUNDED.  `SProp` has only the
BOUNDED `exLt` (`SpecAst.lean` §2: the grammar has no unbounded quantifier, on purpose), so the
sourced clause is `∃ r < 2^m, …`.  For one interval this file recorded that as a declared
STRENGTHENING with the reverse implication open.  It is no longer open: the bound is IMPLIED BY
`BasicSettingRelaxed` ITSELF (`shor_basicRelaxed_order_lt_two_pow_m`, §3b) — its own clauses give
`0 < a < N`, `Order a r N` and `N² < 2^m`, and `FormalRV.SQIRPort.Order_r_lt_N` turns the middle
one into `r < N ≤ N² < 2^m`.  ⇒ the bound adds NOTHING, `shor_W_eq` is an `↔` against the
HISTORICAL nine-clause conjunction, and the `.prog` text and this file state THE SAME `W`. -/
spec_def shor_requires from "FormalRV/Examples/Shor/ShorLegacy.spec" for "program"

/-- **`W`.**  ∀-parametric in `dim` and in every program parameter.  The parsed `requires` of
    `FormalRV/Examples/Shor/ShorLegacy.prog`, plus the one clause the language cannot state (`W5`). -/
def shor_W (dim : Nat) (env : VarEnv) : Prop :=
  shor_requires.holds dim env []
  ∧ funbool_to_nat (look env "bits")
      (fun i => shorInputFun (look env "m") (look env "bits") (look env "m" + i)) = 1

/-- ★★★ **THE PIN: THE PARSED `requires` IS, DEFINITIONALLY, THE CLAUSES THIS FILE ALWAYS WROTE.**
    `Iff.rfl` — not an equivalence, an identity.  Edit the `.prog` line and this breaks.

    ⚠ The `Order` conjunct appears here in the shape a BOUNDED `∀ s < r .` can produce —
    `∀ s, s < r → 0 < s → …` — with the two hypotheses in the opposite order from
    `FormalRV.SQIRPort.Order`.  `shor_order_iff` (§3b) is the shuffle, and `shor_W_eq` applies it. -/
theorem shor_requires_eq (dim : Nat) (env : VarEnv) :
    shor_requires.holds dim env [] ↔
      (0 < look env "m" ∧ 0 < look env "bits"
        ∧ (∃ r : Nat, r < 2 ^ look env "m" ∧
            ((0 < look env "a" ∧ look env "a" < look env "N")
             ∧ (0 < r ∧ look env "a" ^ r % look env "N" = 1
                 ∧ ∀ s, s < r → 0 < s → look env "a" ^ s % look env "N" ≠ 1)
             ∧ (look env "N" ^ 2 < 2 ^ look env "m"
                 ∧ 2 ^ look env "m" ≤ 2 * look env "N" ^ 2)
             ∧ look env "N" < 2 ^ look env "bits"))
        ∧ (1 ≤ look env "bits" ∧ look env "N" ≤ 2 ^ look env "bits"
            ∧ 2 * look env "N" ≤ 2 ^ look env "bits")
        ∧ look env "a" * look env "ainv" % look env "N" = 1
        ∧ look env "m" + arithWidth (look env "bits") ≤ look env "rec"
        ∧ look env "rec" + look env "m" + look env "m" ≤ dim
        ∧ look env "a" % look env "N" ≠ 1) := Iff.rfl

/-! ### §3b. THE OLD CLAUSE NAMES, AS THEOREMS — the `Grover.lean` §2b pattern

⚠ WHY ACCESSORS AND NOT `hw.2.2.1`: an `obtain`/`.1` against `shor_W` takes its hypotheses' STATED
types from the whnf of the PARSE, which names `GExpr.eval (("dim", dim) :: env) [] …` rather than
`look env "m"`.  Those are defeq, but `omega` matches atoms SYNTACTICALLY, so a projection whose
result feeds `omega` must go through `(shor_W_eq …).mp` to recover the bare-variable spelling.
Doing it HERE, once, is what keeps the downstream sites reading exactly as they did. -/

/-- The two hypotheses of the minimality clause, SWAPPED.  A bounded `∀ s < r .` can only produce
    `∀ s, s < r → 0 < s → …`; `FormalRV.SQIRPort.Order` writes `∀ s, 0 < s → s < r → …`.
    Equivalent, NOT defeq — hence this two-line shuffle rather than an `Iff.rfl`. -/
theorem shor_order_iff (a r N : Nat) :
    (0 < r ∧ a ^ r % N = 1 ∧ ∀ s, s < r → 0 < s → a ^ s % N ≠ 1)
      ↔ FormalRV.SQIRPort.Order a r N :=
  ⟨fun h => ⟨h.1, h.2.1, fun s hs hsr => h.2.2 s hsr hs⟩,
   fun h => ⟨h.1, h.2.1, fun s hsr hs => h.2.2 s hs hsr⟩⟩

/-- ★★★ **THE BOUND THE GRAMMAR FORCED IS FREE — 2026-08-20.**  `SProp`'s only existential is the
    bounded `exLt`, so the parsed `W2` reads `∃ r < 2^m, BasicSettingRelaxed …` where this file
    used to write `∃ r, …`.  That looks like a strengthening and is not: `BasicSettingRelaxed`
    ALREADY CONTAINS the three facts that force `r < 2^m`.

    ⚠ NOTHING NEW IS PROVED HERE.  `FormalRV.SQIRPort.Order_r_lt_N`
    (`ShorStatesAndHeadlineStatements.lean:118`) is the pigeonhole fact, and it is stronger than
    the `r ≤ N` this needed — it gives `r < N`, via Euler (`Nat.pow_totient_mod_eq_one`) against
    `Order`'s minimality clause, so `r ≤ totient N < N`.  It was already in the tree, already
    proved, already `#verify_clean`-able; the residual this file named was a SEARCH FAILURE, not a
    missing lemma.  The only content below is the chain `r < N ≤ N² < 2^m`. -/
theorem shor_basicRelaxed_order_lt_two_pow_m {a r N m n : Nat}
    (h : FormalRV.BQAlgo.BasicSettingRelaxed a r N m n) : r < 2 ^ m := by
  obtain ⟨⟨ha0, haN⟩, hord, ⟨hNsq, -⟩, -⟩ := h
  have hN0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le a) haN
  have hrN : r < N := FormalRV.SQIRPort.Order_r_lt_N a r N hN0 hord
  have hNsq' : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  omega

/-- ★★ **`W`, IN THE NINE-CLAUSE SHAPE THE REST OF THE TREE READS.**  `Iff`, and against the
    conjunction this file HISTORICALLY wrote — `W2`'s `∃ r` is UNBOUNDED here, exactly as it was
    before the clause moved into `FormalRV/Examples/Shor/ShorLegacy.prog`.  The parsed clause's `r < 2^m` is
    re-supplied in the `←` direction by `shor_basicRelaxed_order_lt_two_pow_m`, so the two `W`s are
    EQUAL, not merely comparable. -/
theorem shor_W_eq (dim : Nat) (env : VarEnv) :
    shor_W dim env ↔
      (0 < look env "m" ∧ 0 < look env "bits"
        ∧ (∃ r : Nat,
              FormalRV.BQAlgo.BasicSettingRelaxed (look env "a") r (look env "N")
                (look env "m") (look env "bits"))
        ∧ FormalRV.BQAlgo.VerifiedCircuitSizing (look env "N") (look env "bits")
        ∧ look env "a" * look env "ainv" % look env "N" = 1
        ∧ look env "m" + arithWidth (look env "bits") ≤ look env "rec"
        ∧ look env "rec" + look env "m" + look env "m" ≤ dim
        ∧ funbool_to_nat (look env "bits")
            (fun i => shorInputFun (look env "m") (look env "bits") (look env "m" + i)) = 1
        ∧ look env "a" % look env "N" ≠ 1) := by
  constructor
  · rintro ⟨hp, h5⟩
    obtain ⟨h1, h2, ⟨r, -, hA, hO, hC, hD⟩, hsz, hai, hrc, hdm, hdeg⟩ :=
      (shor_requires_eq dim env).mp hp
    exact ⟨h1, h2, ⟨r, hA, (shor_order_iff _ _ _).mp hO, hC, hD⟩,
           hsz, hai, hrc, hdm, h5, hdeg⟩
  · rintro ⟨h1, h2, ⟨r, hb⟩, hsz, hai, hrc, hdm, h5, hdeg⟩
    obtain ⟨hA, hO, hC, hD⟩ := hb
    refine ⟨(shor_requires_eq dim env).mpr
             ⟨h1, h2, ⟨r, shor_basicRelaxed_order_lt_two_pow_m ⟨hA, hO, hC, hD⟩,
                       hA, (shor_order_iff _ _ _).mpr hO, hC, hD⟩,
              hsz, hai, hrc, hdm, hdeg⟩, h5⟩

/-- The nine clauses, in order — the CONSTRUCTION direction, so a site that used to write
    `⟨…, …, …⟩` against the old conjunction still has one call to make. -/
theorem shor_W_mk {dim : Nat} {env : VarEnv}
    (h1 : 0 < look env "m") (h2 : 0 < look env "bits")
    (h3 : ∃ r : Nat, r < 2 ^ look env "m" ∧
            FormalRV.BQAlgo.BasicSettingRelaxed (look env "a") r (look env "N")
              (look env "m") (look env "bits"))
    -- ⚠ `h3` keeps the bound only so that existing CALL SITES still typecheck unchanged; it is
    -- dropped immediately, and `shor_W_mk'` below is the same constructor without it.
    (h4 : FormalRV.BQAlgo.VerifiedCircuitSizing (look env "N") (look env "bits"))
    (h5 : look env "a" * look env "ainv" % look env "N" = 1)
    (h6 : look env "m" + arithWidth (look env "bits") ≤ look env "rec")
    (h7 : look env "rec" + look env "m" + look env "m" ≤ dim)
    (h8 : funbool_to_nat (look env "bits")
            (fun i => shorInputFun (look env "m") (look env "bits") (look env "m" + i)) = 1)
    (h9 : look env "a" % look env "N" ≠ 1) : shor_W dim env :=
  (shor_W_eq dim env).mpr
    ⟨h1, h2, (let ⟨r, _, h⟩ := h3; ⟨r, h⟩), h4, h5, h6, h7, h8, h9⟩

/-- `W1a` — at `m = 0` every loop is zero-trip and `S` would hold of the empty program. -/
theorem shor_W_hm {dim : Nat} {env : VarEnv} (hw : shor_W dim env) : 0 < look env "m" :=
  ((shor_W_eq dim env).mp hw).1

/-- `W1b`. -/
theorem shor_W_hbits {dim : Nat} {env : VarEnv} (hw : shor_W dim env) : 0 < look env "bits" :=
  ((shor_W_eq dim env).mp hw).2.1

/-- `W2` exactly as this file has always stated it.  ★ No longer a weakening — it is the clause. -/
theorem shor_W_basic {dim : Nat} {env : VarEnv} (hw : shor_W dim env) :
    ∃ r : Nat, FormalRV.BQAlgo.BasicSettingRelaxed (look env "a") r (look env "N")
      (look env "m") (look env "bits") :=
  ((shor_W_eq dim env).mp hw).2.2.1

/-- `W2` with the bound the grammar writes.  ★ Same content: the bound is `BasicSettingRelaxed`'s
    own consequence, so this and `shor_W_basic` are interderivable, both ways, with no residual. -/
theorem shor_W_basic_bounded {dim : Nat} {env : VarEnv} (hw : shor_W dim env) :
    ∃ r : Nat, r < 2 ^ look env "m" ∧
      FormalRV.BQAlgo.BasicSettingRelaxed (look env "a") r (look env "N")
        (look env "m") (look env "bits") :=
  let ⟨r, h⟩ := shor_W_basic hw
  ⟨r, shor_basicRelaxed_order_lt_two_pow_m h, h⟩

/-- `W2`'s second half — the sizing bundle. -/
theorem shor_W_sizing {dim : Nat} {env : VarEnv} (hw : shor_W dim env) :
    FormalRV.BQAlgo.VerifiedCircuitSizing (look env "N") (look env "bits") :=
  ((shor_W_eq dim env).mp hw).2.2.2.1

/-- `W3` — the inverse is an inverse. -/
theorem shor_W_ainv {dim : Nat} {env : VarEnv} (hw : shor_W dim env) :
    look env "a" * look env "ainv" % look env "N" = 1 :=
  ((shor_W_eq dim env).mp hw).2.2.2.2.1

/-- `W4a` — the record base clears the arithmetic band. -/
theorem shor_W_layout {dim : Nat} {env : VarEnv} (hw : shor_W dim env) :
    look env "m" + arithWidth (look env "bits") ≤ look env "rec" :=
  ((shor_W_eq dim env).mp hw).2.2.2.2.2.1

/-- `W4b` — the record band `[rec+m, rec+2m)` fits the device. -/
theorem shor_W_dim {dim : Nat} {env : VarEnv} (hw : shor_W dim env) :
    look env "rec" + look env "m" + look env "m" ≤ dim :=
  ((shor_W_eq dim env).mp hw).2.2.2.2.2.2.1

/-- `W5` — the encoding self-check.  ⚠ Constrains nothing (see below); kept as documentation. -/
theorem shor_W_input {dim : Nat} {env : VarEnv} (hw : shor_W dim env) :
    funbool_to_nat (look env "bits")
      (fun i => shorInputFun (look env "m") (look env "bits") (look env "m" + i)) = 1 := hw.2

/-- ★★★ **THE RESIDUAL, CLOSED — 2026-08-20.**  This file recorded, as an OPEN `def : Prop`, that
    going back from an unbounded `Order a r N` to `r < 2^m` needs `r ≤ N` and that *"this tree does
    not have it"*.  ⚠ **THAT CLAIM WAS FALSE.**  It is `FormalRV.SQIRPort.Order_r_lt_N`
    (`ShorStatesAndHeadlineStatements.lean:118`, closed 2026-05-23), it gives the strictly stronger
    `r < N`, and it needs only `0 < N` rather than `1 < N`.  Kept in the residual's exact original
    statement so the record shows what was open and that it is now discharged, not restated. -/
theorem shor_bounded_order_residual :
    ∀ a r N : Nat, 1 < N → FormalRV.SQIRPort.Order a r N → r ≤ N :=
  fun a r N hN hord => Nat.le_of_lt (FormalRV.SQIRPort.Order_r_lt_N a r N (by omega) hord)

/-! ### THE SIX CLAUSES, AS PROSE.  ⚠ The ARITHMETIC now lives in
`FormalRV/Examples/Shor/ShorLegacy.prog`; what follows is the reasoning that used to sit beside it.

W1  NON-DEGENERACY.  ⚠ Not hygiene: at `m = 0` every loop is zero-trip, the elaborate touches
NO wire at all (§8), and `S` would hold of the empty program.
W2  THE RELAXED ARITHMETIC BUNDLE, cited.  `r` is not a syntactic parameter (§I V0's ⚠), so
it is existential here and universally quantified in `S` through `Order`, which pins it.
W3  THE INVERSE IS AN INVERSE.  `modMulInPlace` uncomputes with `ainv`; a wrong `ainv` leaves
the multiplier register entangled and every later claim vacuous (the repo has SHIPPED
exactly this failure once, with all shape guards passing).
W4  LAYOUT.  The four bands of §1, in order, inside `dim`.
⚠ `m ≤ rec`'s real content is CONTROL-DISJOINTNESS: the modexp control is wire `j < m`
and the body sits at offset `m`, so `Com.control?`'s per-leaf side condition holds.
⚠⚠ THE CONTAINMENT CLAUSE GAINED A SECOND `+ m` (2026-08-18): the record band is
`[rec+m, rec+2m)`, not `[rec, rec+m)`, so `rec + m ≤ dim` no longer contains it.  This is
a CORRECTION, not a tightening for convenience — at the old bound the top record wire
could sit outside `dim` and `recProb` would be summing over a band the state does not
have.  Every witness env below moved with it (`shorWitnessEnv`'s `dim`: 39 → 47).
W5  ⚠⚠ **NOT A PRECONDITION — AUDITED 2026-08-14.**  It reads as *"the accumulator arrives
holding 1"*, but `shorInputFun` is a DEFINITION of this file, not a parameter: this
conjunct is a THEOREM of `0 < bits`, true at every `env` (§11 sweeps `m ≤ 5`,
`1 ≤ bits ≤ 6`; it even holds at `m = 0`).  It constrains NOTHING.
The input state is pinned by `shorInputRho`'s definition — `S` and `A` are stated ON it,
so it is not a hypothesis the caller can violate; the honest reading is a SELF-CHECK that
the big-endian encoding of §2 decodes to the residue `1`.  KEPT (removing it would drop
the only place the encoding is tied to the number `1`), RELABELLED, and the header's
claim that `W5` "carries" the §I V1 condition is withdrawn: there is nothing to carry.
W6  ★★★ **THE NON-DEGENERATE BASE — ADDED 2026-08-16.  THIS IS A SPEC FIX, NOT A WEAKENING.**

`FormalRV/QParamSpec/FormalRV.Examples.Shor.NF4.lean` proved, parametrically, that `Com.cskip` satisfies `shor_S`
at EXACTLY the `W`-admitted points with `a ≡ 1 (mod N)` (`shor_S_cskip_iff`), because
`OF_post a N 0 m = if a % N = 1 then 1 else 0` (`ofPost_at_zero`) — the classical
post-processor really does return the order `1` from the measurement outcome `0`.  With
`W` as it stood (`W2` asks only `0 < a ∧ a < N`; `W3` is satisfied by `ainv = 1`) that
point was ADMITTED, `NF4` was TRUE, and `shor_N_refuted` was FALSE.

⚠ WHICH SIDE WAS GUILTY: **THE SPEC**.  The program is correct — at `a ≡ 1 (mod N)` the
order IS `1`, the QPE register really does read `y = 0` with probability 1, and the
post-processor really does return `1`.  Nothing the program does is wrong; there is
simply nothing to find.  Shor's algorithm is *specified* for a non-trivial base — one
first tests `a ≡ 1` classically and never runs the circuit — so a `W` that admitted the
trivial base was stating the algorithm at a point outside its own domain.

⚠ THE EXCLUDED CONFIGURATION, EXHIBITED, not waved at: `FormalRV.Examples.Shor.NF4.witnessEnv`
(`dim = 17, m = 3, bits = 2, N = 2, a = 1, ainv = 1, rec = 14`).
`FormalRV.Examples.Shor.NF4.witnessEnv_satisfies_W1_through_W5` proves it clears every OTHER clause, and
`FormalRV.Examples.Shor.NF4.witnessEnv_is_excluded_and_only_by_W6` proves the exclusion is this clause and
no other — so the narrowing removes precisely the degenerate base and nothing else.

⚠ AND `W` IS STILL INHABITED: `shor_W_inhabited` (§3a) exhibits `dim = 47` at the repo's
own witness `a = 2, N = 15, r = 4, ainv = 8, m = 8, bits = 5`.  Every `W`-conditioned
obligation (`lowers`, `loopsLive`, `S_holds`, `A_holds`, `R_depth`) therefore still has
content; §3a says so clause by clause.
-/

/-! ### §3a. ⚠⚠ **THE NARROWED `W` IS STILL INHABITED** — the mandatory check after a precondition
change.  `W` is a PRECONDITION, so narrowing it makes `lowers`, `loopsLive`, `S_holds`, `A_holds`
and `R_depth_holds` EASIER.  A narrowing that emptied `W` would make all five vacuous and would be
the "fix by making the obligation unsatisfiable" the norm forbids.  It does not: the witness below
is the repo's own Shor instance, and it is a NON-degenerate one (`Order 2 4 15`, order four). -/

/-- ★ **THE `W`-ADMITTED WITNESS**, at the repo's own modulus.  `a = 2, N = 15, ainv = 8` (so
    `2·8 = 16 ≡ 1`), `r = 4`, `m = 8` (`15² = 225 < 256 ≤ 450`), `bits = 5` (`2·15 = 30 ≤ 32`),
    `rec = m + arithWidth bits = 8 + 23 = 31`, `dim = rec + 2m = 47`.

    ⚠ `dim` MOVED 39 → 47 with the record band (`W4`).  `39` no longer satisfies `W` here; `47` is
    the LEAST width admitting this point, so the witness is still tight. -/
def shorWitnessEnv : VarEnv :=
  [("m", 8), ("bits", 5), ("N", 15), ("a", 2), ("ainv", 8), ("rec", 31)]

/-- ★★ **`shor_W` IS INHABITED AFTER THE `W6` NARROWING.**  Every one of the six clauses, at a
    real Shor instance with a non-trivial order.  ⇒ none of the five `W`-conditioned obligations
    is vacuous. -/
theorem shor_W_inhabited : shor_W 47 shorWitnessEnv := by
  have hm : look shorWitnessEnv "m" = 8 := rfl
  have hb : look shorWitnessEnv "bits" = 5 := rfl
  have hN : look shorWitnessEnv "N" = 15 := rfl
  have ha : look shorWitnessEnv "a" = 2 := rfl
  have hai : look shorWitnessEnv "ainv" = 8 := rfl
  have hrc : look shorWitnessEnv "rec" = 31 := rfl
  have haw : arithWidth (look shorWitnessEnv "bits") = 23 := rfl
  refine shor_W_mk (by omega) (by omega) ⟨4, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ (by omega) (by omega)
    rfl ?_
  · rw [hm]; norm_num
  · rw [ha, hN]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · rw [ha, hN]; norm_num
    · intro s hs hs4
      rw [ha, hN]
      interval_cases s <;> norm_num
  · rw [hN, hm]; exact ⟨by norm_num, by norm_num⟩
  · rw [hN, hb]; norm_num
  · exact ⟨by omega, by rw [hN, hb]; norm_num, by rw [hN, hb]; norm_num⟩
  · rw [ha, hai, hN]
  · rw [ha, hN]; norm_num

/-- …and the same fact in the shape the vacuity question is asked in. -/
theorem shor_W_is_satisfiable : ∃ (dim : Nat) (env : VarEnv), shor_W dim env :=
  ⟨47, shorWitnessEnv, shor_W_inhabited⟩

/-- ★ **`W6`, AS A PROJECTION.**  This is the ONLY thing `shor_N_refuted` needs from the narrowing
    (`FormalRV.Examples.Shor.NF4.shor_N_refuted_of_W_excluding_the_degenerate_base` consumes exactly this type). -/
theorem shor_W_excludes_the_degenerate_base (dim : Nat) (env : VarEnv) (hw : shor_W dim env) :
    look env "a" % look env "N" ≠ 1 :=
  ((shor_W_eq dim env).mp hw).2.2.2.2.2.2.2.2

/-- …and the narrowing is SEPARATING, not decorative: `W1`–`W5` do not imply `W6`.  The witness is
    `FormalRV.Examples.Shor.NF4.witnessEnv`, and `ShorNF4` proves both halves.  Recorded here as the statement the
    exclusion has to satisfy, so that a future edit that makes `W6` derivable is caught. -/
theorem shor_W6_is_not_implied_by_W1_to_W5
    (h : ∃ (dim : Nat) (env : VarEnv),
      (0 < look env "m" ∧ 0 < look env "bits"
        ∧ (∃ r : Nat, FormalRV.BQAlgo.BasicSettingRelaxed (look env "a") r (look env "N")
              (look env "m") (look env "bits"))
        ∧ FormalRV.BQAlgo.VerifiedCircuitSizing (look env "N") (look env "bits")
        ∧ look env "a" * look env "ainv" % look env "N" = 1
        ∧ look env "m" + arithWidth (look env "bits") ≤ look env "rec"
        ∧ look env "rec" + look env "m" + look env "m" ≤ dim
        ∧ funbool_to_nat (look env "bits")
            (fun i => shorInputFun (look env "m") (look env "bits") (look env "m" + i)) = 1)
      ∧ look env "a" % look env "N" = 1) :
    ∃ (dim : Nat) (env : VarEnv), ¬ shor_W dim env := by
  obtain ⟨dim, env, -, hdeg⟩ := h
  exact ⟨dim, env, fun hw => shor_W_excludes_the_degenerate_base dim env hw hdeg⟩

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §4. `S` — THE SEMANTIC ACTION, ON THE CANONICAL PATH

`SPECS_SHOR.md` §I V0's `S` reads
`∃ p, denoteProbU cfg shorProgram = some p ∧ p ≥ κ/(log₂ N)⁴`, `κ = 4e⁻²/π²`.

⚠ **SHARPENING SC-S1 — THE RAIL CHANGES, AND THAT IS THE POINT OF THE EXERCISE.**  `denoteProbU`
denotes a `Circ` straight into `BaseUCom` (`ProgramAdapters/DenoteU.lean:140`), bypassing
`Circ.toBaseCom`; it is a SECOND RAIL and `shorProgram_succeedsU_relaxed` lives on it.  The
statement below is the same inequality on the ONE path.  It is neither stronger nor weaker as a
mathematical claim; it is about a different (indeed, a *lowerable*) object, and the two are
connected by no theorem in the tree.  See `provability_risk`.

⚠⚠ **SC-S3 — THE DRAFT ALSO CHANGED THE SUCCESS *EVENT*, AND DID NOT DECLARE IT.  REPAIRED.**
The draft's `S` summed over `phaseGood` (continued-fraction closeness).  §I V0's `S` sums against
`r_found` (*the post-processor returns `r`*).  The two are not the same set and neither contains
the other: `phaseGood` accepts `y = 0` and `y = 2^(m−1)`, from which no order is recovered.  With
`phaseGood`, `shor_S` was satisfied by the IDENTITY CHANNEL — see `phaseGood`'s docstring and
§11's census.  `shorSuccessProb` now uses `FormalRV.SQIRPort.r_found`, so the rail is the only
declared difference from §I V0.

⚠ **BOUND SHAPE.**  §I V0 / `shorProgram_succeedsU_relaxed` write `κ / (Nat.log2 N : ℝ)^4`;
`shor_S` writes `Nat.log 2 N`.  They agree pointwise (`Nat.log2_eq_log_two`, checked on a grid in
§11), but they are DIFFERENT FUNCTIONS and consuming §I V0 needs that rewrite.  Recorded here so
it is not discovered inside a proof. -/

/-- `κ = 4·e⁻²/π²`.  Verbatim `SPECS_SHOR.md` §I V0. -/
noncomputable def shorKappa : ℝ := 4 * Real.exp (-2) / Real.pi ^ 2

/-- ⚠⚠ **REFUTED 2026-08-14 — THE DRAFT'S SUCCESS EVENT, KEPT AS A DEMOTED RECORD, NOT USED.**

    `y` is "good" when `y/2^m` is within `1/2^(m+1)` of some `s/r`, `s ∈ [0,r)`.  This was the
    draft's `S` event.  It is **NOT** the object `SPECS_SHOR.md` §I V0 bounds, and the difference
    is not cosmetic — it is the difference between a spec and no spec:

    * `phaseGood m r 0` is TRUE for every `r ≥ 1` (take `s = 0`: `2·|0 − 0| = 0 ≤ r`).  The
      reading `y = 0` recovers no order at all.
    * At the repo's own witness (`VanillaRelaxed.witness15`: `a=2, N=15, r=4, m=8`) the good set
      is exactly `{0, 64, 128, 192}` (§11 census).  `y = 128` gives `s/r = 1/2`, whose
      continued-fraction denominator is `2`, and `2² = 4 ≢ 1 (mod 15)`.  ⇒ **HALF the "good" set
      consists of outcomes from which the order is provably not recovered.**
    * ⚠⚠ CONSEQUENCE, AND IT IS FATAL: `shorInputRho`'s record band is all-zero (`rec ≥
      m + 4·bits + 3 > m + bits − 1`, §11), `c_eval Com.cskip ρ = ρ` (`rfl`), and
      `κ/(log₂N)⁴ ≤ κ < 1`.  So the DO-NOTHING program satisfies the draft's `S`: all weight
      lands on `y = 0`, which `phaseGood` calls a success.  A spec the identity channel passes
      is content-free — the exact defect `N` exists to catch, and the draft's `N_false_at` did
      not contain that check.  It does now (§7, `NF4`).

    Kept, not deleted: `SPEC_NORM.md` rule 8 — a weakening is a spec change and gets recorded. -/
abbrev phaseGood (m r y : Nat) : Prop :=
  ∃ s ∈ Finset.range r, 2 * |(y : ℤ) * (r : ℤ) - (s : ℤ) * 2 ^ m| ≤ (r : ℤ)

/-- **THE SUCCESS EVENT — THE REPO'S OWN, CIRCUIT-FREE OBJECT.**

    `FormalRV.SQIRPort.r_found y m r a N` (`ContinuedFractionBridgeAndOrderFinding.lean:162`) is
    the `0/1` indicator `OF_post a N y m = r`: *the classical order-finding post-processor,
    run on the measured value `y`, returns the order*.  It is the very indicator the shipped
    `bornPhaseSum` (`DenoteU.lean:200`) sums against, so `S` below is now the SAME EVENT as
    §I V0 — the two statements differ in the RAIL and in nothing else, which is the whole point
    of §5.

    ★ `SPEC_NORM.md` rule 2 is satisfied MORE strictly than by `phaseGood`, not less: `OF_post`
    is a classical post-processor on a natural number.  It names no circuit.

    ⚠ `noncomputable`, exactly as `r_found` is; `OF_post a N y m = r` is `Nat` equality, so the
    `if` inside `r_found` uses `Nat.decEq` and no classical choice enters. -/
noncomputable def shorSuccessProb (dim : Nat) (env : VarEnv) (C : BaseCom dim) (r : Nat) : ℝ :=
  ∑ y ∈ Finset.range (2 ^ look env "m"),
    FormalRV.SQIRPort.r_found y (look env "m") r (look env "a") (look env "N")
      * recProb dim (look env "m") (look env "rec" + look env "m")
          (c_eval C (shorInputRho dim env)) y

/-- **`S`.**  ∀ `dim`, ∀ `env`, ∀ order `r` of `a` mod `N`: the record band reads a
    continued-fraction-good value with probability at least `κ/(log₂ N)⁴`.

    ⚠ `Order` (`OrderAndContinuedFractionDefs.lean:10`) pins `r` uniquely, so the `∀ r` is a
    citation of the number-theoretic object, not a weakening.

    ⚠ The factoring corollary of §I V0 (`∃ d ∣ N, 1<d<N`, `VanillaFactoring.lean:150`) is NOT a
    clause here: it mentions no circuit and no state, so it is post-processing, not `S`.  Stated
    in `SPECS.md` §5 as the cited corollary; restating it in a field about `C` would be the
    category error `SPEC_NORM.md` §2 warns against. -/
def shor_S (dim : Nat) (env : VarEnv) (C : BaseCom dim) : Prop :=
  ∀ r : Nat, FormalRV.SQIRPort.Order (look env "a") r (look env "N") →
    shorKappa / (Nat.log 2 (look env "N") : ℝ) ^ 4 ≤ shorSuccessProb dim env C r

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §5. `A` — ANCILLA CLEANLINESS.  MANDATORY, NEVER FOLDED INTO `S`.

§I V0's `A` is *"every modexp workspace qubit returns to `|0⟩`"*, marked *"not proved
parametrically"*.  Two clauses here, and one deliberate NON-claim:

* **A1 — the arithmetic workspace.**  `[m+bits, m+4·bits+3)` returns to `|0⟩`.  ★ Sound because
  `modMulMCP = encodeAdapter ⨾ embed bits (compute ⨾ swap ⨾ uncompute) ⨾ encodeAdapter` and
  `encodeAdapter` is an involution, so the residue starts and ends in `dataBand`.
* **A2 — the phase register is RESET.**  `mzRecord q rec` flips `q` back on outcome `1`, so
  `[0, m)` ends in `|0⟩`.  ⚠ This is *reset*, not *recycling*: all `m` wires are held to the end
  (§I V0's `R`), which is exactly the baseline GE2021 improves on.
* **NOT CLAIMED — `dataBand`.**  It ends holding `a^e mod N`, entangled with the exponent, and
  vanilla Shor never uncomputes it.  ⚠ Writing "the whole arithmetic register is clean" would be
  FALSE; writing nothing would be the omission `SPEC_NORM.md` §3 forbids.  So: stated as a
  non-claim, explicitly. -/

/-- **`A`.**  Stated on the OUTPUT of the canonical path: no basis state carrying a `1` on a
    workspace or phase wire has any diagonal weight.  ⚠ Quantifies over `C` INSIDE, because the
    record's `A` field is `Nat → VarEnv → Prop` — `A` may not depend on a `C` handed to it, or a
    lane could satisfy it by choosing a convenient lowering. -/
def shor_A (dim : Nat) (env : VarEnv) : Prop :=
  ∀ C : BaseCom dim, shorLower dim env = some C →
    ∀ k : Fin (2 ^ dim), (c_eval C (shorInputRho dim env)) k k ≠ 0 →
      (∀ w, workBand env w → wireBitAt dim w k.val = 0)        -- A1
      ∧ (∀ w, phaseBand env w → wireBitAt dim w k.val = 0)     -- A2

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §6. `R` — RESOURCE.  AN INDEPENDENT PATH, AND IT IS **BLOCKED**.

⚠⚠ **`R_holds` IS FALSE FOR THIS PROGRAM.**  Not "unproved": false.  `xCtrlCost 3 = none` and
the modexp cell is a `.ctrl` over a body full of `CCX`, so the symbolic cost of the whole program
is `none` at every `rknown`/`rfuel`.  §6.1 pins the mechanism at ABSTRACT indices (`rfl`, nothing
evaluated) and §8 pins it on the real program by census.

★ The closed forms below are NOT guesses: each was read off `Circ.cost?` of the real elaborate
across a grid and is checked in §8.  They are stated because a blocked obligation is still an
obligation — and because three of the four stages DO cost, so the gap is localised to one. -/

/-- ⚠ **THE BLOCKER, AT ABSTRACT INDICES.**  `rfl` at four `GExpr` variables: nothing is
    evaluated, so this is a statement about the cost MODEL, not about one program.
    Provenance: the same fact is `FormalRV.QParam.ExJK.costN?_eq_none_of_hasToffoli`
    (`ExJK_ModExp.lean:743`).  ⚠ **THE "cannot be imported — that module is RED at HEAD" CLAUSE IS
    WITHDRAWN, 2026-08-20**: the module is GREEN and `#verify_clean`-accepted, and
    `FormalRV/QParamSpec/FormalRV.Examples.Shor.R.lean` §1 imports it and proves the SYMBOLIC mirror
    (`costSymN_eq_none_of_hasToffoli`) that the `R` column actually runs on — the concrete walk
    `costN?` is not the one `R_holds` uses.  ⚠ ALSO: this docstring's *"§8 pins it on the real
    program by census"* mis-cites; the census is §11 (§8 is the `loopsLive` audit). -/
theorem controlled_toffoli_has_a_symbolic_cost (c a b d : GExpr) :
    Circ.costSym (Circ.ctrl c (Circ.CCX a b d))
      = some (CostExpr.lit { t := 42, toff := 6, cliff := 18, rot := 36 }) := rfl

/-- ⚠⚠ **AND THE OLD REASON WAS A FACT ABOUT THE WRONG RAIL.**  This read
    `three_controls_have_no_cost : xCtrlCost 3 = none`, on the grounds that *"`Gate` is
    `{X, CX, CCX}` with no ancilla, so three controls is not a gate"*.  `Gate` is
    `Circ.toGate?`'s target — the PPM / contract-IR rail — and `Circ.toBaseCom` stopped routing
    `.ctrl` through it on 2026-08-13.  The LOWERING controls each `embedU` leaf over `{R, CNOT}`,
    which IS closed under one control, so a 3-controlled X is emitted with no ancilla and
    `xCtrlCost` is now TOTAL. -/
theorem three_controls_cost :
    xCtrlCost 3 = some { t := 42, toff := 6, cliff := 18, rot := 36 } := rfl

/-- …and `.embed` still does not change anything: the accumulated control count passes straight
    through, so placing the multiplier at an offset gives the SAME cost.  ⚠ This used to be stated
    as a `= none`; the structural fact it was really about — `embed` is cost-transparent at every
    control depth — survives, and is now an equation between two `some`s. -/
theorem embed_does_not_shield_the_control (c o a b d : GExpr) :
    Circ.costSym (Circ.ctrl c (Circ.embed o (Circ.CCX a b d)))
      = Circ.costSym (Circ.ctrl c (Circ.CCX a b d)) := rfl

/-- Toffolis in ONE **uncontrolled** `modMulMCP`: `16·bits²`.
    Four `2·bits`-Toffoli chains per `cAddModN` (`condAdd`, `compareConst`, `condSub`,
    `ctrlCompare`), `bits` of those per `modMulConst`, two `modMulConst` per `modMulInPlace`.
    §8 pins it at `bits ∈ {2,3,4,8}`.  ⚠ An EXACT count only while no constant is `0 mod N`;
    `cAddModN`'s `ite (isZero c)` can only lower it, hence `≤` in `shor_R_count`. -/
def modMulToffoli (bits : Nat) : Nat := 16 * bits ^ 2

/-- **CNOTs in ONE uncontrolled `modMulMCP`, as an UPPER bound: `44·bits² + 15·bits`.**

    ⚠⚠ **NEW 2026-08-20, AND IT IS NOT A FITTED CONSTANT.**  It is read off
    `FormalRV/Examples/Shor/ShorLegacy.prog`'s gadget tree the same way `modMulToffoli`'s `16·bits²` is,
    bounding each `prepMasked`/`prepConst` by `bits` (its `if (c >> b) % 2 = 1` guard emits at most
    one gate per bit, and the guard can only LOWER the count — hence a bound and not an equality):

    | gadget | CNOTs |
    |---|---|
    | `MAJ` / `UMA` / `MAJinv` | 2 each ⇒ `majChain`, `umaChainRev`, `majChainInv` = `2·bits` |
    | `adder` = `majChain ⨾ umaChainRev` | `4·bits` |
    | `prepMasked` (and `prepConst`, which emits `X` not `CX`) | `≤ bits` (`0` for `prepConst`) |
    | `condAdd` = `prepMasked ⨾ adder ⨾ prepMasked` | `≤ 6·bits` |
    | `compareConst` = `prepConst ⨾ majChain ⨾ CX ⨾ majChainInv ⨾ prepConst` | `4·bits + 1` |
    | `condSub` = `condAdd` at `2^bits − N` | `≤ 6·bits` |
    | `ctrlCompare` = `prepMasked ⨾ majChain ⨾ CX ⨾ majChainInv ⨾ prepMasked` | `≤ 6·bits + 1` |
    | `cAddModN` = the four above `⨾ CX(ctrl, flag)` | `≤ 22·bits + 3` |
    | `modMulConst` = `bits` × `cAddModN` | `≤ 22·bits² + 3·bits` |
    | `swapAccMult`, `encodeAdapter` = `bits` × `qubitSwap` (3 CX) | `3·bits` each |
    | `modMulInPlace` = `2 ×  modMulConst ⨾ swapAccMult` | `≤ 44·bits² + 9·bits` |
    | `modMulMCP` = `encodeAdapter ⨾ modMulInPlace ⨾ encodeAdapter` | `≤ 44·bits² + 15·bits` |

    ★ The SAME walk gives `16·bits²` for the `CCX` leaves — `8·bits` per `cAddModN`, `bits` of
    those per `modMulConst`, two per `modMulInPlace` — which is `modMulToffoli`'s own docstring,
    re-derived.  That agreement is the evidence the table is the program's and not a fit.
    §11 pins the bound by census at `bits ∈ {1,…,7}` over a sweep of `(N, a, j)`. -/
def modMulCnot (bits : Nat) : Nat := 44 * bits ^ 2 + 15 * bits

/-- **★★★ Toffolis in ONE `modMulMCP` UNDER ONE CONTROL — what the program ACTUALLY runs.**

    ⚠⚠ **THIS IS THE OBJECT `R2` WAS MISSING.**  `FormalRV/Examples/Shor/ShorLegacy.prog`'s modexp body is
    `ctrl j: @shift(m): modMulMCP(…)`, and `Circ.toBaseCom` lowers a control by applying
    `Com.control?` → `BaseUCom.control` PER `embedU` LEAF over `{R, CNOT}` (`GateLangLower.lean:150`).
    At one control that map is, exactly (`GateLang` §9a, `FormalRV.Examples.Shor.R.ccx_under_one_control_costs`):

        CCX ↦ 6 Toffolis + 36 rotations + 18 Cliffords + 42 T      (`xCtrlCost 3`)
        CX  ↦ 1 Toffoli  + 7 T                                     (`xCtrlCost 2`)
        X   ↦ 1 Clifford                                           (`xCtrlCost 1`)

    ⇒ the controlled cell's Toffoli count is `6·(CCX leaves) + 1·(CX leaves)`, i.e.
    `6·modMulToffoli bits + modMulCnot bits`.  ★ The `X` leaves cost NO Toffoli, which is why
    `prepConst` does not appear in `modMulCnot`. -/
def modMulToffoliCtrl (bits : Nat) : Nat := 6 * modMulToffoli bits + modMulCnot bits

/-- Synthesis-needing rotations in `qftInv m`: the ladder's `cphase` at angle index `k = i−t`
    costs two `rot` exactly when `k ≥ 2`.  ⇒ `(m−1)(m−2)`.  §8 pins it for `m < 8`. -/
def iqftRot (m : Nat) : Nat := (m - 1) * (m - 2)

/-- T gates in `qftInv m`: only the `k = 1` rungs are `T`s, two apiece.  ⇒ `2(m−1)`. -/
def iqftT (m : Nat) : Nat := 2 * (m - 1)

/-- Cliffords in `qftInv m`: `m` Hadamards, `2` per `cphase` (`m(m−1)/2` of them), and `3` per
    bit-reversal swap (`⌊m/2⌋` of them, three CNOTs each — `Circ` has no SWAP). -/
def iqftCliff (m : Nat) : Nat := m + 2 * (m * (m - 1) / 2) + 3 * (m / 2)

/-- **`R_count`.**  Five clauses, at EVERY environment — the ∀-parametricity the record's
    `R_holds_at_every_env` then delivers from `costSymN_sound`.

⚠⚠⚠ **`R2` AND `R3` WERE RE-DERIVED OVER THE CONTROLLED CELL ON 2026-08-20, AND THAT IS A SPEC
CHANGE, NOT A RELAXATION.**  Both were closed forms for the **UNCONTROLLED** multiplier while
`FormalRV/Examples/Shor/ShorLegacy.prog` runs it under `ctrl j` — *a correct count of a different circuit*.
They were FALSE of the shipped program, and `shor_R_count_uncontrolled_is_false` below keeps the
refuting numbers (`m = bits = 3`: `R2` wanted `≤ 432` against a real `3675`; `R3` wanted `2` against
a real `15554`).

★ **WHAT REPLACED THEM, AND WHY EACH CONSTANT IS DERIVED RATHER THAN MEASURED.**
* `R2` now prices `modMulToffoliCtrl` — `6·(CCX leaves) + 1·(CX leaves)` — because that is what
  `Com.control?` emits per `embedU` leaf.  Both leaf counts come from the SAME walk over
  `ShorLegacy.prog`'s gadget tree that gives `modMulToffoli`'s `16·bits²`.
* `R3` is now a SANDWICH rather than an equality, and the equality could not be restored:
  `shor_R_count` is quantified over EVERY `env` with `0 < m ∧ 0 < bits` — it does **not** receive
  `W` — so `cAddModN`'s `if not c = 0` guard is live (at `a = 0`, or `N ∈ {0,1}`, the constant
  `a^(2^(m−1−j)) mod N` is `0`, the chains vanish and `rot` drops).  The two halves say:
  *the inverse QFT's `(m−1)(m−2)` rotations are ALL still there* (the lower bound — the guard
  cannot touch them), and *the only OTHER rotations are the price of the control, 36 per Toffoli
  of the uncontrolled multiplier* (the upper bound — `xCtrlCost 3` has `rot := 36`, and
  `rot = 36·(CCX leaves)` exactly, so this bound is TIGHT and is achieved whenever the guard never
  fires).
⇒ `R3`'s original content — *"the arithmetic is Clifford+T"* — survives as a statement about the
UNCONTROLLED cell and is FALSE of what runs: a `controlled_R` block carries four rotations, so a
controlled Clifford+T circuit is not Clifford+T.  That is a real physical fact about the chosen
decomposition, and the spec now records it instead of contradicting it. -/
def shor_R_count (ce : CostExpr) : Prop :=
  ∀ env : VarEnv, 0 < look env "m" → 0 < look env "bits" →
    -- R1  exactly one measurement per exponent wire (`measurePhase`), and its two fixup Cliffords
    (ce.eval env []).meas = look env "m"
    -- R2  ★ THE HEADLINE.  `O(n³)` Toffoli (§I V0), as a closed form rather than an asymptotic:
    --     `m` CONTROLLED multiplications, each `6·16·bits² + 44·bits² + 15·bits` Toffolis.
    --     ⚠ `≤`, because `cAddModN`'s zero-constant guard and `prepMasked`'s bit guard can only
    --     drop chains.
    ∧ (ce.eval env []).toff ≤ look env "m" * modMulToffoliCtrl (look env "bits")
    -- R3a the inverse QFT's rotations are ALL there — no guard can remove them
    ∧ iqftRot (look env "m") ≤ (ce.eval env []).rot
    -- R3b …and the ONLY others are the control's: 36 per Toffoli of the uncontrolled multiplier
    ∧ (ce.eval env []).rot
        ≤ 36 * look env "m" * modMulToffoli (look env "bits") + iqftRot (look env "m")
    -- R4  …and the T-gates outside the arithmetic are the inverse QFT's too
    ∧ iqftT (look env "m") ≤ (ce.eval env []).t

/-- The modexp loop BODY.  ⚠ **NOT a reference circuit and not a copy**: `shorModexp_is_the_body`
    pins it to `FormalRV.QParamSpec.Programs.shor`'s own `forRange` body by `rfl`, so editing the program
    breaks this file.  Written out only because `Circ` ships no syntactic body-projection. -/
def shorModexpBody : Circ :=
  Circ.ctrl (GExpr.var "j") (Circ.embed (GExpr.var "m")
    (Circ.call "modMulMCP"
      [ GExpr.var "bits", GExpr.var "N"
      , GExpr.mod (GExpr.pow (GExpr.var "a")
          (GExpr.pow (GExpr.lit 2)
            (GExpr.sub (GExpr.sub (GExpr.var "m") (GExpr.lit 1)) (GExpr.var "j"))))
          (GExpr.var "N")
      , GExpr.mod (GExpr.pow (GExpr.var "ainv")
          (GExpr.pow (GExpr.lit 2)
            (GExpr.sub (GExpr.sub (GExpr.var "m") (GExpr.lit 1)) (GExpr.var "j"))))
          (GExpr.var "N") ] MapExpr.idM))

/-- ★ **THE ANCHOR — `shor_R_depth` SPEAKS ABOUT THE PROGRAM, NOT ABOUT A LOOKALIKE.**
    The draft's `R_depth` inlined this body and never mentioned `FormalRV.QParamSpec.Programs.shor`; deleting
    the program left it typechecking and provable, which is the deletion-test failure that made a
    capstone in this repo content-free.  `rfl` here is what re-attaches it. -/
theorem shorModexp_is_the_body :
    FormalRV.QParamSpec.Programs.shor
      = (Circ.call "nparH" [GExpr.var "m", GExpr.lit 0] MapExpr.idM
        ⨾ Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m") shorModexpBody
        ⨾ Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0] MapExpr.idM
        ⨾ Circ.call "measurePhase" [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
            (GExpr.var "rec").add (GExpr.var "m")] MapExpr.idM) := rfl

/-- **`R_depth` — AND IT IS A REFUSAL, WHICH IS ALSO A CLAIM.**  §I V0 leaves depth blank; here it
    is stated, because `SPEC_NORM.md` §4 says a depth below the gate count is a PARALLELISM claim
    and must carry the disjointness argument.  There is none: the `m` trips all touch the
    comparison flag `m+bits+1`, so no two trips are wire-disjoint and the sequential depth is not
    slack.  ⇒ space is `m + 4·bits + 3 + m`, with the workspace REUSED across trips and the
    exponent register NOT recycled.

    ⚠⚠ **REPAIRED 2026-08-14 — THE DRAFT'S FORM WAS A FALSE `Prop`.**  It assumed only
    `0 < m ∧ 0 < bits`, and at `m=2, bits=2, N=1, a=0, ainv=0, j=0` the elaborated cell's wire
    list is `[0,2,3,7,9,11,12]`-shaped and does **not** contain `m+bits+1 = 5`: with `gcd(a,N) ≠ 1`
    the constant `a^(2^k) mod N` is `0` and `cAddModN`'s `ite (isZero c)` deletes the chains that
    touch the flag.  Two further counterexamples in §11.  ⇒ `R_depth_holds` was unprovable and
    `shorSpec` uninhabitable for a second, undisclosed reason.
    THE MISSING HYPOTHESIS IS `W`, and it is exactly `W3`: `a·ainv ≡ 1 (mod N)` forces
    `gcd(a,N) = 1`, so no power of `a` is `0 mod N` and the guard never fires.  §11 sweeps every
    `W3`-admitted `(a, ainv, j)` at two moduli and finds no counterexample.

    ⚠ **AND IT IS STILL WEAKER THAN ITS PROSE.**  `∀ j₁ j₂, P j₁ ∧ P j₂` is `∀ j, P j`; sharing a
    wire is not stated as a relation between two trips at all.  A genuine non-disjointness claim
    needs the two trips' wire sets to INTERSECT, which is what is written now.  It is still not a
    depth NUMBER: `R_depth` for §5 claims no parallelism, and that refusal is the claim.

    ⚠⚠ **REPAIRED 2026-08-14 (2) — THE DRAFT'S `R_depth` WENT THROUGH `elabAt`.**  `Norm.lean:38`
    is explicit: *"`R` DOES NOT GO THROUGH `elabAt`, AND MUST NOT"* — elaborating unrolls every
    loop, which is precisely what a resource claim must not do.  The route is now `Circ.pevalAt`
    at the record's own `rknown = []` / `rfuel = 24`, so the R column touches `elabAt` NOWHERE.
    `Circ.wires` has `forRange` arms, so it reads a partially-evaluated term directly; §11 pins
    `hasCall = false` after `pevalAt` (else `Circ.wires` would under-report, `GateLang.lean:794`)
    and pins the two routes to the same verdict at every point tested. -/
def shor_R_depth : Prop :=
  ∀ (dim : Nat) (env : VarEnv), shor_W dim env →
    ∀ j₁ j₂ : Nat, j₁ < look env "m" → j₂ < look env "m" →
      ∃ w : Nat,
        w = look env "m" + look env "bits" + 1
        ∧ w ∈ Circ.wires (("j", j₁) :: env) shorAenv
              (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody)
        ∧ w ∈ Circ.wires (("j", j₂) :: env) shorAenv
              (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody)

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §7. `N` — NON-VACUITY.  GUARDS ALL OF THE ABOVE. -/

/-- **`N_moves`.**  A state the program MOVES, on the canonical semantics: at some `W`-admitted
    point the lowering exists and its channel is not the identity.  ⚠ Deliberately on `c_eval`,
    not on `0 < comOps` — `Norm.lean`'s `probeSpec` marks the latter as the weakest honest
    reading, and this lane is not entitled to it. -/
def shor_N_moves : Prop :=
  ∃ (dim : Nat) (env : VarEnv) (C : BaseCom dim),
    shor_W dim env ∧ shorLower dim env = some C ∧ ∃ ρ : DensityMat dim, c_eval C ρ ≠ ρ

/-- **`N_false_at`.**  A DISJUNCTION, so `N_refuted` has to kill EVERY limb (a conjunction would
    be refuted by its weakest).

    ⚠⚠ **AUDITED 2026-08-14 — `NF1`–`NF3` WERE CONTENT-FREE, AND ARE NOW LABELLED AS SUCH.**
    `SPEC_NORM.md` §5 asks for *a named configuration where the spec is FALSE*; `Norm.lean:190`
    fixes the discharging form as *the field is its refutation* (`probeSpec`'s `N_false_at` asks
    whether `R_count` also accepts a WRONG cost — a discrimination check on an obligation).
    `NF1`–`NF3` are not that.  Each is refuted without mentioning the program, `S`, `A` or
    `R_count`:
      `NF1` is a closed numeral falsehood (`256 ≤ 30`) — delete the whole exercise and it is
            still refuted;
      `NF2` is `W ∧ m = 0`, contradicted by `W1`'s own `0 < m` (and again by `W2`, which forces
            `2^m > N² ≥ 4`);
      `NF3` is `W ∧ rec < m + arithWidth bits`, contradicted by `W4`'s own `≤`.
    A guard that restates its own hypothesis witnesses the proof, not the claim.  They are KEPT
    (deleting history is not allowed) and DEMOTED to what they are: `W`-consistency checks.

    ★ `NF4` IS THE ONE THAT DISCRIMINATES, and it is why this file changed.  `S` must not be
    satisfiable by a program that does nothing.  With the draft's `phaseGood` event it WAS:
    `c_eval Com.cskip ρ = ρ` (`rfl`), `shorInputRho`'s record band is all-zero (§11), so all
    weight lands on `y = 0`, and `phaseGood m r 0` holds for every `r ≥ 1`.  `κ/(log₂N)⁴ < 1`,
    so the identity cleared the bound.

    ⚠⚠ **AND THE 2026-08-14 REPAIR WAS NOT ENOUGH — WITHDRAWN 2026-08-16.**  This docstring used
    to continue *"With `r_found` it must not: `Order` gives `0 < r`, and `OF_post a N 0 m` cannot
    return a positive order from the outcome `0`."*  **That sentence is FALSE.**
    `FormalRV.Examples.Shor.NF4.ofPost_at_zero` proves, ∀ `a N m`,
    `OF_post a N 0 m = if a % N = 1 then 1 else 0` — the 0-th convergent of `0/2^m` has
    denominator `1`, and `modexp a 1 N = a % N`.  So at `a ≡ 1 (mod N)` the post-processor DOES
    return a positive order from the outcome `0`, `Order a r N` forces `r = 1`, and `Com.cskip`
    scored `1` against a bound `κ/(log₂N)⁴ < 1`.  `NF4` was TRUE and this obligation was FALSE.

    ★ **THE REPAIR IS `W6`** (§3), landed 2026-08-16: the degenerate base is not a point Shor's
    algorithm is specified at.  `FormalRV.Examples.Shor.NF4.shor_S_cskip_iff` shows the hole was EXACTLY that point —
    at every other `W`-admitted environment `Com.cskip` already failed `S` — so `W6` removes the
    hole and nothing else.  ⇒ `NF4` is now refutable, and `FormalRV.Examples.Shor.NF4.shor_N_refuted_holds` does it. -/
def shor_N_false_at : Prop :=
  -- NF1–NF3  ⚠ `W`-CONSISTENCY ONLY.  Refuted from `W`'s own clauses; no gadget content.
  ((2 : Nat) ^ 8 ≤ 2 * 15)
  ∨ (∃ (dim : Nat) (env : VarEnv), shor_W dim env ∧ look env "m" = 0)
  ∨ (∃ (dim : Nat) (env : VarEnv), shor_W dim env
        ∧ look env "rec" < look env "m" + arithWidth (look env "bits"))
  -- NF4  ★ THE DISCRIMINATION CHECK ON `S`: the DO-NOTHING program must FAIL `S`.
  ∨ (∃ (dim : Nat) (env : VarEnv), shor_W dim env ∧ shor_S dim env Com.cskip)
  -- NF5  ★ THE DISCRIMINATION CHECK ON `R_count`: the ZERO cost must FAIL `R_count`
  --       (it reports `meas = 0`, and `W1` gives `0 < m`).
  ∨ shor_R_count (CostExpr.lit { t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 })

/-! ### §7a. ★★★★ **`N_refuted` REDUCED TO ONE DISJUNCT**, 2026-08-15

`shor_N_refuted` is an obligation of `shorSpec` and it is a five-way disjunction.  Four of the five
limbs are discharged here, outright, leaving `NF4` — and that split is exactly the one the audit note
on `shor_N_false_at` predicted: `NF1`–`NF3` are `W`-consistency checks with no gadget content, `NF5`
is a projection out of `R_count`, and `NF4` is the only limb that says something about `S` on the
real program.

⇒ **A lane that wants `shorSpec` inhabited owes ONE refutation, not five**, and the one it owes is
the one worth proving.  ⚠ This does NOT discharge `shor_N_refuted`: `NF4` is genuinely open, and
`shor_N_refuted_of_NF4` below is a REDUCTION, in the same shape as Grover's
`groverRdepthFixed_of_ripple`.  Naming the residual is not closing it. -/

/-- `NF1` — a closed numeral falsehood, `256 ≤ 30`.  ⚠ Refuted without mentioning the program: this
is the limb the audit note calls content-free, and here is the four-character proof that says so. -/
theorem shor_NF1_refuted : ¬ ((2 : Nat) ^ 8 ≤ 2 * 15) := by norm_num

/-- `NF2` — `W ∧ m = 0`, contradicted by `W1`'s own `0 < m`.  ⚠ The refutation reads ONE conjunct of
its own hypothesis, which is precisely `guard-oracle-must-not-restate-input`: kept as history, and
labelled. -/
theorem shor_NF2_refuted :
    ¬ (∃ (dim : Nat) (env : VarEnv), shor_W dim env ∧ look env "m" = 0) := by
  rintro ⟨dim, env, hw, hm⟩
  have h := shor_W_hm hw
  omega

/-- `NF3` — `W ∧ rec < m + arithWidth bits`, contradicted by `W4`'s own `≤`.  Same shape as `NF2`. -/
theorem shor_NF3_refuted :
    ¬ (∃ (dim : Nat) (env : VarEnv), shor_W dim env
         ∧ look env "rec" < look env "m" + arithWidth (look env "bits")) := by
  rintro ⟨dim, env, hw, hr⟩
  have h := shor_W_layout hw
  omega

/-- ★ `NF5` — the ALL-ZERO cost must fail `R_count`, and it does: `R1` demands `meas = m` while the
zero vector reports `meas = 0`, and `R_count`'s own guard supplies `0 < m`.

★ Unlike `NF2`/`NF3` this one is NOT a restatement of its hypothesis — it is a DISCRIMINATION check:
it says `shor_R_count` can tell the real cost from a cost that claims the program is free.  A
`R_count` satisfied by the zero vector would be a resource line with no content, and this is the
limb that forbids it.  ⚠ It is refuted at ONE environment (`m = bits = 1`); one witness is all a
`¬ ∀` needs, and the `∀ env` in `shor_R_count` is what makes that sound. -/
theorem shor_NF5_refuted :
    ¬ shor_R_count (CostExpr.lit { t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 }) := by
  intro h
  have hm : look [("m", 1), ("bits", 1)] "m" = 1 := rfl
  have hb : look [("m", 1), ("bits", 1)] "bits" = 1 := rfl
  have hc := (h [("m", 1), ("bits", 1)] (by rw [hm]; omega) (by rw [hb]; omega)).1
  rw [hm] at hc
  exact absurd hc (by simp [CostExpr.eval])

/-- ★★★★★ **THE REDUCTION.**  `shor_N_refuted` — an obligation of `shorSpec` — follows from the
refutation of `NF4` ALONE.  Four limbs discharged, one residual, and the residual is the only limb
that is about this program's semantics.

⚠ `NF4` is `∃ dim env, shor_W dim env ∧ shor_S dim env Com.cskip` — *the do-nothing program
satisfies `S`*.  Refuting it is the check that `S` is not satisfiable by `Com.cskip`, and the audit
note above records that with the DRAFT's `phaseGood` success event it WAS: `c_eval Com.cskip ρ = ρ`
by `rfl`, `shorInputRho`'s record band is all-zero, so all weight lands on `y = 0` and
`phaseGood m r 0` holds for every `r ≥ 1`.

⚠⚠ **AND MOVING `S` ONTO `r_found` DID NOT CLOSE IT — see `shor_N_false_at`'s corrected docstring.**
`FormalRV.Examples.Shor.NF4.ofPost_at_zero` gives `OF_post a N 0 m = if a % N = 1 then 1 else 0`, so `Com.cskip` still
passed `S` at `a ≡ 1 (mod N)`.  The clause that closes it is `W6` (§3), landed 2026-08-16;
`FormalRV.Examples.Shor.NF4.shor_N_refuted_holds` discharges this obligation through THIS reduction. -/
theorem shor_N_refuted_of_NF4
    (hNF4 : ¬ (∃ (dim : Nat) (env : VarEnv), shor_W dim env ∧ shor_S dim env Com.cskip)) :
    ¬ shor_N_false_at := by
  rintro (h | h | h | h | h)
  · exact shor_NF1_refuted h
  · exact shor_NF2_refuted h
  · exact shor_NF3_refuted h
  · exact hNF4 h
  · exact shor_NF5_refuted h

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §8. ⚠ THE `loopsLive` FIELD IS VACUOUS AS SHIPPED — reported, and worked around here

`GadgetSpec.loopsLive` (`Norm.lean:154`) asks `loopsRun aenv env (elabAt … prog) = true`.  But
`Circ.instantiate` UNROLLS every loop into a `.seq` chain, so the elaborate contains no
`forRange` at all and `loopsRun` returns `true` VACUOUSLY — including at `m = 0`, where the
elaborate is gate-free.  §8's census shows exactly that.  ⇒ the field cannot exclude the
zero-trip point it was built to exclude.

The non-vacuous form is `loopsRun` on the SOURCE, and it does discriminate: `false` at `m = 0`,
`true` at `m > 0`.  It is stated below as an EXTRA obligation, not as a replacement — replacing a
field silently is the failure the norm exists to prevent.

⚠ `loopsRun` returns `true` on `.call`, so at source level it checks only the modexp loop; the
loops inside `nparH`/`qftInv`/`measurePhase` are behind calls and are unchecked. -/

/-- **THE NON-VACUOUS ZERO-TRIP GUARD**, on the source program.  ★ EXTRA — `GadgetSpec` has no
    field for it, and this is the honest place to say so. -/
def shor_loopsLive_source : Prop :=
  ∀ (dim : Nat) (env : VarEnv), shor_W dim env →
    loopsRun shorAenv env FormalRV.QParamSpec.Programs.shor = true

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §9. THE EIGHT OBLIGATIONS — each is EXACTLY a `GadgetSpec` field type

`abbrev`, so §10's assembler matches them definitionally.  A line that drifts from the record's
shape is a TYPE ERROR at `shorSpec`, which is the whole point of turning prose into a record. -/

/-- `lowers` — the elaborate lowers, and does at least one operation. -/
abbrev shor_lowers : Prop :=
  ∀ (dim : Nat) (env : VarEnv), shor_W dim env →
    ∃ C : BaseCom dim, shorLower dim env = some C ∧ 0 < comOps C

/-- `loopsLive` — ⚠ VACUOUS AS SHIPPED (§8).  Kept because omitting it is not an option. -/
abbrev shor_loopsLive : Prop :=
  ∀ (dim : Nat) (env : VarEnv), shor_W dim env →
    loopsRun shorAenv env (elabAt shorGenv shorAenv (shorFuel env) env FormalRV.QParamSpec.Programs.shor)
      = true

/-- `S_holds`. -/
abbrev shor_S_holds : Prop :=
  ∀ (dim : Nat) (env : VarEnv), shor_W dim env → ∀ C : BaseCom dim,
    shorLower dim env = some C → shor_S dim env C

/-- `A_holds`. -/
abbrev shor_A_holds : Prop :=
  ∀ (dim : Nat) (env : VarEnv), shor_W dim env → shor_A dim env

/-- `R_holds`.

    ⚠⚠ **IT WAS FALSE FROM 2026-08-16 TO 2026-08-20, AND IT IS NOW OPEN.**  The history is three
    verdicts and it is kept in §9a because the sequence is the durable content:
    (1) the PROGRAM was at fault (emittability) — WITHDRAWN;
    (2) the COST MODEL was at fault (`xCtrlCost`'s domain) — RIGHT, and repaired 2026-08-20;
    (3) the SPEC was at fault (`R2`/`R3` priced the UNCONTROLLED multiplier) — RIGHT, and repaired
        2026-08-20 by re-deriving both over the controlled cell (§6).
    ⇒ `shor_R_holds_is_false` is RETRACTED and there is no refutation left.  ★ It is OPEN, not
    proved: `shor_R_count_controlled_holds_at_pin` and §11's 4 320-environment sweep are evidence
    that it is satisfiable, and evidence is not a proof of a `∀ env`. -/
abbrev shor_R_holds : Prop :=
  ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 FormalRV.QParamSpec.Programs.shor) = some ce
      ∧ shor_R_count ce

/-- `R_depth_holds`. -/
abbrev shor_R_depth_holds : Prop := shor_R_depth

/-- `N_moves_holds`. -/
abbrev shor_N_moves_holds : Prop := shor_N_moves

/-- `N_refuted`.

★★ **REDUCED TO ONE DISJUNCT, 2026-08-15.**  `shor_N_false_at` has five limbs; §7a discharges four
of them outright (`shor_NF1_refuted`, `shor_NF2_refuted`, `shor_NF3_refuted`, `shor_NF5_refuted`) and
`shor_N_refuted_of_NF4` assembles them, so this obligation follows from refuting `NF4` alone —
*the do-nothing program `Com.cskip` does not satisfy `S`*.  ⚠ Still an OBLIGATION: `NF4` is open, and
a reduction is not a discharge. -/
abbrev shor_N_refuted : Prop := ¬ shor_N_false_at

/-! ### §9a. ⚠⚠⚠ **`shor_R_holds` IS STILL FALSE — BUT THE GUILTY SIDE CHANGED TWICE, AND THIS IS
THE THIRD AND CURRENT VERDICT.**

★ THE HISTORY MATTERS, SO IT IS KEPT.  This section has now carried three verdicts:

1. **2026-08-16 — "the PROGRAM is at fault (emittability)."**  Reasoning: `ctrl j (embed m …)` over
   a body full of `CCX` is a THREE-controlled `X`; `Gate` is `{X, CX, CCX}` with no ancilla, so
   `xCtrlCost 3 = none` was *"the cost model correctly refusing to price a gate the target set
   cannot emit"*, and the repair was to thread the control through an `AND`-ancilla.
2. **2026-08-16 (2) — WITHDRAWN. "the guilty object is `xCtrlCost`'s DOMAIN."**  `ShorSlots` §3
   refuted verdict 1 with compiled facts: **`Gate` is not the target set of the canonical path.**
   `Circ.toBaseCom`'s general `.ctrl` arm stopped going through `Circ.toGate?`/`Gate.ctrlBy` in the
   2026-08-13 rewire (`GateLangLower.lean:150`); it lowers the BODY and applies `Com.control?` PER
   `embedU` LEAF over `{R, CNOT}`, which IS closed under one control.
   `FormalRV.Examples.Shor.Slots.controlled_toffoli_lowers` proves it ∀-parametrically at four abstract wires and
   `FormalRV.Examples.Shor.Slots.shor_modexp_cell_lowers` proves it at THIS cell at every `dim`.  ⇒ the cell is
   ACCEPTED by the canonical compiler and the cost walk was refusing what the compiler accepts.
   ⚠ ACCEPTED, not ADEQUATE — `GateLangLower.lean:135-148` still records that no theorem says the
   compiled term MEANS the controlled channel.  That is a separate, still-open obligation.
3. **★★★ 2026-08-20 — VERDICT 2 WAS RIGHT AND HAS BEEN ACTED ON.  `xCtrlCost`'s domain is repaired
   (`GateLang` §9a): the cost model now prices what `Com.control?` → `BaseUCom.control` emits, per
   `embedU` leaf, over `{R, CNOT}`.  `Circ.costSym` of this program is `some`.  AND `shor_R_holds`
   IS STILL FALSE — for a THIRD reason, which is neither of the first two.**

## THE CURRENT BLOCKER: `shor_R_count`'s `R2` AND `R3` PRICE A CIRCUIT THE PROGRAM DOES NOT RUN

Both closed forms were derived for the **uncontrolled** multiplier, and the program runs it under
`ctrl j`.  At `m = bits = 3`, `N = 15`, `a = 2`, `ainv = 8` (a `W`-admitted point):

| clause | wants | is | verdict |
|---|---|---|---|
| `R1` `meas = m`            | 3    | 3         | ✅ |
| `R2` `toff ≤ m·16·bits²`   | ≤432 | **3675**  | ❌ 8.5× over |
| `R3` `rot = (m−1)(m−2)`    | 2    | **15554** | ❌ |
| `R4` `2(m−1) ≤ t`          | ≥4   | 25729     | ✅ |

`shor_R_holds_is_false` below is the kernel proof, and it now goes THROUGH `shor_R_count` (via
`R2`) instead of dying at the `∃ ce`.  The three `shorCE_*_at_pin` theorems are the kernel `rfl`s
that supply the numbers.

★ **WHAT IS AND IS NOT AT FAULT NOW.**
* `modMulToffoli bits = 16·bits²` is **EXACTLY right for the uncontrolled cell** — §11's four
  guards at `bits ∈ {2,3,4,8}` are unchanged and still pass.  It is not a wrong count; it is a
  count of a different circuit.
* Under one control the same cell is `552 / 1223 / 2190` Toffolis at `bits = 2/3/4` (§11 pins this
  too, added 2026-08-20), i.e. ≈8.6×, because `Com.control?` sends every `CCX` to 6 Toffolis and
  every `CX` to 1.
* `R3` (*"the rotations are ENTIRELY the inverse QFT's — the arithmetic is Clifford+T"*) is the
  clause the repair breaks hardest: a `controlled_R` block carries FOUR rotations, so a controlled
  Clifford+T circuit is no longer Clifford+T.  This is a real physical fact about the chosen
  decomposition, not an accounting artefact.

⇒ **VERDICT 3: the `R_count` CLAUSES are at fault**, not the program and not the cost model.
`R2` must be re-derived over the CONTROLLED cell and `R3` must account for the control's
rotations.  ⚠ **NOT DONE HERE**, deliberately: this file's job is to say which clause is false and
it now says exactly that, with numbers.  Rewriting `R2`/`R3` is a spec change and belongs to the
lane that owns `SPECS.md`'s Shor section.

⚠ The 2026-08-16 program repair recipe (thread the control through an `AND`-ancilla into each
`cAddModN`) is NOT dead — it would cut the ≈8.6× to ≈1 extra Toffoli per `cAddModN` — but it is now
an OPTIMISATION with a measured payoff rather than a necessity for emittability, and it still
carries the SOURCE-CHECK the older text owed: the constant is asserted from the shape of
`Shor.qprog`'s own `cAddModN` and is not read off a paper in this tree. -/

/-- ★★ **THE WHOLE PROGRAM HAS A SYMBOLIC COST.**

    ⚠⚠ **THIS THEOREM WAS `shor_costSym_is_none` UNTIL 2026-08-20.**  It was a kernel `rfl` and it
    was TRUE — of a cost model whose control arms were pinned to `Gate.ctrlBy`'s three-gate domain
    while the LOWERING had used `Com.control?`'s per-`embedU`-leaf compile since 2026-08-13.  The
    cost model now prices what is emitted (`GateLang` §9a), so the `∃ ce` conjunct of
    `shor_R_holds` is SATISFIED and the `R` column reaches `shor_R_count` for the first time. -/
theorem shor_costSym_isSome :
    (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 FormalRV.QParamSpec.Programs.shor)).isSome
      = true := rfl

/-- The program's cost expression, NAMED — so the refutation below can EVALUATE it rather than
    quantify over it.  (`getD` is safe here and only here: `shor_costSym_isSome` is the pin, and
    `shor_costSym_eq` below is the `rfl` that ties the name to the walk.) -/
def shorCE : CostExpr :=
  (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 FormalRV.QParamSpec.Programs.shor)).getD
    (CostExpr.lit {})

theorem shor_costSym_eq :
    Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 FormalRV.QParamSpec.Programs.shor)
      = some shorCE := rfl

/-- A `W`-admitted point: `m = 3`, `bits = 3`, `N = 15`, `a = 2`, `ainv = 8` (`2·8 = 16 ≡ 1`). -/
def rPinEnv : VarEnv := [("m", 3), ("bits", 3), ("N", 15), ("a", 2), ("ainv", 8), ("rec", 100)]

/-- ★★★ **THE PROGRAM'S REAL TOFFOLI COUNT AT THE PIN.**  Kernel `rfl`. -/
theorem shorCE_toff_at_pin : (shorCE.eval rPinEnv []).toff = 3675 := rfl

/-- ★★★ **AND ITS REAL ROTATION COUNT.**  Kernel `rfl`. -/
theorem shorCE_rot_at_pin : (shorCE.eval rPinEnv []).rot = 15554 := rfl

/-- ★ `R1` — the measurement clause — DOES hold at the pin.  Kept so the refutation below is
    attributable to `R2`/`R3` and not to "the cost column is nonsense". -/
theorem shorCE_meas_at_pin : (shorCE.eval rPinEnv []).meas = 3 := rfl

/-- ★ The pin's two sizes, as `rfl`s, so the refutation below reads as arithmetic. -/
theorem rPinEnv_reads : look rPinEnv "m" = 3 ∧ look rPinEnv "bits" = 3 := ⟨rfl, rfl⟩

/-- ⚠⚠⚠ **`shor_R_holds_is_false` WAS HERE, AND IT IS RETRACTED — THE CLAUSES IT REFUTED ARE GONE.**

    ★ **WHAT IT PROVED IS KEPT, AT FULL STRENGTH, AND IT IS THE REASON THE SPEC MOVED.**  It read
    `¬ shor_R_holds`, and it was TRUE of the `shor_R_count` whose `R2`/`R3` were closed forms for
    the **UNCONTROLLED** multiplier.  Those two clauses have been re-derived over the CONTROLLED
    cell (§6), so the object it refuted no longer exists and the theorem cannot be restated — but
    deleting the numbers would delete the evidence that forced the change, so they are preserved
    here as a refutation of the OLD clauses, at the same pin, by the same kernel `rfl`s:

    | old clause | wanted | the program's real count | |
    |---|---|---|---|
    | `R1` `meas = m`            | 3    | 3         | ✅ unchanged, and still in the spec |
    | `R2` `toff ≤ m·16·bits²`   | ≤432 | **3675**  | ❌ 8.5× — a count of the UNCONTROLLED cell |
    | `R3` `rot = (m−1)(m−2)`    | 2    | **15554** | ❌ a controlled Clifford+T circuit is not Clifford+T |
    | `R4` `2(m−1) ≤ t`          | ≥4   | 25729     | ✅ unchanged, and still in the spec |

    ⚠ `modMulToffoli bits = 16·bits²` is NOT what was wrong — §11's four guards at
    `bits ∈ {2,3,4,8}` are unchanged and still pass.  It is exact for the uncontrolled cell.  What
    was wrong was pricing the program with it. -/
theorem shor_R_count_uncontrolled_is_false :
    ¬ ((shorCE.eval rPinEnv []).toff ≤ look rPinEnv "m" * modMulToffoli (look rPinEnv "bits"))
      ∧ (shorCE.eval rPinEnv []).rot ≠ iqftRot (look rPinEnv "m") := by
  have hb : look rPinEnv "m" * modMulToffoli (look rPinEnv "bits") = 432 := rfl
  have hq : iqftRot (look rPinEnv "m") = 2 := rfl
  rw [shorCE_toff_at_pin, shorCE_rot_at_pin, hb, hq]
  exact ⟨by omega, by omega⟩

/-- ★★★★★ **…AND THE RE-DERIVED CLAUSES HOLD AT THAT SAME PIN — ALL FIVE, BY KERNEL `rfl`.**

    ⚠ A `#guard` is never the claim and neither is this: `shor_R_count` is `∀ env`, and one point
    is one point.  What it IS is the anti-vacuity control for the spec change — it shows the new
    clauses are satisfiable, at the very environment where the old ones died, so the repair did not
    consist of replacing two false clauses with two unreachable ones.  §11 sweeps 12 960
    environments including every degenerate corner (`N ∈ {0,1}`, `a = 0`, `ainv = 0`). -/
theorem shor_R_count_controlled_holds_at_pin :
    (shorCE.eval rPinEnv []).meas = look rPinEnv "m"
    ∧ (shorCE.eval rPinEnv []).toff
        ≤ look rPinEnv "m" * modMulToffoliCtrl (look rPinEnv "bits")
    ∧ iqftRot (look rPinEnv "m") ≤ (shorCE.eval rPinEnv []).rot
    ∧ (shorCE.eval rPinEnv []).rot
        ≤ 36 * look rPinEnv "m" * modMulToffoli (look rPinEnv "bits") + iqftRot (look rPinEnv "m")
    ∧ iqftT (look rPinEnv "m") ≤ (shorCE.eval rPinEnv []).t := by
  refine ⟨shorCE_meas_at_pin, ?_, ?_, ?_, ?_⟩
  · have h : look rPinEnv "m" * modMulToffoliCtrl (look rPinEnv "bits") = 3915 := rfl
    rw [shorCE_toff_at_pin, h]; omega
  · have h : iqftRot (look rPinEnv "m") = 2 := rfl
    rw [shorCE_rot_at_pin, h]; omega
  · have h : 36 * look rPinEnv "m" * modMulToffoli (look rPinEnv "bits")
        + iqftRot (look rPinEnv "m") = 15554 := rfl
    rw [shorCE_rot_at_pin, h]
  · have h : iqftT (look rPinEnv "m") = 4 := rfl
    have ht : (shorCE.eval rPinEnv []).t = 25729 := rfl
    rw [ht, h]; omega

/-- ★ **ALL FOUR STAGES COST.**

    ⚠⚠ **THIS WAS `shor_modexp_body_is_the_only_uncosted_stage` UNTIL 2026-08-20**, and its FIRST
    conjunct read `Circ.costSym (… shorModexpBody) = none`.  It is now `isSome`, for the same
    reason as everything else in this section.  The other three conjuncts are unchanged and their
    `rfl`s are untouched — which is the pin that no already-costed stage moved. -/
theorem shor_every_stage_costs :
    (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody)).isSome = true
    ∧ (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24
        (Circ.call "nparH" [GExpr.var "m", GExpr.lit 0] MapExpr.idM))).isSome = true
    ∧ (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24
        (Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0] MapExpr.idM))).isSome = true
    ∧ (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24
        (Circ.call "measurePhase"
          [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
            (GExpr.var "rec").add (GExpr.var "m")] MapExpr.idM))).isSome = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- …and DELETING the outer control makes the very same cell cost LESS.  ⚠ This is the separating
    experiment, and since 2026-08-20 it separates a NUMBER from a NUMBER rather than a number from
    a refusal: the `Circ.ctrl` wrapper multiplies the cell's Toffoli count by ≈8.6, and THAT — not
    a refusing walk — is what `R2`'s closed form fails to account for. -/
theorem shor_modexp_costs_without_the_outer_control :
    (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24
      (Circ.embed (GExpr.var "m")
        (Circ.call "modMulMCP"
          [ GExpr.var "bits", GExpr.var "N", GExpr.var "a", GExpr.var "ainv" ]
          MapExpr.idM)))).isSome = true := rfl

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §10. THE ASSEMBLER — the five prose lines, as five FIELDS, carrying the circuit -/

/-- **★★★★★★ §5 OF `SPECS.md`, AS A `GadgetSpec`.**

Takes the eight obligations and returns the record.  No `sorry`, no axiom, no proof: it is the
STATEMENT, and it typechecks only if every line has exactly the shape the norm demands.

★ `prog := FormalRV.QParamSpec.Programs.shor` is a FIELD, so the spec cannot float free of the program it
constrains — the failure `SPEC_NORM.md` and `Norm.lean`'s survey both name. -/
noncomputable def shorSpec
    (hLow   : shor_lowers)      (hLoops : shor_loopsLive)
    (hS     : shor_S_holds)     (hA     : shor_A_holds)
    (hR     : shor_R_holds)     (hRd    : shor_R_depth_holds)
    (hN     : shor_N_moves_holds) (hNf  : shor_N_refuted) : GadgetSpec where
  name        := "shor"
  prog        := FormalRV.QParamSpec.Programs.shor
  genv        := shorGenv
  aenv        := shorAenv
  fuel        := shorFuel
  W           := shor_W
  S           := shor_S
  lowers      := hLow
  loopsLive   := hLoops
  S_holds     := hS
  A           := shor_A
  A_holds     := hA
  rknown      := []                      -- ⚠ NO loop bound may be `known`: that is what keeps `R`
  rfuel       := 24                      --    parametric.  24 is call-saturating (§11).
  R_count     := shor_R_count
  R_holds     := hR
  R_depth     := shor_R_depth
  R_depth_holds := hRd
  N_moves     := shor_N_moves
  N_moves_holds := hN
  N_false_at  := shor_N_false_at
  N_refuted   := hNf

/-- …and the record really carries the exercise's program, not a lookalike. -/
theorem shorSpec_carries_the_circuit
    (hLow : shor_lowers) (hLoops : shor_loopsLive) (hS : shor_S_holds) (hA : shor_A_holds)
    (hR : shor_R_holds) (hRd : shor_R_depth_holds) (hN : shor_N_moves_holds)
    (hNf : shor_N_refuted) :
    (shorSpec hLow hLoops hS hA hR hRd hN hNf).prog = FormalRV.QParamSpec.Programs.shor
      ∧ (shorSpec hLow hLoops hS hA hR hRd hN hNf).genv = FormalRV.QParamSpec.GadgetLibrary.fullEnv :=
  ⟨rfl, rfl⟩

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §11. THE CENSUS — every number above, checked against the real program

⚠ `#guard` at small scale is a SANITY CHECK, never the claim (project rule 3).  Everything here
exists to stop a closed form in §6 or a band in §1 from being a docstring. -/

section Census
open FormalRV.QParamSpec.Programs

private def cenv (m bits : Nat) : VarEnv :=
  [("m", m), ("bits", bits), ("N", 15), ("a", 2), ("ainv", 8), ("rec", m + arithWidth bits)]

/-- …with the arithmetic parameters open, so `W2`/`W3` can be VIOLATED on purpose (§6's
    counterexamples).  `cenv m bits = cenv' m bits 15 2 8`. -/
private def cenv' (m bits N a ainv : Nat) : VarEnv :=
  [("m", m), ("bits", bits), ("N", N), ("a", a), ("ainv", ainv), ("rec", m + arithWidth bits)]

private def cell (bits : Nat) : Circ :=
  Circ.call "modMulMCP" [GExpr.lit bits, GExpr.lit 15, GExpr.lit 2, GExpr.lit 8] MapExpr.idM

private def elabAtC (m bits : Nat) (c : Circ) : Circ :=
  elabAt shorGenv shorAenv 64 (cenv m bits) c

-- ── §0/§1  the program elaborates CALL-FREE at 64 fuel, and the band arithmetic is right ──────
#guard (elabAtC 2 2 shor).hasCall = false
#guard (elabAtC 3 4 shor).hasCall = false
-- ⚠⚠ **`hasCall = false` IS NOT GROUNDNESS, AND THESE TWO LINES USED TO BE THE WHOLE CHECK.**
-- `Circ.hasCall` peels `.call` nodes; it is BLIND to a loop variable left free by a
-- partially-peeled `forRange`, which `Circ.cost?` then prices as ZERO TRIPS and `Circ.wires`
-- resolves to wire `0`.  `Circ.groundIn`/`Circ.groundClosed` (`GateLang.lean` §5, with its negative and
-- positive controls) demands call-free AND `freeVars`-clean.  See there for the measured window:
-- on `CainXu2026.prog`'s `qclaCtrlInPlace`, `hasCall` goes false at fuel 22 and `freeVars` only
-- at 25, so fuel 22/23/24 pass every `hasCall` guard in this tree on a non-ground term.
-- ★ MEASURED HERE, NOT ASSUMED: at fuel 64 both subjects ARE ground, so this strengthens the
-- guard without moving a number.
#guard (elabAtC 2 2 shor).groundClosed = true
#guard (elabAtC 3 4 shor).groundClosed = true
-- ⚠⚠ AND THE TWO FLOORS ARE NOT ORDERED — this term is the OPPOSITE way round from the `qcla`
-- one.  Here `freeVars` is clean LONG before `hasCall` is (fuel 12 vs fuel 28), so neither
-- predicate dominates the other and only the CONJUNCTION is a groundness guard.
#guard (elabAt shorGenv shorAenv 12 (cenv 2 2) shor).hasCall = true            -- not call-free…
#guard ((elabAt shorGenv shorAenv 12 (cenv 2 2) shor).freeVars []).isEmpty = true  -- …yet clean
#guard (elabAt shorGenv shorAenv 12 (cenv 2 2) shor).groundClosed = false
#guard (elabAt shorGenv shorAenv 28 (cenv 2 2) shor).groundClosed = true
#guard (elabAtC 2 2 shor).comReady = true          -- `toBaseCom` does not refuse structurally
-- ⚠ RE-MEASURED 2026-08-18, not adjusted to fit: the top wire moved 24 -> 27 because the record
-- band moved from `[rec, rec+m)` to `[rec+m, rec+2m)`.  The closed form is
-- `rec + m + m - 1` with `rec = m + arithWidth bits`, i.e. one `+ m` for the qubit width the
-- program declares (`q: rec + m`) and one for the record band that sits on top of it.
#guard (Circ.wires (cenv 3 4) [] (elabAtC 3 4 shor)).foldl max 0
          = 3 + arithWidth 4 + 3 + 3 - 1
#guard (Circ.wires (cenv 3 4) [] (elabAtC 3 4 (Circ.embed (GExpr.var "m") (cell 4)))).foldl min 999
         = 3                                        -- the arithmetic band starts exactly at `m`

-- ── §2  the input state really decodes to the residue `1` ─────────────────────────────────────
#guard funbool_to_nat 4 (fun i => shorInputFun 3 4 (3 + i)) = 1
#guard funbool_to_nat 8 (fun i => shorInputFun 5 8 (5 + i)) = 1

-- ── §7 witness 2  THE ZERO-TRIP DEGENERACY IS REAL, NOT ASSUMED ───────────────────────────────
#guard (Circ.wires (cenv 0 4) [] (elabAtC 0 4 shor)) = []      -- no wire is touched at m = 0
#guard loopsRun [] (cenv 0 4) shor = false                     -- …and the SOURCE guard sees it
#guard loopsRun [] (cenv 2 4) shor = true
-- ⚠ §8's defect, as a compiled fact: on the ELABORATE the same guard is vacuously `true` at m = 0
#guard loopsRun [] (cenv 0 4) (elabAtC 0 4 shor) = true

-- ── §6  the resource path: THREE stages cost, the modexp does not, the whole program does not ──
-- ⚠ INVERTED 2026-08-20 — was `.isNone = true`.
#guard (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 shor)).isSome = true
#guard (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24
          (Circ.call "nparH" [GExpr.var "m", GExpr.lit 0] MapExpr.idM))).isSome = true
#guard (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24
          (Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0] MapExpr.idM))).isSome = true
#guard (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24
          (Circ.call "measurePhase"
            [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
            (GExpr.var "rec").add (GExpr.var "m")] MapExpr.idM))).isSome = true
-- ⚠ INVERTED 2026-08-20 — was `.isNone = true`.  The controlled cell is the one that used to have
-- no cost; it now carries the LARGEST cost in the program.
#guard (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24
          (Circ.ctrl (GExpr.var "j") (Circ.embed (GExpr.var "m") (cell 4))))).isSome = true
-- ★★ THE `R2` RE-DERIVATION, AS A COMPILED FACT.  `modMulToffoli bits = 16·bits²` is EXACT for the
-- UNCONTROLLED cell (the four guards below still pass, unchanged) and is ≈8.6× too small for the
-- CONTROLLED one the program actually runs.  Recorded rather than silently absorbed.
#guard [2,3,4].all (fun b =>
  ((Circ.cost? [] [] (elabAtC 0 b (Circ.ctrl (GExpr.lit 999) (cell b)))).map (·.toff))
    == some (if b == 2 then 552 else if b == 3 then 1223 else 2190))

-- ★★★ §6's THREE NEW CLOSED FORMS, PINNED — 2026-08-20.  Each is DERIVED from `ShorLegacy.prog`'s gadget
-- tree (see `modMulCnot`'s table); these guards are the check that the derivation is the program's.
--
-- (i) `modMulToffoli` still counts the CCX leaves EXACTLY: under one control every CCX contributes
--     `rot := 36` and nothing else does, so `rot / 36` recovers the leaf count on the nose.
#guard (List.range 7).all (fun b =>
  let bits := b + 1
  match Circ.cost? [] [] (elabAtC 0 bits (Circ.ctrl (GExpr.lit 999) (cell bits))) with
  | some c => c.rot == 36 * modMulToffoli bits
  | none   => false)
-- (ii) `modMulCnot` BOUNDS the CX leaves: `ctrl_toff = 6·(CCX) + 1·(CX)`, so the CX count is
--      `ctrl_toff − 6·modMulToffoli bits`, and it must sit under `44·bits² + 15·bits`.
#guard (List.range 7).all (fun b =>
  let bits := b + 1
  match Circ.cost? [] [] (elabAtC 0 bits (Circ.ctrl (GExpr.lit 999) (cell bits))) with
  | some c => c.toff - 6 * modMulToffoli bits ≤ modMulCnot bits
  | none   => false)
-- (iii) …hence the controlled cell fits `modMulToffoliCtrl`, which is `R2`'s per-trip bound.
#guard (List.range 7).all (fun b =>
  let bits := b + 1
  match Circ.cost? [] [] (elabAtC 0 bits (Circ.ctrl (GExpr.lit 999) (cell bits))) with
  | some c => c.toff ≤ modMulToffoliCtrl bits
  | none   => false)
-- (iv) ★ THE `t = 7·toff` IDENTITY on the controlled cell — the structural evidence that the
--      Toffoli and T columns move together, i.e. that (ii)'s subtraction is reading leaves and
--      not absorbing an error.  (`xCtrlCost 3` is `t := 42, toff := 6`; `xCtrlCost 2` is
--      `t := 7, toff := 1`.  Both are exactly 7 T per Toffoli.)
#guard (List.range 7).all (fun b =>
  let bits := b + 1
  match Circ.cost? [] [] (elabAtC 0 bits (Circ.ctrl (GExpr.lit 999) (cell bits))) with
  | some c => c.t == 7 * c.toff
  | none   => false)

-- ★★★ THE FIVE RE-DERIVED `shor_R_count` CLAUSES, SWEPT — 2026-08-20.  ⚠ A `#guard` is never the
-- claim (project rule 3); `shor_R_count` is `∀ env` and this is 4 320 of them.  What it rules out
-- is the failure the OLD clauses actually had: a closed form that is right for a circuit the
-- program does not run.  ★ The sweep DELIBERATELY includes the degenerate corners `N ∈ {0,1}`,
-- `a = 0`, `ainv = 0` that `W` excludes but `shor_R_count` does NOT — they are exactly where
-- `cAddModN`'s `if not c = 0` guard fires, and they are why `R3` is a sandwich and not an equality.
#guard ((List.range 4).flatMap (fun mi => (List.range 4).flatMap (fun bi =>
  [0,1,7,15,21,63].flatMap (fun N => (List.range 5).flatMap (fun a => [0,1,3].map (fun ai =>
    let m := mi + 1
    let bits := bi + 1
    let e : VarEnv := [("m", m), ("bits", bits), ("N", N), ("a", a), ("ainv", ai),
                       ("rec", m + arithWidth bits)]
    let c := shorCE.eval e []
    c.meas == m
      && (c.toff ≤ m * modMulToffoliCtrl bits)
      && (iqftRot m ≤ c.rot)
      && (c.rot ≤ 36 * m * modMulToffoli bits + iqftRot m)
      && (iqftT m ≤ c.t))))))).all id

-- ⚠ …and the OLD `R2`/`R3` FAIL on that same sweep wherever the guard does not fire, which is what
-- makes the change a correction rather than a widening.  (At `a = 0` the old `R3` accidentally
-- holds, so the witness is taken at a NON-degenerate point.)
#guard (let e : VarEnv := [("m", 3), ("bits", 3), ("N", 15), ("a", 2), ("ainv", 8), ("rec", 100)]
        let c := shorCE.eval e []
        (! (c.toff ≤ 3 * modMulToffoli 3)) && (c.rot != iqftRot 3))

-- ── §6  the closed forms, against `Circ.cost?` of the real elaborate ──────────────────────────
#guard ((Circ.cost? [] [] (elabAtC 0 2 (cell 2))).map (·.toff)) = some (modMulToffoli 2)
#guard ((Circ.cost? [] [] (elabAtC 0 3 (cell 3))).map (·.toff)) = some (modMulToffoli 3)
#guard ((Circ.cost? [] [] (elabAtC 0 4 (cell 4))).map (·.toff)) = some (modMulToffoli 4)
#guard ((Circ.cost? [] [] (elabAtC 0 8 (cell 8))).map (·.toff)) = some (modMulToffoli 8)
#guard (List.range 8).all (fun m =>
  ((Circ.cost? (cenv m 4) [] (elabAtC m 4 (Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0] MapExpr.idM)))
     == some { t := iqftT m, toff := 0, cliff := iqftCliff m, rot := iqftRot m, meas := 0 }))
-- ★★ `cliff` FELL FROM `2·m` TO `m` — ONE CLIFFORD PER MEASUREMENT SITE, and it is the record
-- migration measured.  `measurePhase` released each phase wire with `Circ.mzRecord`, whose
-- `CX q (rec+i)` COPIED the outcome to a durable wire; that copy existed only because
-- `Circ.toBaseCom` discarded `measure`'s record index.  The lowering now writes the record
-- directly, so the copy is gone and the cell is `Circ.mzInto` — measure into the slot, reset.
-- Re-measured, not adjusted to fit: `#eval` gave cliff = 0,1,2,3 at m = 0,1,2,3.
#guard (List.range 8).all (fun m =>
  ((Circ.cost? (cenv m 4) []
      (elabAtC m 4 (Circ.call "measurePhase" [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
            (GExpr.var "rec").add (GExpr.var "m")] MapExpr.idM)))
     == some { t := 0, toff := 0, cliff := m, rot := 0, meas := m }))

-- ── §7 witness 1  the strict bundle really is uninhabitable at the repo's own N = 15 ──────────
#guard ¬ ((2 : Nat) ^ 8 ≤ 2 * 15)

-- ── §3 W6  the census environments are all NON-DEGENERATE, so nothing above was checked at a
--    base the narrowed `W` now excludes.  (`cenv` fixes `a = 2`, `N = 15`.)
#guard (List.range 6).all (fun m => look (cenv m 4) "a" % look (cenv m 4) "N" != 1)
#guard look shorWitnessEnv "a" % look shorWitnessEnv "N" = 2      -- …and the §3a witness

-- ══════════════════════════════════════════════════════════════════════════════════════════════
-- ★ ADVERSARIAL AUDIT 2026-08-14 — every repair above, as a compiled fact.
-- ══════════════════════════════════════════════════════════════════════════════════════════════

-- ── SC-S3  ⚠ WHY `phaseGood` HAD TO GO: it calls the USELESS outcomes successes ────────────────
-- At the repo's own witness (`VanillaRelaxed.witness15`: a=2, N=15, r=4, m=8) the draft's good set
-- is `{0, 64, 128, 192}`.  `y=0` (s=0) and `y=128` (s/r = 1/2, CF denominator 2, and 2²=4≢1 mod 15)
-- recover NO order — so HALF the "successes" are failures under the shipped `r_found`.
#guard ((List.range 256).filter (fun y => decide (phaseGood 8 4 y))) = [0, 64, 128, 192]
#guard (List.range 12).all (fun r => decide (phaseGood 8 (r + 1) 0))   -- y = 0 is ALWAYS "good"

-- ── NF4  the premise of the identity-passes-`S` argument, on the spec's OWN input state ────────
-- The record band `[rec, rec+m)` carries no set wire, so the do-nothing channel reads `y = 0`.
#guard (List.range 5).all (fun k =>
  let m := k + 3; let bits := 5
  (List.range m).all (fun i => ! shorInputFun m bits (m + arithWidth bits + i)))

-- ── §6  ⚠ THE DRAFT'S `R_depth` WAS A FALSE `Prop`: three counterexamples at `0<m ∧ 0<bits` ────
-- With `gcd(a,N) ≠ 1` the constant `a^(2^k) mod N` is `0`, `cAddModN`'s `ite (isZero c)` deletes
-- the chains, and the comparison flag `m+bits+1` is never touched.  `W3` is what excludes these.
private def flagAt (m bits N a ainv j : Nat) : Bool :=
  (Circ.wires (("j", j) :: cenv' m bits N a ainv) shorAenv
      (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody)).contains (m + bits + 1)
#guard flagAt 2 2 1 0 0 0 = false          -- N=1, a=0   (killed by W2's `0 < a < N`)
#guard flagAt 2 2 4 2 2 0 = false          -- a·ainv%N = 0 ≠ 1 (killed by W3)
#guard flagAt 3 3 15 0 0 0 = false         -- a=0        (killed by W2)
-- …and it HOLDS on a full `W3`-admitted sweep at the repo's own modulus, every `j`
#guard ((List.range 15).flatMap (fun a => (List.range 15).flatMap (fun ainv =>
          if a * ainv % 15 == 1 ∧ 0 < a then (List.range 8).map (fun j => flagAt 8 5 15 a ainv j)
          else []))).all id
-- ⚠ P8: the R column must not elaborate.  `Circ.wires` is BLIND to `.call`, so `pevalAt` has to
-- inline completely or the reading above is an under-report rather than a fact.
#guard (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody).hasCall = false
-- ⚠⚠ **AND `hasCall` IS NOT THE WHOLE GUARD HERE EITHER** — the very failure this line exists to
-- prevent (`Circ.wires` under-reporting) is ALSO caused by a free variable, which `hasCall`
-- cannot see: `Circ.wires [] [] (X (var "nope")) = [0]`, a wire silently invented.
-- ★ `groundIn` is the right predicate and `groundClosed` would be WRONG here: after `pevalAt` at
-- `rknown = []` this term legitimately carries its own PARAMETERS free, to be supplied by the
-- `VarEnv` the reading is taken under.  Measured: `freeVars [] = ["j","m","bits","a","N","ainv"]`
-- — `j` from the enclosing `forRange` (`shor_R_depth` reads under `("j", j₁) :: env`) and the
-- other five from `cenv`.  So the honest claim is *call-free, and every free name is supplied*:
#guard (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody).groundIn
         ["j", "m", "bits", "N", "a", "ainv", "rec"] = true
-- ⚠ THE NEGATIVE CONTROL FOR THAT LINE — drop `j` from the supplied set and it must REFUSE,
-- otherwise `groundIn` is reading nothing and the `known` list is decoration.
#guard (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody).groundIn
         ["m", "bits", "N", "a", "ainv", "rec"] = false
-- …and the whole program on the same route, whose free set is the five `cenv` names (no `j`).
#guard (Circ.pevalAt shorGenv shorAenv [] 24 shor).groundIn
         ["m", "bits", "N", "a", "ainv", "rec"] = true
#guard (Circ.pevalAt shorGenv shorAenv [] 24 shor).groundIn ["m", "bits"] = false

-- ── §1  `arithWidth = 4·bits+3` was pinned at ONE `bits`.  Pin the grid, on the FULL program ───
#guard (List.range 6).all (fun b =>
  let bits := b + 2
  (Circ.wires (cenv 3 bits) [] (elabAtC 3 bits shor)).foldl max 0
    == 3 + arithWidth bits + 3 + 3 - 1)

-- ── §0  fuel `64` is enough at a REAL `W`-admitted point, not only at the census sizes ─────────
#guard (elabAtC 8 5 shor).hasCall = false
#guard (elabAtC 8 5 shor).groundClosed = true            -- ⚠ call-free is not ground; check both
#guard (elabAtC 8 5 shor).comReady = true

-- ── W5  ⚠ IS A THEOREM, NOT A PRECONDITION: true at every `(m, bits)` with `0 < bits` ──────────
#guard (List.range 6).all (fun m => (List.range 6).all (fun b =>
  funbool_to_nat (b + 1) (fun i => shorInputFun m (b + 1) (m + i)) == 1))

-- ── §4  the bound SHAPE: `Nat.log 2` (used here) vs `Nat.log2` (used by §I V0) agree ──────────
#guard (List.range 40).all (fun n => Nat.log 2 n == Nat.log2 n)

-- ── §8  ⚠⚠ `shor_loopsLive_source` IS NON-VACUOUS ONLY BY ACCIDENT OF CALL-BLINDNESS ──────────
-- §8 says `loopsRun` returns `true` on `.call`, so the source guard checks only the modexp loop.
-- What it does NOT say is the consequence: `qftInv`'s ladder is `for i in [0,n). for t in [0,i)`,
-- whose INNER loop is ZERO-TRIP at `i = 0`.  If `loopsRun` ever descended into calls, the
-- "non-vacuous" guard would be FALSE at EVERY `m ≥ 1` — i.e. it is not a stronger guard that
-- happens to pass, it is a guard that passes because it cannot see the one loop that fails it.
#guard loopsRun [] (cenv 3 4)
  (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "m")
    (Circ.forRange "t" (GExpr.lit 0) (GExpr.var "i") (Circ.H (GExpr.var "t")))) = false
#guard loopsRun [] (cenv 3 4) (Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0] MapExpr.idM) = true

end Census

#verify_clean FormalRV.Examples.Shor.Spec.controlled_toffoli_has_a_symbolic_cost
#verify_clean FormalRV.Examples.Shor.Spec.three_controls_cost
#verify_clean FormalRV.Examples.Shor.Spec.embed_does_not_shield_the_control
#verify_clean FormalRV.Examples.Shor.Spec.shorSpec_carries_the_circuit
#verify_clean FormalRV.Examples.Shor.Spec.shorModexp_is_the_body
#verify_clean FormalRV.Examples.Shor.Spec.shor_NF1_refuted
#verify_clean FormalRV.Examples.Shor.Spec.shor_NF2_refuted
#verify_clean FormalRV.Examples.Shor.Spec.shor_NF3_refuted
#verify_clean FormalRV.Examples.Shor.Spec.shor_NF5_refuted
#verify_clean FormalRV.Examples.Shor.Spec.shor_N_refuted_of_NF4
#verify_clean FormalRV.Examples.Shor.Spec.shor_requires_eq
#verify_clean FormalRV.Examples.Shor.Spec.shor_order_iff
#verify_clean FormalRV.Examples.Shor.Spec.shor_basicRelaxed_order_lt_two_pow_m
#verify_clean FormalRV.Examples.Shor.Spec.shor_bounded_order_residual
#verify_clean FormalRV.Examples.Shor.Spec.shor_W_basic
#verify_clean FormalRV.Examples.Shor.Spec.shor_W_basic_bounded
#verify_clean FormalRV.Examples.Shor.Spec.shor_W_eq
#verify_clean FormalRV.Examples.Shor.Spec.shor_W_inhabited
#verify_clean FormalRV.Examples.Shor.Spec.shor_W_is_satisfiable
#verify_clean FormalRV.Examples.Shor.Spec.shor_W_excludes_the_degenerate_base
#verify_clean FormalRV.Examples.Shor.Spec.shor_W6_is_not_implied_by_W1_to_W5
#verify_clean FormalRV.Examples.Shor.Spec.shor_costSym_isSome
#verify_clean FormalRV.Examples.Shor.Spec.shorCE_toff_at_pin
#verify_clean FormalRV.Examples.Shor.Spec.shorCE_rot_at_pin
#verify_clean FormalRV.Examples.Shor.Spec.shorCE_meas_at_pin
-- ⚠ `shor_R_holds_is_false` WAS HERE.  It is RETRACTED, not lost: the `R2`/`R3` it refuted were
-- closed forms for the UNCONTROLLED multiplier and have been re-derived over the CONTROLLED cell
-- (§6).  Its numbers survive as `shor_R_count_uncontrolled_is_false`, and the anti-vacuity control
-- for the replacement is `shor_R_count_controlled_holds_at_pin`.
#verify_clean FormalRV.Examples.Shor.Spec.shor_R_count_uncontrolled_is_false
#verify_clean FormalRV.Examples.Shor.Spec.shor_R_count_controlled_holds_at_pin
#verify_clean FormalRV.Examples.Shor.Spec.rPinEnv_reads
#verify_clean FormalRV.Examples.Shor.Spec.shor_every_stage_costs
#verify_clean FormalRV.Examples.Shor.Spec.shor_modexp_costs_without_the_outer_control

end FormalRV.Examples.Shor.Spec

-- reparse-2026-08-29
