# Hoare logic for the parsed source

[QParamSpec](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md)

A triple `{{ P }} C {{ Q }}` (`Triple P C Q`, [Hoare.lean](../Hoare.lean)) states that every input state
satisfying `P` is sent by the command's density semantics `c_eval C` to a state satisfying `Q`;
preparation, normalization, ancilla initialization and record ownership are predicates the contract
supplies.
This folder connects that judgment to the parsed `.prog` specifications: parsed assertions as
predicates, basis and coherent rows, frames, measurements, readouts and record-conditioned rows. The
paper audits' `Semantic` folders, the shared audit statements (`FormalRV/Audit/Semantic/Shared`) and
the pass chain's spec transport ([Descent/Passes](../../Descent/Passes/README.md)) consume these rules.

The sequence rule composes $`\{P\}C\{R\}`$ and $`\{R\}D\{Q\}`$. For a swap, the three CNOTs transform
$`(u,v)\to(u,u\oplus v)\to(v,u\oplus v)\to(v,u)`$; a coherent row also tracks off-diagonal basis
pairs. A proof about a measuring command keeps branch weights and phase corrections: equal classical
outputs are not enough for a coherent caller.

| Folder | Subject | Main modules |
|---|---|---|
| [Basis/](Basis/) | Basis rows and what they give a caller: a covering cell list pins the state, support from admitted basis rows, spectators as padded `X` products, deterministic measurement rows to a coherent caller's Born marginal, and a coherent row from a gate's classical action. | [BasisCover](Basis/BasisCover.lean), [BasisSupport](Basis/BasisSupport.lean), [BasisOutcome](Basis/BasisOutcome.lean), [BasisToCoherent](Basis/BasisToCoherent.lean) |
| [Coherent/](Coherent/) | Using a coherent source row: at one basis amplitude (support only), with spectator correlations kept, polarized to keep cross terms between amplitude tables, and instantiated for an arbitrary finite input family. | [CoherentCells](Coherent/CoherentCells.lean), [CoherentFrame](Coherent/CoherentFrame.lean), [CoherentPairs](Coherent/CoherentPairs.lean), [CoherentReindex](Coherent/CoherentReindex.lean) |
| [Frame/](Frame/) | Frame rules: a command that never touches a wire commutes with forgetting it (`forgetRest`), cell support survives such commands, unitary frames from matrix freshness, and prepared coherent rows through the reset frame. | [ResetFrame](Frame/ResetFrame.lean), [ResetFrameCells](Frame/ResetFrameCells.lean), [UnitaryFrame](Frame/UnitaryFrame.lean), [PreparedFrame](Frame/PreparedFrame.lean) |
| [Measure/](Measure/) | Measuring commands: coherent transfer through record writing and exponent measurement, its support contracts, reordering around records, coherent release with a distinct record, and a measuring gadget's basis rows fixing its record marginal on any clean input. | [ExpMeasure](Measure/ExpMeasure.lean), [MeasuredUncompute](Measure/MeasuredUncompute.lean), [MeasuredOrder](Measure/MeasuredOrder.lean), [MeasuringRow](Measure/MeasuringRow.lean) |
| [Readout/](Readout/) | Born consequences of physical program states, and the coherent record-only readout with its fixed-word contract. | [Outcomes](Readout/Outcomes.lean), [Readout](Readout/Readout.lean), [ReadoutContract](Readout/ReadoutContract.lean) |
| [Record/](Record/) | Record-conditioned rows: the branch assertion, record partitions with their reconstruction equation, callee rows consumed on every branch, frames past disjoint records, normalization, record-band placement, and ordered and packed record bands. | [RecordAssertion](Record/RecordAssertion.lean), [RecordPartition](Record/RecordPartition.lean), [RecordConsume](Record/RecordConsume.lean), [RecordFrame](Record/RecordFrame.lean) |

## Notation

The notation follows *Software Foundations* and is on after `open FormalRV.QParamSpec.Hoare`.

| Written | Meaning |
|---|---|
| `{{ P }} C {{ Q }}` | `Triple P C Q` |
| `P ->> Q` | `Entails P Q`: every state satisfying `P` satisfies `Q` |
| `{{ P }} C {{ Q }} within[d] ε` | `Triple P C (Near d ε Q)`: `C` ends within `ε`, in the distance `d`, of a state satisfying `Q` ([Within.lean](Within.lean)) |

A command is written with one form for each constructor of `Com`, in a triple directly and as a
term inside `com{ … }`:

| Written | Meaning |
|---|---|
| `skip` | `Com.cskip` |
| `C₁ ;; C₂` | `Com.useq C₁ C₂` |
| `H q`, `CNOT a b`, any unitary circuit | `Com.embedU` of it |
| `if measure q then C₁ else C₀ end` | `Com.meas q C₁ C₀`: measure wire `q`, run `C₁` on outcome 1 and `C₀` on outcome 0 |
| `for k < n do C end` | `C` for `k = 0, …, n - 1` in turn (a compound bound takes parentheses) |
| `com{ C }` | the command `C` as a term of type `BaseCom dim` |

Any Lean term that denotes a command can stand where a command is expected; a term that shows a
brace goes in parentheses. None of the words is reserved: `skip` and `measure` remain identifiers.

There is one rule for each form, and the rules read as in a textbook:

```lean
theorem Triple.skip (P : Predicate dim) : {{ P }} skip {{ P }}
theorem Triple.seq (h₁ : {{ P }} C₁ {{ Q }}) (h₂ : {{ Q }} C₂ {{ R }}) : {{ P }} C₁ ;; C₂ {{ R }}
theorem Triple.gate (u : BaseUCom dim) (Q : Predicate dim) :
    {{ fun ρ ↦ Q (uc_eval u * ρ * (uc_eval u)ᴴ) }} u {{ Q }}
theorem Triple.meas (q : Nat) (h₁ : {{ P₁ }} C₁ {{ Q₁ }}) (h₀ : {{ P₀ }} C₀ {{ Q₀ }})
    (hpre : ∀ ρ, P ρ → P₁ (proj q dim true * ρ * (proj q dim true)ᴴ) ∧
      P₀ (proj q dim false * ρ * (proj q dim false)ᴴ))
    (hpost : ∀ σ₁ σ₀, Q₁ σ₁ → Q₀ σ₀ → Q (σ₁ + σ₀)) :
    {{ P }} if measure q then C₁ else C₀ end {{ Q }}
theorem Triple.range (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (n : Nat)
    (hstep : ∀ k, k < n → {{ I k }} cell k {{ I (k + 1) }}) : {{ I 0 }} for k < n do cell k end {{ I n }}
theorem Triple.conseq (hpre : P' ->> P) (hpost : Q ->> Q') (h : {{ P }} C {{ Q }}) : {{ P' }} C {{ Q' }}
```

The gate rule is the assignment rule of Hoare logic read backward. The measurement rule runs each
branch on the projected state, not normalised, and asks the postcondition of the sum of the two
results.

[Tactics](Tactics.lean) has one tactic per rule (`hoare_seq M`, `hoare_gate`,
`hoare_meas P₁, Q₁, P₀, Q₀`, `hoare_loop I`, `hoare_pre P`, `hoare_post Q`, `hoare_conseq P, Q`,
`hoare_frame`, `hoare_state`, `hoare_skip`) and decorated programs: the proof of a sequence written
as the program, with an assertion before, between and after its commands.

```lean
example (h₁ : {{ P }} C₁ {{ M }}) (h₂ : {{ M }} C₂ {{ Q' }}) (hq : Q' ->> Q) :
    {{ P }} C₁ ;; C₂ {{ Q }} :=
  decorated
    {{ P }}
    C₁ by exact h₁
    {{ M }}
    C₂ by exact h₂
    {{ Q' }}
    ->> by exact hq
    {{ Q }}
```

A complete example is [Examples/MeasureReset/Proof.lean](../../Examples/MeasureReset/Proof.lean):
measuring a wire and flipping it on outcome 1 leaves it in `|0⟩` from every state.

```lean
theorem reset_lands_in_zero (hq : q < dim) :
    {{ fun _ ↦ True }} if measure q then X q else skip end {{ SuppAt dim q false }} := by
  hoare_meas SuppAt dim q true, SuppAt dim q false, SuppAt dim q false, SuppAt dim q false
  case one => exact flip_one hq
  case zero => hoare_skip
  case pre =>
    intro ρ _
    rw [BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
    exact ⟨suppAt_of_proj dim q true ρ, suppAt_of_proj dim q false ρ⟩
  case post => exact fun _ _ ↦ suppAt_add
```

An approximate triple carries an error budget ([Within](Within.lean)). `{{ P }} C {{ Q }} within[d] ε` is
the triple `{{ P }} C {{ Near d ε Q }}`, where `Near d ε Q` holds of the states within `ε` of `Q` in the
distance `d`; the rules above apply to it unchanged, and a sequence adds the budgets of its commands:

```lean
theorem Triple.seq_within (h₁ : {{ P }} C₁ {{ Q }} within[d] ε₁) (hc : Contracts d C₂)
    (h₂ : {{ Q }} C₂ {{ R }} within[d] ε₂) : {{ P }} C₁ ;; C₂ {{ R }} within[d] (ε₁ + ε₂)
theorem Triple.range_within (cell : Nat → BaseCom dim) (I : Nat → Predicate dim) (n : Nat) (ε : ℝ)
    (hc : ∀ k, k < n → Contracts d (cell k))
    (hstep : ∀ k, k < n → {{ I k }} cell k {{ I (k + 1) }} within[d] ε) :
    {{ I 0 }} for k < n do cell k end {{ I n }} within[d] (n * ε)
```

The tactics `hoare_within_seq M, ε₁, ε₂` and `hoare_within_loop I, ε` apply these two rules.

## Kets

For a circuit on a known number of wires, the proof can be written as a physicist writes it: the ket after
every gate. `Ensemble Ψ` ([Kets.lean](Kets.lean)) holds of the state `∑ |ψ⟩⟨ψ|` over a list `Ψ` of kets, one
for every sequence of measurement outcomes, and the squared norm of a ket is the probability of its
outcomes. The tactic `kets` ([KetTactic.lean](KetTactic.lean)) finds the kets after every command and proves
each step; the coefficients are integer combinations of 1, `e^(iπ/4)`, `i` and `e^(3iπ/4)`, times the symbols
of the start, over a power of `√2`.

```lean
theorem bell_pair :
    {{ Ensemble [kets 2 0 [(1, bits!"00")]] }}
      H 0 ;; CNOT 0 1
    {{ Ensemble [kets 2 1 [(1, bits!"00"), (1, bits!"11")]] }} := by
  kets
```

`ket_program` ([KetProgram.lean](KetProgram.lean)) reads an unrolled `.prog` program into such a command
([KetCommands.lean](KetCommands.lean)) and proves that it means the same as the language's own lowering. A
worked example is [Examples/Teleportation](../../Examples/Teleportation/README.md). `Derivation.read`
([Derivation.lean](Derivation.lean)) returns a finished proof as data, which the
[Python package](../../../python/README.md) prints as mathematics.

The notation is sugar: every form unfolds to `Triple`, `Entails` and the rules of
[Hoare.lean](../Hoare.lean).

Files here: [Tactics](Tactics.lean) (tactics and decorated programs), [Within](Within.lean) (approximate triples), [Parsed](Parsed.lean) (parsed assertions as predicates), [SourceRows](SourceRows.lean)
(source-owned row judgments), [Cells](Cells.lean) (basis writers as cell predicates),
[ActionOfCellStep](ActionOfCellStep.lean) (a basis row's cell step fixes the gate's classical action),
[KrausForm](KrausForm.lean) (Kraus form of `c_eval`, its dual, complete positivity),
[Physical](Physical.lean) (physical-state preservation), [Semantic](Semantic.lean) (probability
contracts on physical states), [PairSupport](PairSupport.lean) and [PairRange](PairRange.lean)
(basis-pair support and loop composition), [RangeBasisContract](RangeBasisContract.lean) (interval
basis rows), [MarginalComposition](MarginalComposition.lean) (composition keeping discarded records),
[MixAction](MixAction.lean) (measuring commands that relabel basis pairs and mix their records),
[FiniteFamilyWriter](FiniteFamilyWriter.lean) (finite coherent writer envelopes),
[PlacedRow](PlacedRow.lean) (rows bound to a placement), [DefinitionTransport](DefinitionTransport.lean)
(contracts across agreeing definitions), [GateAvoids](GateAvoids.lean) (a gate's footprint in the frame
rule), [GroundArrays](GroundArrays.lean) and [LoweringEnv](LoweringEnv.lean) (ground lowering reads no
tables or variables), [PreparedComposition](PreparedComposition.lean) (frame, cell-loop and
measurement-ledger helpers).

Check: `lake build FormalRV.Targets.All` (`lake build FormalRV.Targets.AuditShared` builds all but three modules here).
