# Gidney2025 · what the program is proved to do

[Paper audit](../README.md) · [Resource results](../Resource/README.md) · [Compiler connection](Compilation/README.md)

The proof follows the **parsed program’s own assertions**, from arithmetic gadgets through the prime loop to readout. The installed source composition establishes the top state row; the success theorem additionally assumes the paper’s masked-period-finding Assumption 2. The compiled `.qppm` has separate synthesis and located-noise error terms.

The [September 30 closure record](../../../../docs/maintenance/GIDNEY2025_CLOSURE_2026-09-30.md) documents the installed proof chain and its later build checks. Earlier “19/52”, “39/52” and “final outcome open” notes in historical reports describe earlier sources, not today’s completion status. Conversely, a source proof does not close the provisional cold physical compiler’s proof gaps.

## The proof pattern

A caller uses each callee’s assertion as an interface:

```math
\frac{\{P\}\ C_1\ \{R\}\qquad\{R\}\ C_2\ \{Q\}}
     {\{P\}\ C_1;C_2\ \{Q\}}.
```

For loops, the proof derives the next invariant from the current one:

```math
\{I(i)\}\ C(i)\ \{I(i+1)\}
\quad\Longrightarrow\quad
\{I(0)\}\ C(0);\cdots;C(P-1)\ \{I(P)\}.
```

Here assertions include coherent amplitudes, clean work registers and measurement records, not only basis-state values. The frame condition preserves the caller’s other registers. Readout branches carry their signs until the corresponding phase correction cancels them.

**Example: lookup and erase.** Starting from a superposition of addresses, lookup produces `Σ aₓ |x,f(x)⟩`. X-readout of the temporary word contributes `(-1)^(r·f(x))` in branch `r`; the record-controlled vent supplies the same sign, restoring `Σ aₓ |x⟩`. This is why the [lookup](Lookup/README.md), [graph readout](Readout/Graph/README.md), and [cleanup](Cleanup/README.md) proofs must agree on the same table, record and register placement.

## What the success bound means

The ideal useful-outcome mass $`p_{\rm ideal}`$ is at least `1/6`. The success theorem names two hypotheses besides the source requirements ([TopAssumption2](Composition/TopAssumption2.lean)):

- `Assumption2 u`, **the paper’s Assumption 2**, stated on the instance’s ideal masked state read by the exact Fourier transform: a mask covering the share $`S = 2^{\rm maskBits}/(N \gg t)`$ of the output space costs at most the factor $`1-S`$,

```math
(1-S)\,p_{\rm ideal}\le p_{\rm masked\ ideal}.
```

  No program object appears in it. The paper supports it numerically and does not prove it; neither does this audit.
- `SuccessMargin u`, a numeric inequality on the instance’s parameters, proved at the RSA-2048 point.

The readout gap is not a hypothesis. Reading the ideal masked state with the program’s banded readout instead of the exact transform loses at most $`\eta = 2\pi(m_x+m_y)/2^{\rm gradBits}`$ in the root of the mass: this is theorem T7 of the [repair design](../../../../docs/design/GIDNEY2025_S2_REPAIR.md), proved from the source requirements ([TopReadoutGap](Composition/TopReadoutGap.lean), `readoutGap_of_top`). The definition of the ideal masked mass is checked against the Ekerå–Håstad probability: with no mask and no truncation it is $`p_{\rm ideal}`$ (theorem T8, [TopAssumption2Faithful](Composition/TopAssumption2Faithful.lean)).

With the proved distance of the program’s masked state from the ideal one (T1–T6, $`2\delta/W`$ in squared norm),

```math
\sqrt{p_{\rm program}}\ \ge\ \sqrt{(1-S)/6}-\eta-\sqrt{2\delta/W},
```

and at the RSA-2048 point ($`S=2^{28}/4753864465`$, $`\eta\le3\cdot10^{-6}`$, $`\sqrt{2\delta/W}\le0.0355`$) this gives $`p_{\rm program}\ge 13/100\ge 1/8`$ (`PaperPointEndToEnd.paper_point_success_mass`).

This is a bound on the stated good-record event: the Ekerå–Håstad good-pair test at the two record words as recorded, which are the two measured frequencies, with the first nonzero. (Until 2026-10-11 the program's `outcomes` column applied `wordRev` to the two words, so the event tested the pair at their bit reversals; finding S14 of the [soundness audit](../../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md), repaired in the program text.) It is conditional on the three hypotheses and the source requirements, not a proof of Assumption 2 or an unconditional experimental factoring-success claim. [TopRow4](Composition/TopRow4.lean) supplies the top row and outcome connection; [TopNonvacuous](Composition/TopNonvacuous.lean) shows that the row's other hypotheses and the parsed `requires` can be satisfied. The [paper-point validation](Validation/README.md) separately connects certified RSA-2048 data to those requirements.

**What changed with the repair of finding S2** ([soundness audit 2026-10-10](../../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md), S2; [repair design](../../../../docs/design/GIDNEY2025_S2_REPAIR.md)). Until 2026-10-11 the success theorem assumed a bound on the program’s own outcome mass, which also absorbed the approximation error the paper derives, the approximate frequency readout and the correctness of the residue arithmetic; the audit found that the program before the repair could not satisfy it (its `requires` forbade the accumulator wraparound modulo $`N \gg t`$ that the paper relies on, its loop-1 tables held per-bit logarithms, and its instance had $`h = g^{+d}`$). The repair makes the program and the instance the paper’s: the accumulator is a word modulo `trunc = Mtrunc(modN, shT)`, loop 1 reads one logarithm of each window product (`DLW`), `baseH` is $`g^{-d}`$, the residue-system modulus $`L`$ meets `modN^W1 ≤ L` and `2^f·|L bmod modN| < modN`, and the primes are a residue system (the 65th conjunct; finding S12). These are `requires` conjuncts, proved at the RSA-2048 instance in the [paper-point validation](Validation/README.md). From them theorems T1–T6 derive the program’s mass from the ideal masked state’s, and T9 states the success bound under the paper’s own assumption. What is not proved: the paper’s Assumption 2 (an assumption), and the readout gap T7 (a statement to be proved; until it is, the `1/8` theorem is conditional on it).

## Follow the algorithm

| Stage | Read first | What is retained |
|---|---|---|
| Arithmetic | [Adders](Arithmetic/Adders/README.md), [modular operations](Arithmetic/Modular/README.md) | Values, carry cleanup and coherent phases |
| Lookup | [Lookup](Lookup/README.md), [power products](Arithmetic/PhaseProducts/README.md) | Address amplitudes and table agreement |
| Loop 1 | [Coherent lookup-addition](Loops/Loop1/Coherent/README.md) | Discrete-log window invariant and canceled readout phase |
| Loops 2–3 | [Compression](Loops/Loop2/Composition/README.md), [residue computation](Loops/Loop3/Coherent/README.md) | Modular values and recorded forward phases |
| Loop 4 | [Accumulator update](Loops/Loop4/Composition/README.md) | Residue-selected contribution |
| Uncompute | [Unloop 3](Loops/Unloop3/Coherent/README.md), [Unloop 2](Loops/Unloop2/Composition/README.md) | Clean work registers, canceled forward phases |
| Prime loop | [Coherent prime composition](Primes/Coherent/README.md) | Contributions from the actual indexed tables |
| Final readout | [Preparation](Preparation/README.md), [Fourier](Readout/Fourier/README.md), [outcomes](Readout/Outcomes/README.md) | A distribution on classical records |
| Whole program | [Composition](Composition/README.md), [compilation](Compilation/README.md) | Top row, success event and error transport |

[Bindings](Bindings/README.md) and [contracts](Contracts/README.md) identify source objects and call requirements. Each subject guide links its proof modules. “A2” under `Loops/Loop3/A2` names a repair candidate; it does not mean the paper’s Assumption 2.

## Recheck

From the repository root:

```sh
lake build FormalRV.Targets.Gidney2025
```

This explicit target includes the paper-point certificate and compiler-specification modules; the default build is the core only. Source/program files are parsed during elaboration: after changing a program, use the repository’s [source-aware build helper](../../../../scripts/build/build_hoare.py) so cached proofs do not hide the edit, selecting `--target FormalRV.Targets.Gidney2025` and `--source-directory FormalRV/Audit/Gidney2025`. Run it without another build writing the same cache.

<details>
<summary>Historical investigations and repair evidence</summary>

- [Contract-chain progress log](Reports/CONTRACT_CHAIN_GAP_MAP.md) and [older history](Reports/CONTRACT_CHAIN_GAP_MAP_HISTORY_2026_09_09.md).
- [Earlier faithfulness map](Reports/GIDNEY25_FAITHFULNESS_GAP_MAP.md): different earlier circuit objects, superseded by the installed source composition.
- [Loop-1 investigation](Reports/LOOP1_PAPER_FAITHFUL_GAP.md): retains the unresolved reference cost-formula discrepancy.
- Earlier source repairs included the strict-comparison boundary and the missing third-loop ANF vent. Current [reverse-loop composition](Loops/Unloop3/Composition/README.md) and [repair candidate](Loops/Loop3/A2/Composition/README.md) distinguish installed source results from candidate evidence.
- [Earlier overview](Reports/PreviousOverview.md), [reorganization record](Reports/REORG_PLAN.md) and [early reused-register investigation](Reports/REUSED_MODEXP_AUTORESEARCH.md).

These documents preserve their dated findings, including failed attempts. Their progress counts and old path references are not present-day certification statements.

</details>
