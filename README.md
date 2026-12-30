<p align="center">
  <a href="https://formalrv.org"><img src="docs/readme-figures/logo.svg" width="84" alt="FormalRV"></a>
</p>

<h1 align="center">FormalRV</h1>

<p align="center">
  <b>AI-native, trustworthy, full-stack quantum resource estimation.</b><br>
  Published estimates are formulas. FormalRV compiles the whole program and checks it.
</p>

<p align="center">
  <a href="https://formalrv.org"><b>formalrv.org</b></a> ·
  <a href="https://formalrv.org/start/">15-minute tutorial</a> ·
  <a href="https://formalrv.org/explore/">Compiler explorer</a> ·
  <a href="https://formalrv.org/leaderboard/">Results</a> ·
  <a href="https://formalrv.org/videos/">Videos</a> ·
  <a href="https://formalrv.org/get-involved/">Get involved</a>
</p>

<p align="center">
  <a href="https://formalrv.org"><img src="https://img.shields.io/badge/website-formalrv.org-255ac0.svg" alt="Website: formalrv.org"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-4.37.1-blue.svg" alt="Lean 4.37.1"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT-green.svg" alt="License: MIT"></a>
</p>

How many physical qubits, and how much time, does breaking RSA-2048 take? Published answers summarize an
algorithm, its error correction and its machine in a few hand formulas. FormalRV turns such an estimate into
one explicit program and compiles it through four languages down to a timed schedule on an explicit machine.
**Lean** proves what each layer means and that each compilation step preserves it; an **independent
resource VM** replays the final schedule against the machine's capacities. Nine published proposals are
audited this way, and the checked bounds are longer than the published times by factors from about 5 to many
orders of magnitude.

- **One program, not a formula.** A whole RSA-2048 run is one program, compiled without unrolling: loops and
  named gadgets stay symbolic, and the qubits and the time are read off the compiled schedule.
- **Proved where it can be, checked where it cannot.** Over 1.2 million lines of Lean 4 with no `sorry`; what
  Lean does not prove is checked by certificates and by a separate VM, and every premise is named.
- **AI-native.** The code and the proofs are written with AI agents under human direction, and nothing is
  trusted because an agent wrote it: the Lean kernel and the VM decide what is accepted. You can
  [join in with your own agent](https://formalrv.org/get-involved/).

<table>
  <tr>
    <td width="50%" align="center">
      <a href="https://formalrv.org/#what"><img src="docs/readme-figures/film-q-day.jpg" alt="Film: How close are we to Q-Day? (1:50)"></a><br>
      <a href="https://formalrv.org/#what"><b>How close are we to Q-Day?</b></a>
    </td>
    <td width="50%" align="center">
      <a href="https://formalrv.org/#involved"><img src="docs/readme-figures/film-get-involved.jpg" alt="Film: How to get involved with your own AI agent (2:09)"></a><br>
      <a href="https://formalrv.org/#involved"><b>How to get involved with your own AI agent</b></a>
    </td>
  </tr>
</table>

The longer films (the languages and their Hoare logic, the compilers, modular exponentiation, scheduling and
the VM, noise) are on the [videos page](https://formalrv.org/videos/); the [course](https://formalrv.org/learn/)
and the [exercises](https://formalrv.org/exercises/) go through the same material step by step.

[Results](#results) · [Design](#design) · [One gadget through four layers](#one-gadget-through-four-layers) ·
[Hoare logic in Lean](#hoare-logic-in-lean) · [Python](#programs-in-python) · [Quick start](#quick-start) ·
[Repository map](#repository-map) · [Contributing](#contributing) · [Paper audits](FormalRV/Audit/README.md)

<p align="center">
  <img src="docs/readme-figures/pipeline.gif" width="880" alt="One gadget through FormalRV: its source and specification, the Hoare proof, logical measurements, lattice surgery, timed system calls, the VM's resource check, then the audited papers">
</p>

## Results

<p align="center"><img src="docs/readme-figures/results.svg" width="880" alt="Claimed time against FormalRV's verified bound for nine audited papers, on a logarithmic time axis"></p>

| Audited paper | Claimed | FormalRV bound | Where the gap comes from |
|---|---|---|---|
| [Gidney–Ekerå 2021](FormalRV/Audit/GidneyEkera2021/README.md) | 20 M qubits, 8 h | 17.7 M qubits, **6,591 yr** | A run takes 14.2 d against the paper model's 5.05 h; the [gap table](FormalRV/Audit/GidneyEkera2021/Resource/README.md) names the causes (lookup hallways, layout moves, unlookup, reaction time). At distance 27 a run that long has a proved success bound of only 1 in 1.7·10⁵. |
| [Gidney 2025](FormalRV/Audit/Gidney2025/README.md) | 897,864 qubits, 4.96 d | 1.05 M qubits, **185.7 d** | 6.75 d per run against 12.07 h: arithmetic shares the machine with the maintenance of yoked cold storage. At most 3.06 runs per useful sample; nine samples. |
| [Jacinto et al. 2026](FormalRV/Audit/Jacinto2026/README.md) | 32.0 M qubits, 20 d 9 h | 22.8 M qubits, **102.8 d** | 45.1 d per run on the single-machine reference, at most 2.28 runs. The network layer is not representable yet. |
| [Alice & Bob 2026](FormalRV/Audit/AliceBob/README.md) (LDPC-cat chip) | 22,593 qubits, 3.14 d | 23,619 qubits, **12.6 yr** | 11.57 d per run against 7.84 h: each access to a heavy logical operator of the `[[5045,1434,16]]` block passes through a covering chain and 16 rounds of the whole block. At most 44.06 runs per sample, nine samples. The repetition-code chip: 5.6 yr against 2.67 d. |
| [Pinnacle 2026](FormalRV/Audit/Pinnacle/README.md) | 86,031 qubits, 54.08 h per run | 83,596 qubits, **4.3 yr** | 1,347 d per run, 1.17 runs, per frequency sample. The compiled program keeps the Clifford work the estimator absorbs, and a compiled check round takes 5.0 µs against the 1 µs cycle. |
| [Zhou et al. 2025](FormalRV/Audit/Zhou2025/README.md) | 19.0 M qubits, 5.6 d per run | 19.0 M qubits, **95,457 yr** | 9,019 d per run: table fan-outs and AutoCCZ couplings are lattice surgery where the paper proposes GHZ-state protocols. At most 3,866 runs. The paper's stated additions alone need more CCZ states than it states for the whole program. |
| [Beverland et al. 2022](FormalRV/Audit/Beverland2022/README.md) | 8.72 M qubits, 17 h 43 min per run | 3.12 M qubits, **2.8·10⁷ yr** | 404 d per run with the Clifford operations the estimator removes kept; at most 2.5·10⁷ runs. |
| [Cain–Xu 2026](FormalRV/Audit/CainXu2026/README.md) (Oratomic) | ≈102,000 qubits, 97 d | 400,371 qubits, **1.5·10²⁵¹⁶⁰ yr** | 4,474 yr per run: logical qubits inside a shared high-rate block are addressed one at a time (our serial reconstruction), and a run that long has a success bound of 1 in 3.4·10²⁵¹⁵⁶. |
| [IonQ 2026](FormalRV/Audit/IonQ/README.md) (256-bit ECDLP) | 19,397 qubits, 25.7 d per run | — | No System schedule yet, so no bound. The logical program has 40.49 M Toffolis (paper: 40.42 M) and, under named premises, succeeds with probability at least 0.4066 (paper: 40.7 %). The paper's factory cycle is 17.0 operation cycles where its transport rule gives at least 19.1; above 18.42 its supply criterion needs five CCZ factories, not four. |

**Reading the table.** *Claimed* is the paper's own figure. *FormalRV bound* is a conditional upper bound on
the expected time to the paper's result: the VM-validated runtime of one run of our compiled program, times
the expected number of runs from the success probability proved in Lean, on a machine built by one standard
from the paper's own numbers. A slower compiled schedule is not a lower bound on what the authors could
build; each guide separates the paper's gaps from our implementation's choices and lists the premises.

**Why the gaps are large.** Three mechanisms recur across the audits:

- **Work the estimate does not price.** One arithmetic step expands into measurements, corrections, state
  preparation, cleanup and protection while waiting; the compiled programs keep all of it.
- **Parallelism needs capacity.** Logically independent operations share code blocks, decoders, factories and
  bandwidth; a schedule must supply them together or wait. Gidney–Ekerå's schedule peaks at 12,077 concurrent
  decoder jobs and 2.23 TB/s of classical data.
- **Longer runs fail more often, exponentially.** Added operations and waiting add fault locations; the proved
  success bound falls as $`e^{-\Lambda}`$ with the fault exposure $`\Lambda`$, so the expected run count grows
  as $`e^{\Lambda}`$.

**Closing the gaps.** The same checks guide repairs that keep a paper's program and change what it leaves free:

| Study | Change | Result |
|---|---|---|
| [GidneyEkera2021Fixed](FormalRV/Audit/GidneyEkera2021Fixed/README.md) | Distance 31, windows 3/3, eight runways, 31.5 M qubits | 4.876 d per run (VM), success ≥ 0.9423 (Lean): **≤ 5.17 d** |
| [Gidney2025Fixed](FormalRV/Audit/Gidney2025Fixed/README.md) | One run recovers the logarithm (`s = 1`), distances 27 and 13, 3.6 M qubits | 32.71 d per run, success ≥ 0.7796: **≤ 41.96 d** |
| [CainXuFixedSmallerCode](FormalRV/Audit/CainXuFixedSmallerCode/README.md), [CainXuFixedFixCode](FormalRV/Audit/CainXuFixedFixCode/README.md) | Parallel surgery windows on canonical lifted-product codes | Windows certified and lowered; no paper-level result yet |
| [IonQFixed](FormalRV/Audit/IonQFixed/README.md) | A parameter point where the binary GCD is exact on every input | Failure of the windows ≤ 1.08·10⁻⁴ with nothing assumed of the GCD |
| [Textbook](FormalRV/Audit/Textbook/README.md) | Textbook Shor on the Gidney–Ekerå machine | Prices what the paper's arithmetic optimizations buy |

Every audit, its evidence and its reproduction commands: [paper audits](FormalRV/Audit/README.md).

## Design

<p align="center"><img src="docs/readme-figures/design.svg" width="880" alt="The four languages, the OCaml compiler between them, Lean beneath them, the explicit machine and the independent resource VM"></p>

Each layer exposes one more decision of the estimate and has its own specification language, so a claim is
checked at the layer where it is made. Named gadgets and loops stay symbolic, so a whole RSA-2048 program
compiles and is checked without unrolling.

| Layer | Makes explicit | Language and its logic | Compiled by | Checked by |
|---|---|---|---|---|
| `.prog` | The algorithm and its contract: `requires`, `assumes`, `ensures`, `outcomes`, `resource` | [QParam](FormalRV/QParam/README.md), [QParamSpec](FormalRV/QParamSpec/README.md) | (authored) | Hoare proofs in Lean |
| `.qppm` | Pauli-product measurements, magic states, Pauli frames, approximation and located noise | [QParamPPM](FormalRV/QParamPPM/README.md), [QParamSpecPPM](FormalRV/QParamSpecPPM/README.md) | `prepare_qppm`, proved in [Descent](FormalRV/Descent/README.md) | Lean: verified passes, transported specifications |
| `.qec` | Codes, lattice surgery, syndrome extraction and decoding | [QParamQEC](FormalRV/QParamQEC/README.md), [QParamSpecQEC](FormalRV/QParamSpecQEC/README.md), [QEC](FormalRV/QEC/README.md) | `prepare_qec`, rules in [Compile](FormalRV/Compile/README.md) | Lean surgery theorems; OCaml certificates |
| `.sysprog` | Timed system calls on an explicit machine | [QParamSys](FormalRV/QParamSys/README.md), [QParamSpecSys](FormalRV/QParamSpecSys/README.md) | `qec_sys_staged` ([compiler](compiler/README.md)) | The [resource VM](ftq_vm/README.md) |

**Trust boundary.** Lean proves the meaning of each layer, the gadget specifications, the soundness of the
`.prog` → `.qppm` passes and of selected lowering rules, and each audit's success bound from named premises.
The compiler's output is checked by certificates and by the VM, which is written in OCaml, tested, and pinned
by hash in every stored verdict; it is not proved in Lean. The machine, factory contracts, physical error
rates and a paper's own premises are explicit inputs, listed in each audit guide.

**Check the theorems yourself.** [FormalRVChallenge](FormalRVChallenge/README.md) states 46 headline theorems
in short files that can be read on their own. `lake comparator --paranoid` compares each statement with what
the library proves, accepts no axiom beyond Lean's three standard ones, and has six kernels check the exported
proofs again.

## One gadget through four layers

The animation above follows the Primer's measure-and-reset gadget `mz`: measure a qubit, then apply `X` when
the outcome is 1. Each panel shows one layer's text in the paper's notation (structure and assertion words
blue, gates and system calls teal, registers purple), a circuit of it, and the theorem or check that covers
it; red marks what is not proved.

<p align="center"><img src="docs/readme-figures/layer-1-prog.svg" width="880" alt=".prog: the mz gadget, its specification, a measurement circuit and its Lean checks"></p>

<p align="center"><img src="docs/readme-figures/layer-2-qppm.svg" width="880" alt=".qppm: the compiled measurement program with its Pauli frame, its specification with a logical-error term, and its Lean checks"></p>

<p align="center"><img src="docs/readme-figures/layer-3-qec.svg" width="880" alt=".qec: the surface code, the lattice-surgery program and its checks"></p>

<p align="center"><img src="docs/readme-figures/layer-4-sysprog.svg" width="880" alt=".sysprog: the timed listing, its timeline drawn to scale and the VM verdict"></p>

**The syntax at a glance.** Each language's statements and assertions:

| Layer | Statements | Assertions |
|---|---|---|
| `.prog` | gates (`H`, `CX`, `CCX`, `Rz`, …), `measure q ↦ c[i]`, `when c[i]:`, `for`, `ctrl`, gadget calls, `uncompute` | `requires`, `assumes {{ ket }}`, `ensures {{ ket }}`, `outcomes Pr[…]`, `resource { toffoli, t, clifford, … }` |
| `.qppm` | `measure P -> c[i]`, `prepare`, `ppmrot(θ) P with … magic states`, `frame P`, `when` | the same clauses, with `within ‖Tr_anc(·)‖₁ ≤ E + 2L` and a `noise` header |
| `.qec` | `codes:` (`stab`, `logX`, `logZ`), `alloc`, `prepare`, `merge`, `mergeBatch`, `extract`, `decode`, `split`, `frame on` | `resource { merges, ppms, extracts, decodes, … }` |
| `.sysprog` | `@t ns` `request_ancilla`, `route`, `CNOT`, `measure`, `decode_syndrome`, `pauli_frame_update`, `request_magic`, `call`, `for … every`, `machine { … }` | `spec … resource { qubits, runtime, … }` per gadget and program |

The full specification grammar is [GRAMMAR.md](FormalRV/QParamSpec/QParam/GRAMMAR.md); the `.qec`
language is described in [QParamQEC](FormalRV/QParamQEC/README.md), the instructions of a `.sysprog` in the
[VM guide](ftq_vm/README.md#instruction-reference) and its machine in [MachineSpectable](MachineSpectable.md). To compile this example yourself and get the VM's
verdict (18 qubits, 36,875 ns), follow [MeasureReset](FormalRV/Examples/MeasureReset/README.md).

## Hoare logic in Lean

In Lean, a program and its triple are written as in a textbook Hoare logic: commands in concrete syntax
(`skip`, `C₁ ;; C₂`, `if measure q then C₁ else C₀ end`, `for k < n do C end`), `{{ P }} C {{ Q }}` for a
triple, one rule and one tactic per command form, and decorated programs. The measure-and-reset command of
the example above ends with its qubit in `|0⟩` from every state, and with an `X` after it in `|1⟩`:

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

theorem set_lands_in_one (hq : q < dim) :
    {{ fun _ ↦ True }} if measure q then X q else skip end ;; X q {{ SuppAt dim q true }} :=
  decorated
    {{ fun _ ↦ True }}
    if measure q then X q else skip end by exact reset_lands_in_zero hq
    {{ SuppAt dim q false }}
    X q by exact flip_zero hq
    {{ SuppAt dim q true }}
```

The file is [MeasureReset/Proof.lean](FormalRV/Examples/MeasureReset/Proof.lean). The rules, the tactics
(`hoare_skip`, `hoare_seq`, `hoare_gate`, `hoare_meas`, `hoare_loop`, `hoare_conseq`, `hoare_frame`) and the
triples that hold up to an error, `{{ P }} C {{ Q }} within[d] ε`, are described in
[QParamSpec/Hoare](FormalRV/QParamSpec/Hoare/README.md).

## Programs in Python

The [`formalrv` package](python/README.md) writes the same four languages in Python, one class for each and one
method for each statement. It compiles a program, returns the VM's verdict, draws every layer as
[formalrv.org](https://formalrv.org) does, and shows Lean theorems with the axioms they rest on. In a Jupyter
notebook the website's Explorer runs on your own programs: edit any layer, compile, and step through every pass
([tour](python/notebooks/tour.ipynb)). This is the measure-and-reset program with its specification:

```python
import formalrv as frv
from formalrv import c, dim, ket, pr, q

prog = frv.Prog()
prog.code(frv.surface(d=3))

@prog.program
def reset():
    prog.wires(q=1, c=1)
    prog.measure(0, into=c[0])
    with prog.when(c[0]):
        prog.x(0)

@prog.spec(reset)
def _():
    b = prog.forall(b=2)
    prog.requires(1 <= dim)
    prog.assumes(ket(b, q[0]))
    prog.ensures(ket(0, q[0]) & (c[0] == b))
    prog.outcomes(pr(c[0] == b) == 1)

prog.show()
```

Install it with `pip install formalrv`, or `pip install "formalrv[notebook]"` for the live Explorer in Jupyter.

## Quick start

Lean as pinned in [lean-toolchain](lean-toolchain); OCaml 5.3 with Dune 3, Zarith and Yojson for the
compiler and the VM; Python 3.10 or later for the repository scripts. From the repository root:

```sh
git lfs pull                       # the large audit listings
lake exe cache get                 # Mathlib build cache
lake build FormalRV.Examples.Primer.Proof FormalRV.Examples.Primer.Resource   # the example's Lean proofs
dune runtest --root ftq_vm/ocaml   # the resource VM's tests
```

Then [compile and check the example](FormalRV/Examples/MeasureReset/README.md#reproduce), or build one paper,
for example `lake build FormalRV.Targets.GidneyEkera2021`, and follow its guide. `lake build
FormalRV.Targets.All` is what CI builds; the default `lake build` covers the core only. The
[worked examples](FormalRV/Examples/README.md) explain what each result means.

## Repository map

| Path | What it holds |
|---|---|
| [`FormalRV/Core`](FormalRV/Core/README.md), [`QFT`](FormalRV/QFT/README.md), [`QPE`](FormalRV/QPE/README.md) | Gates with unitary and density semantics; the SQIR-ported QFT and phase estimation |
| [`FormalRV/Arithmetic`](FormalRV/Arithmetic/README.md), [`Shor`](FormalRV/Shor/README.md), [`Qualtran`](FormalRV/Qualtran/README.md) | Adders, multipliers and lookups with their proofs; Shor's algorithm and its success bounds |
| [`FormalRV/QParam`](FormalRV/QParam/README.md), [`QParamSpec`](FormalRV/QParamSpec/README.md) | `.prog`: syntax, elaboration, the specification language and its Hoare logic |
| [`FormalRV/Descent`](FormalRV/Descent/README.md) | `.prog` → `.qppm`: the compiler passes and their soundness |
| [`FormalRV/PPM`](FormalRV/PPM/README.md), [`PauliRotation`](FormalRV/PauliRotation/README.md), [`QParamPPM`](FormalRV/QParamPPM/README.md), [`QParamSpecPPM`](FormalRV/QParamSpecPPM/README.md) | `.qppm`: Pauli-product measurements, rotations, the language, its specifications and certificates |
| [`FormalRV/QEC`](FormalRV/QEC/README.md), [`QParamQEC`](FormalRV/QParamQEC/README.md), [`QParamSpecQEC`](FormalRV/QParamSpecQEC/README.md) | Codes, GF(2) algebra and lattice surgery; the `.qec` language and its resource line |
| [`FormalRV/Compile`](FormalRV/Compile/README.md) | `.qppm` → `.qec` and `.qec` → `.sysprog`: rule soundness and translation-validation certificates |
| [`FormalRV/System`](FormalRV/System/README.md), [`QParamSys`](FormalRV/QParamSys/README.md), [`QParamSpecSys`](FormalRV/QParamSpecSys/README.md) | `.sysprog`: the timed language, its reader, machine model and resource certificates |
| [`FormalRV/Resource`](FormalRV/Resource/README.md), [`Contract`](FormalRV/Contract/README.md), [`Framework`](FormalRV/Framework/README.md), [`Verifier`](FormalRV/Verifier/README.md) | Resource counters and stage runtimes, the obligation framework, paper claims, the `#verify_clean` gate |
| [`FormalRV/Audit`](FormalRV/Audit/README.md) | One folder per paper audit, and the rules, gadgets and inputs they share |
| [`FormalRV/Examples`](FormalRV/Examples/README.md) | Worked examples and regression fixtures |
| [`FormalRV/Targets`](FormalRV/Targets/README.md) | Build targets: one per paper, `Examples`, and `All` |
| [`compiler/`](compiler/README.md) | The OCaml compiler `.prog` → `.qppm` → `.qec` → `.sysprog`, its tests and tools |
| [`ftq_vm/`](ftq_vm/README.md) | The independent resource VM (OCaml) and machine points |
| [`python/`](python/README.md) | The `formalrv` package: programs, compilation, drawings and Lean checks from Python |
| [`scripts/`](scripts/README.md) | Repository guards run by CI, generators and the code map |
| [`docs/`](docs/README.md) | Design documents, reference, maintenance records, the code map and the [README figures](docs/readme-figures/README.md) |

## Contributing

A change is accepted because it checks: the Lean kernel decides the proofs and the VM decides the schedules.
[CONTRIBUTING.md](.github/CONTRIBUTING.md) says what to contribute, what must hold and which checks to run. A
hole in a checker is reported as [SECURITY.md](.github/SECURITY.md) describes. Everyone who takes part follows
the [code of conduct](.github/CODE_OF_CONDUCT.md). What changed since the last revision a paper cites is in the
[changelog](CHANGELOG.md). Before adding code, ask the
[code map](docs/codemap/README.md) where it belongs (`python3 scripts/codemap/codemap.py where "<subject>"`)
and follow the [conventions](docs/reference/CONVENTIONS.md) and [repository rules](AGENTS.md).

## Citing

```bibtex
@software{formalrv,
  author = {Ye, John Zhuoyang and Wu, Xiaodi and Palsberg, Jens},
  title  = {{FormalRV}: trustworthy, full-stack quantum resource estimation},
  year   = {2026},
  url    = {https://github.com/yezhuoyang/FormalRV}
}
```

GitHub's "Cite this repository" button reads the same data from [CITATION.cff](CITATION.cff).

[MIT license](LICENSE). Built on [Mathlib](https://github.com/leanprover-community/mathlib4), with Shor
foundations ported from [SQIR](https://github.com/inQWIRE/SQIR).
