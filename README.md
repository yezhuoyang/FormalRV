<p align="center">
  <a href="https://formalrv.org"><picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/readme-figures/logo-dark.svg">
    <img src="docs/readme-figures/logo-light.svg" width="340" alt="FormalRV">
  </picture></a>
</p>

<h3 align="center">AI-native, trustworthy, full-stack quantum resource estimation</h3>

<p align="center">
  <a href="https://pypi.org/project/formalrv/"><img src="https://img.shields.io/pypi/v/formalrv?label=PyPI&color=255ac0" alt="PyPI version"></a>
  <a href="https://github.com/yezhuoyang/FormalRV/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/yezhuoyang/FormalRV/lean_action_ci.yml?branch=main&label=Lean%20proofs" alt="Lean proofs"></a>
  <a href="https://github.com/yezhuoyang/FormalRV/actions/workflows/ocaml_compiler_ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/yezhuoyang/FormalRV/ocaml_compiler_ci.yml?branch=main&label=compiler" alt="Compiler tests"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-4.37.1-255ac0" alt="Lean 4.37.1"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-green" alt="License: MIT"></a>
</p>

<p align="center">
  <a href="https://yezhuoyang.github.io/FormalRV/"><b>Documentation</b></a> |
  <a href="https://formalrv.org"><b>Website</b></a> |
  <a href="https://formalrv.org/start/"><b>Tutorial</b></a> |
  <a href="https://formalrv.org/explore/"><b>Compiler Explorer</b></a> |
  <a href="https://formalrv.org/leaderboard/"><b>Results</b></a> |
  <a href="https://formalrv.org/videos/"><b>Videos</b></a> |
  <a href="https://formalrv.org/get-involved/"><b>Get involved</b></a>
</p>

<p align="center">
  <a href="https://formalrv.org/explore/"><img src="docs/readme-figures/pipeline.gif" width="880" alt="One program through FormalRV: the algorithm and its contract, Pauli-product measurements, error correction, a timed schedule, and the resource VM's verdict"></a>
</p>

## News

- **2026/12** The [documentation](https://yezhuoyang.github.io/FormalRV/) is online: guides, live examples, and the reference of all four languages and the Python API.
- **2026/12** [`formalrv` 0.2.0](python/README.md): Lean's proofs as mathematics in Jupyter, every compile step, the noise model, and your own AI agent beside you.
- **2026/12** `formalrv` 0.1.0 is on [PyPI](https://pypi.org/project/formalrv/): write, compile and draw programs in Python and Jupyter.
- **2026/12** FormalRV is open source.
- **2026/12** Twelve [in-depth films](https://formalrv.org/videos/) cover the languages, their Hoare logic, the compilers and noise.

## About

How long would a quantum computer need to break RSA-2048? Published answers are formulas. FormalRV turns each
one into a program, compiles it to a timed schedule on an explicit machine, and checks the result.

- **Full stack**: one program through four languages, from the algorithm to timed operations.
- **Proved in Lean**: 1.2 million lines, no `sorry`, and [46 headline theorems](FormalRVChallenge/README.md) rechecked by six kernels.
- **Checked independently**: a [virtual machine](ftq_vm/README.md) replays every schedule against the machine's qubits, decoders, factories and bandwidth.
- **Whole programs**: loops and gadgets stay symbolic, so all of RSA-2048 compiles without unrolling.
- **AI-native**: agents write code and proofs, and the Lean kernel and the VM decide what is accepted.

## Getting started

```bash
pip install "formalrv[notebook]"
```

```python
import formalrv as frv

prog = frv.Prog()
prog.code(frv.surface(d=3))

@prog.program
def bell():
    prog.wires(q=2)
    prog.h(0)
    prog.cx(0, 1)

done = prog.compile(frv.machines.EXAMPLE)
done.verdict      # RESOURCE_VALIDATED: 848 qubits, 0.0012485 s
done.show()       # every layer and compiler pass, drawn
```

Next: the [quickstart](https://yezhuoyang.github.io/FormalRV/start/quickstart.html), the [notebook tour](python/notebooks/tour.ipynb), or the
[15-minute tutorial](https://formalrv.org/start/) with nothing to install.

To build the Lean proofs from source:

```bash
git clone https://github.com/yezhuoyang/FormalRV.git && cd FormalRV
lake exe cache get                             # Mathlib
lake build                                     # the core library
lake build FormalRV.Targets.GidneyEkera2021    # one audited paper
```

## Interactive in Jupyter

Claim what a program does. Lean proves it, and the proof appears beside the circuit, in Hoare logic or in Dirac
notation. Point at a step, and its gate and its line of code light up.

<p align="center">
  <a href="https://yezhuoyang.github.io/FormalRV/guide/proofs.html"><img src="docs/readme-figures/proof.gif" width="780" alt="The proof of teleportation, step by step: each step lights its gate in the circuit and its line in the program, in Hoare logic and in Dirac notation"></a>
</p>

<table>
  <tr>
    <td width="50%" align="center">
      <a href="https://yezhuoyang.github.io/FormalRV/guide/layers.html"><img src="docs/readme-figures/view-layers.png" alt="A program of the error-correction layer, drawn as merges, syndrome rounds and splits"></a><br>
      <a href="https://yezhuoyang.github.io/FormalRV/guide/layers.html"><b>Every layer, drawn</b></a>
    </td>
    <td width="50%" align="center">
      <a href="https://yezhuoyang.github.io/FormalRV/guide/rewriting.html"><img src="docs/readme-figures/view-compile.png" alt="The compile of teleportation as 42 rewriting steps, at the step that turns a rotation into measurements"></a><br>
      <a href="https://yezhuoyang.github.io/FormalRV/guide/rewriting.html"><b>The compiler, step by step</b></a>
    </td>
  </tr>
  <tr>
    <td width="50%" align="center">
      <a href="https://yezhuoyang.github.io/FormalRV/guide/noise.html"><img src="docs/readme-figures/view-noise.png" alt="The places where the hardware can fail, and what one fault does to the later outcomes"></a><br>
      <a href="https://yezhuoyang.github.io/FormalRV/guide/noise.html"><b>Where it can fail</b></a>
    </td>
    <td width="50%" align="center">
      <a href="https://yezhuoyang.github.io/FormalRV/guide/agent.html"><img src="docs/readme-figures/view-agent.png" alt="An AI agent in JupyterLab marks where a program can fail and explains it"></a><br>
      <a href="https://yezhuoyang.github.io/FormalRV/guide/agent.html"><b>Your own AI agent beside you</b></a>
    </td>
  </tr>
</table>

More to open and try: [all views on one page](https://yezhuoyang.github.io/FormalRV/start/views.html) ·
[Lean's proof that a compile is right](https://yezhuoyang.github.io/FormalRV/guide/check.html) ·
[the correctness proof of Shor's algorithm](https://yezhuoyang.github.io/FormalRV/examples/shor.html)

## Results

Nine published proposals, audited layer by layer. Each row steps from the paper's own model (circle) to a
validated machine schedule (blue dot). The right column gives the slowdown of one run and the expected total time.

<p align="center">
  <a href="https://formalrv.org/gap/"><img src="docs/readme-figures/results.png" width="880" alt="Time of one run at each layer for the audited papers, from the paper's model to the validated schedule, on a logarithmic axis"></a>
</p>

<details>
<summary><b>All numbers</b></summary>

| Audit | Published | FormalRV bound on the expected time |
|---|---|---|
| [Jacinto et al. 2026](FormalRV/Audit/Jacinto2026/README.md) | 32.0 M qubits, 20 d 9 h | 22.8 M qubits, **102.8 d** |
| [Gidney 2025](FormalRV/Audit/Gidney2025/README.md) | 897,864 qubits, 4.96 d | 1.05 M qubits, **185.7 d** |
| [Pinnacle 2026](FormalRV/Audit/Pinnacle/README.md) | 86,031 qubits, 54.08 h per run | 83,596 qubits, **4.3 yr** |
| [Alice & Bob 2026](FormalRV/Audit/AliceBob/README.md), repetition-cat | 49,649 qubits, 2.67 d | 50,971 qubits, **5.6 yr** |
| [Alice & Bob 2026](FormalRV/Audit/AliceBob/README.md), LDPC-cat | 22,593 qubits, 3.14 d | 23,619 qubits, **12.6 yr** |
| [Gidney–Ekerå 2021](FormalRV/Audit/GidneyEkera2021/README.md) | 20 M qubits, 8 h | 17.7 M qubits, **6,591 yr** |
| [Zhou et al. 2025](FormalRV/Audit/Zhou2025/README.md) | 19.0 M qubits, 5.6 d per run | 19.0 M qubits, **95,457 yr** |
| [Beverland et al. 2022](FormalRV/Audit/Beverland2022/README.md) | 8.72 M qubits, 17 h 43 min per run | 3.12 M qubits, **2.8·10⁷ yr** |
| [Cain–Xu 2026](FormalRV/Audit/CainXu2026/README.md) (Oratomic) | ≈102,000 qubits, 97 d | 400,371 qubits, **1.5·10²⁵¹⁶⁰ yr** |
| [IonQ 2026](FormalRV/Audit/IonQ/README.md) (256-bit ECDLP) | 19,397 qubits, 25.7 d per run | no machine schedule yet |

</details>

A bound is a conditional upper bound for our compiled program, not a limit on what the authors could build.
The [paper audits](FormalRV/Audit/README.md) explain each gap, list its premises, and include redesigns that
bring Gidney–Ekerå to **5.17 days** on a machine of 31.5 M qubits and Gidney 2025 to **41.96 days** on one of 3.6 M.

## How it works

<p align="center">
  <img src="docs/readme-figures/design.png" width="880" alt="The four languages QParam, QParamPPM, QParamQEC and QParamSys, their inputs, and what Lean, OCaml and the resource VM check">
</p>

Specifications read as in a textbook on Hoare logic:

```lean
theorem reset_lands_in_zero (hq : q < dim) :
    {{ fun _ ↦ True }} if measure q then X q else skip end {{ SuppAt dim q false }}
```

The machine, the factory contracts and the physical error rates are inputs, and the VM is tested OCaml, not
proved in Lean. [What is proved, checked and assumed](docs/reference/ARCHITECTURE.md#what-is-proved-checked-and-assumed)
draws the line exactly.

## Videos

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

## Documentation

**[yezhuoyang.github.io/FormalRV](https://yezhuoyang.github.io/FormalRV/)**

| | |
|---|---|
| **[Get started](https://yezhuoyang.github.io/FormalRV/start/index.html)** | [Installation](https://yezhuoyang.github.io/FormalRV/start/install.html) · [Quickstart](https://yezhuoyang.github.io/FormalRV/start/quickstart.html) · [Interactive views](https://yezhuoyang.github.io/FormalRV/start/views.html) |
| **[User guide](https://yezhuoyang.github.io/FormalRV/guide/index.html)** | [Programs](https://yezhuoyang.github.io/FormalRV/guide/programs.html) · [Proofs](https://yezhuoyang.github.io/FormalRV/guide/proofs.html) · [Compile](https://yezhuoyang.github.io/FormalRV/guide/compile.html) · [Noise](https://yezhuoyang.github.io/FormalRV/guide/noise.html) · [AI agent](https://yezhuoyang.github.io/FormalRV/guide/agent.html) |
| **[Examples](https://yezhuoyang.github.io/FormalRV/examples/index.html)** | [Teleportation](https://yezhuoyang.github.io/FormalRV/examples/teleportation.html) · [An adder](https://yezhuoyang.github.io/FormalRV/examples/adder.html) · [Shor's algorithm](https://yezhuoyang.github.io/FormalRV/examples/shor.html) · [Audited papers](https://yezhuoyang.github.io/FormalRV/examples/papers.html) |
| **[Reference](https://yezhuoyang.github.io/FormalRV/reference/index.html)** | [Python API](https://yezhuoyang.github.io/FormalRV/reference/python/index.html) · [Languages](https://yezhuoyang.github.io/FormalRV/reference/languages/index.html) · [Headline theorems](https://yezhuoyang.github.io/FormalRV/reference/theorems.html) · [Machine](https://yezhuoyang.github.io/FormalRV/reference/machine.html) · [Resource VM](https://yezhuoyang.github.io/FormalRV/reference/vm.html) |
| **[Development](https://yezhuoyang.github.io/FormalRV/development/index.html)** | [Build from source](https://yezhuoyang.github.io/FormalRV/development/build.html) · [Architecture](https://yezhuoyang.github.io/FormalRV/development/architecture.html) · [Changelog](CHANGELOG.md) |
| **Learn** | [Course](https://formalrv.org/learn/) · [Exercises](https://formalrv.org/exercises/) · [Worked examples in Lean](FormalRV/Examples/README.md) |

## Contributing

Contributions are welcome, written by you or by [your own AI agent](https://formalrv.org/get-involved/). See
[CONTRIBUTING.md](.github/CONTRIBUTING.md), the [code of conduct](.github/CODE_OF_CONDUCT.md) and
[SECURITY.md](.github/SECURITY.md) for a hole in a checker.

## Citation

```bibtex
@software{formalrv,
  author = {Ye, John Zhuoyang and Wu, Xiaodi and Palsberg, Jens},
  title  = {{FormalRV}: trustworthy, full-stack quantum resource estimation},
  year   = {2026},
  url    = {https://github.com/yezhuoyang/FormalRV}
}
```

## License and acknowledgment

[MIT](LICENSE). FormalRV builds on [Mathlib](https://github.com/leanprover-community/mathlib4), and its Shor
foundations are ported from [SQIR](https://github.com/inQWIRE/SQIR).
