# Changelog

[FormalRV](README.md) · [Contributing](.github/CONTRIBUTING.md) · [Architecture](docs/reference/ARCHITECTURE.md)

What changes for someone who uses FormalRV: names, languages, tools, and any published number. The reasons
are in the commit messages. A change that moves a number says so in a section "Results".

## Unreleased

Changes since revision `93a7ef66f`, which the paper cites.

### Results

- No published number changes. The compiled listings, the stored VM verdicts and the statements of the
  headline theorems are the same, up to the renamed namespaces below. Paths that named a personal checkout
  in the stored reports are now relative to the repository.

### Added

- `formalrv` 0.1.0 for Python, on PyPI: the four languages as Python classes, compilation, the VM's verdict,
  drawings of every layer, and Lean theorems with the axioms they rest on ([python/](python/README.md)). The
  website's Explorer runs in a Jupyter notebook on your own programs.
- `formalrv` 0.2.0 for Python, on PyPI:
  - `lean.prove`: claim in kets what a program does; Lean calculates the states and proves it. The Hoare proof is
    shown step by step, as in a textbook or in Dirac notation, linked with the circuit.
  - `done.rewriting`: the compile as a derivation, from the gates to the timed operations.
  - `done.check()`: Lean's proof that the `.qppm` and the `.qec` of your own compile mean your program.
  - `done.noise()`: the places that can fail, what each fault does to the result, and the bounds on the success.
  - `formalrv.proofs`: Shor's algorithm, and one program through all layers of a compile, as long proofs to read.
  - `%%ask`: your own AI agent (Claude Code, Codex) works in your notebook; `%%lean` checks a cell of Lean.
- `Compile/Passes/Link/Files.lean`: printed `.qppm` and `.qec` files mean the `.prog` they were compiled from, for
  any program without rotations to synthesize; the theorems about `Examples/DJ` are instances.
- `Shor/OrderFinding/Factor.lean`: an even order gives a factor.
- `prepare_qppm --dump DIR` writes the program after each of the passes P3 to P6, and which rule rewrote each
  statement. `prepare_qppm --canon` prints index expressions in the verified normal form.
- The command `formalrv` and the opam packages `formalrv` (the compiler) and `formalrv-vm` (the resource VM).
- `formalrv` 0.2.1 for Python: the compiler accepts the two kinds of programs listed under "Fixed".
- `formalrv` 0.2.2 for Python. Update to it: up to 0.2.1, a parity, a guard or a sum written with `lambda i: …` inside a
  loop could be compiled as another program, without a message. "Fixed" has the details, and the other repairs.
- `formalrv` 0.2.3 for Python. Update to it if you compile `.prog` files: up to 0.2.2, a loop variable with the name of a
  parameter in the width of the program could make a call use other records than the ones written. An interrupt now ends
  the compile or the Lean check that runs. Both are under "Fixed".
- `formalrv` 0.2.4 for Python. Update to it if you read the `resource` or `ensures` rows of a compiled program: up to
  0.2.3, `magicT`, `synthEps` and the error bound could be too small where a loop calls a gadget that loops over the same
  name. "Fixed" has the details.
- `formalrv` 0.2.5 for Python: a mistake is told what to write, `done.check()` proves the `.qec` also for
  `compile(code=surface(d=3))`, and `machines.example(block)` works for larger codes too. "Fixed" has the details.
- Python: a call needs no `at` where the wires of the gadget stay in place. A mistake is told as one: a block without
  `with`, a size without a value, a negative wire, an angle given to `rz`, `cnot` where the name is `cx`. A result notes a
  record that is read before anything has written it.
- Python: `q[0]` as a wire, `1 << n` as a power of 2, `x & 1` as the lowest bit, and the integers of numpy. `range(n)`,
  `max(n, 1)`, `prog.param.n = 4` and an `if_` about a record are answered with what to write instead.
  A size that gets a value at the compile and is not used by the program is noted.
- Python: `formalrv.__version__`.
- Python: the Explorer always gets an answer from the session; before, a program it did not take left the page waiting.
- Compiler: when a listing fails one of the compiler's own checks, the refusal says what to try and where to report it.
  A program that is too large for its machine, a machine without a factory and a size without a value are told as such.
- A documentation site, <https://yezhuoyang.github.io/FormalRV/>: guides, examples that run in the build and are shown
  as interactive views, and the reference of the Python API, the languages and the headline theorems.
- Notation for the Hoare logic in Lean: `{{ P }} C {{ Q }}`, commands in concrete syntax, one tactic for each
  command form, and decorated programs ([QParamSpec/Hoare](FormalRV/QParamSpec/Hoare/README.md)).
- `FormalRVChallenge`: 46 headline theorems restated in short files for `lake comparator`, which compares the
  statements with the library's and checks the proofs a second time
  ([FormalRVChallenge](FormalRVChallenge/README.md)).
- `scripts/lean_checks/CheckAxioms.lean`: every theorem of the library rests on `propext`,
  `Classical.choice` and `Quot.sound` only.
- API documentation by doc-gen4, with linked signatures ([scripts/build/api_docs.sh](scripts/build/api_docs.sh)).
- `lake lint`: ten environment linters of Batteries and Mathlib on every declaration of the library.
- Import rules between the folders of the library, enforced by `compiler/tools/import_rules.ml`
  ([Architecture](docs/reference/ARCHITECTURE.md)).
- A theorem that the two meanings of a `.qppm` program, one used by each compiler, agree
  ([Compile/Passes](FormalRV/Compile/Passes/README.md)).
- Continuous integration as one gate: a pull request is merged when the style checks and the tests of every area that it
  touches pass, on Linux, macOS and Windows, with random programs through the compiler and the pages of the Python
  package in a real browser. `pre-commit` runs the same style checks on your machine.
- `scripts/lean_checks/CheckRandomPrograms.lean`: random programs are compiled by the rules in Lean and by the compiler,
  and both must write the same `.qppm`. The theorems are about the first, and you run the second.
- Contributor guide, security policy, code of conduct, issue forms, citation data and a glossary.

### Changed

- Lean 4.29.1 → 4.37.1, with the matching Mathlib.
- Namespaces follow the folders. The ones used most:

  | Before | Now |
  |---|---|
  | `FormalRV.Framework` | `FormalRV.Core`, `FormalRV.PPM`, `FormalRV.QEC`, `FormalRV.QPE`, `FormalRV.QFT` |
  | `FormalRV.QParamSpec.QParamSpec` | `FormalRV.QParamSpec` |
  | `FormalRV.Shor.Program` | `FormalRV.QParam` |
  | `FormalRV.Shor.WindowedCircuit` | `FormalRV.Arithmetic.Windowed` |
  | `FormalRV.BQCode` | `FormalRV.PPM` |
  | `FormalRV.QParamSpec.CorpusShor`, `FormalRV.Audit.Vanilla` | `FormalRV.Audit.Textbook` |
  | `GERunway`, `GEFullStatePilot`, `GEWordContract` | `Runway`, `FullState`, `WordContract` under `FormalRV.Audit` |

- Theorem names say what the theorem states. Long hand-written Lean files are split by subject.
- A program that the compiler refuses gets a message that names the statement and the reason.
- The compiler refuses a wire or a record slot that is outside the declared register at every size, and a record
  slot that is written twice. Before, only the resource VM refused the first, and nothing refused the second.
- `--point FILE` refuses a line that is not `NAME=VALUE` and a name that is given twice, and reads a value with a comment
  behind it, as the resource VM does. Before, the compiler passed over such lines in silence.
- Each stage of the compiler, and each subcommand of `formalrv noise`, lists its options with `--help`. A refusal names
  the word that is wrong: "there is no option `--maintenence`; did you mean `--maintenance`?". Before, `qec_sys_staged`
  passed over an option that it does not know, and over a second `--opt`. `prepare_qppm` takes its input as the other
  stages do: `prepare_qppm INPUT.prog`.

### Fixed

- Compiler: the code `surface` is refused above distance 201, where a compile did not end, and so is a rotation finer
  than `pi/2^64`, which the resource VM refused with the name of an internal table.
- Compiler: the names of a `params` line stand on that line. The compiler took more names from the next line, which Lean
  did not read.
- Python: an agent whose question has ended is told so. On Windows it sometimes read `WinError 10053` instead.
- Python: stopping an agent in a notebook leaves no traceback of the connection that it dropped.
- Python: an unknown name is answered with one suggestion, where newer versions of Python added a second one.
- Python: an interrupt ends a compile or a Lean check at once, on Windows too. There, Lean stayed in memory for ever when
  the kernel was restarted during a check; now it ends.
- The compiler accepts a program whose number of qubits is a sum with a size, such as `2*n + 1`.
- A gadget called at a shifted place, `maj() @ shift(i)`, compiles down to a `.sysprog` under explicit maintenance, which
  the Python package uses. Before, its idle rounds left the register and the resource VM refused the listing. No
  listing that was accepted changes.
- Many programs that the last compiler or the resource VM refused, found by random programs and by a list of common
  patterns: a wire that a condition keeps in its register, loops that never run or count down, loops of rotations with
  words of different lengths, a gadget called at a place that moves with a loop, nested loops whose limits depend on each
  other, wide parities, records read under a condition. The Python package selects the passes for them; a listing
  compiled with other options does not change.
- `done.check()` proves the `.qec` also where the code is given to `compile(code=surface(d=3))`. Before, it stopped at the
  `.qppm` and said that Lean has a certificate for `surface(d=3)` only.
- The Python package compiles a program again with its loops written out when a later stage refuses it with its loops.
- A `.prog` file whose loop variable has the name of a parameter in the width of the program, as in `program[q: n, c: 2]`
  with `for 0 ≤ n < 2:`, and which calls a gadget with records inside that loop: the call used other records than the ones
  written. **Compile such programs again.**
- The `resource` and `ensures` rows of a gadget with a loop `for 0 ≤ i < n:` that calls a gadget with a loop over the
  same name, with rotations whose angle depends on `i`, and gives it `i` as an argument: `magicT`, `synthEps` and the error
  bound were those of other angles, often too small. The compiled circuit was right. **Compile such programs again.**
- Lean's reader of `.prog` reads the language that the compiler reads. Before, it took a block for another one where the
  indentation was not two spaces, and so could prove a theorem about another program than the one that was compiled. It
  also took a line that is indented too far, and it refused comparisons such as `n > 2` and records in a free order.
- `done.check()` proves the compile of a program in which a condition without `else` stands in a loop and comes after a
  block that grows with the trip. Lean gave its helper qubits other numbers than the compiler, and refused the compile.
- Lean's reader of `.qppm` takes what the compiler writes: the ranges of a rotation with an `if` or a `mod` inside, and a
  gadget whose gates cancel. A line that it does not know is refused; it was passed over.
- A call at `shift(0)` is a call at `id()` in the `.qppm` too, as it was in Lean.
- A call that puts the record of a gadget outside the register `c:` of its caller is refused.
- The commands in the guides that compile the audits IonQ, Jacinto2026, Pinnacle and Textbook write the stored `.qppm`
  files again; on `main` they had stopped with an error. The files of DJ, Grover and Shor now also state, in their `noise`
  block, the bound on a fault-free run and the number of shots.
- A wire is no longer refused for a trip of an outer loop on which the loop around the wire does not run.
- A refusal says which line it is about, and names what a program or a machine lacks.
- Python: `compile(code="surface")`, a machine for another distance, `if c[0]:`, a noise profile that does not exist and a
  constant that is no probability, as in `done.noise(p=2)`, are each told what to write. Before, `p=2` gave a report
  without the physical circuit. A size above the largest number of the compiler is named as such.
- Python: a `.sysprog` compiled with another machine than the one it states says that the other one is not used.
- Python: the data rates of `machines.example(block)` grow with the block. Before, they stayed those of distance 3, and
  from distance 11 on the machine could not run a CNOT. Runtimes on `example(25)` are a little shorter than before.
- A saved page of `done.noise()` no longer holds the address of a temporary folder, which names the user.
- Python: a loop, a sum and a size that have the same name are kept apart. A parity, a guard, `total` or `every` with
  `lambda i: …` inside a loop, and `prog.param.i` inside a loop, could mean the variable of the loop, and another program
  than the one that was written was compiled. **Compile such programs again.**
- Python: `show()` opens a program that is written in Python; it stopped with an `AttributeError`.
- Python: `Qec` and `Sys` write the sizes of `param` into the source, so a loop may end at one. They and `Qppm` no longer
  have statements that their language lacks; some of those were left out of the source in silence.
- Python: a `.sysprog` without resources, or with a size that has no value, is told what to write.
- A `.qec` whose extraction has both a block range and a check phase (`over FAM[..) phase=NAME`) reads back after it
  is printed. Before, the printer wrote the two in an order that the reader refuses.

### Removed

- The environment variables `FORMALRV_<PASS>=1` that selected the optional passes of `prepare_qec`, deprecated since
  `--opt PASS` exists, and about 50 tracing variables of the compiler that nothing used.
- The first compiler from `.qec` to `.sysprog` and its driver program. `qec_sys_staged` compiles `.qec` files, and
  `prog_passes check|write|out DIR` compiles the `.prog` programs of the repository.
- Unused lowering modules, records of superseded listings, and documents about finished work.
- The Lean program that printed the `.qppm` files before the compiler did (`EmitQppmExamples.lean`), with the 47 modules
  that only it used: the folders `ErrorRows`, `Production`, `RecursiveResources`, `Resources` and `SpecTransport` of
  `QParamSpecPPM`, and parts of three others. `lake build FormalRV FormalRV.Targets.All` now checks every Lean module.
