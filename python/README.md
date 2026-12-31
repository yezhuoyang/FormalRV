# formalrv for Python

Write a fault-tolerant quantum program in Python, prove in Lean what it does, compile it to a timed schedule on a
machine, and look at every step. Your own AI agent can do all of this with you in a notebook.

```sh
pip install "formalrv[notebook]"
```

**[Documentation](https://yezhuoyang.github.io/FormalRV/)**: guides, examples with live interactive views, and the API
reference. The notebook [`tour.ipynb`](https://github.com/yezhuoyang/FormalRV/blob/main/python/notebooks/tour.ipynb) goes
through this page with the pictures.

## Write, prove, compile

```python
import formalrv as frv
from formalrv.dirac import ket, sqrt

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def bell():
    prog.wires(q=2)
    prog.h(0)
    prog.cx(0, 1)


prog  # the last line of a cell: the circuit and the text, linked
```

```python
lean = frv.Lean()
lean.prove(prog, ket(0, 0), (ket(0, 0) + ket(1, 1)) / sqrt(2))  # the Hoare proof, step by step
```

```python
done = prog.compile(frv.machines.EXAMPLE)
done.verdict  # qubits and time, from the resource VM
```

A claim is written as on paper. Lean calculates the state after every gate and proves the claim, or names the first
wrong place. The proof is shown in the style of a textbook on program logics or in Dirac notation. Point at a step:
it says which rule was used, and the gate lights up in the circuit.

## Follow the program down

Write one of these as the last line of a cell:

| In a cell | Shows |
|---|---|
| `done` | every pass of the compiler, what it changed, and the verdict |
| `done.rewriting` | the compile as a derivation: which rule rewrote which line, from gates to timed operations |
| `done.check()` | Lean's proof that the compiled files mean the program: no measurement tells them apart |
| `done.noise(logical=1e-6)` | every place that can fail, what a fault does there, and what is left of the success |
| `done.qppm`, `done.qec`, `done.sys` | one layer, drawn |
| `prog.explore()` | the live Explorer: edit the program or the machine on the screen, and compile |

`done.check()` compares the files with Lean's own copy of the compiler's rules, for programs without rotations by
small angles. It includes the `.qec` for `surface(d=3)`. Nothing is proved about the `.sysprog`: the resource VM
replays it on the machine.

## Long proofs

| In a cell | Shows |
|---|---|
| `frv.proofs.shor` | Shor's algorithm finds the order: from the multiplier to the number of runs, each step a theorem of Lean |
| `frv.proofs.shor_by_eigenvectors` | the same by the eigenvectors of the multiplication |
| `frv.proofs.compiler` | one program and its specification through all four layers, with faults at the end |
| `frv.papers.gidney_2025`, `frv.designs.ionq_fixed` | the website's map of an audited paper or of a design; needs the network |

Any theorem of the library can be shown, by its name:
`lean.FormalRV.Examples.MeasureReset.reset_lands_in_zero()`.

## Ask your own AI agent

```python
%load_ext formalrv
```

```python
%%ask
Write a program that teleports a qubit, prove that it is right, and compile it.
```

The agent types the cells, runs them in your kernel, and answers below. Every page has a button **Ask** to explain
the step you look at; its words stand beside the proof, marked as comments of an AI. Lean checks the proofs, never
the agent.

It is a program that you have already, with your own login: [Claude Code](https://claude.com/claude-code),
[Codex](https://github.com/openai/codex), or any other command (`%ask --agent`). `%ask` alone lists the options.

* **No sandbox.** A cell of the agent can do what you can do. You are asked before a cell that uses the network,
  starts programs or changes files, and with `--confirm` before each one.
* **Your data.** Your question, the cells and their outputs go to the company behind your agent, under your own
  account. FormalRV sends nothing.

`%%lean` at the top of a cell checks a piece of Lean and shows its theorems in the same way.

## One class for each language

| Class | Language | A few of its statements |
|---|---|---|
| `Prog` | `.prog`: circuits on wires | `x` `h` `cx` `ccx` `rz` `measure` `call` `loop` `when` `if_` |
| `Qppm` | `.qppm`: Pauli-product measurements | `measure` `frame` `prepare` `rotate` `parity` `call` |
| `Qec` | `.qec`: code blocks and lattice surgery | `alloc` `merge` `extract` `decode` `split` `cx` `store` `frame` `call` |
| `Sys` | `.sysprog`: timed operations on a machine | `h` `cnot` `route` `measure_z` `request_magic` `decode` `call`, each with `at=` |

Every statement is one method.  A decorated function names a gadget or a program, and its parameters are the
gadget's formals.  Names, registers and codes are Python objects, so a program contains no strings:

| Python | Meaning |
|---|---|
| `n = prog.param.n` | declares the parameter `n` |
| `q[0:n]`, `c[k]` | wires 0 to n - 1, record slot k |
| `with prog.loop(0, n) as i:` | repeats the block for 0 ≤ i < n |
| `ket(x, q[0:n]) * plus(q[n])` | \|x⟩ on the first n wires, \|+⟩ on wire n |
| `total(2**n, lambda y: ...)` | the sum over y < 2^n |
| `(0 < n) & (a < 2**n)` | both conditions hold |

The methods only record statements.  The compiler, not Python, decides whether the result is a program.

## What Lean needs

`lean.prove`, `lean.check`, `done.check()` and `%%lean` need a FormalRV checkout whose library is built
(`lake build`), named by the environment variable `FORMALRV_HOME`. Everything else works without it: the long proofs
come with Lean's record of their statements.

For a program with a specification, Lean also proves what it costs at the sizes you give:

```python
found = lean.check(prog, point={n: 4})
found.resource_row  # theorem: the `resource` line states the gates and the depth, at these sizes
found.gate_count  # theorem: the gates, counted
found.specification  # that the program meets its specification at all sizes: a statement, no proof
```

## Install

The package needs Python 3.10 or later and no other package. The extra `notebook` adds what the live Explorer and
the agent need; the agent needs Python 3.11 or later. From a checkout, `pip install ./python`.

The programs of the compiler and the VM are looked for in the package's `bin/` directory, then in the FormalRV
checkout named by `FORMALRV_HOME`, then on `PATH`.  A wheel for one platform carries them, so nothing else has
to be installed; `bundle_programs.sh` copies them there from a built checkout:

```sh
sh python/bundle_programs.sh
pip wheel ./python --no-deps --config-settings=--build-option=--plat-name=win_amd64
```

The `python-wheels` workflow builds and tests one wheel for each platform:

| Platform | Runs on |
|---|---|
| `manylinux_2_35_x86_64` | Linux with glibc 2.35 or later (Ubuntu 22.04, Debian 12), x86-64 |
| `macosx_15_0_arm64` | macOS 15 or later, Apple silicon |
| `win_amd64` | Windows, x86-64 |

Tests: `pip install "./python[dev,notebook]"`, then `pytest python`.

`src/formalrv/web/site` holds the website's own drawing and Explorer modules and its example programs, unchanged;
`update_web.sh` copies them again from a checkout of the website.

## License

MIT. The compiled programs in a wheel also contain third-party libraries, listed with their licenses in
[`THIRD_PARTY.md`](https://github.com/yezhuoyang/FormalRV/blob/main/python/THIRD_PARTY.md).
