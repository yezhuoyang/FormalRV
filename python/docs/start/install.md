# Installation

```sh
pip install "formalrv[notebook]"
```

The package needs Python 3.10 or later. The extra `notebook` adds what the [Explorer](../guide/explorer.md) and the
[AI agent](../guide/agent.md) use; the agent needs Python 3.11 or later. Without the extra, `pip install formalrv`
installs no other package.

## Platforms

A wheel carries the compiler and the resource VM as programs, so there is nothing else to install.

| Platform | Runs on |
|---|---|
| Linux, x86-64 | glibc 2.35 or later (Ubuntu 22.04, Debian 12) |
| macOS, Apple silicon | macOS 15 or later |
| Windows, x86-64 | Windows 10 or later |

On another platform, [build the programs from source](../development/build.md).

## Check the installation

```{live}
import formalrv as frv

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def hello():
    prog.wires(q=1)
    prog.h(0)


prog.compile(frv.machines.EXAMPLE).verdict
```

`frv.__version__` is the version that you have.

:::{note}
On Windows, Python writes files and pipes in an old encoding, which has no `→` and no `⟩`. To send printed results to a
file, as in `python program.py > out.txt`, set `$env:PYTHONUTF8 = "1"` first.
:::

## Add Lean

Everything works without Lean, except to prove something new. These need a FormalRV checkout with a built library:
`lean.prove`, `lean.check`, `done.check()` and `%%lean`.

```sh
git clone https://github.com/yezhuoyang/FormalRV
cd FormalRV
lake exe cache get      # Mathlib, already built
lake build              # the library
```

[Lean's installer](https://lean-lang.org/install/) provides `lake`. Then name the checkout before you start Python:

::::{tab-set}
:::{tab-item} Linux and macOS
```sh
export FORMALRV_HOME=/path/to/FormalRV
```
:::
:::{tab-item} Windows
```powershell
$env:FORMALRV_HOME = "C:\path\to\FormalRV"
```
:::
::::

| | With `pip install` | Also with a built checkout |
|---|---|---|
| Write and draw programs of all four layers | ✓ | ✓ |
| Compile, and the verdict of the resource VM | ✓ | ✓ |
| The compile step by step, the noise view | ✓ | ✓ |
| Shor's algorithm and the other long proofs | ✓ | ✓ |
| The agent in a notebook | ✓ | ✓ |
| Prove what your own program does | | ✓ |
| Prove that your own compile is right | | ✓ |
