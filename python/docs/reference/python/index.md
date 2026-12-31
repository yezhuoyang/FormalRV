# Python API

```python
import formalrv as frv
```

| Page | Holds |
|---|---|
| [Programs](programs.md) | `Prog`, `Qppm`, `Qec`, `Sys`, documents, codes, the Explorer |
| [Expressions](expressions.md) | wires, records, sizes, and the states and conditions of a specification |
| [Dirac states](dirac.md) | `formalrv.dirac`: the states of `lean.prove` |
| [Lean](lean.md) | `Lean`, `Theorem`, `Proof` |
| [Compile](compile.md) | `Compilation`, `Verdict`, `Rewriting`, `Noise`, machines |
| [Long proofs and papers](library.md) | `proofs`, `papers`, `designs`, `examples` |
| [Notebook](notebook.md) | `%%ask`, `%%lean`, and the session behind them |

Everything in `formalrv.__all__`, and what these objects return, is public. Other names can change without notice.

```{toctree}
:hidden:

programs
expressions
dirac
lean
compile
library
notebook
```
