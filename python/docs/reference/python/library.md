# Long proofs and papers

| Object | Holds |
|---|---|
| `frv.proofs` | `shor`, `shor_by_eigenvectors`, `compiler`: each an [`Argument`](#formalrv.Argument) |
| `frv.papers` | the audited papers, each a [`Map`](#formalrv.papers.Map) |
| `frv.designs` | changed versions of some of them that need less |
| `frv.examples` | small programs of every layer |

`print(frv.papers)` and `print(frv.proofs)` list the names.

```{eval-rst}
.. currentmodule:: formalrv

.. autoclass:: Argument

.. autoclass:: formalrv.argument.Fact

.. autoclass:: formalrv.papers.Map

.. autoclass:: formalrv.examples.Example
```
