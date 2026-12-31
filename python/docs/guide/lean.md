# Lean in a notebook

`lean.prove` writes Lean for you. Write Lean yourself to learn it, or for a statement about all sizes.

This page needs [Lean](../start/install.md#add-lean).

## Check a cell

```python
%load_ext formalrv
```

```lean4
%%lean
theorem flip (α β : ℂ) :
    {{ Ensemble [kets 1 0 [(α, bits!"0"), (β, bits!"1")]] }}
      X 0
    {{ Ensemble [kets 1 0 [(α, bits!"1"), (β, bits!"0")]] }} := by
  kets
```

The cell shows every theorem in it. A triple `{{ P }} C {{ Q }}` is shown as a proof beside its circuit:

```{live}
:hide-code:
:label: What the cell above shows
import formalrv as frv

lean = frv.Lean()
flip = r"""theorem flip (α β : ℂ) :
    {{ Ensemble [kets 1 0 [(α, bits!"0"), (β, bits!"1")]] }}
      X 0
    {{ Ensemble [kets 1 0 [(α, bits!"1"), (β, bits!"0")]] }} := by
  kets
"""
lean.theorems(flip)[0]
```

| Lean | Meaning |
|---|---|
| `{{ P }} C {{ Q }}` | if P holds before the command C, then Q holds after it |
| `C ;; D` | C, then D |
| `kets dim k [(a, bits!"01"), …]` | (1/√2)^k · Σ a\|01⟩ on `dim` wires |
| `Ensemble [ψ₁, ψ₂]` | one state for each result of the measurements |
| `X q`, `H q`, `CNOT a b`, `CCX a b c`, `measureInto q r`, `onRecord r C` | commands |
| `by kets` | calculate the state command by command |

Outside a notebook, `lean.theorems(text)` does the same and returns the theorems.

## Look up a theorem

Every theorem of the library is an attribute, by its full name:

```{live}
print(lean.FormalRV.QPE.qpe_prob_peak_bound())
```

The result has the statement, the docstring, the axioms, the source, and the place in the repository. It is shown as an
interactive proof if it is a triple.

## See also

[The Hoare logic](../concepts/hoare.md) · [The headline theorems](../reference/theorems.md)
