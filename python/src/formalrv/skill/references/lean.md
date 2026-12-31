# The Hoare logic in Lean

`lean.prove` writes Lean for you. Write Lean yourself only if the person wants to see or learn it, or for a statement about all sizes. In a notebook, `%%lean` checks the cell, and shows every theorem in it; a triple is shown as a proof beside its circuit. In code, `lean.theorems(text)` does the same and returns the theorems.

```python
import formalrv as frv

lean = frv.Lean()
found = lean.theorems("""
/-- X exchanges |0⟩ and |1⟩, on every state of one wire. -/
theorem flip (α β : ℂ) :
    {{ Ensemble [kets 1 0 [(α, bits!"0"), (β, bits!"1")]] }}
      X 0
    {{ Ensemble [kets 1 0 [(α, bits!"1"), (β, bits!"0")]] }} := by
  kets

/-- Two of them do nothing. -/
theorem flip_twice (α β : ℂ) :
    {{ Ensemble [kets 1 0 [(α, bits!"0"), (β, bits!"1")]] }}
      X 0 ;; X 0
    {{ Ensemble [kets 1 0 [(α, bits!"0"), (β, bits!"1")]] }} := by
  kets
""")
found[1]
```

* `{{ P }} C {{ Q }}`: if P holds before the command C, then Q holds after it. `C ;; D` is one after the other.
* `kets dim k [(a, bits!"01"), …]` is (1/√2)^k · Σ a|01⟩ on `dim` wires. `Ensemble [ψ₁, ψ₂]` is a mixture, one state per result of the measurements, each with its probability as the squared norm.
* Commands: `X q`, `Z q`, `H q`, `CNOT a b`, `cphase a b k` (k = 0 is CZ), `phase q k`, `CCX a b c`, `measureInto q r` (the result goes to wire r), `onRecord r C`.
* `by kets` calculates the state command by command. `by kets via [P₁, _, P₃]` also checks the states between them.
* The rules by hand: `Triple.seq`, `Triple.gate`, `Triple.measureInto`, `Triple.onRecord`, `Triple.conseq`, `Triple.range` for a loop with an invariant.

A text without `import` has all of this at hand. Never use `sorry` or a new `axiom`; `theorem.holds` shows both. A theorem of the library is `lean.FormalRV.Examples.MeasureReset.reset_lands_in_zero()`.
