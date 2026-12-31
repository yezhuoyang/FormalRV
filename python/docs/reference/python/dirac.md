# Dirac states

States for [`lean.prove`](lean.md), with exact amplitudes. They are not the `ket` of a
[specification](expressions.md#states-and-claims-of-a-specification).

```python
from formalrv.dirac import amp, i, ket, minus, omega, plus, sqrt
```

```{eval-rst}
.. currentmodule:: formalrv.dirac

.. autofunction:: ket

.. autofunction:: sqrt

.. autoclass:: State

.. autoclass:: Amplitude
```

| Name | |
|---|---|
| `plus`, `minus` | \|+⟩ and \|−⟩ on one wire |
| `i` | the imaginary unit |
| `omega`, `ω` | e^(iπ/4) |
| `amp.α` | an unknown amplitude; any name works |
