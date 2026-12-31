# Compile

```{eval-rst}
.. currentmodule:: formalrv

.. autoclass:: Compilation

.. autoclass:: Verdict

.. autoclass:: formalrv.rewriting.Rewriting

.. autoexception:: CompileError

.. autoexception:: ToolchainError
```

## Noise

```{eval-rst}
.. currentmodule:: formalrv.noise

.. autoclass:: Noise

.. autoclass:: Location

.. autoclass:: Fault

.. autoclass:: Round

.. autoclass:: Rates
```

## Machines

```{eval-rst}
.. currentmodule:: formalrv

.. autoclass:: Machine

.. autoclass:: Factory
```

`frv.machines` holds three machines: `EXAMPLE`, the small machine of the examples; `NARROW_LINK`, the same with half the
classical bandwidth; and `EIGHT_QUBITS`, an artificial one with round numbers.
[Machine specification](../machine.md) explains the fields.
