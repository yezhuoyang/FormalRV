# Expressions

Wires, records and sizes are objects, and Python's operators make expressions of them: `+ - * // % ** >> & |` and the
comparisons.

## Registers

| Name | Register |
|---|---|
| `q` | the qubits of a program |
| `c` | the measurement records |
| `anc`, `m` | in `.qppm`: prepared states and internal outcomes |
| `logic`, `logic_ancilla`, `ancilla`, `syndrome` | in `.qec`: code blocks, helper blocks, helper qubits, syndrome bits |
| `data` | in `.sysprog`: the physical data qubits |

`q[3]` is one place and `q[0:n]` the places 0 to n − 1.

## States and claims of a specification

```{eval-rst}
.. currentmodule:: formalrv

.. autofunction:: ket
.. autofunction:: plus
.. autofunction:: minus
.. autofunction:: pr
.. autofunction:: every
.. autofunction:: some
.. autofunction:: implies
.. autofunction:: iff
```

## Arithmetic

```{eval-rst}
.. autofunction:: total
.. autofunction:: product
.. autofunction:: ite
.. autofunction:: max_
.. autofunction:: min_
.. autofunction:: omega
.. autofunction:: num
```

`cos`, `sin`, `exp`, `sqrt`, `floor`, `log2`, `ilog2` and `isqrt` are the functions of these names, `pi` is π, `iota` is the
imaginary unit, and `dim` is the number of wires around the program.

## Pauli operators and prepared states

| Name | |
|---|---|
| `X(…)`, `Y(…)`, `Z(…)` | a Pauli operator on a place; `*` makes a product |
| `angle(…)` | an angle for `rotate` |
| `T_STATE`, `CCZ_STATE`, `AUTO_CCZ_STATE`, `Y_STATE` | states that `Qppm.prepare` prepares |
| `PLUS`, `ZERO`, `Y_PLUS` | states that `Qec.prepare` prepares |
