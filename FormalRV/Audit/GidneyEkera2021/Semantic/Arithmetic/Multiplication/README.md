# GidneyEkera2021: Arithmetic/Multiplication

[Back to semantic index](../../README.md)

Constant multiplication is built from controlled additions and their cleanup. The proof must preserve the control and all registers outside the declared work area.

**Reading example:** a modular multiplier aims to map a valid encoded `x` to `a*x mod N`; its exact modulus, encoding and ancilla requirements are in the linked contract.

- [MulConst](MulConst.lean)
