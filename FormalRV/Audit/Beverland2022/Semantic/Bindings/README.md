# Source bindings

[Source.lean](Source.lean) binds the authored source through the shared program reader.
It compares imported gadget definitions with the existing GE2021 bindings by definitional
equality. See the [semantic index](../README.md) for what these statements do not prove.

[ArithmeticTransport.lean](ArithmeticTransport.lean) establishes presence, equality, and
call-closure for all 41 reused arithmetic gadgets. The existing environment-congruence
theorem then identifies their elaborated circuits at every fuel and environment. The
preparation and multiplication modules use this equality to import proved coherent actions.
