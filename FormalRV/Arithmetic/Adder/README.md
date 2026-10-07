# One adder interface, several implementations

The adder interface packages register placement, decoded arithmetic, preserved inputs and scratch cleanup so callers can reuse a common contract.

## A small example

For n bits, $`|a,b,0\rangle\mapsto|a,(a+b)\bmod2^n,0\rangle`$. With n=3, a=6 and b=5, the result is 3 modulo 8; an overflow claim requires a separate carry-output specification.

Different layouts and costs can realize the same value contract. Check the instantiated layout and resource theorem when replacing an adder.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Cuccaro.lean](Cuccaro.lean)
- [Gidney.lean](Gidney.lean)
- [ContiguousTransport.lean](ContiguousTransport.lean)
- [RelocatedTransport.lean](RelocatedTransport.lean)
- [TwoBaseBoundedAdder.lean](TwoBaseBoundedAdder.lean)
