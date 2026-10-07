# QParamSpecPPM: contracts for the PPM representation

This layer relates logical measurement programs to source assertions, outcomes, approximation bounds and clean-input conditions.

## A small example

A lowering relation typically compares the observable source state with the target state after discarding private helpers: $`\operatorname{Tr}_{\mathrm{helper}}(\mathcal E_{\mathrm{target}}(\rho\otimes|0\rangle\langle0|))=\mathcal E_{\mathrm{source}}(\rho)`$.

The exact relation also carries record and scope conditions. A symbolic resource row does not establish the channel equation.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Pins/Pins.lean](Pins/Pins.lean)
