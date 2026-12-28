# Semantic audit

The audit binds the authored program to its parsed source and reuses the coherent arithmetic proofs of GE2021.

| Folder | What it proves |
|---|---|
| [Bindings](Bindings/README.md) | The 41 reused arithmetic gadgets are the parsed ones, at every elaboration fuel and environment |
| [Preparation](Preparation/README.md) | The coherent actions of the two coset preparations and their composition with the control flip |
| [Multiplication](ModExp/README.md) | The coherent action of the two-pass loaded multiplication; the parsed `requires` give the modular table identity, its word bound and the unlookup identity |
| [Readout](Readout/README.md) | The exact channel of the feedback and readout window with its adaptive Fourier phase, and the composed channel of one reload, multiplication and readout; the windows visit every exponent bit once, in order |
| [Composition](Composition/README.md) | The parsed program's source success: its noiseless channel reads a recoverable outcome with probability at least `1 − (√ehTail + √(2K/2^cm))²`, at least 0.9958 at the assumed point (`bv_source_success_at_assumed`) |

The premises of the last row are the parsed `requires` and the facts of the RSA-2048 instance that they do not carry:
the factorisation `N = p·q`, its logarithm and the period guard. The source requires the canonical bound on the inverse
explicitly, because the inverse congruence alone would not imply it.

Two boundaries remain. The paper's Rust/QIR trace is not public, so nothing here says that this program equals it. The
proof is about the noiseless program: faults are treated in the [resource audit](../Resource/README.md).

The target is [FormalRV.Targets.Beverland2022](../../../Targets/Beverland2022.lean).
