# Jacinto, Gouzien and Sangouard 2026: semantic bindings

[Guide](../README.md) · [Resource findings](../Resource/README.md)

The logical program is Gouzien and Sangouard's windowed modular exponentiation (arXiv:2103.06159,
Apps. A–D), which the paper costs in App. K. These modules bind the parsed file; they do not prove
factoring success.

| Module | Statement |
|---|---|
| [Bindings/Source.lean](Bindings/Source.lean) | `jcGadgets` and `jcProgram` are the parse of [Jacinto2026.prog](../Jacinto2026.prog/sources), accepted by the Lean reader's checks (including the record discipline). Every reused and new gadget resolves (`jacinto_gadgets_present`). The measured Gidney adder's ten members agree with `FormalRV/Examples/MeasAdder`'s parse recursively (`jacinto_measured_adder_environment`), so any body calling only them elaborates identically in both environments (`jacinto_measured_adder_elab`). `hadamards` is GE2021's (`jacinto_hadamards_reused`). The lookup, unlookup, adder wrapper and coset initialiser are new: none is in GE2021's or MeasAdder's table (`jacinto_new_gadgets`). |

## Reuse and its boundary

The existing theorems about the measured Gidney adder (`FormalRV/Examples/MeasAdder/Proof.lean`)
apply to the same members here through `jacinto_measured_adder_elab`. The paper's adder is that
adder placed on separate addend, target and carry registers (the placement map `jcTri`), with a
new carry tail for the `c_pad` padding bits (`jcCarryTail`). No theorem is proved about the placed
composition yet.

The new gadgets follow Gouzien–Sangouard's figures: the uncontrolled lookup split at the address's
top bit (Fig. 10, `jcLookup`/`jcQROM`), the measured unlookup with a unary register on the low half
of the address and a unary-iteration phase lookup over the high half (Figs. 11–12, `jcUnlookup`),
and the coset initialiser of `c_pad` measured, controlled semi-classical additions of `2^k N` with
a semi-classical comparison (Figs. 6–8, `jcCosetInit`). They are checked numerically on small
registers (`compiler/analysis/system_sensitivity/jacinto_source_cases.ml`, every measurement branch
of the cases it runs), not proved.

The unary-iteration phase lookup is written as a flat loop over its leaves, with the same gates in
the same order as the recursive form. The recursive form needs each leaf to read the caller's
X-measurement records from inside a unit that also writes records, which the Lean reader's record
discipline refuses; in the flat form the measurements and the reads are in one unit. The small-
register check covers both one- and two-level iterations.

The window loops run full windows only, over `numFullExp` and `numFullMul` trips (the window counts
less one, tied to them by `requires`). The last exponent window (4 of 5 bits) and the last
multiplicand window (1 bit) follow their loops as separate calls, in the paper's order and with the
same gates; the full multiplicand windows are in a helper, `jcMultiplyAddFull`, so that each unit
writes its record base first, and each window's Hadamards open `jcMultiplication`, which takes the
window's bit count. The system compiler's span check refused the earlier forms: it cannot bound a
trip whose width is `min(w, remaining bits)`, a loop whose bounds subtract, or the end of a trip's
first call when the step's remaining terms include truncated subtractions; the operation order is
the same in every form.

Open: the coherent action of the placed adder, the lookup–add–unlookup step and the windowed
multiplication; the coset approximation error at `c_pad = 28`; the driver's recycled-window
composition and adaptive readout; factoring success.
