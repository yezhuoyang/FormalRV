# Source to PPM review notes

## Confirmed: reversed gadget calls receive zero resource cost

`Examples/Grover/Grover.prog:52-54` calls `andChain`, applies CZ, then uncomputes
`andChain`. `Examples/Grover/ex_Grover.qppm:27` and `:51` preserve those calls, but
the compiled `spec mcz` at line 451 declares
`magicT: 7+(n-2-1)·7`, exactly the cost of **one** call.

Set `n=3, anc=3` (and e.g. `rec=4` for the complete example). Each direction is one
Toffoli and the emitted forward body has seven unconditional `prepare |T>` leaves.
Thus the two directions require **14 T states**, while the compiled contract says
**7**. The complete one-iteration program likewise declares 14 instead of 28.

Root: `compiler/lib/ppmc.ml`, `counts_with`'s `Call` arm, looks up the raw name;
`!rev!andChain` is absent from the memo and the fallback is `zero_counts`.
The marker is preserved by the parser/printer, but no reversed gadget definition is
generated. This is reproducible in current OCaml output, not merely an old artifact.

The unsupported inverse also has an important semantic limit: Lean
`Descent/CoherentPPM.lean:1044` looks up that raw name and its missing-name branch
returns no events. Granting all other leaves correct, `mcz(3,3)` on basis data
`q0=q1=1,q2=0`, carry `q3=0`, should finish with carry zero; dropping the inverse
leaves carry one. That is a witness for the event consumer if its refusal report
is ignored. `QParamPPM/ToCirc.lean:349` instead keeps the unresolved call and
refuses; current OCaml R1 explicitly refuses inverse lowering. Do not report this
as a successful current OCaml QEC compilation that silently omits uncompute.

## Confirmed: conservative conditional counts are advertised as exact

`Examples/PauliCond/93_PauliCond.prog:52` correctly declares `popc(n,cst)` for its
conditional X count. Its compiled `.qppm:24` declares `frame:n, bound:exact`.
At admissible `n=4,cst=0`, it executes **zero** frame updates but declares exactly
**four**; at `n=3,cst=5`, it executes two but declares exactly three.

Root: `counts_with` sums both `Ite` branches (explicitly documented as a ceiling),
while `progc.ml:414-415` selects `exact` merely because the gadget graph is not
recursive. An upper bound is defensible; calling it exact is false. This is separate
from the earlier free-loop-variable undercount.

## Design mismatch requiring a decision: synthesis span scope

`Examples/Primer/01_primer.qppm:191-193` gives all three rotations in `rungCell`
the same `anc[0,synthAnc[e]) c[0,synthBits[e])`; `ppmc.ml`'s `ppm_rot_synth`
hardcodes those bases and the resource cursors charge zero for synthesis.
At `k=1`, all three use `e=4`.

The owning syntax documentation `QParamPPM/Ast.lean:271-283` explicitly calls these
**ranges naming which sites**, and explains that counts cannot detect two rotations
in the same loop body using the same sites. Under that contract, nonempty bands
overlap. Current `rules2.ml` deliberately reinterprets them as private zero-based
opcode scopes. That interpretation would avoid the collision but contradicts the
syntax contract. Treat this as an unresolved language/consumer contract mismatch,
not as a proven current physical overwrite.

## Independent positive checks

`agent_prog_probe.py` constructs quarter-rotation and T-injection **branch Kraus
operators** from prepared `|Y+>`/`|T>` states and actual Pauli projectors, sums every
outcome, and composes the dictionary recipes. X, H, CX, CCX, plus Rz and controlled
Rz at k=0,1,2,3,5 agree with standard gate channels within 8e-15. This tests the
primitive recipes and signs, not artifact byte identity. For depths >=4 it treats
the opaque `ppmrot` as its declared ideal rotation; it does not validate a physical
synthesis implementation. It also assumes distinct fresh injection records, so it
does not excuse the old artifacts' already reported record-reuse bug.

`agent_prog_probe.json` records the results and SHA-256 digests of the two artifacts
used for the accounting counterexamples. No program or compiler code was edited.
