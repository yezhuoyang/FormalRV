# Lookup local quantum compiler certificates

This milestone proves quantum compilation of every local component of the
saved `Examples/Lookup/Lookup.prog` / `Lookup.qppm` recursive gadget
`unaryQROMSegCoh`. The components are the Toffoli prefix, the CX between the
recursive calls, the measured cleanup suffix, and the complete table-selected
leaf loop. It does **not** yet assemble these into an all-depth recursive
quantum certificate or a whole-program source-specification transport theorem.

The source and target are independently parsed by `ClosedQromData`. New kernel
pins cut the source at the same retained calls as the existing target spine.
No replacement source algorithm or assumed target quantum equation is input.

## Reuse and the actual proof boundary

`LocalGateMergeForms` supplies symbolic normal forms of the existing merger for
H, X, CX, and CCX. The CCX theorem accounts for its actual Clifford merge; the
quantum argument continues to use the existing checked run and primitive gate
certificates. Syntactic merger normalization does not waive the run check's
evaluated operand distinctness requirements.

`GuardedProductionDraft.normalize` reuses `AllocatedNormalization.normApp`.
It preserves the source execution, actual allocated channel and returned
record map, retained guards, frame/resource obligations, and approximation
bound. Its fragment check remains an explicit generated condition.

Cutting a saved instruction spine before a retained call introduces a terminal
`nop`. The local draft now obtains the same shape through a proved
`AllocatedAssociation.Shape`; it does not demand a false raw syntax equality
between the terminated cut and the unterminated normalized run.

The local adapters compare the actual saved block's allocated circuit against
the certified lowering, including each conditional frame correction. The
comparison is proved, not passed as a semantic assumption. Incoming private
record bindings and caller placement remain arbitrary.

## Discharged interfaces

| Component | Ancilla reservation | Private allocator records | Public writes | Lowering error |
| --- | ---: | ---: | ---: | ---: |
| Prefix | 21 | 63 | 0 | 0 |
| Middle CX | 3 | 9 | 0 | 0 |
| Measured suffix | 15 | 45 | 1 | 0 |
| Complete leaf loop | `3*W` | `9*W` | 0 | 0 |

Private allocator records include preparation resets. They are not the same
column as the explicit `m[...]` outcomes. All reservations remain explicit;
the local interfaces accept arbitrary incoming counters for composition.
These local interfaces do not replace the separate zero-origin SSA checks.

`QromLocalQuantum.front_packet`, `middle_packet`, and `suffix_packet` construct
`ScopedGuardedPacket.Packet` values from scalar bounds and wire separation.
They return the actual source execution and target allocation, clean-resource
requirements, local frame guarantee, continuity bounds, and zero lowering
error. The suffix explicitly proves that its correction cannot overwrite its
public controlling outcome. Its retained guard is that actual outcome index.

`QromLeafQuantum.packet` covers the entire source leaf loop and its actual
saved target. Width, table contents, segmented destination expressions, caller
placement, and incoming record bindings remain parametric. The source and
target retain their loop and parameter branch. Per-iteration admission is
reused through the existing loop theorem; no finite collection of widths or
table values substitutes for the universal proof.

The leaf loop reserves three ancillas and nine physical record slots per
iteration, including the branch that is skipped. Its proof derives the
positions `base + 3*k` and `recordStart + 9*k` and checks the final capacities.
It handles zero iterations as well as positive widths.

## Approximation and remaining work

Zero is the **local compiler error** for these Clifford+T components. It is
not a claim that an input algorithm or input specification has zero error.
The packets retain their continuity and resource-map bounds for the existing
source-specification transport, whose written budget is

```
compiler error + continuity bound * source error.
```

The new work does not discharge every source-spec transport condition or
generate a newly fully verified `.qppm` program. The remaining semantic work
is to assemble the two recursively produced child packets with these local
packets at every depth, discharge their cross-call support and interval
conditions, and apply the existing source-spec transport to the resulting
whole-program certificate. Whole Examples/Shor coverage, corpus-wide private
SSA/capacity admission, and remaining saved resource-row proofs are still open.

The aggregate `QromQuantumBlocks` includes the previous `BackwardClassical`
milestone. Fresh build and source-provenance evidence is stored under
`QromQuantumBlocksEvidence/`.

The final build passed **4,205 jobs**. All **416 tracked declarations** were
accepted, including **39 new declarations**. All **21 Python audit tests** passed.
The source check covers **878 inputs**, including **862 Lean modules** and
**11 stamped readers**, with no hash mismatches, missing/rejected exports,
unrecorded dependencies, or unresolved paths. The build follows the fresh
snapshot. The source check completed at `2026-09-10T19:43:06Z`.
