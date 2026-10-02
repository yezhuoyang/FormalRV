# Third-loop arithmetic handoff — 2026-09-10

This continuation proves the actual adjacent `gidneyModAddSub` and
`mxDescending` calls inside `gLoop3Step`. Both child source contracts are
consumed, the parent source guard supplies their layout, and the intermediate
state supplies the readout operand and its fresh physical records. The final
assertion retains the modular sum and clean carry rail and resets the operand.
It is a support theorem for this pair, not the complete step or coherent outcome.

The canonical target remains `Gidney2025/Gidney2025.prog`. No language,
gadget body, program body, numeric definition, `.qppm`, or compiler change was
made in this continuation.

## Proof ownership

- `HoareModAddSubPlacement.source_contract` interprets the actual wrapper
  assumes/ensures and consumes `HoareAddNoCarryPlacement.source_contract`.
  Its `call_lower` follows the actual wrapper and adder bodies. Quantum data
  shift by `helpBase`; measurement records keep their absolute addresses.
- `HoareAdderReadoutChain.readout_source` consumes the parsed X-readout
  `BlockAt` and derives its guard from geometry. `sequence` uses `Triple.seq`,
  the maintained adder record-frame theorem and readout locality to retain the
  sum and clean carries. It accepts an adder contract, which each caller must
  supply from that caller's parsed source row.
- `HoareLoop3AdderReadout.parsed_pair` extracts the two adjacent statements
  from `gLoop3Step`, lowers them, derives layout from the step's actual
  `requires`, consumes the placed subtraction row and supplies the adder
  argument to the shared sequence proof. It has no assumed adder or readout
  implementation. The incoming cell assertion is explicit; the preceding
  lookup still needs to establish it.
- `HoareLoop1AdderReadout.parsed_pair` now uses the same sequence theorem.
  Its public statement is unchanged. 70 lines of duplicated
  state/record handoff proof were removed, so the two callers share one owner.

At helper offset `h`, width `n = ell+1`, and subtraction record base
`s = cb + 2^(2*w3) - 2*w3 - 1`, the pair proves:

```
read=a, target=b, carries=0, records[s,s+ell)=0,
readoutRecords[s+ell,s+2*ell+1)=0
    -- actual shifted subtraction; actual X-readout -->
read=0, target=(a+b) mod 2^(ell+1), carries=0.
```

The proof's source contract and composition dependencies are checked by
`#chain_gate`; `#verify_clean` rejects unproved declarations and custom axioms.

## Repaired source interface

The old `gLoop3Step` row specified an address and zero power-product scratch
on input, then only address preservation and cleanup on output. It omitted
the incoming helper target, fresh carries/flag/records, and every arithmetic
relation for the updated target. Such a row could not establish an arithmetic
loop invariant, even if its cleanup claim were proved.

The repaired row explicitly quantifies the two copied windows `x`, `y` and
helper input `b`, while retaining arbitrary initial address `addr`. It owns
fresh read/carry/flag workspace, all local scratch records and `rslot`.
It preserves the copied windows and address and states the helper result as

```
modAddBackVal(ell, modulus,
  (b + lookupVal(2*w3, ell+1, tOff,
    bitXor(2*w3, addr, y+2^w3*x))) % 2^(ell+1)).
```

This describes the current program's encoded subtraction plus add-back.
It does not silently replace the table by the intended modular product.
The complete step's universal `Block` is still unproved.

Two new geometry conjuncts keep the copied discrete-log window before the
residue band and the copied residue window before the helper band. The
previous record/data separation requirement is retained.

The updated `HoareLoop3RecordGuard.admitted_layout` proves the actual source
guard at `ell=2`, `w3=1`, `j=2`, `k=0`, `dlogBase=0`, `resBase=9`,
`helpBase=12`, `addrBase=24`, `ppBase=26`, `cb=30`, `rslot=38`, `dim=64`.
The concrete scratch partition is lookup `[30,31)`, subtraction `[31,33)`,
readout `[33,36)`, add-back `[36,38)`, persistent record `{38}`.
`rejects_overlap` still rejects scratch base zero. These are guard
regressions, not a claim that the entire step is verified.

## Review findings and remaining work

1. **Full-step composition remains open.** Connect copy/lookup to the new
   pair input, preserve the rest of the step frame, supply the shifted
   add-back call and frame its persistent record, then discharge both final
   copies. The partial pair theorem does not count as a complete parent row.
2. **The outer `gLoop3` row still omits required state.** It must establish
   helper initialization, fresh scratch/persistent records and their
   iteration-by-iteration partition. Its current input cannot supply the
   repaired step contract. The full loop invariant remains work to do.
3. **Table agreement is absent from the outer row.** Unlike `gLoop1`, its
   current `requires` does not constrain the executed `Tanf` words to the
   initial modular-power lookup and encoded multiplication contributions.
   An exponentiation conclusion cannot follow from an arbitrary table.
   Add explicit QParamSpec table obligations at the executed offsets and
   prove their arithmetic relation; do not assume the final output itself.
4. **Final-window bounds need repair.** `gLoop3` requires
   `ell <= W3b*w3`, while each step copies a full `w3` residue window.
   This gives coverage but not an upper bound or zero padding. For example,
   `ell=16`, `w3=5`, `W3b=4` reads through residue word index 19; the stated
   residue value owns only indices 0 through 16, and the minimum allocated
   residue/helper spacing is 18 words. These parameters illustrate the
   mismatch; they are not claimed to be a checked whole-program instance.
   Choose clipping or explicit padded storage in the actual program, then
   update its cost and caller proofs together. The analogous discrete-log
   window bound must connect `W3a*w3` to the stated `D`-bit input.
5. **Support is not coherent phase preservation.** Fixed source binders allow
   arbitrary spectator matrices, but do not relate off-diagonal terms between
   different `x/y/b` values. X-readout and the wrap record require correlated
   phase assertions and their later correction. Reuse the existing coherent
   lookup, measured-uncompute and vent interfaces.
6. **Old cost-witness prose is still misleading.** The historical
   `gLoop3Step_column_is_satisfiable`/`gLoop3_column_is_satisfiable` theorems
   prove `SpecCost`, not semantic guard admission. Their names/documentation
   must not be read as a nonvacuity or correctness result.
7. **Avoid duplicated caller-specific handoffs.** The first and third loop
   now share the adder/readout sequence proof. Additional shifted callers
   should use that owner rather than copy another proof of the same frame
   partition and reset behavior.
8. **Validation metadata had stale top-level fields.** The preceding manifest
   kept a constant-adder scope and an older Gidney source hash at its top,
   despite a newer active modular-wrapper entry. The current checkpoint
   refreshes those summary fields and preserves earlier entries as history.

The inventory is unchanged: GE2021 **33/0**, CainXu **50/22**, Gidney2025
**50/5** (reachable gadgets / missing source rows). No previously absent row
was added here. Complete recursive implementation/use and Gidney's full
coherent outcome remain open. These findings concern the formal source;
they do not by themselves establish a defect in the published paper.

## Validation

Targeted checks passed for placed subtraction, the shared sequence, the
parsed third-loop pair and the refactored first-loop pair. The final refreshed
`Audit.Hoare` passed **4,532 jobs**, exit 0, after refreshing 36 reachable
Gidney source readers. All 46 selected frozen input hashes match.
`loop3-arithmetic-source-preservation.log` checks parsed gadgets, programs and
numeric definitions; `loop3-arithmetic-existing-source-preservation.json`
checks every other source region and the unchanged resource column.
The checked source survey also passed. See `loop3ArithmeticHandoff` in
`FullChainValidation.json` and `loop3-arithmetic-validation-status.json`.

The shared-sequence first attempt failed on a decidable literal hidden behind
a local abbreviation; making `0 < 3` explicit fixed it. Its second check and
all subsequent caller/aggregate checks passed. No failure was bypassed with
an axiom, `sorry` or an assumed implementation.
