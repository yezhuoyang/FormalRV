# Second compilation review — 2026-09-04

**The reviewed artifacts are not equivalent across all compilation stages. This pass found eight additional compilation issues and one invalid compiler-provided Code block.** The findings below are separate from the thirteen in the first review. The split finding includes an explicitly isolated channel counterexample; it is not presented as a simulation of the entire currently incorrect physical merge circuit.

The review follows the intended language contract: gadgets and loops remain parametric; data qubits can be reused; VM-provided resources have fresh identities starting at zero in each local allocation scope. Calls may relocate those identities, but must preserve their widths and all references. A measurement result's identity must survive relocation even when a later gadget reads it.

Scope: canonical examples under `Examples`, `Audit/CainXu2026`, `Audit/Gidney2025`, and `Audit/GidneyEkera2021`; negative controls and drafts were excluded. No compiler, example, or specification was edited by this review. Files added in this directory are reports and reproduction artifacts.

## Version and validation record

Other tasks were editing the compiler during this review. A 149-file snapshot, including the executable and the relevant examples and compiler source, was captured at approximately **20:59 PDT, September 4**. It is preserved in [reviewed_snapshot.zip](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/reviewed_snapshot.zip), with a [SHA-256 manifest](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/reviewed_manifest.json). Compiler line numbers in the findings refer to that snapshot; current compiler lines may have moved.

At the **21:11 PDT** recheck, all reviewed `.prog`, `.qppm`, `.qec`, and `.sysprog` files still matched the snapshot. Eight compiler files, including the executable, had changed. Details are recorded in [recheck_status.json](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/recheck_status.json).

- The current executable's `progc --check` reported **22 byte-identical, 0 differ, 0 refused**. [Complete log](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/current_progc_check.log). This establishes artifact agreement with the compiler, not semantic correctness.
- The captured compiler successfully emitted both stages for the cross-gadget and recursive lookup probes. Its checkers reported the failures below. The independent address calculations corroborate those reports.
- Repeating those probes with the newer executable still emitted the offending QEC addresses. Its R2 then refused the cross-gadget probe because a Y preparation could not resolve its allocated block; the lookup invocation raised `Match_failure("bin/main.ml", 364, 27)`. These evolving failures are recorded as validation limits, not counted as additional investigated findings. [Current cross-gadget log](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/current_crosscall.log), [current lookup log](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/current_lookup.log).
- Independent tests of the canonical system artifacts were rerun successfully at the recheck. Thus their reported defects remain in the reviewed files; this report does not claim that the newer executable successfully regenerated all system artifacts.

## Findings

### 1. [P1] QEC → system: symbolic rotations lose their sign and operands

[Shor PPM, line 599](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Shor/50_Shor.qppm:599) distinguishes three rotations: negative Z on `base+s`, negative Z on `base+i`, and positive ZZ on those two operands. [QEC, line 5172](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Shor/50_Shor.qec:5172) preserves those distinctions. [System, line 22278](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Shor/50_Shor.sysprog:22278) emits three identical `ppm_rotate` instructions, apart from their times, with **no target and no negative sign**.

For `qftInv(n=2,base=0)`, iteration `i=1,s=0`, the QEC operations are `-pi/8 Z0`, `-pi/8 Z1`, and `+pi/8 Z0Z1`. The system program cannot distinguish them. This prevents a VM from knowing which unitary to implement, independently of any convention about rotation-angle normalization. The same loss appears in [CainXu system, line 15386](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.sysprog:15386).

Root: captured `compiler/lib/rules2.ml:1627–1633` discards `rneg`, `raxis`, `ranc`, and `rbits`, and constructs an operation without sites. `sys_ast.ml:348` lacks a sign field, and its printer always prints positive. The declared synthesis ancilla and classical resource quantities also disappear; the replacement `bits=` is a decoder-load formula, not preservation of `synthBits`.

Required correction: a parametric VM rotation must carry its signed angle, complete Pauli operands, and the explicit synthesis-resource contract. Keeping synthesis opaque is compatible with the design; erasing which operation it denotes is not.

### 2. [P1] PPM → QEC: a measurement result loses its identity across gadget calls

In Gidney2025, [mxDescending, line 419](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Gidney2025/70_Gidney2025.qppm:419) writes logical outcomes to `c[cb+k]`. [ventCorrectAt, line 510](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Gidney2025/70_Gidney2025.qppm:510) later consumes those outcomes at `c[mBase+stride*b]`. The actual cleanup chain connects these gadgets through `gUnloop3Step` and `gUnloop3HalfA` at lines 349 and 372–373.

R1 maps a producer's logical result to a fresh three-bit transversal parity band: [QEC, line 51](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Gidney2025/70_Gidney2025.qec:51) writes `c[k*12+9,k*12+12)`. But [the consumer, line 102](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Gidney2025/70_Gidney2025.qec:102) retains the original source index and a one-bit width. It is then shifted again by the consumer's fresh output cursor.

The [minimal extracted probe](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_ppm_crosscall.qppm) calls `mxDescending(1,0,1,40)` followed by `ventCorrectAt(40,1,1,1,1)`. Source producer and consumer both name **c[40]**. The target produces **c[9,12)**, then reads **c[52]**, which has never been written. The captured compiler reports exactly `c[52] READ UNWRITTEN`, with `condFlattened=0`; this is independent of the first review's lost compound conditions. [Probe log](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_ppm_crosscall.log). The newer compiler's [QEC output, line 57](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/current_crosscall.qec:57) retains the defect.

Root: captured `rules1.ml:294–300` falls back to an unrelocated single-bit selector when the source slot is absent from the current gadget's map. Each gadget starts with an empty map, and the call interface does not transport input/output result selectors.

Required correction: pass an explicit result handle or a source-to-target result map across calls, including the decoding parity width. An incoming result must refer to its producer's allocation, not be rebased as a new consumer output.

### 3. [P1] PPM → QEC: recursive calls overlap their parents' resource bands

[Lookup PPM, line 168](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Lookup/40_Lookup.qppm:168) calls `unaryQROMSegCoh(d-1,...)` and then allocates more resources. [The QEC call, line 235](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Lookup/40_Lookup.qec:235) gives the child bases `ancilla=144`, `LogicalAncilla=21`, `syndrome=1320`, and `c=63`. Immediately afterward, the parent allocates logical ancilla 21 and physical ancillas `[144,152)`, writes syndrome `[1320,1392)`, and writes classical bits `[63,66)`.

At **d=2**, the child executes its nonempty d=1 body. Its local-zero resources translate to those same parent bases: the child's initial syndrome `[1320,1368)` overlaps the parent, and both write **c[63,66)**. This violates SSA even though each individual gadget begins locally at zero.

An admissible full-program witness is `d=2,W=1,addrBase=0,ancBase=2,posBase=4,posStride=1,ctlW=5,dim=9,T[0..3]=0`; the source sets `cb=ctlW+1=6`. [The witness file](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_ppm_lookup_witness.qppm) is the captured canonical example with only that witness added. [Its log](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_ppm_lookup_witness.log) reports overlapping bands, repeated classical writes, and `ancilla[8685] ALLOCATED TWICE`. [The newer QEC, line 257](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/current_lookup.qec:257) still has the same embedded bases.

Root: captured `rules1.ml:1113–1130` lowers recursion using a zero-width self-call stub. Lines 1150–1169 then multiply the final local totals by `d`, without reallocating any call sites. Moreover, this gadget has **two** recursive children, at PPM lines 168 and 192, and a nonempty lookup base case. Its resource recurrence is not the assumed single-child, zero-base `W(d)=d*local`.

Required correction: solve the actual resource recurrence, including the branches and base case, and use the solved child footprint when assigning every call's band. Changing a gadget header after lowering cannot repair addresses already embedded in its body.

### 4. [P1] QEC → system: reusable logical reset destroys the encoding

[Primer's source mz, line 138](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.prog:138) measures a data qubit and conditionally applies X; its postcondition is `|0>` on that reusable data qubit. [PPM, line 420](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.qppm:420) and [QEC, line 585](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.qec:585) retain that logical operation.

[The system body, line 2420](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.sysprog:2420) instead individually measures physical Z on the first three qubits of the Surface block, decodes their parity, and applies an X frame if needed. There is no quantum recovery or re-encoding afterward. Individual physical measurements reveal more than the joint logical-Z outcome and destroy X stabilizers.

An independent nine-qubit calculation prepares **the actual Code block's encoded |0_L>** from its stabilizer projectors and executes those three physical measurements, summing all outcomes. After the emitted correction, fidelity with the required encoded zero is **1/4**, and the declared stabilizer **X1X2 has expectation 0 rather than +1**. In this witness the logical parity is already zero, so the conditional X does not repair anything. [Calculation](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/reproduce_channels.py), [results](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/channel_evidence.json).

Root: captured `rules2.ml:1290–1350` lowers `MeasLogical` as individual support measurements. That can implement a destructive terminal readout, but not this reset contract. The data block must remain encoded for reuse. Provide a nondestructive logical measurement or an explicit, resource-accounted encoded reset/recovery after destructive readout.

### 5. [P1] QEC → system: split inserts an additional correction that changes the PPM channel

The single-Z rotation fragment in [Primer PPM, line 27](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.qppm:27) prepares Y+, measures ZZ, measures X on the ancilla, and applies its specified Z corrections. [System line 216](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.sysprog:216) adds **X on the data**, controlled by the merge outcome. The source's two Z corrections are still present at system lines 222–223.

To isolate this rule from the already reported wrong merge observable and missing Y preparation, grant the preceding operations their intended meaning. Start the data in |0>, prepare Y+, measure ZZ with outcome s, and measure the ancilla in X with outcome t. The PPM corrections `Z^s Z^t` preserve zero probability of data=1. Insert the emitted **X^s** after the ZZ measurement and that probability becomes **1/2**. A trailing Z sign correction does not alter this witness. The independent calculation is in [reproduce_channels.py](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/reproduce_channels.py).

Root: captured `rules2.ml:1356–1398` applies the conjugate Pauli to the first operand based on merge parity. Anticommutation alone does not justify that extra operation. No corresponding change to the data's logical interpretation or to the source PPM corrections is emitted.

This is an **isolated lowering-rule counterexample under correct preparation and correct logical measurement**, not a numerical simulation of the whole present surgery implementation. Fixing those earlier defects alone would still leave this channel mismatch. Derive the split instrument and any frame convention together, and verify the combined merge/split channel against the source Pauli measurement.

### 6. [P1] Source → PPM: inverse gadget calls are charged zero resources

[Grover source, line 52](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Grover/Grover.prog:52) computes `andChain`, performs CZ, and uncomputes `andChain`. [PPM line 27](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Grover/ex_Grover.qppm:27) and line 51 retain the forward and `!rev!andChain` calls. However, [the mcz resource at line 451](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Grover/ex_Grover.qppm:451) charges only `7+(n-2-1)*7` T states.

At **n=3,anc=3**, each direction is one Toffoli with seven T-state consumptions in the compiled recipe: **14 total, declared 7**. For a complete one-iteration Grover program, the same error produces **14 declared instead of 28** T states. These are undercounts, not conservative bounds.

Root: captured `compiler/lib/ppmc.ml`, `counts_with`'s `Call` arm, looks up the raw `!rev!andChain` name in the ordinary gadget memo. That name is absent, so the fallback is `zero_counts`.

Required correction: account for inverse calls using a specified inverse implementation and its resource contract; refuse unresolved calls instead of charging zero. The current OCaml R1 explicitly refuses inverse lowering. This finding does **not** claim that a successful current OCaml QEC compilation silently drops the inverse. The unsupported inverse's separate Lean-consumer behavior is documented in [agent_prog_findings.md](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_prog_findings.md).

### 7. [P2] Source → PPM: conditional upper bounds are labeled exact

[PauliCond source, line 52](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/PauliCond/93_PauliCond.prog:52) counts conditional X operations using `popc(n,cst)`. [The PPM resource, line 24](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/PauliCond/93_PauliCond.qppm:24) instead declares `frame:n, bound:exact`.

At admissible **n=4,cst=0**, the body executes **zero** frame updates, but the contract says **exactly four**. At n=3,cst=5 it executes two and declares exactly three. The quantum transformation can be correct while its generated resource specification is false.

Root: `counts_with` adds both `Ite` branches as a ceiling, while captured `progc.ml:414–415` selects `exact` simply because the call graph is nonrecursive. Exactness must follow from the counting rule, not absence of recursion. Preserve the predicate-dependent count or mark the result as an upper bound.

### 8. [P2] QEC → system: physical ancilla counts acquire an extra code-width factor and are unused

[Primer QEC, line 20](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.qec:20) distinguishes one **logical** ancilla block from eight **physical** corridor ancillas. [System lines 139–142](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.sysprog:139) expand the logical block to nine physical qubits, but also expand the eight physical ancillas to **72**, request them, and immediately release them without using them. The merge then allocates separate workspace.

The later two physical bands of size five become 45 unused qubits each. In this one `probe`, **18 explicitly specified physical ancillas become 162 unused virtual identities**. This is a unit error and disconnects the stated seam workspace from the physical implementation; it can also inflate VM demand.

Root: captured `rules2.ml:1090–1108` multiplies both `APhys` and `ALogical` allocations by `code.n`, despite their distinct units in `qec_ast.ml:119–145`. `MergeOp(tgt,_)` at line 1152 discards the named ancilla band. Extra syndrome workspace can legitimately be needed, but does not justify multiplying an already physical quantity or ignoring the explicitly supplied corridor.

Required correction: preserve physical versus logical allocation units and bind the emitted seam circuit to its declared workspace. Any additional physical workspace should be separately and explicitly specified.

## Additional Code-generation defect

### 9. [P1] The supplied LP2 logical operators do not encode two Pauli pairs

[Shor LP2 QEC, lines 10–13](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Shor/50_Shor_LP2.qec:10) declares `X0X1`, `X4X5` as its logical X operators, and `Z0Z1`, `Z4Z5` as logical Z. Their X/Z anticommutation matrix is **[[0,0],[0,0]]**, whereas two independent logical qubits require **[[1,0],[0,1]]**. In particular, each purported logical X commutes with its own logical Z. The two X representatives are also equivalent modulo the X stabilizers; likewise the Z representatives.

Captured `compiler/lib/code.ml:361–370` generates these declarations. `check_wf` checks commutation with stabilizers but does not require canonical logical X/Z pairing. The captured compiler accepts the example. A faithful interpretation of two independent source qubits in this declared basis is therefore unavailable.

This is a compiler-provided Code generation/validation defect, rather than a newly introduced operand change between PPM and QEC. Validate logical independence and the full symplectic pairing as well as stabilizer commutation. The [independent artifact probe](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_sys_probe.py) computes the matrix directly from the Code block. No separate all-sites-frame defect is inferred from this invalid basis.

## What did pass, and reproduction

Independent branch-channel calculations for **14 primitive cases** passed: X, H, CX, CCX, and Rz/controlled-Rz for k=0,1,2,3,5. The maximum numerical error was below **8e-15**. These calculations construct measurement branches and compare against standard gate matrices; they do not use artifact byte equality as their semantic test. [Probe](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_prog_probe.py), [results](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_prog_probe.json).

Those positive checks cover the primitive dictionary recipes with fresh records. At synthesis depths they treat opaque PPM rotations as the declared ideal rotation. They do not verify synthesis, parametric loop/call composition, or QEC/system correctness.

To reproduce against the saved version, extract `reviewed_snapshot.zip` into a separate directory. If that directory is `SNAPSHOT`, run the following from this report directory, substituting its actual path:

```text
python reproduce_channels.py --repo SNAPSHOT
python agent_sys_probe.py SNAPSHOT/FormalRV
SNAPSHOT/compiler/_build/default/bin/main.exe qec agent_ppm_crosscall.qppm -o replay_crosscall.qec
SNAPSHOT/compiler/_build/default/bin/main.exe qec agent_ppm_lookup_witness.qppm -o replay_lookup.qec
```

The first two scripts use only Python's standard library. `agent_prog_probe.py` additionally uses NumPy. The compiler's `qec` command emits both `.qec` and adjacent `.sysprog`; the saved probe logs show the original outcomes.

One remaining contract ambiguity is documented separately in [agent_prog_findings.md](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CompilationReviewRound2/agent_prog_findings.md): the syntax describes synthesis ancilla/record spans as site ranges, while current R2 treats them as private opcode scopes. This review does not count repeated zero-based synthesis spans as a proven physical SSA violation until that scope contract is consistent.

The strongest recurring design requirement exposed by these examples is that gadget interfaces must carry **resource units, ownership, result identity, and logical state guarantees**, together with parametric widths. Local zero-based indexing and successful count checks alone do not establish those properties. This remains a counterexample-driven review, not a proof of correctness for the rest of the corpus.
