# Example compilation pipeline review — 2026-09-04

**Result: 13 concrete findings, including incorrect quantum operations, resource undercounts, parameter-dependent register corruption, and violations of non-data SSA.** These findings concern the current working-tree artifacts. No program, compiler, or specification was changed during this review.

The intended contract used here is: programs and resource specifications remain parametric through gadgets and loops; only data qubits are fixed and reusable; VM-provided ancillas and classical records have fresh, locally zero-based identities. SSA means a single allocation/write per identity; reading a measurement outcome more than once is permitted. A caller may rebase a callee's local resource band, provided all uses and declared widths undergo the same substitution. A physical embedding of classical records above the quantum register is compatible with locally zero-based source indices.

The review covered `Examples` and the canonical CainXu2026, Gidney2025, and GidneyEkera2021 artifacts, tracing suspicious examples into the current OCaml compiler. Explicit `Bad` and draft negative controls are excluded from the findings. It is a counterexample-driven review, not an exhaustive proof that all remaining examples are correct.

**Validation performed.** From the repository root, `compiler/_build/default/bin/main.exe progc --check` reported **22 byte-identical, 0 differ, 0 refused**. Thus the present source-to-PPM problems reproduce in the compiler; old README claims of stale artifacts do not describe this check's current result. Read-only lowering of `30_MeasAdder.qppm` reported `condFlattened=111` and `VIRTUAL RESOURCE VIOLATED`, despite separate `SSA OK`, `ANCILLA SSA OK`, `SCHEDULE OK`, and `CLASSICAL SSA OK` messages. Read-only lowering of `93_PauliCond.qppm` reported success at the compiler's witness, illustrating why one witness does not establish parametric safety.

[reproduce.py](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/ExamplePipelineReview_2026_09_04/reproduce.py) independently checks nine small arithmetic, indexing, timing, and quantum counterexamples using only Python's standard library. [evidence.json](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/ExamplePipelineReview_2026_09_04/evidence.json) records its output. The other findings were established by tracing source and target instructions and their lowering rules. The numerical quantum probe isolates the source-level `w=1` defect; it is not a simulation of the full QEC/system pipeline.

## Findings

### 1. [P1] Z and mixed-axis merges compile to the wrong physical observable

[CainXu QEC, line 23](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.qec:23) requests `Z[LogicData[qz+k+1][0]] Z[LogicalAncilla[k*21][0]]`. The same file declares logical Z on local qubits `0,1,2` and stabilizer `Z[0]Z[3]`. However, [system lines 149–161](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.sysprog:149) prepare the syndrome ancilla with H, use it as the control of every CNOT, and read it in X. This measures an **X product** on the selected supports.

At `n=1, k=0, qz=2`, the requested data factor is `Z[27]Z[28]Z[29]`; the emitted factor is `X[27]X[28]X[29]`. That factor anticommutes with the code's `Z[27]Z[30]` stabilizer. This changes the measured logical observable and can disturb the code space. The Surface declaration itself is not the defect demonstrated here.

Root: [rules2.ml, line 790](C:/Users/yezhu/Documents/FormalRV/compiler/lib/rules2.ml:790) takes the first factor's support and uses it for every factor; the `measure_check` implementation at line 861 always emits the X-check circuit. Mixed-axis merges additionally receive the wrong support on some operands. Compile each factor's declared logical representative and Pauli kind, and check the implemented observable against the Code block.

### 2. [P1] An enclosing placement shift disappears at a gadget call

In Gidney2025, [PPM lines 158–159](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Gidney2025/70_Gidney2025.qppm:158) call `gidneyAddNoCarry` under `shift(dlogBase)`. The corresponding [QEC call at line 2074](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Gidney2025/70_Gidney2025.qec:2074) passes the unchanged `LogicData` register. Following its callees reaches `gidneyFirst` operating on `LogicData[2]`; the source requires `dlogBase+2`.

A small admissible `gLoop1` configuration is `W1=1, w1=m=D=2, expBase=6, dlogBase=8, addrBase=14, ppBase=16, cb=top=20, dim=30`, with `P=1, i=tOff=offL1=0`. The target should be **10**, but is **2**. The shipped `dlogBase=1356` configuration should target **1358**. The same pattern affects the shifted adder in `gQftMeasure`.

Root: [rules1.ml, line 1033](C:/Users/yezhu/Documents/FormalRV/compiler/lib/rules1.ml:1033) puts the embedding in `wire_off`; leaf-factor translation reads it, but the call constructor at line 816 does not pass it. Preserve a data-register view/base through calls, including composed embeddings.

### 3. [P1] Compound measurement-controlled corrections become unconditional

[GE2021 PPM, line 1296](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm:1296) guards the CNOT and final `X(expWire+g)` of `gExpAllMeasure` with `when c[cb+g]`. [QEC lines 1602–1636](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/60_GE2021.qec:1602) measure and decode that record, then emit the entire correction without its outer condition. In particular, line 1636 is an unconditional `frame X[LogicData[expWire+g][0]]`.

For one exponent qubit initially zero, the PPM correction is skipped; the target applies the final X. Even granting correctness of the elementary gate decompositions, this turns the promised cleaned exponent into one. CainXu's T-injection S correction has the same defect: the PPM guard at lines 102–109 is absent from the QEC sequence at lines 52–61.

Root: [rules1.ml, line 899](C:/Users/yezhu/Documents/FormalRV/compiler/lib/rules1.ml:899) explicitly emits compound guarded bodies unconditionally and increments `cond_flattened`. Such a sequence may be useful for an explicitly identified resource bound, but it cannot serve as the semantically equivalent compiled program. Preserve conditional blocks or refuse this lowering.

### 4. [P1] Required logical Y-state preparation is erased

[CainXu PPM, line 82](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.qppm:82) requests `prepare |Y+>`. [QEC line 21](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.qec:21) has only `alloc LogicalAncilla[...]`, and [system line 144](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.sysprog:144) requests nine ordinary ancillas before consuming that port in a merge. The state and its encoded preparation are absent.

The quarter-rotation gadget needs the Y eigenstate; an allocation specifying only a count cannot establish it. This also leaves its preparation cost unspecified. The same issue is visible in Primer's first three preparations.

Root: [rules1.ml, line 957](C:/Users/yezhu/Documents/FormalRV/compiler/lib/rules1.ml:957) lowers `YPlus` to `Alloc` and reports `drops_zero`. Add a state-bearing logical preparation with a code-dependent resource contract and corresponding physical realization. It need not use a T factory.

### 5. [P1] PPM measurement scratch records violate SSA within one gadget

[Primer PPM, lines 19–35](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.qppm:19) writes `m[0]` three times and `m[1]` three times in `probe`, with no intervening scope that creates fresh identities. This already fails before considering calls or loops. The same injected-rotation pattern appears throughout MeasAdder and the paper examples.

The independent census finds **six writes into two slots**. Under the canonical record implementation, which XORs a measurement result into a clean record wire, later writes retain parity with previous outcomes; later guards can consequently read the wrong bit. Treating these names as mutable scratch would also contradict the stated language convention.

Root: [ppmc.ml, line 158](C:/Users/yezhu/Documents/FormalRV/compiler/lib/ppmc.ml:158) constructs literal `m` indices; rotation compilation repeatedly supplies the same small integers. Thread a parametric measurement-record cursor alongside the ancilla cursor, across conditionals, calls, and iterations.

### 6. [P1] Nested PPM loops allocate the same ancilla and start above zero

[Gidney2025 PPM, lines 1937–1941](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Gidney2025/70_Gidney2025.qppm:1937) allocates `anc[0+0+i*0+0+S*6+0]` inside `i<k`, `1<=S<2^(k-1-i)`.

At **k=3**, iterations `(i=0,S=1)` and `(i=1,S=1)` both prepare **anc[6]**, unconditionally. The first allocation also starts at 6 despite this being the start of the local gadget. The shipped `w3=3` makes this case relevant. `gQftMeasure` contains another zero outer pitch (`u*0`).

Root: [ppmc.ml, line 313](C:/Users/yezhu/Documents/FormalRV/compiler/lib/ppmc.ml:313) obtains the body footprint with `eval0`, collapsing a parameter-dependent nested footprint to zero. It also computes `v*width` rather than `(v-lo)*width`. Use a symbolic prefix sum or a proven binder-independent upper bound, and subtract the lower bound in local offsets.

### 7. [P1] A captured loop variable makes the declared T count too small

[Gidney2025 PPM, line 2132](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/Gidney2025/70_Gidney2025.qppm:2132) declares `gLoop1`'s `magicT` as `W1*((w1-1)*((2^i-1)*7)+(D-1)*14)`. The `i` arose in the inner power-product loop; at this location it is captured by the specification's prime-index quantifier.

Set `W1=1, w1=m=3, D=2, P=1, i=0`. The declaration is **14 T states**. The called `powerProduct(3)` alone executes `1+3=4` CCX gates, consuming **28 T states**, before counting the adder. Compatible disjoint layout: `expBase=6, dlogBase=9, addrBase=15, ppBase=18, cb=top=26, dim=40, tOff=offL1=0`. This fails both exact-count and upper-bound interpretations.

Root: [ppmc.ml, line 383](C:/Users/yezhu/Documents/FormalRV/compiler/lib/ppmc.ml:383) multiplies the body count by the trip count and discards the loop binder. That law requires a body count independent of the binder. Use a symbolic sum, or explicitly prove and state a ceiling, with capture-free substitution.

### 8. [P1] T-factory workspace is not rebased with its output port

[CainXu system, lines 228–229](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.sysprog:228) requests a magic state into `ancilla[k*8685+218:k*8685+226]`, but its workspace is the fixed `ancilla[227:1045]`; its release names that fixed band too.

At `qclaInitG(n=2,...)`, both iterations consume the same **819 factory ancilla identities**. The output port and ordinary ancillas correctly shift with `k`. Sequential timing does not make this valid under the required SSA convention.

Root: [sys_ast.ml, line 1020](C:/Users/yezhu/Documents/FormalRV/compiler/lib/sys_ast.ml:1020) rebases `sites` and `consumes` but omits `work`. Apply every relevant renaming/substitution to every resource-bearing field and include factory work in freshness checks.

### 9. [P1] A decoder reads syndrome bits before they are produced

[Primer system, line 143](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.sysprog:143) runs three seam rounds every **4200 ns**. The second bit of each round is measured at local time **4400 ns** (line 163), taking **550 ns**. [Line 165](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/Primer/01_primer.sysprog:165) starts decoding all six bits at **4950 ns**.

The final input is available only at `2*4200+4400+550 = 13350 ns`. The decoder starts **8400 ns early**. The inputs from rounds 1 and 2 do not exist when it starts. This is a concrete decoder dependency failure under the listing's own timing contract.

Root: [rules2.ml, line 940](C:/Users/yezhu/Documents/FormalRV/compiler/lib/rules2.ml:940) constructs the multi-round loop directly, but advances the surrounding clock through only the one body used to construct it before emitting the decoder. Advance by the whole loop duration and verify read readiness against producer completion times.

### 10. [P1] A system loop period depends on its own out-of-scope binder

[PauliCond system, line 9](C:/Users/yezhu/Documents/FormalRV/FormalRV/Examples/PauliCond/93_PauliCond.sysprog:9) says `for 0<=i<n every cst/2^i%2*25 ns`. The period is evaluated before `i` is bound; the declared program parameters are only `n,cst`.

For admissible `n=2,cst=2`, strict evaluation has no `i`. Defaulting `i` to zero gives period **0**, although iteration 1 executes a **25 ns** frame update. This makes the duration/offset expression invalid; the small example need not have a same-qubit collision to demonstrate it. More substantial paper gadgets leak the same kind of expression into their declared spans and following instructions.

Root: [rules2.ml, line 973](C:/Users/yezhu/Documents/FormalRV/compiler/lib/rules2.ml:973) uses the symbolic body duration directly as a fixed period, and line 1030 multiplies it by the trip count. Space already has a binder-eliminating bound in this rule; time needs an appropriate bound or a prefix-sum schedule too. Binder-scope checking should reject the emitted example.

### 11. [P1] CainXu permits a lookup width that writes into QCLA carry storage

[CainXu source, line 321](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.prog:321) constrains `W` only by positivity and `tSize=2^W`. The output layout in [lines 1354–1355](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/CainXu2026/80_CainXu2026.prog:1354) starts at `runBase+pieceCount*pieceLen`, with segment length `gSep` and stride `pieceLen+1`. The leaf at line 1287 writes according to bit index `W-1-j`.

The following configuration satisfies all top-level numerical `requires` conditions, including `cxLayout`:

```text
bits=5, cm=1, N=Ninv=15, gSep=pieceLen=3, lgPiece=1,
wExp=wMul=1, W=8, numWinMul=numMults=6, tSize=256,
nA=5, ehM=4, ehL=1, ehD=8, recSlots=812,
pBase=0, wBase=14, ancZone=28, addrZone=42,
accBase=90, addBase=95, expWire=101, recBase=107,
ctrlWire=113, dim=114.
```

Here `pieceCount=2`, `regWidth=14`; the first target register occupies `[14,28)`. Table bit 7 instead targets `14+6+4*(7//3)+7%3 = 29 = ancZone+1`, the first carry qubit of the following QCLA. Table entries 128 activate that write. The reproduction checks 37 numerical predicates and the out-of-band address.

Add an explicit fit condition, such as `W <= pieceCount(bits,gSep)*gSep` for the intended output layout, and propagate it through callers. Merely checking the overall `dim` misses this inter-register corruption.

### 12. [P1] GE2021's allowed `w=1` calls a gadget outside its parameter domain

[GE2021 source, line 791](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/60_GE2021.prog:791) calls `powerProduct(w//2,...)`. The caller's requirement at line 878 allows `w=1`. However, [line 803](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/60_GE2021.prog:803) unconditionally executes `CX(addrBase,ppBase+1)` even for `k=0`, outside the `2^0=1`-qubit power-product band. Its own specification correctly requires `k>0` at line 912.

Witness: `w=W=1, a=1, addrBase=0, ppLow=1, ppHigh=2, posBase=4, posStride=segLen=segStride=1, cb=5, dim=6, tOff=0, T=Tbar=0`. All caller conditions hold. After preparation and both releases, **q[2] remains 1 with probability 1**, violating the high-band cleanup postcondition. The independent six-qubit branch calculation produces basis states 5 and 37, each with probability 1/2; both have q[2]=1.

Implement the zero-width power-product base case or consistently require `w>=2` in callers. The former fits the existing generic split into half-widths.

### 13. [P2] GE2021's outcome specification names a data-derived index, not its record

[GE2021 source, line 903](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/60_GE2021.prog:903) states `Pr[c[posWire(...,i)]=1]=1/2`. The actual measurement at line 779 writes `c[cb+i]`, and the callee's outcome at line 860 uses that correct record index.

For `w=2,W=1,a=0,addrBase=0,ppLow=2,ppHigh=4,posBase=20,posStride=segLen=segStride=1,cb=30,dim=31,tOff=0,T=Tbar=0`, the stated preconditions hold. Only `c[30]` is written; clean `c[20]` stays zero. The claimed probability is therefore **0**, not **1/2**. Change the caller's outcome expression to `c[cb+i]` and check that specification record reads are backed by the intended producer.

## What these examples imply for the design

The examples identify three concrete obligations to enforce at compilation boundaries:

1. **Preserve quantum meaning:** placement maps, runtime conditions, prepared states, and Code-declared Pauli representatives must survive lowering. A nonzero semantic-loss count must prevent issuance of an equivalence claim; a missing state preparation must not report zero loss.
2. **Bind every resource formula:** summation and prefix sums must retain their binders until eliminated correctly. Resource names need capture-free substitution, fresh local bases, and disjoint per-call/per-trip bands, including factory workspace. Boundary values such as zero half-widths must establish callee preconditions.
3. **Check time and production together:** a decoder's input bits must exist at its start; loop periods must be independent of their own binders; declared spans must cover every iteration. Counts and syntactically ordered instructions do not establish these properties.

These are corrections to contracts exercised by the examples, not reasons to abandon the parametric VM approach.

## Limits of the runtime validation

The existing Python VM CLI could not ingest even `93_PauliCond.sysprog`: `python -m ftq_vm sysprog FormalRV/Examples/PauliCond/93_PauliCond.sysprog -P n=2 -P cst=2 --brief` failed with `ParseError` on its `resource { ... }` line. Thus this review does **not** claim a successful full VM run or a complete bandwidth/backlog audit. The timing counterexample above follows directly from the current listing and its declared holds. The CLI grammar mismatch is an additional integration blocker to resolve before relying on cross-checks of the shipped system artifacts.

Existing working-tree changes were preserved. The only added files are this report, the independent reproduction script, and its evidence output.
