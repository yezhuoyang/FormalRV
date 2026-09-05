# R2 compilation review notes

Reviewed against the preserved snapshot `C:/Users/yezhu/AppData/Local/Temp/FormalRV-CompilationReview2-331e64fce4de44d29015d2941309ef01`. Line references below refer to that snapshot's original files. Other tasks are concurrently correcting the working tree.

## [P1] Symbolic rotations lose sign, target, and their declared synthesis bands

`Examples/Shor/50_Shor.qppm:599-601` distinguishes three operations: a negative rotation about `Z q[base+s]`, a negative rotation about `Z q[base+i]`, and a positive rotation about their joint ZZ. The QEC representation keeps those distinctions at `Examples/Shor/50_Shor.qec:5172-5174`. But `Examples/Shor/50_Shor.sysprog:22278-22280` emits the same opcode three times, each `ppm_rotate angle=pi/2^i - s + 2 magic=tSynth[i - s + 2] rounds=3 bits=tSynth[i - s + 2]*24`. None has a target site or a negative sign.

Witness `qftInv(n=2,base=0)`, inner iteration `i=1,s=0`: QEC requests `-pi/8 Z0`, `-pi/8 Z1`, `+pi/8 Z0Z1`; system lowering makes all three indistinguishable except their start time. An opaque rotation leaf may retain its synthesis as an abstraction, but must still say which unitary it implements. There is no unique unitary an interpreter can reconstruct from the output here. This does not rely on any uncertainty about the exact rotation-angle normalization.

Cause: `compiler/lib/rules2.ml:1627-1633` matches only `rexp,rmagic,rrounds` and discards `rneg,raxis,ranc,rbits`; it calls `mk` without sites. `compiler/lib/sys_ast.ml:348` has no sign field; printer lines 362-365 always print positive. `System/SysProg.lean:229` also has no sign/axis fields in the opcode, so this is not just a display issue. The source's synthesis ancilla and classical record counts `synthAnc` and `synthBits` disappear as well, which violates the explicit resource contract even if the system operation internally owns those resources.

Same emitted loss occurs in `Audit/CainXu2026/80_CainXu2026.sysprog:15386-15388`.

## [P2] Physical corridor bands are mistakenly multiplied by code block width, then discarded unused

`Examples/Primer/01_primer.qec:20-22` explicitly distinguishes `alloc LogicalAncilla[0,1)` (one encoded block) from `alloc ancilla[0,8)` (eight physical corridor ancillas). `Examples/Primer/01_primer.sysprog:139-142` correctly turns the first into 9 qubits, but also turns the second into **72**, requests `ancilla[9:80]`, and immediately releases all 72 without any gate touching them. The seam then allocates independent ancillas beginning at 81. Thus the QEC `with ancilla[0,8)` operand is not the workspace used by the circuit.

The two later five-qubit physical bands in this same `probe` become 45 unused qubits each: system lines 184-185 and 226-227. The 18 explicitly requested physical corridor ancillas become **162** virtual identities, all immediately discarded; these counts are exact local constants, not a parameter-bound approximation. This can reject a feasible VM resource budget and makes the stated corridor resource unrelated to the implementation.

Cause: `compiler/lib/rules2.ml:1090-1108` applies `tiles * code.n` to both `APhys` and `ALogical`; `compiler/lib/qec_ast.ml:119-145` explicitly defines their different units. R2's `MergeOp (tgt,_)` at 1152 discards the merged block's named ancilla band. The physical quantum resources required by lowering may legitimately exceed QEC's resources (e.g. fresh syndrome qubits), but that does not justify changing the unit of this explicit physical allocation or not using the specified seam band.

## Supplemental [P1] The shipped LP2 compiler code is not a logical Pauli basis

`Examples/Shor/50_Shor_LP2.qec:10-13` declares `logX[0]=X0 X1`, `logZ[0]=Z0 Z1`, `logX[1]=X4 X5`, `logZ[1]=Z4 Z5`. Every X/Z pair commutes: the pairing matrix is the all-zero 2x2 matrix, whereas a two-logical-qubit basis requires identity. Moreover logX0 and logX1 differ by the product of the two X stabilizers; they denote the same encoded operator. Likewise for Z. `compiler/lib/code.ml:361-370` is the generator of these declarations; `check_wf` checks their commutation with checks but does not enforce canonical X/Z pairing. The shipped `.sysprog` therefore has no valid faithful interpretation as a compilation of the two independent source qubits into this declared basis.

This is a defect of the compiler-provided Code input and its validation, not evidence that every difference between R2's support and `logX[1]` is a distinct semantic error. In particular, R2's all-six-qubit X frame happens to be equivalent modulo stabilizers to the declared LP2 X representative, so the missing per-logical support in frame lowering is **not** separately counted here. The code must first provide a valid logical basis.

`agent_sys_probe.py` performs an independent text/arithmetic check of these three examples; its JSON output is saved by the coordinating review task.
