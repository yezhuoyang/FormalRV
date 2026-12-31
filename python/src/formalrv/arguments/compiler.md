# The compiled program still finds the answer

The program `DJ.prog` asks an oracle one question and reads the hidden mask a. Compilation rewrites it three times: gates become measurements of Pauli products (`.qppm`), each measurement becomes a surgery on blocks of a code (`.qec`), and each surgery becomes timed operations on physical qubits (`.sysprog`). In Lean every one of these files has a meaning of its own. The theorems below say what each rewriting preserves, and end with the statement about the `.qec` file.

program: FormalRV/Examples/Primer/primer.prog
program: FormalRV/Examples/DJ/DJ.prog
program: FormalRV/Examples/DJ/DJ.qppm
program: FormalRV/Examples/DJ/DJ.qec
program: FormalRV/Examples/DJ/DJ.sysprog
given: `n = 2  \text{input qubits, and the mask } a = 1`
given: `\text{every logical qubit is a block of the surface code } [[9, 1, 3]]`
given: `\text{the qubits begin as the code words of } |0…0⟩`
claim: `Pr[ \text{DJ.qec records } a ] = 1`
open: The theorems about the files `DJ.qppm` and `DJ.qec` are for n = 2 and a = 1, because Lean computes with the files there; `done.check()` asks for the same about a compile of your own. The rules that they use, and the theorems about `DJ.prog`, hold for all sizes.
open: The meaning of a `.qec` is ideal: no operation fails, and the decoder is given checks that agree. What faults do is on the page of `done.noise()`.
open: There is no theorem that a `.sysprog` does to the qubits what its `.qec` says. The theorems of that layer are about time and resources, and the resource VM checks every listing.
open: That the last theorem's hypotheses hold for a listing is checked by the compiler, which is written in OCaml, not in Lean.

## The program: `.prog`

The specification stands below the program in the same file. The first two lines are what one proves by hand; the others follow from them.

### The oracle writes a phase
theorem: FormalRV.QParamSpec.CorpusPrimer.djOracle_correct
shows: `|x⟩|−⟩ ↦ (−1)^{a·x} |x⟩|−⟩   \text{with } a·x = a_{0}x_{0} ⊕ a_{1}x_{1} ⊕ …`
at: prog djOracle
X|−⟩ = −|−⟩. So a CNOT from wire i changes nothing on the target and gives the minus sign to the terms with $x_i = 1$. The proof is an induction on the number of wires.

### The state at the end
theorem: FormalRV.Examples.DJ.djC_channel
shows: `|0…0⟩ ↦ |0…0⟩|−⟩   \text{and the record holds } c = a`
at: prog dj
The Hadamard gates before the oracle make every x, those after it add up the signs, and only |a⟩ is left. The measurement writes it down and resets the qubits.

### The specification: the state
theorem: FormalRV.Examples.DJ.djC_correct
shows: `\text{from } |0…0⟩ \text{ the program ends in } |0⟩_{q[0,n)}|−⟩_{q[n]}`
at: prog dj
The lines `assumes` and `ensures`, for every n and a.

### The specification: the outcome
theorem: FormalRV.Examples.DJ.djC_outcomes
shows: `Pr[ c = a ] = 1`
at: prog dj | measure
The line `outcomes`, for every n and a.

### The specification: the resources
theorem: FormalRV.Examples.DJ.Resource.dj_specCostOK
shows: `\text{Clifford gates} = 3n + 2 + |a|,   \text{measurements} = n`
at: prog dj
|a| is the number of ones in a: the oracle has one CNOT for each. Lean counts on the program as it is written, with its loops.

## Gates become measurements: `.qppm`

On a code one can measure Pauli products, so the first compiler turns each gate into rotations $e^{−iπP/4}$ about products P of Pauli operators, and each rotation into measurements with an extra qubit.

### One rotation, by two measurements
theorem: FormalRV.QParamPPM.GenericQuarterProduction.quarterCommand_channel
shows: `|ψ⟩|Y+⟩ ↦ e^{−iπP/4}|ψ⟩   \text{by measuring } P⊗Z \text{ and } 1⊗X`
at: qppm djOracle | prepare |Y+> -> anc[3·i] | measure Z q[i] X q[n] | measure X anc[3·i] -> | when m[6·i]: | when m[6·i+1]: | frame Z q[i] X q[n]
Both results are random, and each result 1 leaves an extra factor P. The two lines `when … frame` take it away again, in software. The state of the extra qubit afterwards no longer matters.

### A run of gates
theorem: FormalRV.Descent.Passes.compiled_run_lowers
shows: `⟦ \text{compiled run} ⟧ρ = ⟦ \text{gates} ⟧ρ   \text{on the program's qubits}`
at: qppm program
A Hadamard gate is three such rotations, about Z, X and Z, and the same for the other gates. Rotations about the same product are merged when nothing between them objects.

### A whole program
theorem: FormalRV.Descent.Passes.ground_endpoint_truncate
shows: `|tr(O ⟦ \text{compile } p ⟧ρ) − tr(O ⟦ p ⟧ρ)| ≤ ε   \text{for observables } O \text{ of the data}`
Loops, calls and branches on a result are treated here too. The error ε comes from rotations by small angles that are left out; a program without such rotations has ε = 0.

### `DJ.qppm` is what the rules give
theorem: FormalRV.Examples.DJ.GroundEndpoint.program_is_the_compilation
shows: `\text{compile}(\text{DJ.prog}) = \text{DJ.qppm}`
at: qppm program
Lean reads both files and runs its own copy of the compiler's rules, so nobody has to trust the compiler that wrote the file. Another theorem does the same for the gadgets.

### `DJ.qppm` means `DJ.prog`
theorem: FormalRV.Examples.DJ.GroundEndpoint.dj_artifact_means_source
shows: `tr(O ⟦ \text{DJ.qppm} ⟧ρ) = tr(O ⟦ \text{DJ.prog} ⟧ρ)`
at: qppm program
For every observable O of the three qubits and the two recorded bits: no measurement on them can tell the two files apart. All gates here are Clifford gates, so the error is zero.

### Result by result
theorem: FormalRV.Examples.DJ.LinkedMeanings.dj_branches_mean_source
shows: `∑_{\text{results}} tr(O ρ_{\text{results}}) = tr(O ⟦ \text{DJ.prog} ⟧ρ)`
at: qppm program
The next compiler looks at a program as a list of branches, one for each sequence of results. Their sum is the state of the line before.

## Measurements become surgeries: `.qec`

Each logical qubit is now a block of nine qubits with eight checks. The measurement of a product of logical operators joins blocks for some rounds and separates them again.

### What the code must satisfy
theorem: FormalRV.Compile.Passes.QecSemantics.codeModel_laws
shows: `P̄^{2} = 1,   P̄^{†} = P̄,   P̄ S = S P̄   \text{for every check } S`
at: qec mz | merged1
The logical operator $P̄$ is a product of Paulis on the qubits of the blocks. Lean checks these laws by computation, for the code in the header of the file.

### Merge
theorem: FormalRV.Compile.Passes.QecSemantics.merge_phase
shows: `ρ ⊗ |+⟩⟨+| ↦ ∑_{b} Π_{b} ρ Π_{b} ⊗ |+⟩⟨+|   \text{with } Π_{b} = \frac{1 + (−1)^{b} P̄}{2}`
at: qec mz | alloc ancilla[0,1) | prepare | merged1
An extra qubit in |+⟩ is joined to the blocks. The new check $P̄⊗X$ has the result b, the value of $P̄$, and gives it again in every further round.

### The rounds in between
theorem: FormalRV.Compile.Passes.QecSemantics.extract_phase
shows: `\text{every check } S \text{ of the blocks reads } 0`
at: qec mz | extract | decode
$P̄$ commutes with the checks, so the merge does not leave the code. A check that reads 1 would show a fault; here there are none.

### Split
theorem: FormalRV.Compile.Passes.QecSemantics.split_phase
shows: `Π_{b} ρ Π_{b} ⊗ |+⟩⟨+| ↦ Π_{b} ρ Π_{b} ⊗ |0⟩⟨0|`
at: qec mz | Z[LogicData
The extra qubit is measured in the Z basis. Both results leave the same state on the blocks, so this result needs no record.

### A surgery measures the logical operator
theorem: FormalRV.Compile.Passes.QecSemantics.surgeryBlock_measures
shows: `ρ ↦ ∑_{b} Π_{b} ρ Π_{b},   \text{with the record } b`
at: qec mz
The three steps together, for any code with the laws above, any product $P̄$, and any number of rounds.

### A whole program
theorem: FormalRV.Compile.Passes.compile_sound_certified
shows: `⟦ \text{compile } p ⟧ \text{ on code words } = \text{ the code words of } ⟦ p ⟧`
at: qec program
Branch by branch: each branch of the `.qec` holds the encoded state of one branch of the `.qppm`, and the parity of its records is the result there.

### `DJ.qec` is what the rules give
theorem: FormalRV.Examples.DJ.CompiledMeansSource.valid
shows: `\text{compile}(\text{DJ.qppm}) = \text{DJ.qec}`
at: qec program
Again Lean compares the file on disk with the output of the rules.

### `DJ.qec` means `DJ.prog`
theorem: FormalRV.Examples.DJ.CompiledMeansSource.dj_qec_means_source
shows: `∑_{\text{results}} tr(O ρ_{\text{results}}) = tr(O ⟦ \text{DJ.prog} ⟧ρ)`
at: qec program
The two compilers together. On the left are the logical states whose code words the branches of `DJ.qec` hold.

### `DJ.qec` records the mask
theorem: FormalRV.Examples.DJ.CompiledMeansSource.dj_qec_records_mask
shows: `Pr[ \text{DJ.qec records } a ] = 1`
at: qec program
The observable is now "the recorded bits are a". Its value is 1 for the source, and so it is 1 for the compiled file.

## Surgeries become timed operations: `.sysprog`

The scheduler gives each operation a start time. These theorems say what a schedule must satisfy, and that it is enough to check it.

### The order may change
theorem: FormalRV.Compile.SysPasses.SyscallOrder.time_order_runs
shows: `\text{run by start time} = \text{run in the order of the text}`
at: sysprog mz
As long as two operations that affect each other keep their order. Operations that do not affect each other commute.

### The machine is never too small
theorem: FormalRV.Compile.SysPasses.Capacity.capOK_sound
shows: `\text{load at every time } τ ≤ \text{capacity}`
at: sysprog mz | @0 ns | @275 ns
It is enough to compare the load with the capacity when an operation starts, because the load grows at no other time.

### Nothing is left out, too early or too late
theorem: FormalRV.Compile.SysPasses.Chain.unit_resource_sound
shows: `\text{the work of the .qec is done, in order, within the time stated, on separate qubits}`
at: sysprog mz
If the compiler's checks of a listing succeed, then every syndrome round and every decoding is executed, an operation starts after those that it depends on have ended, the last one ends in time, and no two allocated groups of qubits overlap.

## With faults

### Faults add up
theorem: FormalRV.Descent.Passes.LocatedAs.close
shows: `|tr(O(\text{noisy } ρ − \text{ideal } ρ))| ≤ 2(p_{L} N_{L} + p_{T} N_{T} + p_{I} N_{I})`
at: qppm program
$N_L$ counts logical measurements and preparations, $N_T$ magic states and $N_I$ the places where a logical qubit waits. This is the term after `within` in the specification of `DJ.qppm`.
