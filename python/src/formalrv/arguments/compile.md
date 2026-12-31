# The compiled files mean the program

The compiler is not trusted. Lean read the files of this compile, ran its own copy of the compiler's rules, and compared. The theorems below are about exactly these files, at these sizes. The last one says that nobody can tell the compiled file from the program by a measurement.

given: `ρ \text{: any state of the <qubits>, with every other qubit and every record at } 0`
given: `O \text{: any observable of the <data>}`
claim: `tr(O ⟦ \text{<file>.<last>} ⟧ρ) = tr(O ⟦ \text{<file>.prog} ⟧ρ)`
open: This is not about what the program itself does. That is a claim of its own, for `lean.prove`; what it shows of the program then holds for the compiled file too.
open: No theorem says that a `.sysprog` does to the qubits what its `.qec` says. The resource VM replays that file and checks its time and its resources.
open: No operation fails here. What faults do is on the page of `done.noise()`.

## Gates become measurements: `.qppm`

### The `.qppm` is what the rules give
theorem: Compiled.qppm_is_the_compilation
shows: `\text{compile}(\text{<file>.prog}) = \text{<file>.qppm}`
at: qppm program
Lean's copy of the rules gives the program that is in the file, statement by statement and in the same expressions. The same holds for the gadgets.

### The rules cover this program
theorem: Compiled.covered
shows: `\text{<states>},   \text{<measurements>},   ε = 0`
at: prog <file>
Lean followed every loop, call and condition at these sizes. Each one is of a kind that the theorem about the rules speaks of. No rotation is left out, so the error ε of the compile is zero.

### The `.qppm` means the program
theorem: Compiled.qppm_means_source
shows: `tr(O ⟦ \text{<file>.qppm} ⟧ρ) = tr(O ⟦ \text{<file>.prog} ⟧ρ)`
at: qppm program
The resource states and the results of the measurements inside are ignored on the left. On the <data> the two are the same.

### Result by result
theorem: Compiled.branches_mean_source
shows: `∑_{\text{results}} tr(O ρ_{\text{results}}) = tr(O ⟦ \text{<file>.prog} ⟧ρ)`
at: qppm program
The next compiler looks at a program as a list of branches, one for each sequence of results. Every result is read only after it is measured, so no branch ends in an error, and their sum is the state of the line before.

## Measurements become surgeries: `.qec`

### The code has a certificate
theorem: Compiled.code_is_certified
shows: `\text{the code of <file>.qec} = [[9, 1, 3]]`
The code in the header of the file is the surface code for which Lean has checked the stabilizers and the logical operators. Every logical qubit is a block of it, and the last theorem is about such blocks.

### The `.qec` is what the rules give
theorem: Compiled.qec_is_the_compilation
shows: `\text{compile}(\text{<file>.qppm}) = \text{<file>.qec}`
at: qec program
Again Lean compares the file with its own copy of the rules: which blocks merge, for how many rounds, and which records are decoded together.

### The `.qec` means the program
theorem: Compiled.qec_means_source
shows: `∑_{\text{results}} tr(O ρ_{\text{results}}) = tr(O ⟦ \text{<file>.prog} ⟧ρ)`
at: qec program
The blocks start in the code words of ρ. The file then runs without an error, and each of its branches holds the code word of a logical state $ρ_{\text{results}}$. Together these states agree with the program on every observable.
