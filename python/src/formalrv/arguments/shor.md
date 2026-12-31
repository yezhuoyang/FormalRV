# Shor's program finds the order

The program `Shor.prog` finds the order r of a number a modulo N. This is its correctness, in the order in which one would read the circuit: the arithmetic multiplies modulo N, the state is followed from one line of the program to the next, some outcomes are likely, and from such an outcome a classical computer finds r. Every formula stands for a theorem of Lean, whose exact statement opens below it.

program: FormalRV/Examples/Shor/Shor.prog
given: `1 < N,  0 < a < N,  a·a^{-1} mod N = 1`
given: `r  is the least number above 0 with  a^{r} mod N = 1`
given: `N^{2} < 2^{m} ≤ 2N^{2}  and  2N ≤ 2^{n}   \text{(m wires for the exponent, n = bits for a number)}`
claim: `Pr[ \text{the outcome gives } r ] ≥ \frac{4}{π^{2} K(N)}   \text{with K(N) the largest k with } k! ≤ N`
open: The steps are about ideal gates. What noise does to the bound is in `noise.success`, as `done.noise()` shows it.
open: That the sizes are possible in time is no part of this: the time and the qubits come from the compiler and the resource VM.
open: At least half of all a have an even order r with $a^{r/2} ≠ −1$ modulo N, if N is odd and has two different prime factors. FormalRV has no proof of this step from a random a to a factor.

## Multiplication modulo N

The only operation on numbers is x ↦ a·x mod N, as a reversible circuit that leaves its helpers as it found them. It is built from an adder.

### Add a constant, modulo N, if a control bit is 1
theorem: FormalRV.Arithmetic.sqir_style_controlledModAddConst_gate_clean
shows: `|c⟩|x⟩|0⟩ ↦ |c⟩|x + c·k mod N⟩|0⟩   \text{for } x, k < N`
at: prog cAddModN
The gadget adds k, compares with N, subtracts N if the sum was too large, and clears the bit of the comparison with a second one. The last part of the statement matters most: every helper is 0 again, so that no trace of x is left behind.

### Multiply by adding, once for every bit
theorem: FormalRV.Arithmetic.modmult_const_gate_state_eq_from
shows: `|x⟩|y⟩|0⟩ ↦ |x⟩|y + a·x mod N⟩|0⟩   \text{for } y < N`
at: prog modMulConst
Bit w of x controls the addition of $a·2^{w}$ mod N. The proof is an induction on the number of bits already treated.

### Multiply in place
theorem: FormalRV.Arithmetic.modmult_inplace_state_eq
shows: `|x⟩|0⟩ ↦ |a·x mod N⟩|0⟩   \text{for } x < N`
at: prog modMulInPlace
First |x⟩|0⟩ becomes |x⟩|a·x⟩. After a swap, the multiplier for $−a^{-1}$, the negative of the inverse, turns the old x into $x − a^{-1}·a·x = 0$. This is where a needs an inverse modulo N.

### The multiplier on the wires of the program
theorem: FormalRV.Arithmetic.modmult_MCP_gate_apply_encode
shows: `|x⟩_n|0⟩ ↦ |a·x mod N⟩_n|0⟩`
at: prog modMulMCP
The same with the number on the n wires that the main program uses, whose first wire is the highest bit. The adapters on both sides reverse the order of the wires.

## The state, from line to line

The program begins in |0⟩|1⟩|0⟩: m wires for the exponent, the number 1, and helpers. On the exponent's wires the first one is the highest bit; x′ is x with its m bits in the reverse order.

### The Hadamard gates make every exponent at once
theorem: FormalRV.QParam.Ex1.hBandCom_makes_uniform_over
shows: `|0⟩|ψ⟩ ↦ \frac{1}{\sqrt{2^{m}}} ∑_{x < 2^{m}} |x⟩|ψ⟩`
at: prog shor | nparH
One Hadamard gate on each of the m wires, whatever the other wires hold.

### The loop multiplies its way to a power
theorem: FormalRV.Audit.Textbook.Modexp.modexpLoop_mcpState
shows: `|x⟩|1⟩|0⟩ ↦ |x⟩|a^{x′} mod N⟩|0⟩`
at: prog shor | for 0 ≤ j | ctrl j | modMulMCP
Wire j controls the multiplication by $a^{2^{m−1−j}}$. The proof is an induction on the turns of the loop: after k turns the number is the product of the powers of the first k wires, it is below N, and the helpers are 0, so the multiplier can be used again.

### The value in closed form
theorem: FormalRV.Audit.Textbook.OutcomesOrbit.modexpAcc_eq_pow_revN
shows: `\text{the number after m turns} = a^{x′} mod N`
at: prog shor | for 0 ≤ j | ctrl j | modMulMCP
The product of the chosen powers is one power, whose exponent has the bits of x in the reverse order.

### Exponents and powers become entangled
theorem: FormalRV.Audit.Textbook.WireA.nparH_then_loop
shows: `|0⟩|1⟩|0⟩ ↦ \frac{1}{\sqrt{2^{m}}} ∑_{x < 2^{m}} |x⟩|a^{x′} mod N⟩|0⟩`
at: prog shor | nparH | for 0 ≤ j | ctrl j | modMulMCP
Both lines together. The powers repeat with the period r, and this is what the next line makes visible.

### The inverse Fourier transform
theorem: FormalRV.Audit.Textbook.WireA.qftInv_on_the_loop_output
shows: `… ↦ \frac{1}{2^{m}} ∑_{x < 2^{m}} ∑_{y < 2^{m}} e^{−2πi x′ y/2^{m}} |y′⟩|a^{x′} mod N⟩|0⟩`
at: prog shor | qftInv
The transform acts on the exponent alone, in every branch of the entangled state.

### The program is these three lines and the readout
theorem: FormalRV.Audit.Textbook.ChainOutcomes.shor_final_state_of_loop
shows: `⟦ \text{Shor.prog} ⟧ = \text{Hadamards ; loop ; inverse transform ; readout}`
at: prog shor
The circuit that Lean reads from the file `Shor.prog`, for any sizes that satisfy the conditions, has the state above when its m wires are measured. Nothing is drawn or copied by hand: the theorem speaks about the file.

## The likely outcomes

### The probability of an outcome
theorem: FormalRV.Audit.Textbook.OutcomesOrbit.shorBandRead_eq_avg_qpe_prob
shows: `Pr[y] = \frac{1}{r} ∑_{s < r} p_y(s/r)   \text{with } p_y(θ) = | \frac{1}{2^{m}} ∑_{x < 2^{m}} e^{2πi x (θ − y/2^{m})} |^{2}`
at: prog shor | measurePhase
The exponents with the same power are those that differ by a multiple of r. Summing over them gives an average over the r fractions s/r: each one contributes the outcomes of a phase estimation with the phase s/r.

### An outcome close to the phase is likely
theorem: FormalRV.QPE.qpe_prob_peak_bound
shows: `|2^{m}θ − y| ≤ 1/2   ⇒   p_y(θ) ≥ \frac{4}{π^{2}}`
The sum is geometric. Its size is $\frac{sin(2^{m}πδ)}{2^{m} sin(πδ)}$ with $δ = θ − y/2^{m}$, and $|sin t| ≥ 2|t|/π$ for $|t| ≤ π/2$.

### The outcome next to a multiple of 1/r
theorem: FormalRV.SQIRPort.qpe_prob_at_s_closest_ge
shows: `p_{y_k}(k/r) ≥ \frac{4}{π^{2}}   \text{for } y_k \text{ the integer closest to } 2^{m}k/r`
The closest integer is at most 1/2 away.

### There are r good outcomes
theorem: FormalRV.Audit.Textbook.OutcomesOrbit.qpeAvg_peak
shows: `Pr[y_k] ≥ \frac{4}{π^{2} r}   \text{for every } k < r`
at: prog shor | measurePhase
Of the average over the fractions, the term s = k alone is enough.

## From an outcome to the order

### The fraction k/r is a convergent
theorem: FormalRV.SQIRPort.k_over_r_is_convergent
shows: `gcd(k, r) = 1   ⇒   \frac{k}{r}  \text{ is a convergent of the continued fraction of }  \frac{y_k}{2^{m}}`
This is why the exponent has so many wires: with $2^{m} > N^{2}$, the fraction $y_k/2^{m}$ is closer to $k/r$ than $1/(2r^{2})$, and a fraction that close is a convergent.

### The classical computer finds r
theorem: FormalRV.SQIRPort.r_found_1
shows: `gcd(k, r) = 1   ⇒   \text{the outcome } y_k \text{ gives } r`
It goes through the convergents and takes the first denominator d with $a^{d}$ mod N = 1.

### Enough of the k have no factor in common with r
theorem: FormalRV.SQIRPort.totient_div_ge_inv_invFact
shows: `\frac{φ(r)}{r} ≥ \frac{1}{K(N)}   \text{for } r ≤ N`
φ(r) counts the k < r with gcd(k, r) = 1. The bound grows very slowly with N: K(N) is at most 300 for a number of 2048 bits.

### Add up the good outcomes
theorem: FormalRV.Arithmetic.shor_bound_of_peak_invFact
shows: `∑_{y \text{ gives } r} Pr[y]  ≥  φ(r)·\frac{4}{π^{2} r}  ≥  \frac{4}{π^{2} K(N)}`
The outcomes $y_k$ are different for different k, so their probabilities add up. The theorem is about any distribution in which the r outcomes are likely, and does not know where it comes from.

## The program

### Shor.prog meets its specification
theorem: FormalRV.Audit.Textbook.ChainOutcomes.vanillaShor_outcomes_at_blockCtx
shows: `Pr[ \text{the outcome of Shor.prog gives } r ] ≥ \frac{4}{π^{2} K(N)}`
at: prog shor
This is the line `outcomes` in the specification of the program, read from the file by Lean, at all sizes that the line `requires` allows.

## After the run

### How often to run it
theorem: FormalRV.Shor.RepeatedRuns.expected_shots_le
shows: `E[ \text{runs until the first success} ] ≤ \frac{1}{p}   \text{if every run succeeds with probability at least } p`
The runs need not be independent: it is enough that each one succeeds with probability p or more whatever happened before.

### From the order to a factor
theorem: FormalRV.Shor.OrderFinding.factor_of_order
shows: `r \text{ even},  a^{r/2} mod N ≠ N − 1   ⇒   1 < gcd(a^{r/2} − 1, N) < N`
N divides $a^{r} − 1 = (a^{r/2} − 1)(a^{r/2} + 1)$, but neither of the two factors, so each of them has a part of N.
