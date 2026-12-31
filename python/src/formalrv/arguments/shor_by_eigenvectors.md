# Shor's algorithm by eigenvectors

The textbook proof of the same algorithm, for circuits that are built in Lean: multiplication by a is a unitary map with r eigenvectors, whose eigenvalues are the powers of $e^{2πi/r}$. Phase estimation reads such an eigenvalue, and the start state 1 is the equal sum of all eigenvectors.

program: FormalRV/Examples/Shor/Shor.prog
given: `1 < N,  0 < a < N,  a·a^{-1} mod N = 1`
given: `r  is the least number above 0 with  a^{r} mod N = 1`
given: `N^{2} < 2^{m} ≤ 2N^{2}  \text{and n = } ⌊log₂ 2N⌋ + 1 \text{ qubits for a number}`
claim: `Pr[ \text{the outcome gives } r ] ≥ \frac{κ}{⌊log₂ N⌋^{4}}   \text{with } κ = \frac{4e^{−2}}{π^{2}}`
open: The circuit of this theorem is built in Lean from the same multiplier as `Shor.prog`; for the program in the file see `proofs.shor`.
open: The bound is the one of the literature. `proofs.shor` has a better one: 4/(π²·300) instead of 3·10⁻¹⁵ for a number of 2048 bits.

## The oracle

### One multiplication
theorem: FormalRV.Arithmetic.modmult_correct
shows: `U_a |x⟩|0⟩ = |a·x mod N⟩|0⟩   \text{for } x < N`
at: prog modMulMCP
The multiplier is a circuit of X, CNOT and Toffoli gates. On numbers it is a permutation, and so its matrix is this map.

### All the powers that are needed
theorem: FormalRV.Arithmetic.f_modmult_circuit_verified_bits_MMI
shows: `U_i |x⟩|0⟩ = |a^{2^{i}}·x mod N⟩|0⟩   \text{for every i}`
at: prog shor | for 0 ≤ j | ctrl j | modMulMCP
One circuit for each i, with the constants $a^{2^{i}}$ mod N and its inverse, which a classical computer calculates beforehand.

## The eigenvectors

They are $|ψ_k⟩ = \frac{1}{\sqrt{r}} ∑_{j < r} e^{−2πi j k/r} |a^{j} mod N⟩$, for k = 0, …, r − 1.

### Their eigenvalues
theorem: FormalRV.SQIRPort.modmult_eigenstate_combined_eigen_lsb
shows: `U_i |ψ_k⟩ = e^{2πi 2^{i} k/r} |ψ_k⟩`
Multiplication moves $a^{j}$ to $a^{j+1}$, which is one step around a circle with r places.

### They are orthonormal
theorem: FormalRV.SQIRPort.modmult_eigenstate_combined_orthonormal
shows: `⟨ψ_{k}|ψ_{l}⟩ = \text{1 if k = l, else 0}`
The powers $a^{0}, …, a^{r−1}$ are different modulo N, because r is the least exponent that gives 1.

### Together they are the start state
theorem: FormalRV.SQIRPort.orbit_decomposition_combined_matrix
shows: `|1⟩ = \frac{1}{\sqrt{r}} ∑_{k < r} |ψ_k⟩`
Nobody can prepare one eigenvector without knowing r, but their sum is the number 1.

## Phase estimation

### The Hadamard gates
theorem: FormalRV.SQIRPort.npar_H_kron_zeros_eq_uniform_sum
shows: `H^{⊗m}|0⟩|ψ⟩ = \frac{1}{\sqrt{2^{m}}} ∑_{x < 2^{m}} |x⟩|ψ⟩`
at: prog shor | nparH

### The controlled powers write the phase
theorem: FormalRV.SQIRPort.QPE_pre_QFT_on_eigenstate_fourier_form
shows: `|0⟩|ψ⟩ ↦ \frac{1}{\sqrt{2^{m}}} ∑_{x < 2^{m}} e^{2πi x θ} |x⟩|ψ⟩   \text{for an eigenvector with the phase } θ`
at: prog shor | for 0 ≤ j | ctrl j | modMulMCP
The eigenvector does not change. Its eigenvalue goes into the amplitude of the control.

### The circuit of the inverse transform
theorem: FormalRV.SQIRPort.uc_eval_real_QFTinv_layer_eq_IQFT_matrix
shows: `⟨y| \text{QFT}^{†} |x⟩ = \frac{1}{\sqrt{2^{m}}} e^{−2πi x y/2^{m}}`
at: prog qftInv
The ladder of Hadamard gates and controlled rotations is the matrix of the inverse Fourier transform.

### On one eigenvector
theorem: FormalRV.SQIRPort.QPE_var_lsb_on_modmult_eigenstate
shows: `|0⟩|ψ_k⟩ ↦ |φ(k/r)⟩|ψ_k⟩   \text{with } |φ(θ)⟩ = ∑_{y} α_y(θ) |y⟩`
at: prog shor | nparH | for 0 ≤ j | ctrl j | modMulMCP | qftInv

### On the start state
theorem: FormalRV.SQIRPort.Shor_final_state_lsb_eq_shor_orbit_state
shows: `|0⟩|1⟩ ↦ \frac{1}{\sqrt{r}} ∑_{k < r} |φ(k/r)⟩|ψ_k⟩`
at: prog shor | nparH | for 0 ≤ j | ctrl j | modMulMCP | qftInv
The circuit is linear, so it acts on each eigenvector of the sum.

## The measurement

### An outcome close to the phase is likely
theorem: FormalRV.QPE.qpe_prob_peak_bound
shows: `|2^{m}θ − y| ≤ 1/2   ⇒   |α_y(θ)|^{2} ≥ \frac{4}{π^{2}}`

### The outcome next to a multiple of 1/r
theorem: FormalRV.SQIRPort.qpe_prob_at_s_closest_ge
shows: `|α_{y_k}(k/r)|^{2} ≥ \frac{4}{π^{2}}   \text{for } y_k \text{ the integer closest to } 2^{m}k/r`

### There are r good outcomes
theorem: FormalRV.Arithmetic.QPE_MMI_correct_relaxed
shows: `Pr[y_k] ≥ \frac{4}{π^{2} r}   \text{for every } k < r`
at: prog shor | measurePhase
The eigenvectors are orthonormal, so the branches of the sum do not disturb each other, and branch k has the weight 1/r.

## From an outcome to the order

### The fraction k/r is a convergent
theorem: FormalRV.SQIRPort.k_over_r_is_convergent
shows: `gcd(k, r) = 1   ⇒   \frac{k}{r}  \text{ is a convergent of the continued fraction of }  \frac{y_k}{2^{m}}`

### The classical computer finds r
theorem: FormalRV.SQIRPort.r_found_1
shows: `gcd(k, r) = 1   ⇒   \text{the outcome } y_k \text{ gives } r`

### Enough of the k have no factor in common with r
theorem: FormalRV.SQIRPort.phi_n_over_n_lowerbound_proved
shows: `\frac{φ(r)}{r} ≥ \frac{e^{−2}}{⌊log₂ N⌋^{4}}   \text{for } r ≤ N`

### Add up the good outcomes
theorem: FormalRV.Arithmetic.shor_bound_of_peak
shows: `∑_{y \text{ gives } r} Pr[y]  ≥  φ(r)·\frac{4}{π^{2} r}  ≥  \frac{κ}{⌊log₂ N⌋^{4}}`

## The theorem

### For any circuit that multiplies
theorem: FormalRV.Arithmetic.Shor_correct_var_relaxed
shows: `Pr[ \text{the outcome gives } r ] ≥ \frac{κ}{⌊log₂ N⌋^{4}}   \text{if every } U_i \text{ multiplies by } a^{2^{i}}`
at: prog shor

### With the multiplier
theorem: FormalRV.Arithmetic.Shor_correct_verified
shows: `Pr[ \text{the outcome gives } r ] ≥ \frac{κ}{⌊log₂ N⌋^{4}}`
at: prog shor
No assumption about the circuit is left: the multiplier above takes the place of the oracle.
