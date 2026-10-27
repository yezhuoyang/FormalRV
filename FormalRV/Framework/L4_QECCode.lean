/-!
# QEC code interface of the four-layer framework

This module defines `QECCode`, a quantum LDPC code given by its `[[n, k, d]]` parameters and its X and Z
parity-check matrices, as the bottom layer of the four-layer software-stack framework. It also defines
`f_code`, a stub for the subthreshold logical-error-rate ansatz that returns the physical error rate
unchanged.
-/

namespace FormalRV.Framework

/-- A quantum LDPC code, given by its parity-check matrices and code parameters.

`(n, k, d)` are the standard `[[n, k, d]]` code parameters: `n` physical
data qubits, `k` logical qubits encoded, `d` minimum-weight stabilizer
distance.

`hx` and `hz` are the X- and Z-stabilizer parity-check matrices,
represented as lists of rows of bits. A row `[true, false, false, true]`
encodes a stabilizer acting nontrivially on qubits 0 and 3. -/
structure QECCode where
  n : Nat
  k : Nat
  d : Nat
  hx : List (List Bool)
  hz : List (List Bool)
  deriving Inhabited

/-- Subthreshold logical-error-rate ansatz `p_L = a (p_g / p_star)^{(d+1)/2}`,
held here as a placeholder Nat-domain stub. Future ticks will refine to
`Real` and supply explicit coefficients for the surface code and
qLDPC families considered by the paper.

The current stub returns the physical error rate unchanged — a trivial
upper bound (true for `d = 1`) that lets the file build dependency-free. -/
def f_code (p_g_thousandths : Nat) (d : Nat) : Nat :=
  let _ := d
  p_g_thousandths

/-- Smoke check: the stub builds and `f_code` is callable. -/
example : f_code 1 5 = 1 := by rfl

end FormalRV.Framework
