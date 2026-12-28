import FormalRV.Framework.QECCodeLayer

/-!
# Concrete QEC code instances by parameters

This module defines concrete codes as `QECCode` records carrying `(n, k, d)`, as identifiers for
implementer submissions: the Steane [[7,1,3]] code (`steane_713`), non-rotated surface codes at
distances 3, 5, 7, 11 and 25 (`surface_d3`, `surface_d5`, `surface_d7`, `surface_d11`,
`surface_d25`), and the [[144,18,12]] bivariate-bicycle code (`lp_144_18_12`). Their parity matrices
are left empty, to be filled in per submission, and `steane_713_with_parity` gives the Steane code
with its concrete Hamming-code parity matrices.

The records carry code parameters only; nothing here computes a logical error rate. The
cycle-level logical error rate is an input that the implementer justifies through their own code
analysis (Monte Carlo, analytic ansatz, decoder model). The framework does not derive it from `p_g`
and `d`, which would presuppose a code family and a subthreshold formula.
-/

namespace FormalRV.QEC

open FormalRV.Framework

/-! ## Concrete QEC code instances -/

/-- Steane [[7, 1, 3]] code.  CSS, distance 3, 7 physical qubits
    per logical.  Smallest demonstrative QEC code. -/
def steane_713 : QECCode :=
  { n := 7, k := 1, d := 3, hx := [], hz := [] }

/-- Surface code distance 3, [[9, 1, 3]] (non-rotated). -/
def surface_d3 : QECCode :=
  { n := 9, k := 1, d := 3, hx := [], hz := [] }

/-- Surface code distance 5, [[25, 1, 5]]. -/
def surface_d5 : QECCode :=
  { n := 25, k := 1, d := 5, hx := [], hz := [] }

/-- Surface code distance 7, [[49, 1, 7]]. -/
def surface_d7 : QECCode :=
  { n := 49, k := 1, d := 7, hx := [], hz := [] }

/-- Surface code distance 11, [[121, 1, 11]].
    Typical Gidney-Ekerå 2021 / Gidney 2025 working distance for
    RSA-2048 surface-code resource estimates. -/
def surface_d11 : QECCode :=
  { n := 121, k := 1, d := 11, hx := [], hz := [] }

/-- Surface code distance 25, [[625, 1, 25]].
    Hot-storage distance for Gidney 2025 yoked-surface architecture. -/
def surface_d25 : QECCode :=
  { n := 625, k := 1, d := 25, hx := [], hz := [] }

/-- Cain–Xu et al. 2026 space-efficient lifted-product
    `[[2610, 744, ≤ 16]]` qLDPC code.  Used in qianxu's RSA-2048
    estimate; encodes many logical qubits per code block.

    For per-logical analysis we use the per-logical
    perspective: each logical qubit costs `n / k ≈ 3.5` physical
    qubits on this code, much smaller than surface code.  Here
    we provide the [[144, 18, 12]] bivariate-bicycle variant
    (smaller demonstrative instance from Bravyi et al. 2024). -/
def lp_144_18_12 : QECCode :=
  { n := 144, k := 18, d := 12, hx := [], hz := [] }

/-! ## Steane [[7, 1, 3]] parity matrices (concrete)

    The standard Steane code parity-check matrices.  Both `Hx`
    and `Hz` equal the [7, 4] Hamming-code parity check.  Three
    stabilizer generators each, weight-4 each. -/

/-- Steane [[7, 1, 3]] code with concrete parity matrices.
    Used for the demonstrative Cuccaro-on-Steane submission. -/
def steane_713_with_parity : QECCode :=
  { n := 7, k := 1, d := 3
  , hx := [ [false, false, false, true,  true,  true,  true ]
          , [false, true,  true,  false, false, true,  true ]
          , [true,  false, true,  false, true,  false, true ] ]
  , hz := [ [false, false, false, true,  true,  true,  true ]
          , [false, true,  true,  false, false, true,  true ]
          , [true,  false, true,  false, true,  false, true ] ] }

end FormalRV.QEC
