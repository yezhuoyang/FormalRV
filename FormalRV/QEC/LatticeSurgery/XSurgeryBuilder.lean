import FormalRV.QEC.LatticeSurgery.LDPCSurgery
import FormalRV.QEC.LatticeSurgery.SurgeryDemoSteane

/-!
# Canonical single-ancilla logical-X̄ surgery gadget for any code

This module defines `canonicalXSurgery qec ℓ tau bound`, the single-ancilla surgery gadget that
measures the X-type logical with support `ℓ` on any code: one ancilla qubit with two ancilla
X-checks, a connection row carrying `ℓ`, and a span witness selecting the two new checks, whose
GF(2) sum is `ℓ ++ [false]`. Verification stays a per-instance `decide`, and CSS-ness of the merged
code needs `ℓ` to be a genuine X-type logical. `steane_x_surgery_hx_canonical` shows that the
builder reproduces the merged `H_X` of the hand-built Steane gadget; `ZSurgeryBuilder` and the
code-family modules under `FormalRV/QEC/Codes` build on it.
-/

namespace FormalRV.QEC

open FormalRV.Framework FormalRV.Framework.LDPC

/-- The canonical single-ancilla logical-X̄ surgery gadget on `qec`, measuring
    the X-type logical with support `ℓ` (length `qec.n`), running `tau`
    syndrome rounds, with declared qLDPC bound `bound`. -/
def canonicalXSurgery (qec : QECCode) (ℓ : BoolVec) (tau bound : Nat) :
    SurgeryGadget :=
  { data_code := qec
    ancilla_n := 1
    ancilla_hx := [[true], [true]]
    ancilla_hz := []
    conn_x := [ℓ, zero_vec qec.n]
    conn_z := List.replicate qec.hz.length [false]
    tau_s := tau
    target_pauli := ℓ ++ [false]
    span_witness := zero_vec qec.hx.length ++ [true, true]
    merged_qldpc_bound := bound }

/-- The builder reproduces the merged X-check matrix of the explicit Steane gadget
`steane_x_surgery` (support `{0,1,2}` of `X̄ = X₀X₁X₂`, `τ_s = 2`, bound 4). -/
theorem steane_x_surgery_hx_canonical :
    (canonicalXSurgery steane_713_with_parity
        [true, true, true, false, false, false, false] 2 4).merged_hx
      = SurgeryGadget.merged_hx
          FormalRV.LatticeSurgery.SurgeryDemoSteane.steane_x_surgery := by
  decide

end FormalRV.QEC
