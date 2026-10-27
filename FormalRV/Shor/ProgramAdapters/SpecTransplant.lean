import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Shor.VerifiedShor.ShorFromVerifiedModMulFamily

/-!
# Shor's success bound transplanted onto the AST oracle family

`Equiv.modMulMCP_toGate` shows that the AST gadget translates to the repository's `modmult_MCP_gate`
as a `Gate` term. This module builds the per-iterate oracle family `astModMulFamily` directly from
the AST program and proves it is the same function as the verified `f_modmult_circuit_verified_bits`
(`astModMulFamily_eq`), so the Shor success bound `≥ κ/(log₂ N)⁴` holds for the AST family by
rewriting with the existing parametric theorem (`astShorProgram_correct`).
`astModMulFamily_uc_well_typed` discharges the well-typedness side condition, giving
`astShorProgram_correct_wt`. The ancilla is `sqir_modmult_rev_anc bits`, the dimension at which the
verified family lives.
-/

namespace FormalRV.Shor.ProgramAdapters.SpecTransplant


-- These modules previously LIVED in `FormalRV.Shor.Program`, so the frozen layer's names
-- (`shorProgram`, `shorGadgets`, `revIdx`, …) resolved by namespace.  They are adapters and
-- now live in `ProgramAdapters`; the frozen names must therefore be opened explicitly.
open FormalRV.Shor.Program
open FormalRV.SQIRPort FormalRV.Arithmetic FormalRV.Framework
open FormalRV.Shor.Program.GateLang FormalRV.Shor.ProgramAdapters.Equiv

/-- **The AST program's per-iterate oracle family.**

    Iterate `i` is the AST modular multiplier `cModMulMCP bits N (a^(2^i) % N) (ainv^(2^i) % N)`,
    translated by the language's own `Circ.toGate` and then by `Gate.toUCom` into a `BaseUCom` at
    the headline dimension `bits + sqir_modmult_rev_anc bits`.

    Everything to the left of `Gate.toUCom` is the frozen AST; no repo gate builder appears. -/
noncomputable def astModMulFamily (a ainv N bits : Nat) :
    Nat → FormalRV.SQIRPort.BaseUCom (bits + sqir_modmult_rev_anc bits) :=
  fun i =>
    Gate.toUCom (bits + sqir_modmult_rev_anc bits)
      (Circ.toGate [] (cModMulMCP bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)))

/-- **The AST family IS the repo's verified family** — equal as functions, by the syntactic
    capstone `modMulMCP_toGate` alone (one `rw`, then `rfl`). -/
theorem astModMulFamily_eq (a ainv N bits : Nat) :
    astModMulFamily a ainv N bits = f_modmult_circuit_verified_bits a ainv N bits := by
  funext i
  unfold astModMulFamily f_modmult_circuit_verified_bits
  rw [modMulMCP_toGate]

/-- **CAPSTONE — vanilla Shor's success bound, stated about the AST PROGRAM.**

    `probability_of_success … (astModMulFamily a ainv N bits) ≥ κ / (log₂ N)⁴`, where the oracle
    family is built out of the frozen AST circuit language and nothing else.

    Proof: rewrite with `astModMulFamily_eq` (i.e. with the syntactic AST ≡ repo-gate equality),
    then apply the EXISTING `Shor_correct_parametric_modmult` at the existing
    `f_modmult_circuit_verified_bits_MMI`.  No part of the Shor analysis is re-derived. -/
theorem astShorProgram_correct
    (a ainv r N m bits : Nat)
    (h_basic : BasicSetting a r N m bits)
    (hbits : 1 ≤ bits) (hN2 : 2 ≤ N) (hNb : N ≤ 2 ^ bits) (hN2b : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1)
    (h_wt : ∀ i, i < m → uc_well_typed (astModMulFamily a ainv N bits i)) :
    probability_of_success a r N m bits (sqir_modmult_rev_anc bits)
        (astModMulFamily a ainv N bits)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [astModMulFamily_eq]
  refine Shor_correct_parametric_modmult a r N m bits (sqir_modmult_rev_anc bits)
    (f_modmult_circuit_verified_bits a ainv N bits) h_basic
    (f_modmult_circuit_verified_bits_MMI a ainv N bits hbits hN2 hNb hN2b h_inv) ?_
  intro i hi
  have := h_wt i hi
  rwa [astModMulFamily_eq] at this

/-- The well-typedness side condition is DISCHARGEABLE for the AST family (it is the repo family's,
    transported by `astModMulFamily_eq`), so the capstone is not vacuous. -/
theorem astModMulFamily_uc_well_typed
    (a ainv N bits : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hNb : N ≤ 2 ^ bits) (hN2b : 2 * N ≤ 2 ^ bits) :
    ∀ i, uc_well_typed (astModMulFamily a ainv N bits i) := by
  intro i
  rw [astModMulFamily_eq]
  exact f_modmult_circuit_verified_bits_uc_well_typed a ainv N bits hbits hN_pos hNb hN2b i

/-- The capstone with the well-typedness hypothesis discharged: the AST program's success bound
    from arithmetic side conditions only. -/
theorem astShorProgram_correct_wt
    (a ainv r N m bits : Nat)
    (h_basic : BasicSetting a r N m bits)
    (hbits : 1 ≤ bits) (hN2 : 2 ≤ N) (hNb : N ≤ 2 ^ bits) (hN2b : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1) :
    probability_of_success a r N m bits (sqir_modmult_rev_anc bits)
        (astModMulFamily a ainv N bits)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 :=
  astShorProgram_correct a ainv r N m bits h_basic hbits hN2 hNb hN2b h_inv
    (fun i _ => astModMulFamily_uc_well_typed a ainv N bits hbits (by omega) hNb hN2b i)

end FormalRV.Shor.ProgramAdapters.SpecTransplant

-- Axiom-cleanliness gate: the AST-program restatement introduces NO new axioms.
#verify_clean FormalRV.Shor.ProgramAdapters.SpecTransplant.astModMulFamily_eq
#verify_clean FormalRV.Shor.ProgramAdapters.SpecTransplant.astShorProgram_correct
#verify_clean FormalRV.Shor.ProgramAdapters.SpecTransplant.astShorProgram_correct_wt
