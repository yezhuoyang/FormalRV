/-
  FormalRV.Descent.SuccessBound
  ─────────────────────────────
  **THE CONNECTION TO THE SUCCESS-PROBABILITY CHAIN.**

  I spent a long time treating "no Born layer" as the gap between this compilation work and
  `Shor_correct_var`.  That was wrong, and the repo says so: the Born layer EXISTS
  (`prob_partial_meas`, `probability_of_success`), and
  `SQIRPort.prob_of_success_congr_via_uc_eval` (Shor/OrderFinding/ProbabilityTransfer.lean:42) is
  the seam.  Its own docstring:

      "a PPM compilation whose denotation equals `uc_eval` (on the nose) of the verified circuit
       inherits its success bound."

  So what is needed is NOT a Born development but an ORACLE-LEVEL identity — `QPE_var_lsb` is a
  fixed skeleton and only the oracle family varies.

  ## What this module proves

  The oracle the COMPILER consumes and the oracle the SUCCESS BOUND is about are the same term.

  `Descent`'s pipeline starts from `Circ.expand shorGadgets fuel (call "modMulMCP" …)` — the
  gadget-library expansion of the frozen program's own oracle call.  `SpecTransplant.astModMulFamily`
  is built from `Equiv.cModMulMCP`.  §1 proves these are the SAME `Circ`, by `rfl`.  §2 pushes that
  through `Equiv.modMulMCP_toGate` to the repo's verified `modmult_MCP_gate`, and §3 to the family
  `astModMulFamily` that `SpecTransplant.astShorProgram_correct` scores.

  MEASURED FIRST: fuel 9 is the least that reaches it (`#eval` over `List.range 12` returned
  `[9,10,11]`), and the identity was checked at three parameter tuples before being proved.

  ## Honest scope

  * §4 records which capstone consumes this and under WHICH hypotheses.  Note that
    `SpecTransplant.astShorProgram_correct` carries `BasicSetting` TOGETHER WITH `2*N ≤ 2^bits`,
    and `VanillaRelaxed.strict_hyps_force_pow2` proves that pair forces `2^bits = 2*N` — so that
    statement applies to NO odd modulus.  The non-degenerate route is `VanillaRelaxed`'s.
  * This module connects the ORACLE.  It does NOT by itself say the compiled PPM program realises
    `QPE_var_lsb`; that additionally needs the ancilla-mediated control (`ctrlAnc`) to be related to
    the `control` former `QPE_var_lsb` uses.  Named, not hidden.
-/
import FormalRV.Shor.ProgramAdapters.SpecTransplant
import FormalRV.Shor.ProgramAdapters.VanillaRelaxed
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 2000000

namespace FormalRV.Descent.SuccessBound

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gadgets
open FormalRV.Shor.ProgramAdapters
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Shor.ProgramAdapters.SpecTransplant
open FormalRV.Shor.ProgramAdapters
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.SQIRPort
open GExpr

/-! ## §1. The compiler's input IS the frozen `cModMulMCP`. -/

/-- The gadget-library expansion of the frozen program's oracle call — the term every `Descent`
pass actually starts from. -/
def compilerOracleCirc (bits N a ainv : Nat) : Circ :=
  Circ.expand shorGadgets 9 (.call "modMulMCP" [lit bits, lit N, lit a, lit ainv] MapExpr.idM)

/-- **★★ THE COMPILER AND THE SPEC CONSUME THE SAME TERM.**  Fuel 9 is the least that reaches it
(measured before proving). -/
theorem compilerOracleCirc_eq (bits N a ainv : Nat) :
    compilerOracleCirc bits N a ainv = cModMulMCP bits N a ainv := rfl

/-! ## §2. Hence the compiler's oracle IS the repo's verified gate. -/

/-- **★★ THE COMPILER'S ORACLE IS `modmult_MCP_gate`.**  `Equiv.modMulMCP_toGate` transported
along §1 — so every existing theorem about `modmult_MCP_gate` (`modmult_correct`,
`MultiplyCircuitProperty`, `ModMulImpl`, the Shor success bound) applies to the term the compiler
consumes, with nothing re-proved. -/
theorem compilerOracle_toGate (bits N a ainv : Nat) :
    Circ.toGate [] (compilerOracleCirc bits N a ainv) = modmult_MCP_gate bits N a ainv := by
  rw [compilerOracleCirc_eq, modMulMCP_toGate]

/-! ## §3. …and the compiler's oracle FAMILY is the one the success bound scores. -/

/-- The compiler's per-iterate oracle family, built from the gadget-library expansion. -/
noncomputable def compilerOracleFamily (a ainv N bits : Nat) :
    Nat → FormalRV.SQIRPort.BaseUCom (bits + sqir_modmult_rev_anc bits) :=
  fun i =>
    Gate.toUCom (bits + sqir_modmult_rev_anc bits)
      (Circ.toGate [] (compilerOracleCirc bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)))

/-- **★★★ THE COMPILER'S ORACLE FAMILY IS `astModMulFamily`.**  So it is also
`f_modmult_circuit_verified_bits` (`SpecTransplant.astModMulFamily_eq`), and
`probability_of_success` at the compiler's family is literally the quantity
`SpecTransplant.astShorProgram_correct` bounds. -/
theorem compilerOracleFamily_eq (a ainv N bits : Nat) :
    compilerOracleFamily a ainv N bits = astModMulFamily a ainv N bits := by
  funext i
  unfold compilerOracleFamily astModMulFamily
  rw [compilerOracleCirc_eq]

/-- …and therefore the repo's verified family. -/
theorem compilerOracleFamily_eq_verified (a ainv N bits : Nat) :
    compilerOracleFamily a ainv N bits = f_modmult_circuit_verified_bits a ainv N bits := by
  rw [compilerOracleFamily_eq, astModMulFamily_eq]

/-! ## §4. THE SUCCESS BOUND, AT THE COMPILER'S OWN ORACLE FAMILY. -/

/-- **★★★ THE ARC CLOSES AT THE ORACLE.**  Order finding, run with the oracle family the
`Descent` compiler consumes, succeeds with probability `≥ κ / (log₂ N)⁴`.

Nothing about the Shor analysis is re-derived: §3 rewrites the compiler's family to the repo's
verified one and `SpecTransplant.astShorProgram_correct` does the rest.

⚠ **Scope.**  These are `astShorProgram_correct`'s hypotheses verbatim, and they include
`BasicSetting` TOGETHER WITH `2*N ≤ 2^bits`.  `VanillaRelaxed.strict_hyps_force_pow2` proves that
pair forces `2^bits = 2*N`, i.e. `N` a power of two — so this statement, like the capstone it
transports, applies to NO ODD MODULUS.  It is recorded here in the form the existing chain
supports; the non-degenerate route is `VanillaRelaxed`'s relaxed setting, and porting this
transport onto it is the remaining step. -/
theorem compilerOracle_success_bound
    (a ainv r N m bits : Nat)
    (h_basic : BasicSetting a r N m bits)
    (hbits : 1 ≤ bits) (hN2 : 2 ≤ N) (hNb : N ≤ 2 ^ bits) (hN2b : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1)
    (h_wt : ∀ i, i < m → uc_well_typed (astModMulFamily a ainv N bits i)) :
    probability_of_success a r N m bits (sqir_modmult_rev_anc bits)
        (compilerOracleFamily a ainv N bits)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [compilerOracleFamily_eq]
  exact astShorProgram_correct a ainv r N m bits h_basic hbits hN2 hNb hN2b h_inv h_wt


/-! ## §5. THE SAME BOUND, AT A SETTING THAT IS NOT VACUOUS.

§4 transports the STRICT capstone and therefore inherits its degeneracy.  `VanillaRelaxed` supplies
the repaired route: `BasicSettingRelaxed` drops the unused `2^bits ≤ 2N`, so
`VerifiedCircuitSizing`'s `2N ≤ 2^bits` no longer collapses the regime.  Transporting onto THAT is
the same one-line rewrite, and the result covers odd moduli. -/

/-- **★★★ THE ARC CLOSES AT THE ORACLE, NON-VACUOUSLY.**  Order finding, run with the oracle family
the `Descent` compiler consumes, succeeds with probability `≥ κ/(log₂N)⁴` at the RELAXED setting —
the one that admits odd `N`. -/
theorem compilerOracle_success_bound_relaxed
    (a ainv r N m bits : Nat)
    (h_basic_r : BasicSettingRelaxed a r N m bits)
    (h_sizing : VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    probability_of_success a r N m bits (sqir_modmult_rev_anc bits)
        (compilerOracleFamily a ainv N bits)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [compilerOracleFamily_eq]
  exact astShorProgram_correct_relaxed a ainv r N m bits h_basic_r h_sizing h_inv

/-- **★ THE ODD-MODULUS CANARY, at the compiler's own family.**  No hypotheses: `N = 15`.
`VanillaRelaxed.strict_capstone_cannot_reach_15` proves the §4 route CANNOT state this, so §5 is a
strict extension rather than a restatement. -/
theorem compilerOracle_success_at_15 :
    probability_of_success 2 4 15 8 5 (sqir_modmult_rev_anc 5)
        (compilerOracleFamily 2 8 15 5)
      ≥ κ / (Nat.log2 15 : ℝ) ^ 4 :=
  compilerOracle_success_bound_relaxed 2 8 4 15 8 5
    witness15_basic witness15_sizing witness15_inv

#verify_clean FormalRV.Descent.SuccessBound.compilerOracle_success_bound_relaxed
#verify_clean FormalRV.Descent.SuccessBound.compilerOracle_success_at_15
#verify_clean FormalRV.Descent.SuccessBound.compilerOracleCirc_eq
#verify_clean FormalRV.Descent.SuccessBound.compilerOracle_toGate
#verify_clean FormalRV.Descent.SuccessBound.compilerOracleFamily_eq
#verify_clean FormalRV.Descent.SuccessBound.compilerOracleFamily_eq_verified
#verify_clean FormalRV.Descent.SuccessBound.compilerOracle_success_bound

end FormalRV.Descent.SuccessBound
