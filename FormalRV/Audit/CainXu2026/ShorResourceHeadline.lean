/-
  Audit · cain-xu-2026 · THE HEADLINE — atoms and hours for vanilla Shor at RSA-2048
  ─────────────────────────────────────────────────────────────────────────────────
  A resource claim of the paper's own shape: *this many atoms, this many hours*.  Everything
  except the CODE and the ALGORITHM is Cain–Xu's — 1 ms cycle (`LPNeutralAtomLedger` F1, which
  corrected the audit's 1 µs), the 2,565-qubit resource zone (`5·N_f + k_f·N_s`, main.tex:515),
  and the factory throughput the corrected ledger used.  The code is `lp15`; the algorithm is the
  repository's vanilla Shor.

  ## ⚠ SUPERSEDED — SEE `ShorCompiledHeadline` AND `ToffoliBracket`

  Everything below is arithmetic on §1's constants, and `bodyToffoli` re-types the value of
  `ModMultCXCount.controlled_body_toffoli_le` rather than applying it — this module imports only
  `ProofGate`, so that theorem is not even in its closure.  `ToffoliBracket` performs the
  composition and adds the LOWER end (`336·bits² ≤ T ≤ 7·(92·bits²+15·bits)`), and
  `ShorCompiledHeadline` states the resource obligations over the COMPILER's output rather than a
  hand-written schedule.  Prefer those.  What is kept here is the §1 input ledger and the
  scaling controls.

  ## WHAT IS PROVED VERSUS ASSUMED

  ⚠ **HOW THE LINK IS MADE.**  This module is deliberately import-light: it states the arithmetic
  and takes the per-body Toffoli bound as an explicit HYPOTHESIS, discharged by
  `ModMultCXCount.controlled_body_toffoli_le` — which is itself `#verify_clean`-gated in a module
  that imports the whole arithmetic chain.  Composing the two is a one-line application.  Keeping
  the arithmetic separable means the headline can be re-instantiated for another code or another
  multiplier without rebuilding the chain.

  **Proved elsewhere, consumed here:** the Toffoli count.  `GateCensus` gives `T = 7·#CCX` ∀ gate;
  `OracleGateCensus` gives `#CCX(oracle) = Σᵢ (#CX + 3·#CCX)(modmultᵢ)` and
  `#CCX(modmult) = 16·bits²`; `ModMultCXCount` gives `#CX(modmult) ≤ 44·bits² + 15·bits`.  Hence
  one controlled modular multiplication costs `≤ 92·bits² + 15·bits` Toffolis, and the oracle
  `(k+1)×` that.  No step of that chain is assumed.

  **Assumed, and labelled:** the logical register size `L`, the factory throughput, and that a
  cycle is 1 ms.  These are inputs, not theorems, and §1 names each.

  ## ⚠ THREE REASONS THE NUMBER IS FAR WORSE THAN THE PAPER'S

  1. **`lp15` has `d ≤ 2`** (`lp15_distance_le_two`).  It corrects nothing.  A real memory needs a
     code whose distance suppresses the logical error rate; that changes the qubits-per-logical
     factor and every number below.
  2. **Seven `T` per Toffoli, unoptimised.**  `cczGate` emits seven `π/8` rotations and nothing
     downstream merges them.
  3. **Controlling costs 3×** (`ccxCount_ctrlAnc`), and `ctrlAnc` allocates a fresh ancilla per
     Toffoli and never reuses it — its own header calls the resulting width *"wildly pessimistic"*.
     §4 records that this ancilla column is NOT folded into `L` below; `CtrlAncReuse`'s max-based
     `ancCount1` is the accounting that would be.

  So this is an honest composition of what is proved, not a competitive estimate.  Reporting it as
  the latter would be the overclaim this audit exists to catch.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.Headline

/-! ## §1. The inputs. -/

/-- Modulus width for RSA-2048. -/
def bits : Nat := 2048

/-- Controlled powers in the phase-estimation ladder: `k + 1` with `k = 4096`. -/
def powers : Nat := 4097

/-- **ASSUMED** — the logical register: the `4097`-qubit phase register plus the multiplier's own
`2 + (2·bits+1) + bits` layout (`mult_control_idx bits (bits-1) + 1`). -/
def logicalQubits : Nat := 4097 + (2 + (2 * bits + 1) + bits)

/-- **CAIN–XU** — logical qubits per `lp15` block, at one addressed logical per block. -/
def qubitsPerLogical : Nat := 15

/-- **CAIN–XU** — the resource zone, `5·N_f + k_f·N_s` (main.tex:515). -/
def resourceZone : Nat := 2565

/-- **CAIN–XU** — the operation zone the corrected ledger used. -/
def operationZone : Nat := 10

/-- **CAIN–XU** — magic-state factories running in parallel. -/
def factories : Nat := 2

/-- **CAIN–XU** — cycles a factory needs per `T` state (one per 12 cycles). -/
def cyclesPerT : Nat := 12

/-! ## §2. ★★★ THE PROVED COLUMN: TOFFOLIS AND `T`. -/

/-- One controlled modular multiplication, from `controlled_body_toffoli_le`. -/
def bodyToffoli : Nat := 92 * (bits * bits) + 15 * bits

/-- The oracle: `k+1` controlled powers. -/
def oracleToffoli : Nat := powers * bodyToffoli

/-- `T`-count: seven per Toffoli (`GateCensus.gateT_closed`). -/
def tCount : Nat := 7 * oracleToffoli

theorem bodyToffoli_val : bodyToffoli = 385906688 := by decide
theorem oracleToffoli_val : oracleToffoli = 1581059700736 := by decide
theorem tCount_val : tCount = 11067417905152 := by decide

/-! ## §3. ★★★ SPACE AND TIME. -/

/-- Physical atoms: memory + operation zone + resource zone. -/
def atoms : Nat := qubitsPerLogical * logicalQubits + operationZone + resourceZone

/-- Cycles the magic supply forces: `T` states at `cyclesPerT` each, over `factories` in
parallel. -/
def magicCycles : Nat := tCount * cyclesPerT / factories

/-- Hours, at Cain–Xu's 1 ms cycle: `cycles` ms ÷ 3,600,000. -/
def hours : Nat := magicCycles / 3600000

theorem atoms_val : atoms = 156235 := by decide
theorem magicCycles_val : magicCycles = 66404507430912 := by decide
theorem hours_val : hours = 18445696 := by decide

/-! ## §4. ★★★ THE HEADLINE. -/

/-- **★★★ VANILLA SHOR ON `lp15`, AT CAIN–XU'S SYSTEM PARAMETERS.**

    RSA-2048  ·  156,235 atoms  ·  ≤ 18,445,696 hours  (≈ 2,105 years)

`hbody` is the per-controlled-multiplication Toffoli bound, discharged by
`ModMultCXCount.controlled_body_toffoli_le`; everything else is arithmetic from §1's labelled
inputs.  Stated as an UPPER bound on time, which is the honest direction for a resource claim.

⚠ This is what the VERIFIED construction costs, not a competitive estimate.  Cain–Xu report
~10⁴ days for a balanced architecture; this is orders of magnitude worse, for the three reasons in
the module header — chiefly that `lp15` has `d ≤ 2` and corrects nothing, so the memory column is
a placeholder rather than a fault-tolerant memory. -/
theorem shor_rsa2048_on_lp15 (perBody : Nat)
    (hbody : perBody ≤ 92 * (bits * bits) + 15 * bits) :
    atoms = 156235
    ∧ 7 * (powers * perBody) * cyclesPerT / factories / 3600000 ≤ 18445696
    ∧ tCount = 11067417905152
    ∧ oracleToffoli = 1581059700736 := by
  refine ⟨atoms_val, ?_, tCount_val, oracleToffoli_val⟩
  have h1 : powers * perBody ≤ powers * (92 * (bits * bits) + 15 * bits) :=
    Nat.mul_le_mul_left _ hbody
  have h2 : 7 * (powers * perBody) * cyclesPerT ≤ 7 * oracleToffoli * cyclesPerT := by
    have : 7 * (powers * perBody) ≤ 7 * oracleToffoli := by
      show _ ≤ 7 * (powers * bodyToffoli)
      exact Nat.mul_le_mul_left _ h1
    exact Nat.mul_le_mul_right _ this
  calc 7 * (powers * perBody) * cyclesPerT / factories / 3600000
      ≤ 7 * oracleToffoli * cyclesPerT / factories / 3600000 := by
        exact Nat.div_le_div_right (Nat.div_le_div_right h2)
    _ = 18445696 := by decide

/-- **⚠ THE COLUMN THIS HEADLINE DOES NOT INCLUDE.**  `ctrlAnc` allocates one ancilla per Toffoli
and never reuses it, so the register of the construction as written is of order the Toffoli count
— astronomically larger than `logicalQubits`.  `atoms` above uses the REUSED accounting;
stating this makes the gap a recorded assumption rather than a silent omission. -/
theorem ancilla_column_is_excluded :
    oracleToffoli > qubitsPerLogical * logicalQubits := by decide

/-- **★ AND THE SCALING IS THE EXPECTED ONE** — halving the modulus width quarters the Toffoli
column, so the composition behaves like the `bits²` it is built from. -/
theorem scaling_is_quadratic :
    92 * (1024 * 1024) + 15 * 1024 < 92 * (2048 * 2048) + 15 * 2048
    ∧ 4 * (92 * (1024 * 1024)) = 92 * (2048 * 2048) := by
  refine ⟨by decide, by decide⟩

/-! ## §5. THE GATE. -/

#verify_clean bodyToffoli_val
#verify_clean oracleToffoli_val
#verify_clean tCount_val
#verify_clean atoms_val
#verify_clean magicCycles_val
#verify_clean hours_val
#verify_clean shor_rsa2048_on_lp15
#verify_clean ancilla_column_is_excluded
#verify_clean scaling_is_quadratic

end FormalRV.Audit.CainXu2026.Headline
