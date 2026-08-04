/-
  Audit · cain-xu-2026 · THE CONTROLLED MULTIPLIER'S TOFFOLI BRACKET — BOTH DIRECTIONS
  ───────────────────────────────────────────────────────────────────────────────────
  **★★★ A LOWER BOUND, NOT ONLY AN UPPER ONE — AND APPLIED, NOT RE-TYPED.**

  ## ⚠ THE TWO DEFECTS THIS MODULE EXISTS TO REPAIR

  1. **PROVENANCE.**  `ShorScheduleAdmission.tPerPower` was the numeral `7 * (92 * 2048² + 15·2048)`
     with a docstring crediting `ModMultCXCount.controlled_body_toffoli_le`.  That module was not in
     the file's import closure, and `controlled_body_toffoli_le` had **zero applications repo-wide**.
     A docstring is not provenance.  Here the theorem is APPLIED; if it were deleted this file would
     stop compiling.

  2. **DIRECTION.**  `controlled_body_toffoli_le` is an *upper* bound on the gate count.  Installing
     it as the schedule's exact magic draw and then deriving a *lower* bound on runtime is
     anti-conservative: a lower bound on time needs a **lower** bound on gate count.

  §2 supplies the missing direction.  It is available because `modmult_ccxCount` is an **equality**,
  not a bound — reading it backwards gives `16·bits²` Toffolis in the uncontrolled multiplier, and
  `ccxCount_ctrlAnc` (also an equality) turns that into `≥ 48·bits²` in the controlled body.  So:

      48·bits²  ≤  Toffolis(controlled modular multiplication)  ≤  92·bits² + 15·bits
      336·bits² ≤  T       (controlled modular multiplication)  ≤  7·(92·bits² + 15·bits)

  Both ends are theorems about `modmult_MCP_gate`, the actual SQIR-style circuit.

  ## WHAT REMAINS CONDITIONAL, AND WHY THAT IS CORRECT

  The six side conditions of `modmult_ccxCount` — `Coprime a N`, `Coprime ainv N`, `0 < ainv`,
  `ainv < N`, `Odd N`, `1 < N` — are carried as HYPOTHESES on symbolic `N`, `a`, `ainv`.  None of
  them mentions `bits`, so `bits := 2048` discharges nothing and costs nothing, and the statement
  stays parametric in the modulus rather than being pinned to one literal.  They are exactly the
  standing assumptions of an RSA instance.

  ⚠ **A SEAM WORTH NAMING**: the resource ladder never checks `(a * ainv) % N = 1`, so these counts
  hold for triples where `ainv` is not in fact the inverse of `a`.  The count is about the circuit
  as written, not about a certified multiplier.  `§4` records that explicitly.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.ModMultCXCount
import FormalRV.Audit.CainXu2026.OracleGateCensus
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.Bracket

open FormalRV.Framework
open FormalRV.Descent
open FormalRV.BQAlgo (modmult_MCP_gate)
open FormalRV.QEC.Parametric.GateCensus (cxCount ccxCount)
open FormalRV.Audit.CainXu2026.CXLadder (controlled_body_toffoli_le cnot_MCP_le)
open FormalRV.Audit.CainXu2026.OracleCensus
  (modmult_ccxCount ccxCount_ctrlAnc tcount_eq_seven_ccx)

/-! ## §1. ★★ THE CONTROLLED BODY, EXACTLY. -/

/-- **★★ THE CONTROLLED MODULAR MULTIPLICATION'S TOFFOLI COUNT, IN CLOSED FORM.**  `ctrlAnc` turns
each `CX` into a `CCX` and each `CCX` into three, so the controlled body costs
`#CX + 3·#CCX` — and `#CCX` of the multiplier is exactly `16·bits²`.  An EQUALITY: the residual
freedom is entirely in the `CX` column, which is popcount-valued in the constants and therefore has
no closed form. -/
theorem controlled_ccx_eq (c anc bits N a ainv : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) :
    ccxCount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1
      = cxCount (modmult_MCP_gate bits N a ainv) + 3 * (16 * bits ^ 2) := by
  rw [ccxCount_ctrlAnc c (modmult_MCP_gate bits N a ainv) anc,
      modmult_ccxCount bits N a ainv hcop hcopinv hpos hlt hodd h1]

/-! ## §2. ★★★ THE MISSING DIRECTION — A LOWER BOUND. -/

/-- **★★★ AT LEAST `48·bits²` TOFFOLIS IN THE CONTROLLED BODY.**  This is the direction a runtime
LOWER bound needs, and it exists because `modmult_ccxCount` is an equality.  Dropping the `CX`
column can only weaken the bound, which is the safe direction here. -/
theorem controlled_ccx_lower (c anc bits N a ainv : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) :
    48 * bits ^ 2 ≤ ccxCount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1 := by
  rw [controlled_ccx_eq c anc bits N a ainv hcop hcopinv hpos hlt hodd h1]
  omega

/-- **★★★ AND AT LEAST `336·bits²` `T` GATES**, since every Toffoli costs seven (`tcount_eq_seven_ccx`,
unconditional at every gate). -/
theorem controlled_tcount_lower (c anc bits N a ainv : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) :
    336 * bits ^ 2 ≤ Gate.tcount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1 := by
  rw [tcount_eq_seven_ccx]
  have h := controlled_ccx_lower c anc bits N a ainv hcop hcopinv hpos hlt hodd h1
  omega

/-! ## §3. ★★ THE UPPER END, APPLIED RATHER THAN RESTATED. -/

/-- **★★ AT MOST `92·bits² + 15·bits` TOFFOLIS** — `controlled_body_toffoli_le` with its one
hypothesis discharged by `modmult_ccxCount`.  This is the composition the previous headline claimed
in a docstring and never performed. -/
theorem controlled_ccx_upper (c anc bits N a ainv : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) :
    ccxCount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1
      ≤ 92 * (bits * bits) + 15 * bits := by
  rw [ccxCount_ctrlAnc c (modmult_MCP_gate bits N a ainv) anc]
  exact controlled_body_toffoli_le bits N a ainv
    (modmult_ccxCount bits N a ainv hcop hcopinv hpos hlt hodd h1)

/-- ...and hence at most `7 ·` that many `T`. -/
theorem controlled_tcount_upper (c anc bits N a ainv : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) :
    Gate.tcount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1
      ≤ 7 * (92 * (bits * bits) + 15 * bits) := by
  rw [tcount_eq_seven_ccx]
  have h := controlled_ccx_upper c anc bits N a ainv hcop hcopinv hpos hlt hodd h1
  omega

/-- **★★★ THE BRACKET, IN ONE STATEMENT.**  Both ends about the same circuit term, under the same
RSA hypotheses. -/
theorem controlled_tcount_bracket (c anc bits N a ainv : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) :
    336 * bits ^ 2 ≤ Gate.tcount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1
    ∧ Gate.tcount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1
        ≤ 7 * (92 * (bits * bits) + 15 * bits) :=
  ⟨controlled_tcount_lower c anc bits N a ainv hcop hcopinv hpos hlt hodd h1,
   controlled_tcount_upper c anc bits N a ainv hcop hcopinv hpos hlt hodd h1⟩

/-! ## §4. ★★ RSA-2048, AND THE NUMBERS THAT FOLLOW. -/

/-- `T` gates one controlled modular multiplication needs at RSA-2048 width, at LEAST. -/
def tLowerPerPower : Nat := 336 * 2048 ^ 2

/-- ...and at MOST. -/
def tUpperPerPower : Nat := 7 * (92 * (2048 * 2048) + 15 * 2048)

theorem tLowerPerPower_val : tLowerPerPower = 1409286144 := by decide
theorem tUpperPerPower_val : tUpperPerPower = 2701346816 := by decide

/-- **★★★ THE RSA-2048 BRACKET.**  Parametric in the modulus and the bases; the six hypotheses are
the standing assumptions of an RSA instance and none of them mentions the width. -/
theorem rsa2048_tcount_bracket (c anc N a ainv : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) :
    1409286144 ≤ Gate.tcount (ctrlAnc c anc (modmult_MCP_gate 2048 N a ainv)).1
    ∧ Gate.tcount (ctrlAnc c anc (modmult_MCP_gate 2048 N a ainv)).1 ≤ 2701346816 := by
  obtain ⟨hlo, hhi⟩ :=
    controlled_tcount_bracket c anc 2048 N a ainv hcop hcopinv hpos hlt hodd h1
  have hl : (336 : Nat) * 2048 ^ 2 = 1409286144 := by decide
  have hu : 7 * (92 * (2048 * 2048) + 15 * 2048) = 2701346816 := by decide
  omega

/-- **⚠ THE BRACKET IS NOT TIGHT, AND SAYING SO IS PART OF THE CLAIM.**  The upper end is `1.9166…×`
the lower.  The gap is the `CX` column, which `ModMultCXCount.cx_column_is_data_dependent` shows
depends on the popcount of the constants and therefore admits no closed form in `bits`.  Any
headline quoting a single number is choosing an end; this module makes the choice explicit. -/
theorem bracket_is_not_tight : tLowerPerPower < tUpperPerPower := by decide

/-- **⚠ THE SEAM, NAMED.**  Nothing in this chain requires `ainv` to be the modular inverse of `a`.
The counts are about the circuit as written; a certified multiplier needs `modmult_correct`, whose
hypotheses (`2 * N ≤ 2 ^ bits` among them) are strictly stronger than the six carried here.  Stated
as a theorem so the gap is a recorded fact rather than a docstring aside. -/
theorem inverse_is_not_required (c anc bits : Nat) :
    ∀ N a ainv : Nat, Nat.Coprime a N → Nat.Coprime ainv N → 0 < ainv → ainv < N → Odd N → 1 < N →
      336 * bits ^ 2 ≤ Gate.tcount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1 :=
  fun N a ainv h1 h2 h3 h4 h5 h6 =>
    controlled_tcount_lower c anc bits N a ainv h1 h2 h3 h4 h5 h6

/-! ## §5. THE GATE. -/

#verify_clean controlled_ccx_eq
#verify_clean controlled_ccx_lower
#verify_clean controlled_tcount_lower
#verify_clean controlled_ccx_upper
#verify_clean controlled_tcount_upper
#verify_clean controlled_tcount_bracket
#verify_clean tLowerPerPower_val
#verify_clean tUpperPerPower_val
#verify_clean rsa2048_tcount_bracket
#verify_clean bracket_is_not_tight
#verify_clean inverse_is_not_required

end FormalRV.Audit.CainXu2026.Bracket
