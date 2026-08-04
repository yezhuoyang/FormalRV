/-
  Audit · cain-xu-2026 · A SCHEDULE THAT ACTUALLY PROVISIONS THE ARITHMETIC
  ────────────────────────────────────────────────────────────────────────
  **★★★ CLOSING THE 19× MAGIC UNDER-PROVISION.**

  ## ⚠ THE DEFECT

  `ShorCompiledHeadline.schedule_underprovisions_magic` proves that the compiled schedule draws
  `297,700,515,840` magic states while the modular arithmetic it is supposed to implement needs at
  least `5,772,436,045,824`.  Both sides are theorems about real objects — the left is `progMagic` of
  the compiler's output, the right is `4096 ×` a bound proved about `modmult_MCP_gate` — so the
  disagreement is a genuine defect and not a modelling choice.

  Every runtime figure derived from that schedule inherits it.

  ## WHERE THE DEFECT ACTUALLY IS

  Not in the program: `ShorIndexed.shorI` is already parametric, with the inner trip counts `A` and
  `T` bound by `.var "A"` and `.var "T"`.  The defect is at the **INSTANTIATION** — `rsaEnv` binds
  `A = 2048`, `T = 4095`, giving `A·T = 8,386,560` Toffolis per controlled power against the
  `≥ 48·bits² = 201,326,592` the circuit needs.

  ## THE FIX

  §1 states what it means for a width choice to provision the arithmetic, against the UPPER end of
  `ToffoliBracket` — provisioning must cover the worst case, not the best:

      FaithfulPerPower bits A T  :=  7·(92·bits² + 15·bits) ≤ 8·(A·T)

  §2 exhibits a STRUCTURAL choice that satisfies it at every width `≥ 6`: `A = 83·bits`, `T = bits`.
  Not a hand-picked pair — a formula, proved for all `bits`.

  §3 proves the payoff: at faithful widths, the compiled schedule's magic column covers the
  circuit's `T` requirement, ∀ layout and ∀ distance.

  §4 prices it.  ⚠ **Closing this gap makes the machine WORSE, by about 38×** — which is the point.
  The old figure was cheap because it was wrong.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.ShorCompiledHeadline
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.Faith

open FormalRV.Framework
open FormalRV.Descent
open FormalRV.BQAlgo (modmult_MCP_gate)
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Kernel.ShorIndexed
open FormalRV.QEC.Kernel.ShorResource
open FormalRV.QEC.Kernel.ShorGrounded
open FormalRV.Audit.CainXu2026.Bracket (controlled_tcount_upper)

/-! ## §1. ★★ WHAT IT MEANS TO PROVISION THE ARITHMETIC. -/

/-- **★★ FAITHFULNESS, PER CONTROLLED POWER.**  The schedule spends `A·T` Toffolis on one controlled
modular multiplication, and the compiler emits `8` magic states per Toffoli (Cain–Xu's `8T → CCZ`).
The circuit needs at most `7·(92·bits² + 15·bits)` `T` states.  Stated against the UPPER end of the
bracket: a schedule that provisions only the lower end runs out on a worse-than-best-case instance. -/
def FaithfulPerPower (bits A T : Nat) : Prop :=
  7 * (92 * (bits * bits) + 15 * bits) ≤ 8 * (A * T)

/-- **★★★ A FAITHFUL WIDTH CHOICE COVERS THE CIRCUIT.**  ∀ modulus, ∀ bases, under the standing RSA
hypotheses: the magic the schedule spends on one controlled power is at least the `T` count of the
gate that power compiles to. -/
theorem faithful_covers_one_power (c anc bits N a ainv A T : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N)
    (hf : FaithfulPerPower bits A T) :
    Gate.tcount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1 ≤ 8 * (A * T) :=
  Nat.le_trans (controlled_tcount_upper c anc bits N a ainv hcop hcopinv hpos hlt hodd h1) hf

/-! ## §2. ★★★ A STRUCTURAL WIDTH CHOICE, NOT A HAND-PICKED PAIR. -/

/-- Modular additions per controlled multiplication, at width `bits`. -/
def faithfulA (bits : Nat) : Nat := 83 * bits

/-- Toffolis per modular addition. -/
def faithfulT (bits : Nat) : Nat := bits

/-- **★★★ `A = 83·bits`, `T = bits` IS FAITHFUL AT EVERY WIDTH `≥ 6`.**  A formula, proved ∀ `bits`,
rather than a pair chosen to make one instance work. -/
theorem faithfulWidths_are_faithful (bits : Nat) (h6 : 6 ≤ bits) :
    FaithfulPerPower bits (faithfulA bits) (faithfulT bits) := by
  show 7 * (92 * (bits * bits) + 15 * bits) ≤ 8 * (83 * bits * bits)
  have hlin : 105 ≤ 20 * bits := by omega
  have hmul : 105 * bits ≤ 20 * bits * bits := by
    have := Nat.mul_le_mul_right bits hlin
    omega
  have hl : 7 * (92 * (bits * bits) + 15 * bits) = 644 * (bits * bits) + 105 * bits := by ring
  have hr : 8 * (83 * bits * bits) = 664 * (bits * bits) := by ring
  have h20 : 20 * bits * bits = 20 * (bits * bits) := by ring
  omega

/-- **⚠ AND THE OLD CHOICE IS NOT FAITHFUL** — the negative control, at RSA-2048's actual numbers.
`8 · 2048 · 4095 = 67,092,480` against a requirement of `2,701,346,816`: short by more than `40×`. -/
theorem old_widths_are_not_faithful : ¬ FaithfulPerPower 2048 2048 4095 := by
  show ¬ (7 * (92 * (2048 * 2048) + 15 * 2048) ≤ 8 * (2048 * 4095))
  decide

/-! ## §3. ★★★ THE COMPILED SCHEDULE AT FAITHFUL WIDTHS. -/

/-- The modular-exponentiation seams alone are a lower bound on the whole schedule's magic column:
`totalSeamsN` adds the IQFT ladder on top. -/
theorem modexp_le_total (R A T : Nat) : R * (A * (T * 8)) ≤ totalSeamsN R A T := by
  show R * (A * (T * 8)) ≤ modexpSeamsAt cainXuSeamsPerToffoli R A T + iqftSeamsN R
  show R * (A * (T * 8)) ≤ R * (A * (T * 8)) + iqftSeamsN R
  omega

/-- **★★★ AT FAITHFUL WIDTHS THE SCHEDULE PROVISIONS EVERY POWER.**  ∀ layout, ∀ distance, ∀ modulus
and bases satisfying the RSA hypotheses: the compiled program's magic column is at least the number
of controlled powers times the `T` count of the gate each power compiles to.

This is the theorem `schedule_underprovisions_magic` says is FALSE at the old widths.  It is the
closure of that defect: not a re-statement, a repair at the instantiation. -/
theorem faithful_schedule_provisions (L : Layout) (d : IdxExpr) (env : String → Nat)
    (R bits N a ainv c anc : Nat)
    (hR : env "R" = R) (hA : env "A" = faithfulA bits) (hT : env "T" = faithfulT bits)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) (h6 : 6 ≤ bits) :
    R * Gate.tcount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1
      ≤ progMagic env (compileK L d shorI) := by
  have hmag := CH.shor_magic_grounded L d env R (faithfulA bits) (faithfulT bits) hR hA hT
  have hcov := faithful_covers_one_power c anc bits N a ainv (faithfulA bits) (faithfulT bits)
    hcop hcopinv hpos hlt hodd h1 (faithfulWidths_are_faithful bits h6)
  have hstep : R * Gate.tcount (ctrlAnc c anc (modmult_MCP_gate bits N a ainv)).1
      ≤ R * (8 * (faithfulA bits * faithfulT bits)) := Nat.mul_le_mul_left R hcov
  have hshape : R * (8 * (faithfulA bits * faithfulT bits))
      = R * (faithfulA bits * (faithfulT bits * 8)) := by ring
  have hlow := modexp_le_total R (faithfulA bits) (faithfulT bits)
  rw [hmag]
  omega

/-! ## §4. ★★ WHAT FAITHFULNESS COSTS.

⚠ The corrected figure is far WORSE than the one it replaces.  That is the expected direction: the
old number was cheap because the schedule was not doing the work. -/

/-- RSA-2048 faithful widths: `A = 83 · 2048`, `T = 2048`. -/
theorem rsa_faithful_widths : faithfulA 2048 = 169984 ∧ faithfulT 2048 = 2048 := by
  refine ⟨by decide, by decide⟩

theorem rsa_faithful_is_faithful : FaithfulPerPower 2048 (faithfulA 2048) (faithfulT 2048) :=
  faithfulWidths_are_faithful 2048 (by decide)

/-- Seams the faithful modular exponentiation costs at RSA-2048. -/
def faithfulModexpSeams : Nat := 4096 * (169984 * (2048 * 8))

theorem faithfulModexpSeams_val : faithfulModexpSeams = 11407433138176 := by decide

/-- **★★★ THE CORRECTED DEADLINE.**  ∀ device: admitting the faithful schedule at `d = 25` forces at
least `285,185,828,454,400` cycles — `79,218,285` hours at Cain–Xu's 1 ms cycle, roughly **9,000
years**.

Against the `2,067,364` hours the unfaithful schedule implied, this is `38×` worse.  The gap is
exactly the arithmetic the old parameterisation was not paying for. -/
theorem faithful_rsa_cycles :
    faithfulModexpSeams * 25 = 285185828454400
    ∧ faithfulModexpSeams * 25 / 3600000 = 79218285 := by
  rw [faithfulModexpSeams_val]
  refine ⟨by decide, by decide⟩

/-- **★★ THE PRICE OF HONESTY, SIDE BY SIDE.**  Both figures are seams of the same compiled program
shape; only the width instantiation differs, and only one of the two provisions the arithmetic. -/
theorem faithfulness_costs_38x :
    297700515840 * 25 / 3600000 = 2067364
    ∧ faithfulModexpSeams * 25 / 3600000 = 79218285
    ∧ 297700515840 < faithfulModexpSeams := by
  rw [faithfulModexpSeams_val]
  refine ⟨by decide, by decide, by decide⟩

/-- **★★ AND THE UNDER-PROVISION IS NOW A CLOSED CASE.**  The old widths fail faithfulness; the new
ones satisfy it at every width `≥ 6`.  Both halves proved, so the repair is attributable to the
instantiation rather than to a change of claim. -/
theorem underprovision_closed :
    ¬ FaithfulPerPower 2048 2048 4095
    ∧ FaithfulPerPower 2048 (faithfulA 2048) (faithfulT 2048) :=
  ⟨old_widths_are_not_faithful, rsa_faithful_is_faithful⟩

/-! ## §5. THE GATE. -/

#verify_clean faithful_covers_one_power
#verify_clean faithfulWidths_are_faithful
#verify_clean old_widths_are_not_faithful
#verify_clean modexp_le_total
#verify_clean faithful_schedule_provisions
#verify_clean rsa_faithful_widths
#verify_clean rsa_faithful_is_faithful
#verify_clean faithfulModexpSeams_val
#verify_clean faithful_rsa_cycles
#verify_clean faithfulness_costs_38x
#verify_clean underprovision_closed

end FormalRV.Audit.CainXu2026.Faith
