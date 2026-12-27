import FormalRV.Shor.ProgramAdapters.DenoteU
import FormalRV.Shor.VerifiedShor.VerifiedShorTheorem

/-!
# The frozen program's Shor success bound at the relaxed setting

The strict capstones `SpecTransplant.astShorProgram_correct`, `Denote.shorProgram_succeeds` and
`DenoteU.shorProgram_succeedsU` assume `BasicSetting` together with `2 * N ≤ 2 ^ bits`, which force
`2 ^ bits = 2 * N`, so `N` is a power of two and no odd modulus qualifies; this module proves that
in the kernel (`strict_hyps_force_pow2`, `strict_hyps_N_pow_two`, `strict_hyps_exclude_odd`). It
transports the relaxed theorem `Shor_correct_with_sqir_verified_modmult_usable`, which uses
`BasicSettingRelaxed` and the same oracle family at the same ancilla, onto the AST program
(`astShorProgram_correct_relaxed`) and the frozen program (`shorProgram_succeedsU_relaxed`). At the
odd modulus `N = 15` (`witness15`: `a = 2`, `r = 4`, `bits = 5`) the bound is fully discharged
(`shorProgram_succeeds_at_15`), a case the strict capstone cannot reach
(`strict_capstone_cannot_reach_15`).

The trap: the last conjunct of `BasicSetting` is `N < 2^bits ∧ 2^bits ≤ 2*N`, and the strict layer
was transplanted from `Shor_correct_var`. The canonical headline
`Shor_correct_verified_no_modmult_axioms` uses `BasicSettingRelaxed`, which drops the unused bound
`2^bits ≤ 2*N`. `Shor_correct_with_sqir_verified_modmult_usable` is already parametric in `bits` and
about the oracle family `f_modmult_circuit_verified_bits` at ancilla `sqir_modmult_rev_anc bits`,
which is where `SpecTransplant.astModMulFamily_eq` lands, so the transport is a single rewrite. Clean
`#print axioms` output on the strict capstones says nothing about their applicability.
-/

namespace FormalRV.Shor.ProgramAdapters

open FormalRV.SQIRPort FormalRV.Arithmetic
open FormalRV.Shor.ProgramAdapters.SpecTransplant
open FormalRV.Shor.ProgramAdapters.Denote
open FormalRV.Shor.ProgramAdapters.DenoteU

/-! ## §1. The defect, as a theorem

Not prose: if the strict hypotheses are ever reintroduced, these break. -/

/-- **The strict capstone's hypotheses force `2 ^ bits = 2 * N`.**  `BasicSetting`'s fourth
conjunct gives `2 ^ bits ≤ 2 * N`; the multiplier's sizing hypothesis gives the converse. -/
theorem strict_hyps_force_pow2 (a r N m bits : Nat)
    (h_basic : BasicSetting a r N m bits) (hN2b : 2 * N ≤ 2 ^ bits) :
    2 ^ bits = 2 * N := by
  have h := h_basic.2.2.2.2
  omega

/-- **Hence `N` is a power of two.** -/
theorem strict_hyps_N_pow_two (a r N m bits : Nat)
    (h_basic : BasicSetting a r N m bits) (hN2b : 2 * N ≤ 2 ^ bits) (hb : 1 ≤ bits) :
    N = 2 ^ (bits - 1) := by
  have h2 : 2 ^ bits = 2 * N := strict_hyps_force_pow2 a r N m bits h_basic hN2b
  have hsplit : (2 : Nat) ^ bits = 2 * 2 ^ (bits - 1) := by
    conv_lhs => rw [show bits = 1 + (bits - 1) by omega]
    rw [pow_add, pow_one]
  omega

/-- **Therefore no odd `N > 1` can satisfy them.**  This is the whole content of the defect:
the strict capstone is unusable at every modulus Shor is run on. -/
theorem strict_hyps_exclude_odd (a r N m bits : Nat)
    (h_basic : BasicSetting a r N m bits) (hN2b : 2 * N ≤ 2 ^ bits)
    (hodd : N % 2 = 1) (hN1 : 1 < N) : False := by
  have hb : 1 ≤ bits := by
    by_contra h
    have hb0 : bits = 0 := by omega
    subst hb0
    have h2 := strict_hyps_force_pow2 a r N m 0 h_basic hN2b
    simp at h2; omega
  have hN := strict_hyps_N_pow_two a r N m bits h_basic hN2b hb
  have hk : 1 ≤ bits - 1 := by
    by_contra h
    have : bits - 1 = 0 := by omega
    rw [this] at hN; simp at hN; omega
  have : (2 : Nat) ^ (bits - 1) % 2 = 0 := by
    have : (2 : Nat) ^ (bits - 1) = 2 * 2 ^ (bits - 1 - 1) := by
      conv_lhs => rw [show bits - 1 = 1 + (bits - 1 - 1) by omega]
      rw [pow_add, pow_one]
    omega
  omega

/-! ## §2. The repair — the AST capstone at the relaxed setting

Same statement shape, same oracle family, same ancilla; the only difference is that the
hypotheses are the ones the repo's own headline uses. -/

/-- **The AST program's success bound, at the relaxed setting.**

`BasicSettingRelaxed` drops the unused `2^bits ≤ 2N` bound, so `VerifiedCircuitSizing`'s
`2N ≤ 2^bits` does not collapse the regime.  Proof: one `rw` with the syntactic
AST-≡-repo-gate equality, then the existing relaxed theorem.  Nothing is re-derived. -/
theorem astShorProgram_correct_relaxed
    (a ainv r N m bits : Nat)
    (h_basic_r : BasicSettingRelaxed a r N m bits)
    (h_sizing : VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    probability_of_success a r N m bits (sqir_modmult_rev_anc bits)
        (astModMulFamily a ainv N bits)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [astModMulFamily_eq]
  exact Shor_correct_with_sqir_verified_modmult_usable a r N m bits ainv
    h_basic_r h_sizing h_inv

/-- **Capstone — the frozen PROGRAM's success bound, at the relaxed setting.**

The statement `DenoteU.shorProgram_succeedsU` should have had: `shorProgram` denotes a
probability under the compositional denotation, and that probability is `≥ κ/(log₂N)⁴`,
for every modulus in the standard Shor regime — odd ones included. -/
theorem shorProgram_succeedsU_relaxed (cfg : ShorCfg)
    (h_basic_r : BasicSettingRelaxed cfg.a cfg.r cfg.N cfg.m cfg.bits)
    (h_sizing : VerifiedCircuitSizing cfg.N cfg.bits)
    (h_inv : cfg.a * cfg.ainv % cfg.N = 1) :
    ∃ p : ℝ, denoteProbU cfg FormalRV.Shor.Program.shorProgram = some p
             ∧ p ≥ κ / (Nat.log2 cfg.N : ℝ) ^ 4 :=
  ⟨_, denoteProbU_shorProgram cfg,
    astShorProgram_correct_relaxed cfg.a cfg.ainv cfg.r cfg.N cfg.m cfg.bits
      h_basic_r h_sizing h_inv⟩

/-! ## §3. Non-vacuity at an odd modulus (plan B1.3, item 3)

The plan asks for a *compiling* non-vacuity canary, in the discharging form — not
`example : … := by decide`, which does not elaborate for the ∀-order-minimality clause.
This is that canary, at `N = 15`: the smallest odd composite Shor is ever demonstrated on,
and a modulus the strict capstone provably cannot reach (§1). -/

/-- The witness configuration: `a = 2`, `ainv = 8`, `r = 4`, `N = 15`, `m = 8`, `bits = 5`. -/
def witness15 : ShorCfg :=
  { a := 2, ainv := 8, r := 4, N := 15, m := 8, bits := 5 }

/-- `2` has order `4` mod `15`.  The ∀-minimality clause is discharged by `interval_cases`,
not by `decide` — there is no `Decidable` instance for an unbounded `∀ s : Nat`. -/
theorem witness15_order : Order 2 4 15 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro s hs hsr
  interval_cases s <;> decide

theorem witness15_basic : BasicSettingRelaxed 2 4 15 8 5 :=
  ⟨⟨by norm_num, by norm_num⟩, witness15_order, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem witness15_sizing : VerifiedCircuitSizing 15 5 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

theorem witness15_inv : (2 * 8) % 15 = 1 := by norm_num

/-- **The canary — the frozen program's bound, fully discharged, at an odd modulus.**

No hypotheses.  `N = 15`, and the bound holds.  The strict capstone
(`DenoteU.shorProgram_succeedsU`) cannot state this: §1's `strict_hyps_exclude_odd` proves its
hypotheses are unsatisfiable here. -/
theorem shorProgram_succeeds_at_15 :
    ∃ p : ℝ, denoteProbU witness15 FormalRV.Shor.Program.shorProgram = some p
             ∧ p ≥ κ / (Nat.log2 15 : ℝ) ^ 4 :=
  shorProgram_succeedsU_relaxed witness15 witness15_basic witness15_sizing witness15_inv

/-- **The canary is real, not a regime the strict capstone also covers.**  At `N = 15` the
strict hypothesis set is contradictory, so §2 is a strict extension rather than a restatement. -/
theorem strict_capstone_cannot_reach_15 (a r m bits : Nat)
    (h_basic : BasicSetting a r 15 m bits) (hN2b : 2 * 15 ≤ 2 ^ bits) : False :=
  strict_hyps_exclude_odd a r 15 m bits h_basic hN2b (by norm_num) (by norm_num)

end FormalRV.Shor.ProgramAdapters

-- Axiom-cleanliness gates.  Note these are `#verify_clean` (build-failing), not `#print axioms`
-- (which only prints): `FormalRV/Shor/Program/` carries 41 of the latter and 0 of the former, so
-- a `sorry` there is green.  Adapters written from here on use the real gate.
#verify_clean FormalRV.Shor.ProgramAdapters.strict_hyps_force_pow2
#verify_clean FormalRV.Shor.ProgramAdapters.strict_hyps_N_pow_two
#verify_clean FormalRV.Shor.ProgramAdapters.strict_hyps_exclude_odd
#verify_clean FormalRV.Shor.ProgramAdapters.astShorProgram_correct_relaxed
#verify_clean FormalRV.Shor.ProgramAdapters.shorProgram_succeedsU_relaxed
#verify_clean FormalRV.Shor.ProgramAdapters.witness15_order
#verify_clean FormalRV.Shor.ProgramAdapters.shorProgram_succeeds_at_15
#verify_clean FormalRV.Shor.ProgramAdapters.strict_capstone_cannot_reach_15
