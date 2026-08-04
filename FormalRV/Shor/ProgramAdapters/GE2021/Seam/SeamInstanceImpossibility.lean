/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamInstanceImpossibility
  ════════════════════════════════════════════════════════════════════
  ⚠★★★★★★ **THE PARAMETER MISMATCH IS IRREPARABLE BY CHOOSING A DIFFERENT SETTING.**

  `Seam/SeamParameterMismatch` showed that the capstone's two halves describe different problem
  instances — the frozen program at `N = 15, bits = 6`, the analytic witness at `N = 3599, bits = 414`
  — but only AT those two objects.  That leaves the obvious hope: pick a different `EHWeldSetting`,
  one matched to the frozen program.

  §1–§3 close that hope.  **No `EHWeldSetting` compatible with the capstone's own hypotheses can have
  `S.bits` equal to the frozen program's width**, for every `S` and every parameter tuple at once.

  The reason is arithmetic, not accidental.  The capstone carries `hbits`:

      eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits

  and `eBaseDefaultVMul wE wM b = 1 + 2·(wE + wM) + (2·b + 1) + b`.  Its own positivity hypotheses
  (`0 < wEmax`, `0 < wMmax`, `1 ≤ cm + rest`) force that value to be at least `9`.  The frozen
  program's `bits` is `6`.

  ⇒ **The frozen program must be re-instantiated at a wider register.**  That is a change to the
  OBJECT, not a proof anyone can write, and it is the actionable answer to "what is left".

  §4 adds the independent lower bound from the analytic side: `EHNoWrap` forces `10 ≤ S.r`, so the
  setting needs a group element of order at least `10`.  The frozen program's `N = 15` has only `8`
  units in total, so its multiplicative orders cannot reach `10` — recorded here as the arithmetic
  fact `8 < 10` about the unit count, with the group-theoretic step (order ≤ unit count) NOT proved,
  and therefore NOT claimed.

  ⚠ SCOPE.  §3 is an impossibility about `S.bits`, proved.  §4's `10 ≤ S.r` is proved; the step from
  there to "N = 15 is impossible" is NOT, and is flagged rather than asserted.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamParameterMismatch
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)
open FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch (ge2021ProgramBits)

set_option autoImplicit false

/-! ## §1. THE CAPSTONE'S OWN HYPOTHESES FORCE A WIDTH FLOOR -/

/-- **`eBaseDefaultVMul` is at least `9` under the capstone's positivity hypotheses.**

`1 + 2·(wE + wM) + (2·b + 1) + b` with `wE ≥ 1`, `wM ≥ 1`, `b ≥ 1` is at least
`1 + 4 + 3 + 1 = 9`. -/
theorem eBaseDefaultVMul_ge_nine (wEmax wMmax b : Nat)
    (hwE : 0 < wEmax) (hwM : 0 < wMmax) (hb : 1 ≤ b) :
    9 ≤ eBaseDefaultVMul wEmax wMmax b := by
  unfold eBaseDefaultVMul
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.eBaseDefaultVMul_ge_nine

/-- **★★★★★ `hbits` FORCES `9 ≤ S.bits`.**

Every `EHWeldSetting` the capstone can be instantiated at has a register of at least `9` bits. -/
theorem hbits_forces_width_floor (S : EHWeldSetting) (wEmax wMmax cm rest : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hb1 : 1 ≤ cm + rest)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits) :
    9 ≤ S.bits := by
  rw [← hbits]
  exact eBaseDefaultVMul_ge_nine wEmax wMmax (cm + rest) hwEmax hwMmax hb1

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.hbits_forces_width_floor

/-! ## §2. THE FROZEN PROGRAM IS BELOW THE FLOOR -/

/-- **The frozen program's width is `6`** — re-exported from `SeamParameterMismatch` so §3 is
    self-contained. -/
theorem program_bits_eq_six : ge2021ProgramBits = 6 :=
  (FormalRV.Shor.ProgramAdapters.GE2021SeamParameterMismatch.ge2021_program_instance).2

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.program_bits_eq_six

/-! ## §3. ⚠★★★★★★ THE IMPOSSIBILITY -/

/-- **⚠★★★★★★ NO SETTING COMPATIBLE WITH THE CAPSTONE MATCHES THE FROZEN PROGRAM'S WIDTH.**

For EVERY `EHWeldSetting S` and EVERY parameter tuple satisfying the capstone's own hypotheses,
`S.bits ≠ ge2021ProgramBits`.

⇒ The parameter mismatch recorded in `SeamParameterMismatch` is not an artefact of choosing
`witnessS`.  It cannot be repaired by picking a better setting: the frozen program's `bits = 6` is
strictly below the floor `9` that `hbits` imposes.

⇒ **The frozen program must be re-instantiated at `bits ≥ 9`.**  That is a change to the object. -/
theorem no_compatible_setting_matches_the_program_width
    (S : EHWeldSetting) (wEmax wMmax cm rest : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hb1 : 1 ≤ cm + rest)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits) :
    S.bits ≠ ge2021ProgramBits := by
  have h9 := hbits_forces_width_floor S wEmax wMmax cm rest hwEmax hwMmax hb1 hbits
  rw [program_bits_eq_six]
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.no_compatible_setting_matches_the_program_width

/-- ⚠★★★★ **AND THE FLOOR IS TIGHT, SO `9` IS NOT AN ARTEFACT OF A LOOSE ESTIMATE.**

At `wEmax = wMmax = 1`, `cm + rest = 1` the value is exactly `9`, so §1's bound is attained and the
gap to the program's `6` is real rather than an artefact of over-estimating. -/
theorem width_floor_is_attained : eBaseDefaultVMul 1 1 1 = 9 := by
  unfold eBaseDefaultVMul; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.width_floor_is_attained

/-! ## §4. THE ANALYTIC SIDE'S OWN FLOOR -/

/-- **★★★★★ `EHNoWrap` FORCES `10 ≤ S.r`.**

`EHNoWrap S` is `2^(ℓ+m) + 2^ℓ·d ≤ r`.  The structure's own field conditions give `1 ≤ ℓ`, `2 ≤ m`
and `0 < d`, hence `2^(ℓ+m) ≥ 2^3 = 8` and `2^ℓ·d ≥ 2`.

⇒ Any usable setting needs a group element whose multiplicative order is at least `10`. -/
theorem ehNoWrap_forces_order_floor (S : EHWeldSetting) (hnw : EHNoWrap S) : 10 ≤ S.r := by
  have h3 : 3 ≤ S.ℓ + S.m := by have := S.h_ℓ; have := S.h_m; omega
  have h8 : (8 : Nat) ≤ 2 ^ (S.ℓ + S.m) := by
    calc (8 : Nat) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (S.ℓ + S.m) := Nat.pow_le_pow_right (by norm_num) h3
  have h2 : (2 : Nat) ≤ 2 ^ S.ℓ := by
    calc (2 : Nat) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ S.ℓ := Nat.pow_le_pow_right (by norm_num) S.h_ℓ
  have hd : 1 ≤ S.d := S.h_d0
  have hmul : (2 : Nat) ≤ 2 ^ S.ℓ * S.d := by
    calc (2 : Nat) = 2 * 1 := by norm_num
      _ ≤ 2 ^ S.ℓ * S.d := Nat.mul_le_mul h2 hd
  have := hnw
  unfold EHNoWrap at this
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.ehNoWrap_forces_order_floor

/-- ⚠★★★ **THE FROZEN PROGRAM'S MODULUS HAS TOO FEW UNITS FOR THAT — the arithmetic half only.**

`N = 15` has `8` units (`{1,2,4,7,8,11,13,14}`), and `8 < 10`.

⚠ WHAT IS PROVED HERE IS `8 < 10` AND NOTHING ELSE.  Concluding "so `N = 15` admits no element of
order `≥ 10`" additionally needs *order ≤ number of units*, which is standard group theory but is NOT
proved in this repo and is NOT claimed here.  Stated this way so the gap sits in the kernel rather
than in a docstring — the same discipline `BandDefectAtWitness` applies to the band. -/
theorem unit_count_of_fifteen_is_below_the_order_floor : Nat.totient 15 < 10 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have hcop : Nat.Coprime 3 5 := (Nat.coprime_primes h3 h5).mpr (by norm_num)
  have hval : Nat.totient 15 = 8 := by
    rw [show (15 : ℕ) = 3 * 5 from by norm_num, Nat.totient_mul hcop,
        Nat.totient_prime h3, Nat.totient_prime h5]
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.unit_count_of_fifteen_is_below_the_order_floor

/-! ## §5. WHAT MUST CHANGE, NAMED -/

/-- **The obligation that would reconcile the two halves.**

A frozen program instantiated at an environment whose `bits` is the SAME as the setting's, at a
setting satisfying `EHNoWrap`.  §3 proves the shipped environment cannot be that program. -/
def InstancesAreReconciled (S : EHWeldSetting) (programBits : Nat) : Prop :=
  EHNoWrap S ∧ programBits = S.bits

/-- ⚠★★★★★ **AND IT IS UNSATISFIABLE AT THE SHIPPED ENVIRONMENT**, for every `S` the capstone
    admits — directly from §3. -/
theorem not_reconciled_at_the_shipped_program
    (S : EHWeldSetting) (wEmax wMmax cm rest : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hb1 : 1 ≤ cm + rest)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits) :
    ¬ InstancesAreReconciled S ge2021ProgramBits := by
  rintro ⟨-, heq⟩
  exact no_compatible_setting_matches_the_program_width S wEmax wMmax cm rest
    hwEmax hwMmax hb1 hbits heq.symm

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.not_reconciled_at_the_shipped_program

/-- ★★★ **…but the obligation is SATISFIABLE in principle** — at `witnessS` with `programBits`
    matched to it.  So §5 is a real target, not an unreachable shape: what fails is the SHIPPED
    environment, not the statement. -/
theorem reconciled_is_satisfiable :
    InstancesAreReconciled
      FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.witnessS
      FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.witnessS.bits :=
  ⟨FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.hnw_witness, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility.reconciled_is_satisfiable

end FormalRV.Shor.ProgramAdapters.GE2021SeamInstanceImpossibility
