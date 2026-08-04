/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.EndToEnd — **THE WHOLE CHAIN, IN ONE PLACE, WITH
  EVERY REMAINING OBLIGATION NAMED AND THE NON-VACUITY ACCOUNTED FOR.**

  ## What this file is

  Twenty-four modules prove pieces of Gidney-2025's semantic correctness.  This one states the
  end-to-end theorem they add up to, so that what is PROVED, what is ASSUMED, and what is merely
  INHABITED can be read off in one place instead of inferred across files.

  ## ★ THE PART THAT IS UNCONDITIONALLY PROVED AND NON-VACUOUS

  `arithmetic_chain_factors` below is `Capstone.gidney25_end_to_end` instantiated at
  `CapstoneWitness.validatedE2E`.  It is not an implication and it has no open hypothesis:

      ehFactor validatedE2E.d validated.N  divides  765770679491,  is > 1,  and is < N

  and `CapstoneWitness.end_to_end_witness_recovers_743401` names the divisor.  The witness is not
  degenerate: six real primes, `hu` checked at all 36 index pairs against the program's own
  `contribOf` basis, `acc` defined as the CRT dot product
  (`CapstoneWitness.witness_is_not_degenerate`).

  ⚠ What it does NOT claim: that the quantum run produces that `d`.  `validatedE2E` discharges
  `hQuantumArrow` by CHOOSING `d = p + q − 2`, which rules out vacuity without proving Item A.

  ## ⚠ AND WHAT THIS FILE DELIBERATELY DOES NOT CONTAIN

  No structure bundling the open obligations, and no theorem quantified over one.  I wrote both and
  deleted them: the theorem ignored its argument, and the fields — opaque `Prop`s — are inhabited by
  `True`.  Stated honestly (as propositions about `c_eval` of the shipped gadgets) such a structure
  would be uninhabitable by me today, and a capstone over an uninhabited structure is vacuously true.
  Either way it would look like assembly while being none.  §2 lists the obligations in prose, where
  they cannot masquerade as proof.

  ## The obligation ledger, by rail

    * ARITHMETIC — closed.  Four loops on the reference model, the prime-loop composition, arrow M2,
      loop4's capacity condition, the factoring endpoint.
    * `denote` RAIL, loop2 family — `gLoop2` closed to `gLoop2_band_is_the_least_residue` modulo the
      environment instantiation; `gUnloop2` anchored (`expand_gUnloop2_at_program_args`).
    * DENSITY RAIL, the four H-bearing loops — the library is complete (cell, fragment,
      pair→superposition, release lowering, vent/phaseup, shared fixup); what is missing is the
      `envD`-to-library JOIN, of which `FrozenGadgetAnchors` does the first step for `ventPhaseup`.
    * PAPER — Items A (Ekerå-2023 Thm 1) and D (Gidney's Assumption 2), open mathematics.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.CapstoneWitness
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DlogSumReindex
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.EndToEnd

open FormalRV.CFS (ehFactor ehCofactor)
open FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec (G25Instance validated)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Capstone (gidney25_end_to_end)
open FormalRV.Shor.ProgramAdapters.Gidney2025.CapstoneWitness
  (validatedE2E end_to_end_is_non_vacuous end_to_end_witness_recovers_743401)

/-! ## §1. ★★★★★★ THE UNCONDITIONAL, NON-VACUOUS THEOREM -/

/-- **★★★★★★ THE ARITHMETIC CHAIN FACTORS `N`, WITH NO OPEN HYPOTHESIS.**

    Every arrow from the instance spec to a nontrivial divisor is discharged: the four loops'
    value laws on the reference model, the prime-loop composition, arrow M2, loop4's capacity
    condition, and Ekerå–Håstad recovery.  Instantiated at the validated witness this is a closed
    statement about the number `765770679491`.

    ⚠ It is a statement about the reference MODEL and the classical post-processing.  The circuit
    obligations are listed in §2, and Item A — that the quantum run yields this `d` — is assumed by the
    witness rather than proved. -/
theorem arithmetic_chain_factors :
    ehFactor validatedE2E.d validated.N ∣ validated.N
  ∧ 1 < ehFactor validatedE2E.d validated.N
  ∧ ehFactor validatedE2E.d validated.N < validated.N :=
  end_to_end_is_non_vacuous

/-- ★★★ …and the divisor is the actual prime factor, not a trivial one. -/
theorem arithmetic_chain_recovers_743401 :
    ehFactor validatedE2E.d validated.N = 743401
  ∧ ehCofactor validatedE2E.d validated.N = 1030091 :=
  end_to_end_witness_recovers_743401

/-! ## §2. ⚠ THE REMAINING OBLIGATIONS — AS PROSE, DELIBERATELY NOT AS A STRUCTURE

An earlier revision of this file declared a `G25CircuitChain` structure with `Prop` fields and a
theorem `chain_conclusion (_c : G25CircuitChain) : …`.  **Both are deleted.**  The theorem ignored
its argument — it was §1 with an unused parameter — and the fields, being opaque `Prop`s, are
inhabited by `True`.  Together they made the chain look assembled while adding nothing, which is the
failure mode this project exists to avoid.

⚠ The honest form of those fields would be concrete propositions about `c_eval` of the shipped
gadgets.  Written that way the structure would be UNINHABITABLE BY ME today — because inhabiting it
IS the remaining work — and a capstone quantified over an uninhabited structure is vacuously true.
So the obligations are listed here in prose, where they cannot masquerade as proof:

  1. **loop2 family, `denote` rail.**  `gLoop2`'s per-level step at the loop's own binder —
     `Loop2CircuitBridge.bandInv_step_from_circuit` has the shape; the environment hypotheses need
     instantiating.  `gUnloop2`'s bounded step and fold; its anchoring is closed
     (`Unloop2CircuitBridge.expand_gUnloop2_at_program_args`, `rfl` on `envD`).
  2. **density rail, the four H-bearing loops.**  The `envD`-to-library join:
     `Circ.expand envD f (Circ.call "gLoopK" …)` identified with what
     `coherentClearWord_phaseup` consumes.  `FrozenGadgetAnchors` does step one for `ventPhaseup`;
     `Release.lean` §4 is the worked example, for `mxDescending`.
  3. **Item A** — Ekerå-2023 Theorem 1.  **Item D** — Gidney's Assumption 2.  Open mathematics,
     carried as fields of `Capstone.G25EndToEnd` where their SHAPE constrains them: `hQuantumArrow`'s
     antecedent is the arithmetic conclusion, so it cannot be satisfied by something unrelated to
     the program.

⇒ (1) and (2) are what separate "the reference model factors `N`" — §1, proved and witnessed — from
"the frozen circuit factors `N`", which is not proved. -/

/-- ★★ **WHERE THE REAL NON-VACUITY LIVES.**  §1's content is not this file's — it is
    `CapstoneWitness.validatedE2E`, whose six primes, 36-pair `hu` check and CRT-dot-product `acc`
    make `Capstone.G25EndToEnd` inhabited NON-degenerately.  Restating the recovered factor here
    keeps that visible from the top of the chain. -/
theorem non_vacuity_is_witnessed :
    ehFactor validatedE2E.d validated.N = 743401
  ∧ ehFactor validatedE2E.d validated.N * ehCofactor validatedE2E.d validated.N = validated.N := by
  refine ⟨arithmetic_chain_recovers_743401.1, ?_⟩
  rw [arithmetic_chain_recovers_743401.1, arithmetic_chain_recovers_743401.2]
  show (765770679491 : Nat) = 743401 * 1030091
  norm_num

/-! ## §3. Verifier gate -/

#verify_clean arithmetic_chain_factors
#verify_clean arithmetic_chain_recovers_743401
#verify_clean non_vacuity_is_witnessed

end FormalRV.Shor.ProgramAdapters.Gidney2025.EndToEnd
