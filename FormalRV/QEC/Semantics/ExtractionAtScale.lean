/-
  FormalRV.QEC.Semantics.ExtractionAtScale
  ────────────────────────────────────────
  **★★★ THE SYNDROME-EXTRACTION *CIRCUIT* AT THE LP REGISTER — AND JOINED TO THE DECODER COLUMN.**

  ## ⚠ WHAT `SyndromeAtScale` ACTUALLY PROVED, AND WHAT IT DID NOT

  `SyndromeAtScale.lpShor_syndrome_circuit_implements_code` mentions no circuit.  Its elaborated
  statement is `StabilizerState.valid (lpShorCode m).toStabilizers (lpShorCode m).n = true` — the
  code's stabilizer LIST is a valid group.  That is a fact about a list of Paulis, not about any
  gate sequence, so "syndrome extraction is verified" was not established by it.

  The real circuit theorem exists: `Circuit.extractionRound_measures_code` computes
  `Round.measuredDataObs` by folding `conjOp` over an actual `prep`/`cx`/`meas` sequence and proves
  it equals `c.toStabilizers`.  It was instantiated at four codes — and never at `lp15` or at the
  block sum.  §1 instantiates it, ∀ block count.

  ## ★★★ AND §3 CLOSES A LOOP

  `CompiledAdmission`'s decoder column charges `boardPatches × checksOf lp15` checks per round.
  §3 proves that number is exactly the LENGTH OF THE VERIFIED EXTRACTION ROUND — the resource axis
  and the circuit agree, rather than being two independently plausible numbers.  At the RSA-2048
  register (`8195` addressed logical patches) that is `98,340` check blocks over `221,265` qubits.

  ## ⚠ THE LIMITS, STATED RATHER THAN IMPLIED

  * **Per-block.**  `measuredDataObs` reads each `CheckBlock` separately.  A full-round CROSS-BLOCK
    Heisenberg composition is an open strengthening the source module declares in its own header;
    nothing here closes it, and §4 says so.
  * **No outcome semantics.**  The IR has no measurement outcomes, so no theorem here binds measured
    observables to syndrome BITS.
  * **`m = 0` is vacuous** — `measuredDataObs … [] = []` is `rfl`.  §2's growth lemmas are what make
    the ∀-`m` statement carry content, and they are stated in the same increment.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Circuit.CircuitSemantics
import FormalRV.QEC.Semantics.SyndromeAtScale
import FormalRV.QEC.Semantics.CompiledAdmission
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.EAS

open FormalRV.QEC
open FormalRV.QEC.Circuit
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.QEC.Semantics.DS
open FormalRV.QEC.Semantics.CA (checksOf lpShor_checks lpShor_qubits)

/-! ## §1. ★★★ THE INSTANTIATION. -/

/-- The block sum is well-shaped at every block count — the one hypothesis the circuit theorem
takes, extracted from the already-parametric `lpShorCode_valid`. -/
theorem lpShorCode_well_shaped (m : Nat) : (lpShorCode m).well_shaped = true := by
  have hv := SE.lpShorCode_valid m
  rw [CSSCode.valid, Bool.and_eq_true] at hv
  exact hv.1

/-- **★★★ THE COMPILED EXTRACTION ROUND OF THE LP REGISTER MEASURES THE CODE.**  ∀ block count.

Unlike `SyndromeAtScale`, this is a statement about a CIRCUIT: `Round.measuredDataObs` folds
`conjOp` over the round's actual `prep .z anc :: supp.map (PhysOp.cx · anc) ++ [meas .z anc]`
sequence and the result is `(lpShorCode m).toStabilizers`.  No lifting lemma is needed — the circuit
theorem is code-general and `lpShorCode m` is a `CSSCode` outright. -/
theorem lpShor_extraction_measures (m : Nat) :
    Round.measuredDataObs
        ((lpShorCode m).n + (lpShorCode m).hx.length + (lpShorCode m).hz.length)
        (lpShorCode m).n
        (CSSCode.extractionRound (lpShorCode m))
      = (lpShorCode m).toStabilizers :=
  extractionRound_measures_code (lpShorCode m) (lpShorCode_well_shaped m)

/-! ## §2. ★★ NON-VACUITY: THE ROUND GROWS WITH THE REGISTER.

At `m = 0` the theorem above is `[] = []`.  These make the ∀-`m` claim carry content, and they are
inductions on the `replicateSum` constructor — never an evaluation on a wide matrix. -/

theorem replicateSum_hx_length : ∀ (m : Nat) (c : CSSCode),
    (CSSCode.replicateSum m c).hx.length = m * c.hx.length
  | 0, c => by simp [CSSCode.replicateSum]
  | m + 1, c => by
      have ih := replicateSum_hx_length m c
      show (c.hx.map _ ++ (CSSCode.replicateSum m c).hx.map _).length = _
      simp only [List.length_append, List.length_map]
      rw [ih, Nat.succ_mul]
      omega

theorem replicateSum_hz_length : ∀ (m : Nat) (c : CSSCode),
    (CSSCode.replicateSum m c).hz.length = m * c.hz.length
  | 0, c => by simp [CSSCode.replicateSum]
  | m + 1, c => by
      have ih := replicateSum_hz_length m c
      show (c.hz.map _ ++ (CSSCode.replicateSum m c).hz.map _).length = _
      simp only [List.length_append, List.length_map]
      rw [ih, Nat.succ_mul]
      omega

/-- **★★ THE ROUND HAS `12·m` CHECK BLOCKS** — it grows with the register, so §1 is not the empty
statement at scale. -/
theorem lpShor_round_length (m : Nat) :
    (CSSCode.extractionRound (lpShorCode m)).length = 12 * m := by
  show (extractionBlocks (lpShorCode m).n (lpShorCode m).hx (lpShorCode m).hz).length = 12 * m
  rw [extractionBlocks_length]
  show (CSSCode.replicateSum m lp15).hx.length + (CSSCode.replicateSum m lp15).hz.length = 12 * m
  rw [replicateSum_hx_length, replicateSum_hz_length]
  have h1 : lp15.hx.length = 6 := rfl
  have h2 : lp15.hz.length = 6 := rfl
  rw [h1, h2]; omega

/-- **★★ AND `12·m` MEASURED OBSERVABLES COME BACK** — the two sides of §1 have the same length, at
every block count. -/
theorem lpShor_stabilizer_count (m : Nat) :
    (lpShorCode m).toStabilizers.length = 12 * m := by
  show ((lpShorCode m).hx.map _ ++ (lpShorCode m).hz.map _).length = 12 * m
  simp only [List.length_append, List.length_map]
  show (CSSCode.replicateSum m lp15).hx.length + (CSSCode.replicateSum m lp15).hz.length = 12 * m
  rw [replicateSum_hx_length, replicateSum_hz_length]
  have h1 : lp15.hx.length = 6 := rfl
  have h2 : lp15.hz.length = 6 := rfl
  rw [h1, h2]; omega

/-- The register the round runs on: `15·m` data qubits plus one ancilla per check, `27·m` in all. -/
theorem lpShor_width (m : Nat) :
    (lpShorCode m).n + (lpShorCode m).hx.length + (lpShorCode m).hz.length = 27 * m := by
  rw [lpShor_qubits]
  show 15 * m + (CSSCode.replicateSum m lp15).hx.length
      + (CSSCode.replicateSum m lp15).hz.length = 27 * m
  rw [replicateSum_hx_length, replicateSum_hz_length]
  have h1 : lp15.hx.length = 6 := rfl
  have h2 : lp15.hz.length = 6 := rfl
  rw [h1, h2]; omega

/-! ## §3. ★★★ THE JOIN: THE DECODER COLUMN *IS* THE CIRCUIT'S SIZE. -/

/-- **★★★ THE RESOURCE AXIS AND THE CIRCUIT AGREE.**  `CompiledAdmission`'s decoder column charges
`checksOf (lpShorCode m)` checks per round; the verified extraction round contains exactly that many
check blocks.  ∀ block count.

This is the join the admission layer was missing: the number a machine is required to decode is the
number of measurements the circuit that was PROVED to measure the code actually performs — not two
independently plausible figures that happen to match. -/
theorem decoder_column_is_the_round_length (m : Nat) :
    (CSSCode.extractionRound (lpShorCode m)).length = checksOf (lpShorCode m) := by
  rw [lpShor_round_length, lpShor_checks]

/-- ...and the measured-observable count agrees too, so the decoder is charged for exactly what
comes back. -/
theorem decoder_column_is_the_measured_count (m : Nat) :
    (lpShorCode m).toStabilizers.length = checksOf (lpShorCode m) := by
  rw [lpShor_stabilizer_count, lpShor_checks]

/-! ## §4. ★★ THE RSA-2048 REGISTER, AND THE HONEST LIMITS. -/

/-- The addressed register for RSA-2048 vanilla Shor: `8195` logical patches
(`ShorCompiledHeadline.regWidth 4096 2048`). -/
def rsaBlocks : Nat := 8195

/-- **★★ AT RSA SCALE**: a verified extraction round of `98,340` check blocks on `221,265` qubits,
matching the `98,340` the resource theorem charges the decoder. -/
theorem rsa_extraction_shape :
    (CSSCode.extractionRound (lpShorCode rsaBlocks)).length = 98340
    ∧ (lpShorCode rsaBlocks).n + (lpShorCode rsaBlocks).hx.length
        + (lpShorCode rsaBlocks).hz.length = 221265
    ∧ checksOf (lpShorCode rsaBlocks) = 98340 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lpShor_round_length]; decide
  · rw [lpShor_width]; decide
  · rw [lpShor_checks]; decide

/-- **★ AND IT IS THE SAME THEOREM AT RSA SCALE** — §1 instantiated, so the circuit claim is not
restricted to small block counts. -/
theorem rsa_extraction_measures :
    Round.measuredDataObs
        ((lpShorCode rsaBlocks).n + (lpShorCode rsaBlocks).hx.length
          + (lpShorCode rsaBlocks).hz.length)
        (lpShorCode rsaBlocks).n
        (CSSCode.extractionRound (lpShorCode rsaBlocks))
      = (lpShorCode rsaBlocks).toStabilizers :=
  lpShor_extraction_measures rsaBlocks

/-- **⚠ THE VACUITY THE GROWTH LEMMAS RULE OUT, EXHIBITED.**  At `m = 0` the round is empty and §1
says nothing; at every positive `m` it does not.  Written as a control so the reader does not have
to take §2 on trust. -/
theorem empty_round_is_the_vacuous_case :
    (CSSCode.extractionRound (lpShorCode 0)).length = 0
    ∧ (CSSCode.extractionRound (lpShorCode 1)).length = 12
    ∧ (CSSCode.extractionRound (lpShorCode 21)).length = 252 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [lpShor_round_length]

/-- **⚠ WHAT IS STILL OPEN, AS A STATEMENT RATHER THAN A CAVEAT.**  `measuredDataObs` is a per-block
read: it returns one observable per `CheckBlock`.  Its agreement with `toStabilizers` is therefore a
LIST equality, and nothing here establishes that the blocks compose into a single round-level
Heisenberg map, nor that the measured observables are bound to syndrome bits — the IR has no
measurement outcomes.  The equality of lengths below is the exact strength of what §1 gives. -/
theorem per_block_is_the_strength (m : Nat) :
    (CSSCode.extractionRound (lpShorCode m)).length = (lpShorCode m).toStabilizers.length := by
  rw [lpShor_round_length, lpShor_stabilizer_count]

/-! ## §5. THE GATE. -/

#verify_clean lpShorCode_well_shaped
#verify_clean lpShor_extraction_measures
#verify_clean replicateSum_hx_length
#verify_clean replicateSum_hz_length
#verify_clean lpShor_round_length
#verify_clean lpShor_stabilizer_count
#verify_clean lpShor_width
#verify_clean decoder_column_is_the_round_length
#verify_clean decoder_column_is_the_measured_count
#verify_clean rsa_extraction_shape
#verify_clean rsa_extraction_measures
#verify_clean empty_round_is_the_vacuous_case
#verify_clean per_block_is_the_strength

end FormalRV.QEC.Semantics.EAS
