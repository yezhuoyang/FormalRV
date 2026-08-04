/-
  FormalRV.QEC.Circuit.DecodePayload
  ──────────────────────────────────
  **WHAT THE DECODER IS ACTUALLY HANDED — read off the extraction CIRCUIT.**

  The VM's `decode_syndrome rounds=r` opcode named a ROUND COUNT and a set of wires.  A round count
  is a ledger entry, not data: nothing related `r` to the number of parity bits the code's extraction
  actually produces, so a listing could declare `rounds=27` on a distance-27 machine and no check
  would notice that the implied payload — every stabiliser, every round, every patch — was never
  carried anywhere.  Two volumes existed in the model (a board-wide per-cycle rate, and a per-merge
  volume inside the reaction derivation) and NEITHER was attached to the opcode.

  ## Why this is stated on the circuit and not on the code

  `SyndromeLoad.patchChecks c = |hx| + |hz|` counts the code's GENERATORS.  That is a fact about the
  parity-check matrices, and one could imagine an extraction that measures some other number of
  things.  The object the decoder is actually fed is the output of
  `CSSCode.extractionRound` — a real `Round` of `CheckBlock`s with ancillas and a CX schedule, the
  same object `StimEmit` serialises and `steane_extraction_stim_eq` / `surface3_extraction_stim_eq`
  pin against Stim.  §1 proves that circuit emits exactly ONE measurement per generator, so the two
  agree; §2 then prices the decode off the circuit's own measurement count.

  ⚠ THIS FILE WAS FIRST WRITTEN AGAINST A FRESHLY-DEFINED `Round` STRUCTURE AND THAT WAS WRONG —
  the repository already had an extraction circuit (`QEC/Circuit/SyndromeExtraction.lean`,
  `QEC/Circuit/ExtractionCount.lean`, CX counts, widths, a Stim bridge), and defining a second,
  weaker notion of "a round" beside it would have proved a theorem about the new definition rather
  than about the circuit that is actually compiled.  Reuse is not tidiness here; it is the
  difference between a claim about the artifact and a claim about a synonym.

  ## Scope — read this before quoting a number

  `decodePayload` is the decoder's INPUT VOLUME in raw parity bits.  It is NOT a soft-information or
  detector-event count (real decoders consume DIFFERENCES of consecutive rounds — the same volume up
  to the boundary round), and it is not a claim that `rotatedSurface d` is a valid CSS code at every
  `d` (proved at `d ∈ {3,5,7,27}` only; the COUNT is parametric, VALIDITY is not).

  No `sorry`, no `axiom`, no `native_decide`, no `decide` on a bound parameter.
-/
import FormalRV.QEC.Circuit.ExtractionCount
import FormalRV.QEC.Kernel.SyndromeLoad
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Circuit.DecodePayload

open FormalRV.QEC
open FormalRV.Framework.LDPC
open FormalRV.Resource
open FormalRV.QEC.Circuit
open FormalRV.QEC.Codes.Surface
open FormalRV.QEC.Kernel.SyndromeLoad

/-! ## §1. The extraction circuit emits one parity per stabilizer. -/

/-- **★★★ THE EXTRACTION ROUND IS COMPLETE FOR ITS CODE.**

One measurement per generator — no stabilizer unmeasured, none measured twice, nothing extra.  This
is the step that turns `checks_per_round` from a declared machine parameter into a property of the
COMPILED CIRCUIT: the decoder's per-round input is `patchChecks c` bits because the circuit emits
`patchChecks c` measurements. -/
theorem extraction_emits_one_parity_per_check (c : CSSCode) :
    measCountC (Round.ops c.extractionRound) = patchChecks c := by
  rw [measCountC_round, CSSCode.extractionRound, extractionBlocks_length, patchChecks]

/-- **★★★ AND FOR THE ROTATED PATCH THAT IS `d² − 1`, AT EVERY DISTANCE.**

`Codes.Surface.rotatedSyndromeQubits_eq` supplies the parametric count; this carries it onto the
circuit.  Before it, the only grounded value was `d = 27`. -/
theorem extraction_parities_rotated (d : Nat) :
    measCountC (Round.ops (rotatedSurface d).extractionRound) = d * d - 1 := by
  rw [extraction_emits_one_parity_per_check, patchChecks_rotated]

/-- The CX schedule scales with the total check support — recorded so a reader can see that the
round is a real circuit and not a list of row lengths. -/
theorem extraction_is_a_circuit (c : CSSCode) :
    cxCountC (Round.ops c.extractionRound)
      = (c.extractionRound.map (fun b => b.supp.length)).foldl (· + ·) 0 :=
  cxCountC_round _

/-! ## §2. What a decode call must ingest. -/

/-- Parity bits a decode covering `rounds` rounds of `patches` patches must be handed. -/
def decodePayload (rounds patches : Nat) (c : CSSCode) : Nat :=
  rounds * patches * patchChecks c

/-- **★★★ THE PAYLOAD IS THE CIRCUIT'S OWN MEASUREMENT COUNT, `rounds x patches` times over.**

This is the theorem the VM's `parametric.decode_payload` mirrors.  Stating it against
`measCountC` rather than against `patchChecks` is what makes it a claim about the extraction that is
compiled, rather than about a count someone declared. -/
theorem decodePayload_eq_circuit_parities (rounds patches : Nat) (c : CSSCode) :
    decodePayload rounds patches c
      = rounds * patches * measCountC (Round.ops c.extractionRound) := by
  rw [decodePayload, extraction_emits_one_parity_per_check]

/-- The payload is the per-round board load, `rounds` times over — connecting to `SyndromeLoad.loadOf`,
which is what the board-wide bandwidth check already charged. -/
theorem decodePayload_eq_rounds_mul_load (rounds patches : Nat) (c : CSSCode) :
    decodePayload rounds patches c = rounds * loadOf patches c := by
  rw [decodePayload, loadOf, Nat.mul_assoc]

/-- **★★★ THE PARAMETRIC PAYLOAD.** -/
theorem decodePayload_rotated (rounds patches d : Nat) :
    decodePayload rounds patches (rotatedSurface d) = rounds * patches * (d * d - 1) := by
  rw [decodePayload, patchChecks_rotated]

/-! ## §3. The headline volumes — read off the code, not declared. -/

/-- **★★★ A DISTANCE-27 MERGE HANDS THE DECODER 39 312 PARITY BITS** — 27 rounds x 2 patches x 728.
This is the per-decode volume the VM's reaction model prices the response time on. -/
theorem payload_d27_merge : decodePayload 27 2 (rotatedSurface 27) = 39312 := by
  rw [decodePayload_rotated]

/-- **★★★ AND IT IS CUBIC IN THE DISTANCE.**  This is what makes it a bandwidth problem rather than
a bookkeeping one: doubling the distance does not double the decoder's input. -/
theorem payload_d51_merge : decodePayload 51 2 (rotatedSurface 51) = 265200 := by
  rw [decodePayload_rotated]

theorem payload_grows_superlinearly :
    decodePayload 51 2 (rotatedSurface 51) > 6 * decodePayload 27 2 (rotatedSurface 27) := by
  rw [payload_d27_merge, payload_d51_merge]
  omega

/-! ## §4. ★★ NEGATIVE CONTROLS — the count is attributable.

Written in the same increment as the definitions they guard, per the repository rule that a
definition satisfied only by being weak is not a check. -/

/-- **★★ AN EXTRACTION THAT DROPS ONE CHECK EMITS ONE FEWER PARITY.**

The failure mode this file exists to prevent is an extraction that measures fewer stabilizers than
the code has while still being priced as if it measured all of them.  Both conjuncts matter: the
first says the deficit is visible in the CIRCUIT's measurement count, the second says it would
otherwise have made the machine look CHEAPER — the direction that flatters a bandwidth claim. -/
theorem dropped_check_lowers_the_parity_count (c : CSSCode) (h : 0 < patchChecks c) :
    measCountC (Round.ops c.extractionRound.tail) + 1 = patchChecks c
      ∧ measCountC (Round.ops c.extractionRound.tail) < patchChecks c := by
  have hlen : c.extractionRound.length = patchChecks c := by
    rw [CSSCode.extractionRound, extractionBlocks_length, patchChecks]
  have htail : measCountC (Round.ops c.extractionRound.tail) = patchChecks c - 1 := by
    rw [measCountC_round, List.length_tail, hlen]
  omega

/-- **★★ DROPPING ONE ROUND FROM A DECODE STRICTLY LOWERS THE PAYLOAD.**

Exactly the user-visible failure: "the syntax says `rounds=27` — was 27 rounds of data actually
carried?"  If `r` and `r+1` priced the same, `rounds=` would be decorative. -/
theorem dropped_round_lowers_the_payload (r w : Nat) (c : CSSCode)
    (hc : 0 < patchChecks c) (hw : 0 < w) :
    decodePayload r w c < decodePayload (r + 1) w c := by
  rw [decodePayload, decodePayload]
  have h1 : r * w < (r + 1) * w := by
    have he : (r + 1) * w = r * w + w := Nat.succ_mul r w
    omega
  exact (Nat.mul_lt_mul_right hc).mpr h1

/-- **★★ AND THE PAYLOAD IS NOT CONSTANT IN THE DISTANCE** — a decoder sized on the `d = 27` volume
is under-provisioned by more than 6x at `d = 51`, which is exactly where a distance sweep lives. -/
theorem payload_is_distance_sensitive :
    decodePayload 27 2 (rotatedSurface 27) ≠ decodePayload 51 2 (rotatedSurface 51) := by
  rw [payload_d27_merge, payload_d51_merge]
  omega

/-! ## §5. THE GATE. -/

#verify_clean FormalRV.QEC.Circuit.DecodePayload.extraction_emits_one_parity_per_check
#verify_clean FormalRV.QEC.Circuit.DecodePayload.extraction_parities_rotated
#verify_clean FormalRV.QEC.Circuit.DecodePayload.extraction_is_a_circuit
#verify_clean FormalRV.QEC.Circuit.DecodePayload.decodePayload_eq_circuit_parities
#verify_clean FormalRV.QEC.Circuit.DecodePayload.decodePayload_eq_rounds_mul_load
#verify_clean FormalRV.QEC.Circuit.DecodePayload.decodePayload_rotated
#verify_clean FormalRV.QEC.Circuit.DecodePayload.payload_d27_merge
#verify_clean FormalRV.QEC.Circuit.DecodePayload.payload_d51_merge
#verify_clean FormalRV.QEC.Circuit.DecodePayload.payload_grows_superlinearly
#verify_clean FormalRV.QEC.Circuit.DecodePayload.dropped_check_lowers_the_parity_count
#verify_clean FormalRV.QEC.Circuit.DecodePayload.dropped_round_lowers_the_payload
#verify_clean FormalRV.QEC.Circuit.DecodePayload.payload_is_distance_sensitive

end FormalRV.QEC.Circuit.DecodePayload
