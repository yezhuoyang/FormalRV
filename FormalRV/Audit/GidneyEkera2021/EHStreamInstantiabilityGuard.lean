/-
  FormalRV.Audit.GidneyEkera2021.EHStreamInstantiabilityGuard — a GUARD + REUSE LEDGER + TYPED TARGET for
  the GE2021 OPTIMIZED semantic weld.  No semantic overclaim; thin Audit ledger only.

  ──────────────────────────────────────────────────────────────────────────────────────────────────────
  GUARD (why `egRfreeStream` is NOT the published optimized count object)
  ──────────────────────────────────────────────────────────────────────────────────────────────────────
  `ModExpAtStreamReduction.egRfreeStream_matchesResidue_unconditional` requires `hbits : numWin * w = bits`
  (the multiplicand windows tile the accumulator).  The PUBLISHED GE2021 optimized count object
  (`WindowedComposedAt.rsa2048_modExpAt_toffoli_derived`, Toffoli = 2 578 993 152) uses
    • `w = 10`  — this is the COMBINED LOOKUP ADDRESS width `g_exp + g_mul = 5 + 5`, NOT a multiplicand
      window width;
    • `numWin = numWinOf 2048 5 1024 = 1024`;
    • `bits = 2048`;
  and `1024 * 10 = 10240 ≠ 2048`.  So `egRfreeStream` (a single constant-multiply block; reference stream
  object) cannot instantiate the published optimized count parameters.  The optimized circuit groups
  EXPONENT-window qubits INTO the lookup address (`g_exp` high bits) alongside the MULTIPLICAND window
  (`g_mul` low bits) — it is not a sequence of independent constant multipliers.

  ──────────────────────────────────────────────────────────────────────────────────────────────────────
  REUSE LEDGER (combined-address exponent-window code already in `Arithmetic/Windowed`)
  ──────────────────────────────────────────────────────────────────────────────────────────────────────
  The two-level (exponent-window ⊕ multiplicand-window) addressing the optimized circuit needs is ALREADY
  implemented and kernel-clean — reuse, do not reimplement:
    • `WindowedArith.address_concat` — `(ei·2^mWin + mi)/2^mWin = ei ∧ (…)%2^mWin = mi` (address split).
    • `WindowedExpStep.concat_testBit`, `concat_lt` — bit decomposition + bound of the concatenated address.
    • `WindowedExpStep.expTable g_k wM j addr = g_k^(addr/2^wM)·(2^wM)^j·(addr%2^wM)`, `expTable_row` — the
      TWO-argument table: exponent window (high bits) selects the power, multiplicand window (low bits) is
      the operand.  **g_exp = wE (high), g_mul = wM (low); combined address width = wE + wM.**
    • `WindowedExpStep.expWindowStepOf` / `expWindowPassOf` — one exponent-window pass over `numWin`
      multiplicand windows.
    • `WindowedExpInPlaceQ.expStepInvT_step`, `expWindowInPlace_correct`, `windowedExpInPlaceQ_correct` —
      the in-place protocol; **coverage hypothesis is `numWin * wM = bits` (g_mul!), independent of the
      lookup-address width `wE + wM`** — exactly the width separation required.
    • Exponent product collapse ALREADY PROVED — reuse, do NOT re-derive:
        – `WindowedArith.windowed_exp : g^e = ∏ i, g^(window cexp e i · (2^cexp)^i)`  (arbitrary window).
        – `WindowedArith.windowed_exp_modProduct : (∏ i, g^(window cexp e i · (2^cexp)^i) % N) % N = g^e % N`
          — the MOD-N exponent-window product (the EH per-exponent-window constant product for one base;
          apply twice for the two-register EH product `g^x · y_inv^y`).
    • EH per-control collapse already done: `EHConstStream.ehConstStream_two_register_collapse`.

  ──────────────────────────────────────────────────────────────────────────────────────────────────────
  TYPED TARGET (the smallest replacement theorem; NOT yet proved — explicitly OPEN, no abstract Prop)
  ──────────────────────────────────────────────────────────────────────────────────────────────────────
  The combined-address headline `WindowedExpStep.expWindowPassOf_correct` currently gives
      `decodeAccOf … = (g_k ^ window wE e k * y) % 2 ^ bits`   (mod 2^bits — COSET representative).
  The GE2021-faithful target is the SAME statement with `% N` (true modular), OR the coset/runway
  approximate version bounding the deviation:

    TARGET-A (exact mod-N, deterministic no-wrap):
      under `g_k^(window wE e k) · (decoded y) < 2^bits` (no-wrap budget),
      `decodeAccOf … = (g_k ^ window wE e k * y) % N` follows from the mod-2^bits result + a divMod/coset
      reduction.  MISSING LEMMA: a combined-address analogue of `ModExpAtReductionDirect.s3_divMod`
      reducing the mod-2^bits accumulator to `% N` for the `expWindowPassOf` layout (reuse `divModNAt`).

    TARGET-B (coset/runway approximate):
      `goodProb(approx) ≥ goodProb(exact) − totalDeviation`, with the constant
      `WindowedCostModel.totalDeviation = 41/536870912 ≤ 10^-7` (already proved) tied to the
      `expWindowPassOf` circuit.  MISSING: compose `CosetDeviationCircuitTied` / `PmDistLocalDeviation`
      against the `expWindowPassOf` object (the runway pieces exist; the composition is open).

  Neither TARGET is closed here.  This file asserts ONLY the guard (proved) + the ledger/target (doc).
  Kernel-clean: no sorry, no new axioms, no native_decide.
-/
import FormalRV.Shor.WindowedComposedAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHStreamInstantiabilityGuard

open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.WindowedComposedAt
  (modExpAt numMultsOf numWinOf rsa2048_modExpAt_toffoli_derived)

/-- **Guard (parameters).**  The published GE2021 optimized count parameters violate the
    `numWin * w = bits` hypothesis of `egRfreeStream_matchesResidue_unconditional`: `1024 * 10 ≠ 2048`. -/
theorem published_count_params_violate_stream_hbits :
    numWinOf 2048 5 1024 * 10 ≠ 2048 := by decide

/-- **Guard (object).**  The published optimized count object has Toffoli count `2 578 993 152` AND its
    parameters `(w, numWin, bits) = (10, 1024, 2048)` violate `numWin * w = bits`.  Hence the
    constant-multiply stream block `egRfreeStream` is a REFERENCE stream object, not the windowed
    optimized circuit whose count the paper publishes. -/
theorem stream_block_not_published_optimized_object
    (W : Nat) (Tfam : Nat → Nat → Nat → Nat) (q_start : Nat) :
    EGate.toffoli (modExpAt 10 W 2048 Tfam q_start (numMultsOf 3072 5 5) (numWinOf 2048 5 1024))
        = 2578993152
      ∧ numWinOf 2048 5 1024 * 10 ≠ 2048 :=
  ⟨rsa2048_modExpAt_toffoli_derived W Tfam q_start, by decide⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHStreamInstantiabilityGuard.published_count_params_violate_stream_hbits
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHStreamInstantiabilityGuard.stream_block_not_published_optimized_object

end FormalRV.Audit.GidneyEkera2021.EHStreamInstantiabilityGuard
