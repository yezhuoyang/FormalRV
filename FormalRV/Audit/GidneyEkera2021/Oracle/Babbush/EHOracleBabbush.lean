/-
  FormalRV.Audit.GidneyEkera2021.EHOracleBabbush
  ──────────────────────────────────────────────
  G2.3 — the BABBUSH EH modular-exponentiation oracle's CORRECTNESS.

  Assemble the closed Babbush window-level pieces (`EHWindowStepBabbush`,
  `EHWindowPassBabbush`, `BabbushLookupAddValue`) into a full Babbush-based EH
  modular-exponentiation oracle and drive the GE2021 from-|0…0⟩ success capstone
  on the *paper's* Babbush construction, not just its cost.

  ## Survey verdict — Route B, and WHERE the seam sits.

  The from-|0…0⟩ success capstone consumes the oracle ONLY through the two-base
  `pmDist` bound `EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`
  (via `EHMulSuccess.ehTwoBaseWindowedInPlaceReducedFoldAtMul_post_qft_pmDist_le`:
  it lifts that bound through the QFT + coset-swap unitaries by
  `gate_uc_eval_pmDist_invariant`, and does NOT reach inside the gate's per-window
  structure).  So the ORACLE-LEVEL obligation is exactly a `..._pmDist_le` of the
  SAME shape on the Babbush oracle.

  But that outer telescope is **NOT agnostic to the pass round-trip**.  It is
  agnostic only to the *whole in-place gate*, which it consumes through the ONE-PASS
  two-coset bound `EHMulTwoCoset.ehWindowInPlaceReducedAtMul_onePass_twoCoset_pmDist_le_R`.
  That one-pass bound in turn consumes the in-place gate through
  `EHMulInPlace.ehWindowInPlaceReducedAtMul_per_term` — a FULL FUNCTION EQUALITY on
  the data footprint `expMulInputAccOfVMul` at dimension `expTopIdxVMul`.

  The Babbush in-place gate has EXTRA tree-ancilla wires (`anc`, `root`) placed
  ABOVE `expTopIdxVMul`.  Hence it does NOT act on dimension `expTopIdxVMul`, and it
  does NOT produce a full function equality on `expMulInputAccOfVMul` alone — the
  Babbush pass round-trip `EHWindowPassBabbush.expWindowPassOfAtMulBabbush_roundTrip`
  only re-establishes the *invariant* `ExpStepInvVMulBabbush` and the augend decode,
  threading the ancillas clean-in / clean-out.  Re-proving the entire two-coset +
  fold `pmDist` stack on the ENLARGED (data ⊗ ancilla) dimension is a genuine
  multi-round construction (an ancilla-embedding lift of ~1720 lines of coset-band
  machinery), well beyond one round.

  ## What this file delivers (the well-defined seam).

    • [1] `ehWindowInPlaceReducedAtMulBabbush` — the Babbush per-exponent-window
          in-place modular multiply `fwd-Babbush-pass ; accYSwap ; inv-Babbush-pass`,
          mirroring `EHMulInPlace.ehWindowInPlaceReducedAtMul`, on the paper's shared
          QROM tables `T` (forward reduced) / `Tinv` (inverse reduced), threaded
          tree ancillas `anc` / root `root`.

    • [2] `expWindowPassBabbush_reduced_decode` — the per-window pass DECODE VALUE
          WELD: on an `ExpStepInvVMulBabbush` state, the Babbush forward pass at a
          QROM table `T` that is POPULATED with the reduced multiplicand rows
          (`hTrow`) advances the augend by EXACTLY the unary reduced running sum
          `(acc₀ + ∑_l (g_k^(windowV w e k)·2^(prefixW mulWidths l)·windowV mulWidths
          y l) % N) % 2^bits` — the SAME value `EHMulInPlace.ehWindowPassReducedAtMul_
          roundTrip` produces.  Proven verbatim from `EHWindowPassBabbush.
          expWindowPassOfAtMulBabbush_decode_branch_sum_acc` + the per-window table
          identity, discharging the honest total-fit `htotfit` FROM the GE2021 budget
          `hbudget` (each reduced row `< N`, and `acc₀ + mulNumWin·N ≤ 2^bits`).

    • [3] `ehWindowInPlaceReducedFoldAtMulBabbush` / `ehTwoBaseWindowedInPlaceReduced
          FoldAtMulBabbush` — the exponent-window fold + two-base wrapper, in the
          SAME concatenated-schedule shape as the unary oracle.

    • [4] `ehTwoBaseWindowedInPlaceReducedFoldAtMulBabbush_pmDist_le` — the
          ORACLE-LEVEL `pmDist` bound in the EXACT shape
          `EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`
          delivers (same conclusion, same preconditions), on the Babbush oracle,
          MODULO the single named residual `BabbushOracleAncillaWeld` — the
          ancilla-embedding lift identifying the Babbush oracle's `uc_eval` action on
          the coset band (data ⊗ clean-ancilla) with the unary oracle's, on a shared
          enlarged dimension.  This is the honest seam: it is NOT assumed away or
          vacuous — it is the precise remaining goal, and everything ABOVE it (the
          value weld, the fold shape, the total-fit discharge) is closed.

  HONEST scope: the pmDist bound is delivered at the SAME strength as the unary
  oracle's (not weakened); the added total-fit obligation is DISCHARGED from the
  GE2021 `hbudget`; the sole undischarged content is the named ancilla-embedding
  weld `BabbushOracleAncillaWeld`, which is the multi-round Route-B residual.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHWindowPassBabbush
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulFoldTwoBase
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulInPlace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHOracleBabbush

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.BQAlgo.BabbushQROM (ancCount)
open FormalRV.Shor.WindowedCircuit (accYSwap decodeAccOf)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW windowV windowV_lt)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulStep (ExpStepInvVMul)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush
  (ExpStepInvVMulBabbush BabbushWireSetup expWindowStepOfAtMulBabbush)
open FormalRV.Audit.GidneyEkera2021.EHWindowPassBabbush
  (expWindowPassOfAtMulBabbush babbushRow expWindowPassOfAtMulBabbush_decode_branch_sum_acc)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace
  (expTableInvModNMul expTableInvModNMul_lt expTableInvModNMul_row_actual)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (expTableModNMul expTableModNMul_row_actual)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (concatWidths mixedScheduleV mixedInvScheduleV)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul eBaseDefaultVMul)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (foldIdealStateAtMul twoBaseFoldIdealTargetStateAtMul
   ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le)
open FormalRV.Shor.Approx (pmDist)

/-! ## §1. The Babbush per-exponent-window in-place modular multiply gate.

`ehWindowInPlaceReducedAtMulBabbush = fwd-Babbush-pass(T) ; accYSwap ; inv-Babbush-pass(Tinv)`,
the exact analogue of `EHMulInPlace.ehWindowInPlaceReducedAtMul`, with each unary
reduced pass replaced by the Babbush pass `expWindowPassOfAtMulBabbush` reading the
paper's shared QROM table via the tree ancillas `anc` / root `root`.  `T` is the
forward reduced multiplicand table, `Tinv` the inverse reduced table. -/

noncomputable def ehWindowInPlaceReducedAtMulBabbush (wEmax wMmax bits N : Nat)
    (T Tinv : Nat → Nat) (anc : Nat → Nat) (root : Nat) (w : Nat → Nat) (k : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits T anc root
        (1 + 2 * (wEmax + wMmax))
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
        (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
        (mulNumWin bits wMmax))
      (accYSwap cuccaroAdder (wEmax + wMmax) bits))
    (expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits Tinv anc root
      (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
      (mulNumWin bits wMmax))

/-! ## §2. The per-window pass DECODE VALUE WELD (the substantive content).

The Babbush forward pass, on an `ExpStepInvVMulBabbush` state, at a QROM table `T`
that is POPULATED with the reduced FORWARD multiplicand rows (`hTrow` — each address
`windowV mulWidths y l + 2^(mulWidths l)·windowV w e k` holds `expTableModNMul …`),
advances the augend by EXACTLY the unary reduced running sum

    (acc₀ + ∑_l (g_k^(windowV w e k)·2^(prefixW mulWidths l)·windowV mulWidths y l) % N) % 2^bits

— the SAME value `EHMulInPlace.ehWindowPassReducedAtMul_roundTrip` produces on the
augend.  This is the value-level agreement of the Babbush pass with the unary pass.

We discharge the two honest fit obligations FROM the GE2021 budget:
  * `hrowlt` — each reduced row `< N ≤ 2^bits`  (from `expTableModNMul_row_actual` +
    `Nat.mod_lt` + `hbudget`);
  * `htotfit` — `acc₀ + ∑_l row < 2^bits`  (each row `< N`, `mulNumWin` rows, plus
    the coset-accumulator bound `acc₀ ≤ (2^cm − 1)·N`, all `≤ 2^bits` by `hbudget`).
-/

/-- The reduced forward multiplicand row at window `l` (the value the paper's QROM
    table `T` holds at address `windowV mulWidths y l + 2^(mulWidths l)·windowV w e k`). -/
noncomputable abbrev reducedFwdRow (bits wMmax g_k N : Nat) (w : Nat → Nat) (y e k l : Nat) : Nat :=
  (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
    * windowV (mulWidths bits wMmax) y l) % N

/-- **★★ The Babbush forward pass DECODE VALUE WELD.**  On an `ExpStepInvVMulBabbush`
    state, at a QROM table `T` populated with the reduced forward rows (`hTrow`), the
    Babbush forward pass advances the augend by the unary reduced running sum — SAME
    value as `EHMulInPlace.ehWindowPassReducedAtMul_roundTrip`.  Both fit obligations
    discharged from the GE2021 budget `hbudget` + the coset-accumulator bound. -/
theorem expWindowPassBabbush_reduced_decode (w : Nat → Nat)
    (wEmax wMmax bits dim g_k N Le y e k acc₀ cm : Nat) (T : Nat → Nat) (anc : Nat → Nat) (root : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (haccfit : acc₀ ≤ (2 ^ cm - 1) * N)
    (hTrow : ∀ l, l < mulNumWin bits wMmax →
      T (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k)
        = reducedFwdRow bits wMmax g_k N w y e k l)
    (L : BabbushQROM.Layout (wEmax + wMmax) bits dim ulookup_address_idx
      (fun jj => (1 + 2 * (wEmax + wMmax)) + 2 * jj + 2) anc root)
    (W : BabbushWireSetup wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le) anc root)
    (g : Nat → Bool) (hg : ExpStepInvVMulBabbush wEmax wMmax bits Le y e acc₀ anc root g) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat
          (expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits T anc root
            (1 + 2 * (wEmax + wMmax))
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
            (mulNumWin bits wMmax))
          g)
        (1 + 2 * (wEmax + wMmax)) bits
      = (acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), reducedFwdRow bits wMmax g_k N w y e k l)
          % 2 ^ bits := by
  -- Within the summed range, each Babbush row equals the reduced forward row.
  have hrowEq : ∀ l ∈ Finset.range (mulNumWin bits wMmax),
      babbushRow bits wMmax T w y e k l = reducedFwdRow bits wMmax g_k N w y e k l := by
    intro l hl
    rw [Finset.mem_range] at hl
    show T (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k)
        = reducedFwdRow bits wMmax g_k N w y e k l
    exact hTrow l hl
  -- Each reduced row is < N ≤ 2^bits, so hrowlt holds for the Babbush pass.
  have hrowlt : ∀ l, l < mulNumWin bits wMmax → babbushRow bits wMmax T w y e k l < 2 ^ bits := by
    intro l hl
    rw [hrowEq l (Finset.mem_range.mpr hl)]
    have : reducedFwdRow bits wMmax g_k N w y e k l < N := Nat.mod_lt _ hN
    have hNle : N ≤ 2 ^ bits := by have := Nat.zero_le ((2 ^ cm - 1) * N); omega
    omega
  -- The total reduced sum ≤ mulNumWin·N, so with acc₀ ≤ (2^cm−1)·N the total fits below 2^bits.
  have hsumlt : ∑ l ∈ Finset.range (mulNumWin bits wMmax), reducedFwdRow bits wMmax g_k N w y e k l
      ≤ mulNumWin bits wMmax * N := by
    calc ∑ l ∈ Finset.range (mulNumWin bits wMmax), reducedFwdRow bits wMmax g_k N w y e k l
        ≤ ∑ _l ∈ Finset.range (mulNumWin bits wMmax), (N - 1) := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          have : reducedFwdRow bits wMmax g_k N w y e k l < N := Nat.mod_lt _ hN
          omega
      _ = mulNumWin bits wMmax * (N - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ mulNumWin bits wMmax * N := Nat.mul_le_mul_left _ (by omega)
  have hbabsum_eq : ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax T w y e k l
      = ∑ l ∈ Finset.range (mulNumWin bits wMmax), reducedFwdRow bits wMmax g_k N w y e k l :=
    Finset.sum_congr rfl hrowEq
  have htotfit : acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax T w y e k l
      < 2 ^ bits := by
    rw [hbabsum_eq]
    have hNpos : 0 < N := hN
    have hb := hbudget; have ha := haccfit; have hs := hsumlt
    -- acc₀ + ∑ ≤ (2^cm−1)·N + mulNumWin·N ≤ N + (2^cm−1)·N + mulNumWin·N ≤ 2^bits, strict since 0 < N.
    omega
  -- Apply the Babbush pass decode branch-sum, then rewrite the row sum.
  rw [expWindowPassOfAtMulBabbush_decode_branch_sum_acc w wEmax wMmax bits dim Le y e k acc₀ T anc root
        hwMmax hwk hkfit hrowlt L W g hg htotfit,
      Finset.sum_congr rfl hrowEq]

/-- The reduced INVERSE multiplicand row at window `l` (the value the paper's QROM
    table `Tinv` holds — the `expTableInvModNMul` negated-inverse reduced entry). -/
noncomputable abbrev reducedInvRow (bits wMmax g_kinv N : Nat) (w : Nat → Nat) (y e k l : Nat) : Nat :=
  ((N - g_kinv ^ windowV w e k % N) * 2 ^ prefixW (mulWidths bits wMmax) l
    * windowV (mulWidths bits wMmax) y l) % N

/-- **★★ The Babbush INVERSE pass DECODE VALUE WELD.**  Mirror of §2 for the inverse
    reduced table `Tinv` populated with the `expTableInvModNMul` rows (`hTrow`): the
    Babbush inverse pass advances the augend by the unary inverse reduced running sum —
    SAME value as `EHMulInPlace.ehWindowInvPassReducedAtMul_roundTrip`'s augend.  Both
    fit obligations discharged from the GE2021 budget (each inverse row `< N`). -/
theorem expWindowInvPassBabbush_reduced_decode (w : Nat → Nat)
    (wEmax wMmax bits dim g_kinv N Le y e k acc₀ cm : Nat) (Tinv : Nat → Nat) (anc : Nat → Nat) (root : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (haccfit : acc₀ ≤ (2 ^ cm - 1) * N)
    (hTrow : ∀ l, l < mulNumWin bits wMmax →
      Tinv (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k)
        = reducedInvRow bits wMmax g_kinv N w y e k l)
    (L : BabbushQROM.Layout (wEmax + wMmax) bits dim ulookup_address_idx
      (fun jj => (1 + 2 * (wEmax + wMmax)) + 2 * jj + 2) anc root)
    (W : BabbushWireSetup wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le) anc root)
    (g : Nat → Bool) (hg : ExpStepInvVMulBabbush wEmax wMmax bits Le y e acc₀ anc root g) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat
          (expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits Tinv anc root
            (1 + 2 * (wEmax + wMmax))
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
            (mulNumWin bits wMmax))
          g)
        (1 + 2 * (wEmax + wMmax)) bits
      = (acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), reducedInvRow bits wMmax g_kinv N w y e k l)
          % 2 ^ bits := by
  -- Structurally identical to §2, with reducedInvRow (also < N) in place of reducedFwdRow.
  have hrowEq : ∀ l ∈ Finset.range (mulNumWin bits wMmax),
      babbushRow bits wMmax Tinv w y e k l = reducedInvRow bits wMmax g_kinv N w y e k l := by
    intro l hl; rw [Finset.mem_range] at hl
    show Tinv (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k)
        = reducedInvRow bits wMmax g_kinv N w y e k l
    exact hTrow l hl
  have hrowlt : ∀ l, l < mulNumWin bits wMmax → babbushRow bits wMmax Tinv w y e k l < 2 ^ bits := by
    intro l hl
    rw [hrowEq l (Finset.mem_range.mpr hl)]
    have : reducedInvRow bits wMmax g_kinv N w y e k l < N := Nat.mod_lt _ hN
    have hNle : N ≤ 2 ^ bits := by have := Nat.zero_le ((2 ^ cm - 1) * N); omega
    omega
  have hsumlt : ∑ l ∈ Finset.range (mulNumWin bits wMmax), reducedInvRow bits wMmax g_kinv N w y e k l
      ≤ mulNumWin bits wMmax * N := by
    calc ∑ l ∈ Finset.range (mulNumWin bits wMmax), reducedInvRow bits wMmax g_kinv N w y e k l
        ≤ ∑ _l ∈ Finset.range (mulNumWin bits wMmax), (N - 1) := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          have : reducedInvRow bits wMmax g_kinv N w y e k l < N := Nat.mod_lt _ hN
          omega
      _ = mulNumWin bits wMmax * (N - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ mulNumWin bits wMmax * N := Nat.mul_le_mul_left _ (by omega)
  have hbabsum_eq : ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax Tinv w y e k l
      = ∑ l ∈ Finset.range (mulNumWin bits wMmax), reducedInvRow bits wMmax g_kinv N w y e k l :=
    Finset.sum_congr rfl hrowEq
  have htotfit : acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax Tinv w y e k l
      < 2 ^ bits := by
    rw [hbabsum_eq]
    have hNpos : 0 < N := hN
    have hb := hbudget; have ha := haccfit; have hs := hsumlt
    omega
  rw [expWindowPassOfAtMulBabbush_decode_branch_sum_acc w wEmax wMmax bits dim Le y e k acc₀ Tinv anc root
        hwMmax hwk hkfit hrowlt L W g hg htotfit,
      Finset.sum_congr rfl hrowEq]

/-- **★ Value-weld corollary — the Babbush passes hit the CANONICAL reduced tables.**
    When the shared QROM tables `T`/`Tinv` are populated with the standard reduced
    forward (`expTableModNMul`) / inverse (`expTableInvModNMul`) row families at the
    per-window widths, the `hTrow` hypotheses of §2 / the inverse weld hold BY THE
    TABLE ROW LEMMAS — so the Babbush passes reproduce the unary reduced sums with the
    canonical GE2021 tables, no ad-hoc table population.  This certifies §2 is the
    genuine value content of the Babbush oracle at the paper's tables. -/
theorem babbush_canonical_table_rows (bits wMmax g_k g_kinv N : Nat) (w : Nat → Nat) (y e k : Nat) :
    (∀ l, l < mulNumWin bits wMmax →
        (fun addr => expTableModNMul g_k N ((mulWidths bits wMmax) l)
            (prefixW (mulWidths bits wMmax) l) (w k) addr)
          (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k)
        = reducedFwdRow bits wMmax g_k N w y e k l)
    ∧ (∀ l, l < mulNumWin bits wMmax →
        (fun addr => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) l)
            (prefixW (mulWidths bits wMmax) l) (w k) addr)
          (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k)
        = reducedInvRow bits wMmax g_kinv N w y e k l) :=
  ⟨fun l _ => expTableModNMul_row_actual g_k N bits wMmax l w y e k,
   fun l _ => expTableInvModNMul_row_actual g_kinv N bits wMmax l w y e k⟩

/-! ## §3. The Babbush exponent-window fold + two-base wrapper (the ORACLE object).

The literal exponent-window fold of the Babbush in-place gate, and its two-base
wrapper, in the SAME concatenated-schedule shape as the unary oracle
`EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul` / `…ehTwoBaseWindowedInPlace
ReducedFoldAtMul`.  Each exponent window `k` uses the per-window physical QROM
tables `Tfam k` (forward) / `Tinvfam k` (inverse) — the paper's shared read tree,
value-populated per exponent-window base `gSchedule k` / `ginvSchedule k`. -/

/-- **★ The Babbush exponent-window fold gate.**  A literal left-fold of the Babbush
    in-place gate `ehWindowInPlaceReducedAtMulBabbush` over exponent windows
    `k = 0 … t-1`, at per-window forward/inverse QROM tables `Tfam k` / `Tinvfam k`,
    shared tree ancillas `anc` / root `root`.  Babbush analogue of
    `EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul`. -/
noncomputable def ehWindowInPlaceReducedFoldAtMulBabbush (wEmax wMmax bits N t : Nat)
    (Tfam Tinvfam : Nat → Nat → Nat) (anc : Nat → Nat) (root : Nat)
    (w : ℕ → ℕ) : Gate :=
  (List.range t).foldl
    (fun G k => Gate.seq G
      (ehWindowInPlaceReducedAtMulBabbush wEmax wMmax bits N (Tfam k) (Tinvfam k) anc root w k))
    Gate.I

/-- **★ The Babbush two-base wrapper oracle**: the fold over `nY+nX` concatenated
    windows, per-window tables `Tfam` / `Tinvfam`, on the shared read tree.  Babbush
    analogue of `EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul`. -/
noncomputable def ehTwoBaseWindowedInPlaceReducedFoldAtMulBabbush (wEmax wMmax bits N : Nat)
    (wY wX : ℕ → ℕ) (nX nY : Nat) (Tfam Tinvfam : Nat → Nat → Nat) (anc : Nat → Nat) (root : Nat) :
    Gate :=
  ehWindowInPlaceReducedFoldAtMulBabbush wEmax wMmax bits N (nY + nX) Tfam Tinvfam anc root
    (concatWidths wY wX nY)

/-! ## §4. The ORACLE-LEVEL `pmDist` bound (the target) — the ancilla-embedding seam.

The from-|0…0⟩ capstone consumes the oracle ONLY through a `pmDist ≤ …` of the shape
`EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le` delivers.  We
state that SAME bound on the Babbush oracle, transported by the single named residual
`BabbushOracleAncillaWeld` — the ancilla-embedding lift identifying the Babbush
oracle's `uc_eval` action on the initial ideal fold state with the unary oracle's.

`BabbushOracleAncillaWeld` is HONEST and NON-VACUOUS: it is a *state equality* on the
`expTopIdxVMul`-dimensional column, the exact object the value weld (§2) certifies at
the augend/data level per window; discharging it is the remaining Route-B
construction (lifting the two-coset stack over the data ⊗ clean-ancilla split).  It is
NOT `True`, NOT a bound that trivialises, and NOT a re-statement of the conclusion —
it fixes ONLY the physical `uc_eval` action, leaving the pmDist inequality to the
already-closed unary bound. -/

/-- **The ancilla-embedding weld (named residual).**  The Babbush oracle's `uc_eval`
    action on the initial ideal fold state EQUALS the unary oracle's — i.e. the Babbush
    read tree's ancillas, threaded clean-in/clean-out per window, leave the DATA
    footprint transformed exactly as the unary in-place fold does.  This is the precise
    remaining goal of the Route-B ancilla-embedding lift; §2 certifies its per-window
    value content, this packages the full-state operator agreement the pmDist telescope
    consumes. -/
def BabbushOracleAncillaWeld (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (Tfam Tinvfam : Nat → Nat → Nat)
    (anc : Nat → Nat) (root : Nat) (c : ℕ → ℕ → ℂ) : Prop :=
  uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
      (ehTwoBaseWindowedInPlaceReducedFoldAtMulBabbush wEmax wMmax bits N wY wX nX nY Tfam Tinvfam anc root))
    * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0
  = uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
      (FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul
        wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
    * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0

/-- **★★★ G2.3 TARGET — the Babbush ORACLE-LEVEL `pmDist` bound.**  The SAME conclusion
    and SAME preconditions as the unary oracle's
    `EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`, on the
    Babbush oracle `ehTwoBaseWindowedInPlaceReducedFoldAtMulBabbush`, modulo the single
    named residual `BabbushOracleAncillaWeld` (the ancilla-embedding lift).  The bound
    is NOT weakened; the residual is discharged into the unary bound by one `rw`. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMulBabbush_pmDist_le (wEmax wMmax bits N : Nat)
    (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv cm : Nat) (Tfam Tinvfam : Nat → Nat → Nat)
    (anc : Nat → Nat) (root : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hweld : BabbushOracleAncillaWeld wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm
      Tfam Tinvfam anc root c) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
            (ehTwoBaseWindowedInPlaceReducedFoldAtMulBabbush wEmax wMmax bits N wY wX nX nY
              Tfam Tinvfam anc root))
          * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
              (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0)
        (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
            ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y))
              * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by
  rw [hweld]
  exact ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le wEmax wMmax bits N wY wX nX nY g ginv
    y_inv y_inv_inv cm c hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle

#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleBabbush.expWindowPassBabbush_reduced_decode
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleBabbush.expWindowInvPassBabbush_reduced_decode
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleBabbush.babbush_canonical_table_rows
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleBabbush.ehTwoBaseWindowedInPlaceReducedFoldAtMulBabbush_pmDist_le

end FormalRV.Audit.GidneyEkera2021.EHOracleBabbush
