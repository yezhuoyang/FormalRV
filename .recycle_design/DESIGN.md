# Faithful qubit-recycled semiclassical IQFT — validated design

**Status (2026-07-20):** core object DESIGNED + NUMERICALLY VALIDATED (3 independent numpy checks, all ~1e-16)
BEFORE any Lean, per `validate-core-objects-before-building`. The prior `.autoresearch` recycled object
(`recCohStageMat`/`recycledLadderStageRec`) is ABANDONED (proven FALSE for a≥2). This is the faithful replacement.

## The bug in the abandoned object (why it was false)
Abandoned stage: `recycledLadderStageRec = recycledLadderFold ; H 0 ; record`, i.e. feed-forward crz-fold
(controls = record wires `rec jc`, TARGET = reused wire 0) applied to a wire in state |0⟩, then ONE `H 0`,
then measure+record+reset. A controlled-PHASE on a |0⟩ target is identity ⇒ the crz-fold vanishes ⇒ the record
marginal is ANGLE-INDEPENDENT (kernel-proven `recCrzFold_id_of_wire0_support`), while a real IQFT is angle-dependent.
ROOT CAUSE: no PHASE-LOADING onto the reused wire — the feed-forward is fed into a fresh |0⟩ where it does nothing.

## The faithful stage (the fix — a LOCAL prefix)
Reused wire = wire 0. At stage k the reused wire must be a LIVE phase-carrying wire when the feed-forward + final H act:

    faithful stage S_k  (matrix, leftmost applied last):
        S_k = H0 · [∏_{jc∈(k,w)} controlled_Rz(rec jc, 0, ladderAngle 0 k jc)] · PK_k · H0
    c_eval sequence (first applied leftmost):
        embedU(H 0)  ;  PK_k  ;  recycledLadderFold w k ang rec  ;  embedU(H 0)  ;  (meas 0 (recordResetBody 0 (rec k)))

vs abandoned `recycledLadderStageRec = recycledLadderFold ; H0 ; record`.
TWO additions: (1) a PREP `H 0` (|0⟩→|+⟩ so there is a |1⟩ branch to phase), (2) the PHASE-KICK `PK_k`.

`PK_k` = the "Input e[...]" of GE2021 Fig. exponent-grouping = controlled-U^{2^k} from the WORK register onto the
reused wire (the modular-multiplication phase kickback). Abstractly: `PK_k = controlled-U_k`, `U_k` pairwise-commuting
unitaries on the work register (powers of one U = ×g mod N; they share an eigenbasis, so WLOG simultaneously diagonal;
the equivalence is basis-independent since work is traced out). This is what the abandoned object was missing entirely.

## Validated object (fixed-dim density-channel form the Lean uses)
- dim = 1 + w + T. wire 0 = reused control; wires [1,1+w) = records (rec k = 1+k); wires [1+w,1+w+T) = work.
- input ρ0 = |0⟩⟨0|_0 ⊗ |0…0⟩⟨0…0|_rec ⊗ ρ_work.
- countdown k = w−1 … 0: ρ ← record_channel_k( S_k ρ S_k† );  record_channel_k = measure wire0, CNOT 0→rec k, reset 0.
- record-marginal = trace out wire 0 AND work → w-qubit density on records; its diagonal = record distribution.

## What was validated (numerics in this folder)
- `validate_faithful.py` — product phase-kick input, recycled record dist vs coherent IQFT dist: worst 4.4e-16.
- `validate_entangled.py` — GENUINELY ENTANGLED work register (controlled-U^{2^k}, the case the EH weld produces),
  recycled record dist vs coherent phase-estimation control dist: worst 4.4e-16.
- `validate_fixeddim.py` — the EXACT fixed-dim density-channel + ptrace record-marginal form: worst 3.3e-16.
- Alignment: record-k ↔ coherent control wire-k (LSB-first records), NO extra bit reversal between them.
- (`.autoresearch/qft_validate.py` independently validates the general-input semiclassical≡coherent at 3.3e-16.)

## Coherent target + reuse of the CLOSED machinery
Coherent counterpart = w control wires (each |+⟩) + work; controlled-U_k on control wire k; coherent IQFT on the w
control wires; Born-measure controls. Equivalent to: (prep H^⊗w ; phase-kicks) produce input σ, then `scIQFTAt (w+T) 0 w`
reads σ. So coherent-marginal = `scIQFTAt`-marginal on σ, and the CLOSED `scIQFTAt_diag` / `h2foldAt`
(SemiClassicalTwoRegIQFT.lean) bridge scIQFTAt ↔ `coherentCountdownAt` ↔ `liftedTwoRegQFT` — reuse verbatim for the
QFT half. The NEW content = recycled record-marginal = scIQFTAt-marginal-on-σ (cross-dimensional: 1 reused wire vs w).

## Reusable existing scaffolding (survey done)
- `RecycledLadderCapstone.lean`: `recycledLadderFold` (feed-forward fold, KEEP), `recordResetBody`, `recycledLadderCountdown`
  recursion shape, phase-count-match (STEP-0 wall already closed), the per-stage-coherence fold lemmas being built
  (recycled ladder = H0·crzFold under MeasFixed on records) — extend to the faithful stage.
- `RecycledOutcomeRecord.lean`: `recordResetBody`, `recordMeas_ctrl_reset(_right)`, `recordedReduced`, `recTuple_is_leading`
  (record↔control endianness), CNOT-records-bit.
- `SemiClassicalTwoRegIQFT.lean` (CLOSED): `scIQFTAt`, `scIQFTAt_diag`, `h2foldAt`, `semiClassicalCountdownAt`,
  `coherentCountdownAt`, `UComm`/`uComm_defers` deferral engine, two-register join theorems, `liftedTwoRegQFT` weld.
- `SemiClassicalQFT.lean`: `scCPhase`. `SemiClassicalQFTIQFTIdentify`: `measFixed_conj`, `scCPhase_coherent_on_measfixed`,
  `proj_comm_controlled_Rz`.

## Proof architecture (primary route — reassess after first Lean rounds; DO NOT over-plan)
1. Define the faithful stage `recStageFaithful` (+ `PK_k` abstract controlled-U on work) and `recCountdownFaithful`.
   Its scCPhase/phase-count and well-typedness carry from the existing lemmas (only a prefix added).
2. Coherentize (same dim): `recCountdownFaithful = recCohCountdownFaithful` under MeasFixed-on-records — analog of the
   existing `recH2Fold`, now on the faithful stage (H0·crzFold·PK·H0). Reuse `measFixed_conj` + the generalised
   `recycled coherent fold` lemmas already in RecycledLadderCapstone.
3. Cross-dimensional marginal identity (the genuine new content, now TRUE): `recCohCountdownFaithful` record-marginal
   (ptrace wire0+work) diagonal = `scIQFTAt (w+T) 0 w`-marginal on σ = phase-kicked input. Candidate technique:
   record-copy deferral (defer each reused-wire measurement onto the FROZEN disjoint record wire rec k, `uComm_defers`
   on the record wire) + the record↔control endianness `recTuple_is_leading`, threading the a-stage induction.
4. Chain the CLOSED `scIQFTAt_diag`/`h2foldAt` → coherent → `liftedTwoRegQFT`; then two-register assembly (offset to
   base a for register B) via `scTwoRegIQFT_join_coherentU`; finally weld into the EH measured-density QFT stage.

## ROUND-3b STATEMENT LOCKED (2026-07-20, `validate_round3b.py`, per-slice 4.4e-16)
The cross-dim identity holds PER-(control=o, work=y) DIAGONAL SLICE (stronger than work-traced; reuses
`partial_meas_index`). Target (faithful analog of the FALSE `RecMarginalIdentitySingle`, but TRUE):
  ∀ o (ho:o<2^w) (y:Fin(2^(w+T)/2^w)),
    (ptraceFirst 1 (w+T) (recCohCountdownFaithful w ang rec pk w INPUT)) [pmi ⟨o,ho⟩ y]diag.re
      = (c_eval (embedU (coherentCountdownAt _ base w)) σ) [pmi ⟨o,ho⟩ y]diag.re
with INPUT = fresh |0⟩_0 ⊗ |0⟩_records ⊗ ρ_work; σ = coherent phase-kicked input; rec k = 1+k (record k ↔ control
wire k, LSB, NO extra bit-reversal vs coherentCountdownAt). Frame options: coherent in 1+w+T at base 1 (wire 0
spectator |0⟩), then ptrace/reindex; or w+T at base 0 after peel. pk relocation (wire 0 recycled ↔ wire k coherent)
= single-qubit gate reloc for the PRODUCT case (pk k = Rz on wire), swap(0,1+k)-conjugation for the ENTANGLED
(controlled-U-from-work) case. PRODUCT case (T=0 or work-spectator) = cleanest FIRST milestone; ENTANGLED = the
EH-weld case (layer on after).
PAPER CONFIRMATION (main.tex:1012-1016 + Fig exponent-grouping): exponent qubits phased by feed-forward (R_z) from
prev measurements, used as modmult controls (the phase-kick), measured in frequency basis (QFT+measure), discarded+
recycled. Feed-forward R_z and modmult are BOTH diagonal-on-the-qubit ⇒ COMMUTE ⇒ my stage order (pk then
feed-forward) = paper's (feed-forward then pk). No source code for GE2021 (resource paper); Griffiths-Niu
quant-ph/9511007 is the semiclassical-QFT reference. NO GAP — faithfully formalizing the paper.

## Hard rules
Verify with `lake env lean` (NOT lake build); kernel-clean; `#verify_clean`; no sorry/native_decide/admit.
lean-lsp crashes on the Unicode files → compile-driven only. Branch audit/ge2021-eh-oracle-m1; do not commit; do not
touch .autoresearch/ root. VALIDATE any new core object numerically before building on it.
