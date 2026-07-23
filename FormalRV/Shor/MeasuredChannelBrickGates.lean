/-
  FormalRV.Shor.MeasuredChannelBrickGates — kernel-cleanliness gates for the measured-coherent
  density-channel BRICKS that the exact-constant weld (STEP 6+) consumes.
  ════════════════════════════════════════════════════════════════════════════════════════════

  These three theorems are the reusable atoms that make "the measured circuit IS the reversible
  unitary on the encoded subspace, coherences intact" go through at the amplitude/superposition
  level.  They COMPILE clean, but were not previously `#verify_clean`-gated; this file adds the
  gates so the finish-line rigor standard (axioms ⊆ {propext, Classical.choice, Quot.sound})
  holds for every brick the coherence pipeline rides on.

    • `measANDUncompute_perfect`            — Gidney's merged-AND uncompute atom (X-basis measure +
      classically-controlled `CZ` fixup) is the PERFECT uncompute on the computed family
      (the per-node lever of `MeasuredBabbushReadChannel.unaryQROMPosCoh_channel`).
    • `measWordUncompute_splitPhaseLookup`  — the word-level split-phase-lookup uncompute channel.
    • `physMeasWindowedModNMulInPlace_channel` — the WHOLE physical measured modular multiplier's
      density channel = the reversible multiplier's conjugation (the worked precedent that
      STEPS 7–9 instantiate).

  Pure gate file: no new definitions, no `sorry`, no `native_decide`, no axioms.
-/
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Shor.SplitPhaseFixup
import FormalRV.Shor.MeasuredCoherentCircuit
import FormalRV.Verifier.ProofGate

#verify_clean FormalRV.Shor.MeasuredANDUncompute.measANDUncompute_perfect
#verify_clean FormalRV.Shor.SplitPhaseFixup.measWordUncompute_splitPhaseLookup
#verify_clean FormalRV.Shor.MeasuredCoherentCircuit.physMeasWindowedModNMulInPlace_channel
