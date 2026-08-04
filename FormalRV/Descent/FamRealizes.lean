/-
  FormalRV.Descent.FamRealizes
  ────────────────────────────
  **ONE OBJECT: THE CONTROLLED-POWERS PPM PROGRAM, WITH ITS EXACT DENOTATION PROVED.**

  Until now the two halves lived in different programs, and I said so:

  * `ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly` proved an EXACT (ε = 0) per-branch
    denotation — but for `exactShorPPM`, whose oracle stage is a single UNCONTROLLED gate.
  * `PPMSuccessFam` put genuine CONTROLLED POWERS into the program (`famOracleGate`,
    `uc_eval_famOracleGate_eq_controlled_powers`) and proved `exactShorPPMFam_wf` — but carried no
    per-branch denotation theorem.

  They join for a reason that was sitting in the definition the whole time
  (`PPMSuccessFam.lean:600`):

      exactShorPPMFam k bits N a ainv anc
        = exactShorPPM (famWidth k bits N a ainv) k (k+1) anc (famOracleGate k bits N a ainv)

  The family program IS the general program instantiated at the family oracle gate.  So the exact
  denotation theorem applies to it VERBATIM — the only thing needed was its two Gate-IR side
  conditions, and `PPMSuccessFam` already proves both parametrically
  (`famOracleGate_opsOK`, `famOracleGate_width_le`, from `ctrlFold_opsOK`/`ctrlFold_width_le`).

  ## What this delivers

  `exactShorPPMFam_realizes_exactly` — a SINGLE `PPMProg` that simultaneously:

  * contains the `k+1` controlled powers `a^(2^i) mod N`, each controlled on its own phase wire, with
    `revIndex` matching `WholeProgramExact.shorOracleStage` (`shorOracleStage_family_anchor`, `rfl`);
  * has its per-branch denotation PROVED, with the EXACT (unbanded) inverse QFT — no band parameter,
    no `iqftMat`, no `ε` anywhere in the statement or hypotheses;
  * is well formed (`exactShorPPMFam_wf`), parametrically, with nothing `decide`d.

  Parametric in `k, bits, N, a, ainv, anc` and in the branch `ω` and input `ψ`.

  ## Honest scope

  * This is COMPILER correctness of the controlled-powers program: its denotation is the intended
    operator composition.  It is NOT a success-probability claim.
  * **The end-to-end probability is still NOT derived from the program.**
    `PPMSuccessFam.famSuccessProb_ge_kappa` remains conditional on `FamPhaseMarginalBridge`, which is
    a `def … : Prop`, not a theorem.  All five of its residuals — (b1a) controlled powers,
    (b1b) width transport, (b2) H layer, (b3) input frame, (b4) bit-reversal — are now separate
    theorems; what is missing is their ASSEMBLY into the bridge's single equation.
  * The clean-control-ancilla hypothesis is irremovable in this construction (`ctrlAnc`'s uncompute
    flips a dirty ancilla), so it will appear in any final statement.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.PPMSuccessFam
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 40000

namespace FormalRV.Descent.FamRealizes

open FormalRV.Framework FormalRV.PauliRotation FormalRV.BQAlgo FormalRV.PPM.Prog
open FormalRV.Descent FormalRV.Descent.PPMSuccessFam FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Resource
open Matrix

/-- **★★★★★ ONE OBJECT: CONTROLLED POWERS *AND* A PROVED EXACT DENOTATION.**

The family program's per-branch denotation, with the EXACT inverse QFT — no band, no `ε`.  Obtained
by instantiating `exactShorProgram_compiles_and_realizes_exactly` at the family oracle gate, which is
legitimate because `exactShorPPMFam` is *definitionally* `exactShorPPM` at that gate
(`PPMSuccessFam.lean:600`), and because both Gate-IR side conditions are proved parametrically. -/
theorem exactShorPPMFam_realizes_exactly (k bits N a ainv anc : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ω : Nat → Bool) (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    (progDenote (ampsWidth (famWidth k bits N a ainv)
          (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))) ω []
        (exactShorPPMFam k bits N a ainv anc)).mulVec
      (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
        (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
        (famWidth k bits N a ainv) ψ)
    = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))) 0
        * (gphase (famOracleGate k bits N a ainv)
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth (famWidth k bits N a ainv)
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))) ω
            (MeasureStage.afterTrace ω []
              (lowerFlatN (famWidth k bits N a ainv) 0
                (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv)))))
            (Prims.measurePhasePPM anc
              (PPMProg.cwidth (lowerFlatN (famWidth k bits N a ainv) 0
                (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))) (k + 1))).mulVec
          (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
            (ancOutAmpsN ω (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))) 0)
            (famWidth k bits N a ainv)
            ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
                * applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
                * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec ψ)) :=
  exactShorProgram_compiles_and_realizes_exactly (famWidth k bits N a ainv) k (k + 1) anc
    (famOracleGate k bits N a ainv)
    (famOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (famOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)
    (phase_le_famWidth k bits N a ainv) ω ψ

/-- **★★★★ THE CONJUNCTION, IN ONE STATEMENT.**  The same `PPMProg` is well formed AND has the exact
per-branch denotation — so "controlled powers" and "proved semantics" are properties of ONE object,
not two.  (Both conjuncts depend on the same `(k, bits, N, a, ainv, anc)`; there is no free
parameter linking them, unlike the round-4 conjunction the audit flagged.) -/
theorem exactShorPPMFam_wf_and_realizes (k bits N a ainv anc : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf (exactShorPPMFam k bits N a ainv anc) = true
    ∧ ∀ (ω : Nat → Bool) (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ),
        (progDenote (ampsWidth (famWidth k bits N a ainv)
              (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))) ω []
            (exactShorPPMFam k bits N a ainv anc)).mulVec
          (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
            (famWidth k bits N a ainv) ψ)
        = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))) 0
            * (gphase (famOracleGate k bits N a ainv)
                * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
          • (progDenote (ampsWidth (famWidth k bits N a ainv)
                (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))) ω
                (MeasureStage.afterTrace ω []
                  (lowerFlatN (famWidth k bits N a ainv) 0
                    (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv)))))
                (Prims.measurePhasePPM anc
                  (PPMProg.cwidth (lowerFlatN (famWidth k bits N a ainv) 0
                    (exactQpeRotsN (k + 1)
                      (gateRots (famOracleGate k bits N a ainv))))) (k + 1))).mulVec
              (stateOver
                (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
                (ancOutAmpsN ω (exactQpeRotsN (k + 1)
                  (gateRots (famOracleGate k bits N a ainv))) 0)
                (famWidth k bits N a ainv)
                ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
                    * applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
                    * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec ψ)) :=
  ⟨exactShorPPMFam_wf k bits N a ainv anc hbits hN_pos hN hN2,
   fun ω ψ => exactShorPPMFam_realizes_exactly k bits N a ainv anc hbits hN_pos hN hN2 ω ψ⟩

/-! ### Why there is no explicitly-written `N = 15` instance here.

The parametric theorems above COVER `N = 15` (`bits = 5, k = 7, a = 2, ainv = 8`): all four
multiplier preconditions hold there (`1 ≤ 5`, `0 < 15`, `15 ≤ 32`, `30 ≤ 32`), so
`exactShorPPMFam_wf_and_realizes 7 5 15 2 8 anc` is a legitimate application.

What is NOT possible is writing that instance out as its own theorem: elaborating the statement at
concrete values forces the elaborator to unfold `famWidth 7 5 15 2 8`, and at that size
(≈3600 wires — the multiplier's ~400 Toffolis times 8 controlled powers, since `ctrlAnc` allocates
one ancilla per Toffoli and never reuses them) the file worker STACK-OVERFLOWS.  Measured, not
guessed: it crashed at `maxRecDepth 40000`.

That is a statement about term size, not about the mathematics — the parametric theorem applies at
those arguments regardless.  Any future concrete witness must either use a toy `(bits, N)` or avoid
forcing `famWidth`. -/

#verify_clean FormalRV.Descent.FamRealizes.exactShorPPMFam_realizes_exactly
#verify_clean FormalRV.Descent.FamRealizes.exactShorPPMFam_wf_and_realizes

end FormalRV.Descent.FamRealizes
