/-
  FormalRV.Descent.RealOracleInstance
  ───────────────────────────────────
  **`exactShorPPM` AT THE REAL MODULAR-MULTIPLICATION ORACLE — POSITIONED, PARAMETRIC.**

  `ExactShorPPM`'s §10 witness runs `exactShorPPM 11 7 8 11 demoOracle15` where
  `demoOracle15 = CCX 8 9 10 ⨾ CX 8 9` is a THREE-GATE TOY, and that module's own note says so:

      "⚠ HONEST, and it matters: the ORACLE here is the small explicit `Gate` `CCX 8 9 10 ⨾ CX 8 9`
       … discharging `decide` on the `N = 15` modular-multiplication `Gate` is not attempted."

  This module removes the toy.  The oracle becomes
  `Gate.shiftBy (k+1) (modmult_MCP_gate bits N a ainv)` — the repo's VERIFIED SQIR multiplier
  (`Arithmetic/ModMult/ModMultDef.lean:105`, the same term `SuccessBound.compilerOracle_toGate`
  proves the compiler consumes), relabelled to sit ABOVE the `k+1` phase wires — and the register
  becomes `(k+1) + (bits + sqir_modmult_rev_anc bits)`: the phase register plus EXACTLY the
  register `probability_of_success` and `SuccessBound.compilerOracleFamily` run on.

  ## What this buys, precisely

  `ExactShorPPM.exactShorPPM_wf_exact_conj_bound` is a conjunction whose own audit note reads:

      "**Nothing in the statement links `g` to `compilerOracleFamily a ainv N bits`, nor `n` to
       `bits + sqir_modmult_rev_anc bits`.**  At the `N = 15` witness the halves are not even on
       the same register (390 wires vs 39) and use different oracles."

  §4 below is that conjunction with BOTH of those links made: `g` is the real multiplier at the
  SAME `(bits, N, a, ainv)` the success half scores, and `n` is the phase register plus the success
  half's own register.  It is still a conjunction — §6 says exactly what is missing to make it an
  implication, and that missing thing is NOT the side conditions.

  Three hypotheses also disappear.  §2 discharges `opsOK`, `width ≤ n` and `k+1 ≤ n` —
  parametrically, with NO `decide` in any side-condition proof — from hypotheses the conjunction
  ALREADY carries (`VerifiedCircuitSizing` and `BasicSettingRelaxed`), so §4 has strictly fewer
  hypotheses than the theorem it instantiates (`n` and `g` are determined too) while covering a
  strictly better oracle.

  `decide` occurs exactly twice, both in §5 and both on resource arithmetic (`realWidth_at_15`,
  `realOracle15_is_not_a_toy`); no other theorem in this file depends on either.

  ## Reuse (nothing here is re-proved)

  * `OracleSideConditions.opsOK_of_wellTyped` / `width_le_of_wellTyped`
    (`Descent/OracleSideConditions.lean:55,68`) — `Gate.WellTyped` projects onto both guards.
  * `modmult_MCP_gate_wellTyped`
    (`Arithmetic/ModMult/Internal/AccumulatorRange/CleanBundleAndAdapter.lean:455`).
  * `Gate.shiftBy_wellTyped` / `Gate.shiftBy_applyNat` / `Gate.shiftBy_applyNat_below`
    (`Arithmetic/Adder/Gidney.lean:121,67,46`) — the positioning transport.
  * `ExactShorPPM.exactShorPPM_wf`, `exactShorProgram_compiles_and_realizes_exactly`,
    `exactShorPPM_wf_exact_conj_bound` (`Descent/ExactShorPPM.lean:936,1013,1073`).

  ## ⚠⚠ THE FOURTH GAP — READ §6 BEFORE QUOTING ANYTHING ABOVE IT

  `exactShorPPM` takes ONE oracle `Gate` and its stage-2 factor is the UNCONTROLLED `applyMat n g`.
  QPE's stage 2 is `WholeProgramExact.shorOracleStage` = `controlled_powers` — `k+1` DIFFERENT
  family members, each CONTROLLED on its own phase wire.  §6.1 PROVES (does not assert) that the
  object this module installs is completely independent of the phase register — the opposite
  structural character from a controlled cascade — and §6.2 names the missing identity as a `Prop`
  and states exactly what is and is not established about it.  This module CLOSES the side
  conditions and TIGHTENS the parameter linkage; it does NOT close that identity, and no theorem
  here may be read as saying the compiled `PPMProg` realises `QPE_var_lsb`.
-/
import FormalRV.Descent.ExactShorPPM
import FormalRV.Descent.OracleSideConditions
import FormalRV.Arithmetic.Adder.Gidney
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.RealOracleInstance

open FormalRV.Framework
open FormalRV.PauliRotation
open FormalRV.Resource
open FormalRV.BQAlgo
open FormalRV.PPM.Prog
open FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.Dictionary (revPerm)

/-! ## §1. THE POSITIONED REAL ORACLE, AND ITS REGISTER. -/

/-- The register the compiled program runs on: `k+1` phase wires, then the verified multiplier's
own `modmult_total_dim bits = bits + sqir_modmult_rev_anc bits` data-plus-workspace wires.  The
second summand is LITERALLY the register `SuccessBound.compilerOracleFamily` and
`probability_of_success` use. -/
def realWidth (k bits : Nat) : Nat := (k + 1) + modmult_total_dim bits

/-- Unfolded, so the joint with the success half is inspectable rather than asserted. -/
theorem realWidth_eq (k bits : Nat) :
    realWidth k bits = (k + 1) + (bits + sqir_modmult_rev_anc bits) := rfl

/-- **THE REAL SHOR ORACLE, POSITIONED.**  `modmult_MCP_gate bits N a ainv` — the term
`SuccessBound.compilerOracle_toGate` proves the compiler's `Circ` expands to — relabelled by
`Gate.shiftBy (k+1)` so that it acts on the data wires ABOVE the `k+1` phase wires that
`hLayerMat n (k+1)` and the sweep own. -/
def realOracleGate (k bits N a ainv : Nat) : Gate :=
  Gate.shiftBy (k + 1) (modmult_MCP_gate bits N a ainv)

/-- The QPE family member at iterate `i`: multiplication by `a^(2^i) mod N`, positioned.  This is
the per-`i` gate of `SuccessBound.compilerOracleFamily a ainv N bits`, up to the positioning. -/
def realOracleFamilyGate (k bits N a ainv i : Nat) : Gate :=
  realOracleGate k bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)

/-! ## §2. THE TWO SIDE CONDITIONS, PARAMETRICALLY — no `decide`, no toy gate. -/

/-- The positioned oracle is `Gate.WellTyped` at the phase-plus-multiplier register. -/
theorem realOracleGate_wellTyped (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    Gate.WellTyped (realWidth k bits) (realOracleGate k bits N a ainv) :=
  Gate.shiftBy_wellTyped (k + 1) (modmult_total_dim bits) _
    (modmult_MCP_gate_wellTyped bits N a ainv hbits hN_pos hN hN2)

/-- **★★ `opsOK` FOR THE POSITIONED REAL ORACLE.**  The guard `exactShorPPM_wf` and
`exactShorProgram_compiles_and_realizes_exactly` carry, discharged for the real multiplier at every
parameter tuple satisfying the modmult preconditions. -/
theorem realOracleGate_opsOK (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    opsOK (realOracleGate k bits N a ainv) = true :=
  FormalRV.Descent.OracleSideConditions.opsOK_of_wellTyped _ _
    (realOracleGate_wellTyped k bits N a ainv hbits hN_pos hN hN2)

/-- **★★ `width ≤ n` FOR THE POSITIONED REAL ORACLE**, at any register at least as wide as the
phase-plus-multiplier one. -/
theorem realOracleGate_width_le (k bits N a ainv n : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (hn : realWidth k bits ≤ n) :
    width (realOracleGate k bits N a ainv) ≤ n :=
  le_trans
    (FormalRV.Descent.OracleSideConditions.width_le_of_wellTyped _ _
      (realOracleGate_wellTyped k bits N a ainv hbits hN_pos hN hN2))
    hn

/-- The phase register fits: `k+1 ≤ realWidth k bits`, the third guard `exactShorPPM` carries. -/
theorem phase_le_realWidth (k bits : Nat) : k + 1 ≤ realWidth k bits :=
  Nat.le_add_right _ _

/-- Both guards at EVERY family member `i` — so whoever closes §6's cascade identity already has
the side conditions for all `k+1` controlled powers, not just one. -/
theorem realOracleFamilyGate_opsOK (k bits N a ainv i : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    opsOK (realOracleFamilyGate k bits N a ainv i) = true :=
  realOracleGate_opsOK k bits N _ _ hbits hN_pos hN hN2

theorem realOracleFamilyGate_width_le (k bits N a ainv i n : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (hn : realWidth k bits ≤ n) :
    width (realOracleFamilyGate k bits N a ainv i) ≤ n :=
  realOracleGate_width_le k bits N _ _ n hbits hN_pos hN hN2 hn

/-! ## §3. THE PROGRAM, INSTANTIATED AT THE REAL ORACLE. -/

/-- **★★★ THE COMPILED PROGRAM IS WELL FORMED AT THE REAL ORACLE.**  `exactShorPPM_wf` with its
two Gate-IR guards discharged by §2 — the toy gate is gone. -/
theorem realShorPPM_wf (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf
        (exactShorPPM (realWidth k bits) k (k + 1) anc (realOracleGate k bits N a ainv)) = true :=
  exactShorPPM_wf (realWidth k bits) k (k + 1) anc (phase_le_realWidth k bits) _
    (realOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (realOracleGate_width_le k bits N a ainv _ hbits hN_pos hN hN2 le_rfl)

/-- …and at every family member, for the same reason. -/
theorem realShorPPM_wf_family (k bits N a ainv i anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf
        (exactShorPPM (realWidth k bits) k (k + 1) anc
          (realOracleFamilyGate k bits N a ainv i)) = true :=
  realShorPPM_wf k bits N _ _ anc hbits hN_pos hN hN2

/-- **★★★★ THE PER-BRANCH CLOSED FORM, AT THE REAL ORACLE.**  `ExactShorPPM`'s capstone with `g`
instantiated at the verified multiplier and `n` at the phase-plus-multiplier register: on EVERY
measurement branch `ω`, the compiled PPM program of all four stages equals an explicit branch scalar
times the stage-4 operator applied to the ideal QPE vector.  Exact — no band, no `ε`.

⚠ The stage-2 factor is `applyMat _ (realOracleGate …)`, ONE uncontrolled multiplication.  See §6. -/
theorem realShorProgram_realizes_exactly
    (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ω : Nat → Bool) (ψ : Fin (2 ^ realWidth k bits) → ℂ) :
    (progDenote
        (ampsWidth (realWidth k bits)
          (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))) ω []
        (exactShorPPM (realWidth k bits) k (k + 1) anc (realOracleGate k bits N a ainv))).mulVec
      (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))
        (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))
        (realWidth k bits) ψ)
    = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))) 0
        * (gphase (realOracleGate k bits N a ainv)
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote
          (ampsWidth (realWidth k bits)
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))) ω
          (MeasureStage.afterTrace ω []
            (lowerFlatN (realWidth k bits) 0
              (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv)))))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth
              (lowerFlatN (realWidth k bits) 0
                (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv)))))
            (k + 1))).mulVec
        (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))
          (ancOutAmpsN ω (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))) 0)
          (realWidth k bits)
          ((denoteSeq (realWidth k bits) (exactIQFTRots (k + 1))
              * applyMat (realWidth k bits) (realOracleGate k bits N a ainv)
              * hLayerMat (realWidth k bits) (k + 1)).mulVec ψ)) :=
  exactShorProgram_compiles_and_realizes_exactly (realWidth k bits) k (k + 1) anc _
    (realOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (realOracleGate_width_le k bits N a ainv _ hbits hN_pos hN hN2 le_rfl)
    (phase_le_realWidth k bits) ω ψ

/-! ## §4. ★★★★★ THE CONJUNCTION, WITH BOTH PARAMETER LINKS MADE.

`ExactShorPPM.exactShorPPM_wf_exact_conj_bound` has free `n` and free `g`, and its own audit note
records that nothing ties either to the success half.  Here `g` is the real multiplier at the SAME
`(bits, N, a, ainv)` the success half scores, and `n = (k+1) + (bits + sqir_modmult_rev_anc bits)`
is the phase register plus the success half's OWN register.  It also carries strictly FEWER
hypotheses: `hops`, `hw` and `hk` are gone, discharged by §2 from `h_sizing` and `h_basic_r`.

It is STILL A CONJUNCTION.  §6 is the reason. -/

/-- **★★★★★ THE THREE CONJUNCTS AT THE REAL ORACLE, ON THE SUCCESS HALF'S OWN REGISTER.**

1. `exactShorPPM (realWidth k bits) k (k+1) anc (realOracleGate k bits N a ainv)` is a well-formed
   `PPMProg`;
2. its per-branch denotation is the EXACT QPE closed form (no band, no `ε`);
3. the Shor success bound `≥ κ/(log₂N)⁴` holds for the whole-program operator whose
   measurement-basis stage is the same exact ladder — at the same `(a, ainv, r, N, bits)` and on the
   register `bits + sqir_modmult_rev_anc bits` that conjuncts 1–2 now sit above.

⚠ **HONEST SCOPE.**  Conjuncts 1–2 are about a `PPMProg`; conjunct 3 is about
`WholeProgramExact.shorProgramOp`, a SQIR matrix, and its proof term is
`exactPPMShor_succeeds_relaxed` — PRE-EXISTING content.  What is new relative to
`exactShorPPM_wf_exact_conj_bound` is that the two halves now share `(bits, N, a, ainv)` and the
data register, and that the oracle is the verified multiplier rather than a three-gate toy.  The
halves are still DIFFERENT OBJECTS: a `Gate` versus a `controlled_powers` matrix.  §6. -/
theorem realOracle_wf_exact_conj_bound
    (a ainv r N bits k anc : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    PPMProg.wf
        (exactShorPPM (realWidth k bits) k (k + 1) anc (realOracleGate k bits N a ainv)) = true
    ∧ (∀ (ω : Nat → Bool) (ψ : Fin (2 ^ realWidth k bits) → ℂ),
        (progDenote
            (ampsWidth (realWidth k bits)
              (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))) ω []
            (exactShorPPM (realWidth k bits) k (k + 1) anc
              (realOracleGate k bits N a ainv))).mulVec
          (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))
            (realWidth k bits) ψ)
        = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))) 0
            * (gphase (realOracleGate k bits N a ainv)
                * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
          • (progDenote
              (ampsWidth (realWidth k bits)
                (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))) ω
              (MeasureStage.afterTrace ω []
                (lowerFlatN (realWidth k bits) 0
                  (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv)))))
              (Prims.measurePhasePPM anc
                (PPMProg.cwidth
                  (lowerFlatN (realWidth k bits) 0
                    (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv)))))
                (k + 1))).mulVec
            (stateOver
              (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))))
              (ancOutAmpsN ω (exactQpeRotsN (k + 1) (gateRots (realOracleGate k bits N a ainv))) 0)
              (realWidth k bits)
              ((denoteSeq (realWidth k bits) (exactIQFTRots (k + 1))
                  * applyMat (realWidth k bits) (realOracleGate k bits N a ainv)
                  * hLayerMat (realWidth k bits) (k + 1)).mulVec ψ)))
    ∧ FormalRV.Descent.WholeProgramExact.probSuccessOfOp a r N (k + 1) bits
        (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
        (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
          (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
          (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
            • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1)))))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  obtain ⟨hbits, hN, hN2⟩ := h_sizing
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le a) h_basic_r.1.2
  exact ⟨realShorPPM_wf k bits N a ainv anc hbits hN_pos hN hN2,
    fun ω ψ => realShorProgram_realizes_exactly k bits N a ainv anc hbits hN_pos hN hN2 ω ψ,
    FormalRV.Descent.WholeProgramExact.exactPPMShor_succeeds_relaxed a ainv r N (k + 1) bits
      (Nat.succ_pos k) h_basic_r ⟨hbits, hN, hN2⟩ h_inv⟩

/-! ## §5. THE NON-VACUOUS WITNESS — `N = 15`, ODD.

The hypotheses of §4 are jointly satisfiable at an ODD modulus, so §4 is not vacuous.  The three
witnesses are the repo's own (`ProgramAdapters.witness15_basic/_sizing/_inv`), the same ones
`SuccessBound.compilerOracle_success_at_15` uses, and the register is
`realWidth 7 5 = 8 + (5 + 26) = 39` — versus the toy witness's 11.

⚠ **The price is visible in the build log.**  `ExactShorPPM`'s §10 emits an `exponent 390 exceeds
the threshold` notice; the statement below emits `exponent 8659`, because the PPM state space is
`2 ^ ampsWidth 39 (ancAmpsN …)` and the real multiplier's `1459` gates compile to a rotation
sequence needing `8620` teleportation ancillas.  That is a 22× larger object, and it is the honest
cost of replacing the three-gate toy — nothing here makes the real oracle cheap. -/

/-- The `N = 15` register is the phase register plus the verified multiplier's own. -/
theorem realWidth_at_15 : realWidth 7 5 = 39 := by decide

/-- **★★ THE ORACLE REALLY IS THE REAL ONE — a KERNEL-CHECKED structural separation from the toy.**

Paired with its own negative control, so the numbers cannot be read as confirming whatever object
happens to be there: the positioned real multiplier at `N = 15` has width `31`, `1459` gates and
`400` Toffolis, against `ExactShorPPM.demoOracle15` — the gate every previous witness used — at
width `11`, `2` gates and `1` Toffoli.  Both columns are asserted, so a wrong object cannot make
the statement pass by accident on either side.  `decide`, so the KERNEL checks it, not `#eval`.
The `31 ≤ realWidth 7 5 = 39` slack is the eight wires the multiplier declares but never touches. -/
theorem realOracle15_is_not_a_toy :
    width (realOracleGate 7 5 15 2 8) = 31
    ∧ gateCount (realOracleGate 7 5 15 2 8) = 1459
    ∧ countToffoli (realOracleGate 7 5 15 2 8) = 400
    ∧ width demoOracle15 = 11
    ∧ gateCount demoOracle15 = 2
    ∧ countToffoli demoOracle15 = 1 := by decide

/-- **★★★ THE WELL-FORMEDNESS WITNESS AT THE REAL `N = 15` ORACLE.**  No hypotheses, no `decide` on
the gate — the guards come from §2, parametrically.  `ExactShorPPM`'s §10 could only state this for
`demoOracle15`. -/
theorem realShorPPM_wf_at_15 (anc : Nat) :
    PPMProg.wf (exactShorPPM (realWidth 7 5) 7 8 anc (realOracleGate 7 5 15 2 8)) = true :=
  realShorPPM_wf 7 5 15 2 8 anc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **★★★★ THE THREE CONJUNCTS AT `N = 15`, WITH THE REAL ORACLE AND NO HYPOTHESES.**  `N = 15` is
odd, `bits = 5`, `m = k+1 = 8`, `a = 2`, `ainv = 8`, `r = 4`; the register is 39 wires, of which 31
are the verified multiplier's. -/
theorem realOracle_conj_bound_at_15 (anc : Nat) :
    PPMProg.wf (exactShorPPM (realWidth 7 5) 7 8 anc (realOracleGate 7 5 15 2 8)) = true
    ∧ (∀ (ω : Nat → Bool) (ψ : Fin (2 ^ realWidth 7 5) → ℂ),
        (progDenote
            (ampsWidth (realWidth 7 5)
              (ancAmpsN (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8))))) ω []
            (exactShorPPM (realWidth 7 5) 7 8 anc (realOracleGate 7 5 15 2 8))).mulVec
          (stateOver (ancAmpsN (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8))))
            (ancAmpsN (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8))))
            (realWidth 7 5) ψ)
        = (branchScalarN ω (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8))) 0
            * (gphase (realOracleGate 7 5 15 2 8)
                * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ 8))
          • (progDenote
              (ampsWidth (realWidth 7 5)
                (ancAmpsN (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8))))) ω
              (MeasureStage.afterTrace ω []
                (lowerFlatN (realWidth 7 5) 0
                  (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8)))))
              (Prims.measurePhasePPM anc
                (PPMProg.cwidth
                  (lowerFlatN (realWidth 7 5) 0
                    (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8)))))
                8)).mulVec
            (stateOver (ancAmpsN (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8))))
              (ancOutAmpsN ω (exactQpeRotsN 8 (gateRots (realOracleGate 7 5 15 2 8))) 0)
              (realWidth 7 5)
              ((denoteSeq (realWidth 7 5) (exactIQFTRots 8)
                  * applyMat (realWidth 7 5) (realOracleGate 7 5 15 2 8)
                  * hLayerMat (realWidth 7 5) 8).mulVec ψ)))
    ∧ FormalRV.Descent.WholeProgramExact.probSuccessOfOp 2 4 15 8 5
        (FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
        (FormalRV.Descent.WholeProgramExact.shorProgramOp 8
          (5 + FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily 2 8 15 5)
          (((Real.sqrt 2 / 2 : ℂ) ^ 8 / exactIQFTPhase 8)
            • (revPerm 8 * denoteSeq 8 (exactIQFTRots 8))))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  realOracle_wf_exact_conj_bound 2 8 4 15 5 7 anc
    FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv

/-! ## §6. ⚠⚠⚠ THE FOURTH GAP — ONE GATE IS NOT THE CONTROLLED CASCADE.

Everything above installs the real multiplier as `exactShorPPM`'s oracle parameter.  That parameter
enters the semantics as ONE uncontrolled factor `applyMat n g`.  QPE's stage 2 is

    WholeProgramExact.shorOracleStage m anc f
      = BaseUCom.controlled_powers (fun i => map_qubits (· + m) (f (revIndex m i))) m

i.e. `m = k+1` DIFFERENT family members, the `i`-th CONTROLLED on phase wire `i`.  These are not the
same object, and the difference is not bookkeeping: §6.1 PROVES the compiled stage-2 factor is
completely independent of the phase register, which the controlled cascade is not.

This is a gap of the same weight as the Born layer and the width transport.  It is **not** closed
here, and none of §1–§5 depends on it being closed — but no statement above may be read as saying
the compiled `PPMProg` realises `QPE_var_lsb`.

### §6.1 The proof that the gap is real. -/

/-- The positioned oracle NEVER TOUCHES a phase wire: its `applyNat` action is the identity on every
wire `< k+1`.  (`Gate.shiftBy_applyNat_below`, `Arithmetic/Adder/Gidney.lean:46`.) -/
theorem realOracleGate_fixes_phase_wires (k bits N a ainv : Nat) (f : Nat → Bool) (p : Nat)
    (hp : p < k + 1) :
    Gate.applyNat (realOracleGate k bits N a ainv) f p = f p :=
  Gate.shiftBy_applyNat_below (k + 1) _ f p hp

/-- **★★ THE COMPILED STAGE 2 IGNORES THE PHASE REGISTER ENTIRELY.**  Its action on the data wires
depends on the input ONLY through the data wires: two inputs agreeing above wire `k` produce equal
outputs above wire `k`, whatever they do on the phase wires.

A `controlled_powers` cascade does the opposite by construction — the `i`-th power fires exactly
when phase wire `i` is set.  So this theorem is the precise sense in which §1–§5 install the oracle
GATE and not the QPE oracle STAGE. -/
theorem realOracleGate_data_action_ignores_phase (k bits N a ainv : Nat) (f f' : Nat → Bool)
    (hagree : ∀ j, f (j + (k + 1)) = f' (j + (k + 1))) (p : Nat) :
    Gate.applyNat (realOracleGate k bits N a ainv) f (p + (k + 1))
      = Gate.applyNat (realOracleGate k bits N a ainv) f' (p + (k + 1)) := by
  have hfun : (fun j => f (j + (k + 1))) = (fun j => f' (j + (k + 1))) := funext hagree
  show Gate.applyNat (Gate.shiftBy (k + 1) (modmult_MCP_gate bits N a ainv)) f (p + (k + 1))
      = Gate.applyNat (Gate.shiftBy (k + 1) (modmult_MCP_gate bits N a ainv)) f' (p + (k + 1))
  rw [Gate.shiftBy_applyNat, Gate.shiftBy_applyNat, hfun]

/-! ### §6.2 The missing identity, NAMED. -/

/-- **THE FOURTH GAP, AS A `Prop`.**  What would have to hold for `exactShorPPM`'s stage-2 factor to
be the QPE oracle stage: the positioned gate's `applyMat` semantics must equal the bit-reversal
conjugate (`GateDictionary.uc_eval_toUCom_eq_revPerm_conj`, `Descent/GateDictionary.lean:98`) of
`shorOracleStage`'s `uc_eval`.

**IT IS NOT PROVED HERE.**  Precisely what §6.1 establishes and what it does not: §6.1 proves the
LEFT side is completely independent of the phase register.  The RIGHT side is `controlled_powers`,
whose `i`-th factor fires on phase wire `i`.  This module does NOT prove the right side is
phase-DEPENDENT — that needs the multiplier to act nontrivially, which is not shown here — so §6.1
is NOT a formal refutation of the identity.  What it is: a proof that the two sides have opposite
structural character, and therefore that installing the real multiplier as a single oracle `Gate`
(everything in §1–§5) gets no closer to this identity than the toy gate did.

Closing it requires compiling the whole `forRange j (ctrl j (embed m (call "modMulMCP" …)))` loop to
ONE `Gate` and relating `Descent/CtrlElim`'s shared-ancilla control (`ctrlAnc`) to SQIR's `control`;
the nearest existing result, `CtrlElim.ctrlOne_applyNat`, is at the `applyNat` level and holds only
on the ancilla-zero sector.  `SuccessBound`'s own header names the same obligation.

This `def` is a NAME for an obligation, not a claim: nothing in this file, and nothing that imports
it, may assume it. -/
def StageTwoIsQPEOracleStage (k bits N a ainv : Nat) : Prop :=
  applyMat ((k + 1) + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits))
      (realOracleGate k bits N a ainv)
    = revPerm ((k + 1) + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits))
      * FormalRV.Framework.uc_eval
          (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
            (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
            (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits))
      * revPerm ((k + 1) + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits))

#verify_clean FormalRV.Descent.RealOracleInstance.realWidth_eq
#verify_clean FormalRV.Descent.RealOracleInstance.realOracleGate_wellTyped
#verify_clean FormalRV.Descent.RealOracleInstance.realOracleGate_opsOK
#verify_clean FormalRV.Descent.RealOracleInstance.realOracleGate_width_le
#verify_clean FormalRV.Descent.RealOracleInstance.phase_le_realWidth
#verify_clean FormalRV.Descent.RealOracleInstance.realOracleFamilyGate_opsOK
#verify_clean FormalRV.Descent.RealOracleInstance.realOracleFamilyGate_width_le
#verify_clean FormalRV.Descent.RealOracleInstance.realShorPPM_wf
#verify_clean FormalRV.Descent.RealOracleInstance.realShorPPM_wf_family
#verify_clean FormalRV.Descent.RealOracleInstance.realShorProgram_realizes_exactly
#verify_clean FormalRV.Descent.RealOracleInstance.realOracle_wf_exact_conj_bound
#verify_clean FormalRV.Descent.RealOracleInstance.realWidth_at_15
#verify_clean FormalRV.Descent.RealOracleInstance.realOracle15_is_not_a_toy
#verify_clean FormalRV.Descent.RealOracleInstance.realShorPPM_wf_at_15
#verify_clean FormalRV.Descent.RealOracleInstance.realOracle_conj_bound_at_15
#verify_clean FormalRV.Descent.RealOracleInstance.realOracleGate_fixes_phase_wires
#verify_clean FormalRV.Descent.RealOracleInstance.realOracleGate_data_action_ignores_phase

end FormalRV.Descent.RealOracleInstance
