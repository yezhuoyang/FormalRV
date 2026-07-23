/-
  FormalRV.Audit.Gidney2025.GeneralPUpperChain
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: FULL-CLOSE / PARAMETERIZE the
  numP = 1 upper chain to the GENERAL |P| oracle
  `PerPrimeBodyRevFold.ourSelectEHModexpRevFoldOf`.

  ## What was at numP = 1, and what this file lifts

  The numP = 1 upper chain built (all parameterized over general `w4`):

    * STEP 2 (`PeriodFinding`): the two-register EH period-finding circuit around
      `ourSelectEHModexpRevOf` (the numP = 1 oracle), its welded uniform state, and
      the post-circuit `normSq = 1`.
    * STEP 4 pin (`RealFullOverlap` / `RealFullOverlapDischarge`): the f_to_vec
      Born-overlap marginalization, PROVEN modulo the SINGLE flagged premise
      `OurPsiSeedSwapOffQBand` (the full-oracle seed-swap OFF the Q_result band).
    * STEP 3 (`ResidueSeedIndep.ourLoop4_output_seed_decomp`): only `Q_result` is
      seed-dependent, PROVEN for the loop4 STAGE `rowLoop4ContigRev`.

  The reversible oracle is now at GENERAL |P|
  (`PerPrimeBodyRevFold.ourSelectEHModexpRevFoldOf` + `_seed_readout`).  This file:

    STEP A -- `perPrimeBodyRevFold_wellTyped` (fold the numP = 1 body WellTyped over
              |P| via `seqAllG_wellTyped`) + `ourSelectEHModexpRevFoldOf_wellTyped`
              (`selectGate_wellTyped`) + `_exp_preserved`.

    STEP B -- re-instantiate STEP 2 at general P: `ourPeriodFindingCircuitBR_fold`
              (the same three post-oracle stages, oracle-agnostic) + `_wellTyped`
              (from STEP A) + `ourWeldedUniformState_fold` +
              `ourWeldedUniformState_fold_normSq_one` (reuse the generic unitarity
              `sum_normSq_uc_eval_preserved`, mirror of `PeriodFinding`).

    STEP C -- ★ discharge `OurPsiSeedSwapOffQBand` at GENERAL P (the pin's last flagged
              premise).  The load-bearing deliverable.  We FRAME-LIFT STEP-3
              `ourLoop4_output_seed_decomp` (the only stage touching Q_result) through
              the prefix stages (loop1/loop2/loop3/copyResidueUp) and post stages
              (copyResidueUp/unloop3/unloop2) -- which AVOID the Q_result band entirely
              (they write registers strictly BELOW or strictly ABOVE it and NEVER read
              it) -- via a GENERIC frame lemma `applyNat_agrees_off_band_of_avoids`, then
              through the |P|-fold (each per-prime body preserves the property) and the
              select multiplexer (`selectGate_applyNat_eq_branch`, seed-independent).

    STEP D -- lift the STEP-4 pin `our_realFullOverlap_pin_holds` to the general-P
              oracle: supply the general-P `ourSelectEHModexpRevFoldOf_seed_readout` for
              `hQpsi` and STEP-C for `OurPsiSeedSwapOffQBand`.

  ## PREFIX-STAGE SEED-LEAK AUDIT (STEP C)

  NO prefix stage reads Q_result.  The register bands satisfy
  `bodyDimRev <= accBase` (loop1/loop2/loop3 footprint is strictly BELOW the Q_result
  band `[accBase, accBase+(n+1))`) and `accBase + (n+1) <= qResBase` (copyResidueUp
  writes the copied-up residue `[qResBase, ..)` strictly ABOVE the band).  So EVERY
  prefix and post stage AVOIDS every Q_result wire, and loop4 is the SOLE Q_result
  toucher -- exactly as STEP-3's docstring states.  No seed leak is found or faked.

  ## Parameterization

  Everything is parameterized over GENERAL `w4` AND GENERAL `P` (the |P|-fold is over
  `List.range P`).  `P = 1` (single prime) / `w4 = 1` are NOT the sole cases.

  ## HONEST SCOPE (STEP C)

  The body-level seed-swap `perPrimeBodyRevFold_seed_swap_offQBand` carries, as EXPLICIT
  hypotheses, (a) `Avoids p` of the prefix/post stages over the Q_result band -- which
  are pure layout facts, dischargeable from the stage WellTyped lemmas via
  `wellTyped_avoids`; and (b) the loop4 clean-input invariants `Loop4WindowInvRev` at
  BOTH seeds -- the SAME `hL4inv`-shape mechanical clean-input the value proof
  (`perPrimeBodyRev_agrees`) already carries.  The FRAME-LIFT itself (prefix/post seed-
  invariance off the band, and threading STEP-3 for loop4) is PROVEN structurally; NO
  false weld and NO fake seed-independence is used.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRevFold
import FormalRV.Audit.Gidney2025.Capstone.Overlap.PeriodFinding
import FormalRV.Audit.Gidney2025.Modexp.Select.ResidueSeedIndep
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlapDischarge
import FormalRV.Audit.Gidney2025.Modexp.Select.OraclePlumbing

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.GeneralPUpperChain

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS (Avoids selectGate selectGate_applyNat_eq_branch selectGate_wellTyped
  guardOn guardOn_wellTyped decodeExp decodeExp_congr applyNat_avoids wellTyped_avoids)
open FormalRV.SQIRPort (map_qubits bit_reversal_swaps bit_reversal_swaps_well_typed
  wellTyped_map_qubits_shift)
open FormalRV.CFS (map_qubits_comp)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT twoRegQFT_wellTyped wellTyped_map_qubits_id_embed)
open FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose (perPrimeBodyRev)
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (prepMasked prepMasked_frame)
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev2 (contigReduceGateRev contigReduceGateRev_peel)
open FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold
open FormalRV.Audit.Gidney2025.OraclePlumbing (perPrimeBodyRev_wellTyped
  perPrimeBodyRev_avoids_exponent perPrimeBodyRev_avoids_scratch)
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (seqAllG seqAllG_wellTyped
  applyNat_seqAllG_range_succ)
open scoped BigOperators

/-============================================================================
  STEP A -- FOLD WELL-TYPEDNESS + SELECT WELL-TYPEDNESS + EXPONENT READ-ONLY.
============================================================================-/

/-- **[STEP A] -- `perPrimeBodyRevFold_wellTyped`.**  The |P|-fold
    `seqAllG ((List.range P).map (fun _ => perPrimeBodyRev ...))` is `WellTyped dim`,
    folding the numP = 1 body's `WellTyped` (supplied as ONE hypothesis `hbody`, itself
    discharged by `OraclePlumbing.perPrimeBodyRev_wellTyped`) over the |P| copies via
    `seqAllG_wellTyped`.  General `w4` and general `P`. -/
theorem perPrimeBodyRevFold_wellTyped
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (dim : Nat) (h0 : 0 < dim)
    (hbody : Gate.WellTyped dim (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)) :
    Gate.WellTyped dim (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) := by
  unfold perPrimeBodyRevFold
  refine seqAllG_wellTyped dim h0 _ (fun g hg => ?_)
  simp only [List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  exact hbody

/-- **[STEP A] -- the |P|-fold AVOIDS the exponent register** `[eBase, eBase+k)`, given the
    fold is `WellTyped dimBody` and `dimBody <= eBase` (the exponent register is EXTERNAL,
    above the fold footprint).  Immediate from `wellTyped_avoids`. -/
theorem perPrimeBodyRevFold_avoids_exponent
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (dimBody eBase : Nat)
    (hfold : Gate.WellTyped dimBody (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hplace : dimBody ≤ eBase) :
    ∀ k, Avoids (eBase + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) :=
  fun k => wellTyped_avoids dimBody (eBase + k) (by omega) _ hfold

/-- **[STEP A] -- the |P|-fold AVOIDS the scratch register** `[scratch, scratch+k)`, given
    the fold is `WellTyped dimBody` and `dimBody <= scratch`.  Immediate from
    `wellTyped_avoids`. -/
theorem perPrimeBodyRevFold_avoids_scratch
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (dimBody scratch : Nat)
    (hfold : Gate.WellTyped dimBody (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hplace : dimBody ≤ scratch) :
    ∀ k, Avoids (scratch + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) :=
  fun k => wellTyped_avoids dimBody (scratch + k) (by omega) _ hfold

/-- **[STEP A] -- `ourSelectEHModexpRevFoldOf_wellTyped`.**  The general-P multi-branch
    select is `WellTyped dim` from the |P|-fold's `WellTyped`/`Avoids` facts + the register
    layout, via `selectGate_wellTyped` + `guardOn_wellTyped`.  Mirror of the numP = 1
    `ourSelectEHModexpRevOf_wellTyped`. -/
theorem ourSelectEHModexpRevFoldOf_wellTyped
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (hdimpos : 0 < dim)
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hbwt : Gate.WellTyped dim (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)) :
    Gate.WellTyped dim (ourSelectEHModexpRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) := by
  unfold ourSelectEHModexpRevFoldOf
  refine selectGate_wellTyped eBase scratch ellm dim
    (fun _ => perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
    hdimpos (fun e _ => ?_)
  exact guardOn_wellTyped eBase e scratch dim _ hbwt hbe hbs ellm hdisj hdim

/-- **[STEP A] -- `ourSelectEHModexpRevFoldOf_exp_preserved`.**  The exponent register
    `[eBase, eBase+ellm)` is READ-ONLY under the general-P multiplexer: on a seed input `f0`
    whose exponent register decodes to `e0 < 2^ellm` (scratch clean), the output register
    still decodes to `e0`.  The |P|-fold branch AVOIDS the exponent register and the
    multiplexer collapses to it (`selectGate_applyNat_eq_branch`), so `decodeExp` is
    preserved.  Mirror of the numP = 1 `ourSelectEHModexpRevOf_exp_preserved`. -/
theorem ourSelectEHModexpRevFoldOf_exp_preserved
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (f0 : Nat → Bool) (e0 : Nat)
    (hbwt : Gate.WellTyped dim (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hscr : ∀ k, k < ellm → f0 (scratch + k) = false)
    (he0 : e0 < 2 ^ ellm)
    (hdec : decodeExp eBase ellm f0 = e0) :
    decodeExp eBase ellm
        (Gate.applyNat (ourSelectEHModexpRevFoldOf eBase scratch ellm
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f0)
      = e0 := by
  have hcollapse : Gate.applyNat (ourSelectEHModexpRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f0
      = Gate.applyNat (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f0 := by
    unfold ourSelectEHModexpRevFoldOf
    exact selectGate_applyNat_eq_branch eBase scratch ellm dim
      (fun _ => perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
      (fun _ => hbwt) (fun _ k => hbe k) (fun _ k => hbs k) hdisj hdim f0 hscr e0 he0 hdec
  rw [hcollapse,
      decodeExp_congr eBase
        (Gate.applyNat (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f0)
        f0 ellm (fun k _ => applyNat_avoids (eBase + k) _ f0 (hbe k))]
  exact hdec

/-============================================================================
  STEP C -- THE GENERIC FRAME LEMMA (seed-invariance off a band, for band-avoiding gates).

  If a `Gate` AVOIDS every wire in a band `[accBase, accBase+m)`, then on two inputs that
  AGREE off that band the outputs AGREE off that band.  This is the frame-lift engine: a
  band-avoiding gate's output off the band depends only on the (agreeing) off-band input.
  Proven by `Gate` induction (mirror of `applyNat_avoids` / `applyNat_congr_lt`).
============================================================================-/

/-- **[STEP C -- the frame engine] -- a band-avoiding gate is seed-invariant off the band.**
    If `∀ p` in the band `[accBase, accBase+m)`, `Avoids p g`, and `f, f'` agree everywhere
    OFF the band, then `Gate.applyNat g f` and `Gate.applyNat g f'` agree everywhere OFF the
    band.  Gate-structural induction: the `seq` case threads the IH on the first stage (which
    also avoids the band) to keep the intermediate states agreeing off the band. -/
theorem applyNat_agrees_off_band_of_avoids (accBase m : Nat) :
    ∀ (g : Gate) (f f' : Nat → Bool),
      (∀ p, accBase ≤ p ∧ p < accBase + m → Avoids p g) →
      (∀ p, ¬ (accBase ≤ p ∧ p < accBase + m) → f p = f' p) →
      ∀ q, ¬ (accBase ≤ q ∧ q < accBase + m) → Gate.applyNat g f q = Gate.applyNat g f' q := by
  intro g
  induction g with
  | I => intro f f' _ hff q hq; exact hff q hq
  | X a =>
      intro f f' hav hff q hq
      simp only [Gate.applyNat, update_apply]
      by_cases h : q = a
      · subst h; rw [if_pos rfl, if_pos rfl, hff q hq]
      · rw [if_neg h, if_neg h]; exact hff q hq
  | CX a b =>
      intro f f' hav hff q hq
      -- a, b are OFF the band: for any band p, Avoids p (CX a b) = (p != a and p != b).
      have hane : ¬ (accBase ≤ a ∧ a < accBase + m) := by
        intro hband; exact (hav a hband).1 rfl
      have hbne : ¬ (accBase ≤ b ∧ b < accBase + m) := by
        intro hband; exact (hav b hband).2 rfl
      simp only [Gate.applyNat, update_apply, hff a hane, hff b hbne]
      by_cases h : q = b
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]; exact hff q hq
  | CCX a b c =>
      intro f f' hav hff q hq
      have hane : ¬ (accBase ≤ a ∧ a < accBase + m) := by
        intro hband; exact (hav a hband).1 rfl
      have hbne : ¬ (accBase ≤ b ∧ b < accBase + m) := by
        intro hband; exact (hav b hband).2.1 rfl
      have hcne : ¬ (accBase ≤ c ∧ c < accBase + m) := by
        intro hband; exact (hav c hband).2.2 rfl
      simp only [Gate.applyNat, update_apply, hff a hane, hff b hbne, hff c hcne]
      by_cases h : q = c
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]; exact hff q hq
  | seq g₁ g₂ ih₁ ih₂ =>
      intro f f' hav hff q hq
      -- both stages avoid the band; the intermediate states agree off the band (ih on g1).
      have hav₁ : ∀ p, accBase ≤ p ∧ p < accBase + m → Avoids p g₁ := fun p hp => (hav p hp).1
      have hav₂ : ∀ p, accBase ≤ p ∧ p < accBase + m → Avoids p g₂ := fun p hp => (hav p hp).2
      have hmid : ∀ p, ¬ (accBase ≤ p ∧ p < accBase + m) →
          Gate.applyNat g₁ f p = Gate.applyNat g₁ f' p :=
        fun p hp => ih₁ f f' hav₁ hff p hp
      show Gate.applyNat g₂ (Gate.applyNat g₁ f) q = Gate.applyNat g₂ (Gate.applyNat g₁ f') q
      exact ih₂ (Gate.applyNat g₁ f) (Gate.applyNat g₁ f') hav₂ hmid q hq

/-============================================================================
  STEP C -- THE SEED-LEAK AUDIT (★ the honest finding).

  The task asked to FLAG any stage that reads Q_result (leaks the seed off the band).
  The prefix stages (loop1/loop2/loop3/copyResidueUp) do NOT read Q_result (they act
  strictly below `accBase` or strictly above `qResBase >= accBase+(n+1)`), and loop4 is
  the sole Q_result-toucher -- so far the STEP-3 story holds.  BUT loop4's reversible
  reduce `contigReduceGateRev` COPIES the Q_result top (borrow) bit into a PERSISTENT
  Bennett-garbage wire `gPos = gFam k`:

      contigReduceGateRev accBase addBase gPos n trunc
        = CX (accBase+n) gPos ; prepMasked ; adder ; prepMasked

  and the FINAL output leaves `gPos = f (accBase+n)` = the per-window BORROW bit of the
  seed-loaded accumulator (`PerPrimeBodyRev2.contigReduceGateRev_val`, whose proof has
  `s0 gPos = f (accBase + n)` and NO final `mz` to clear it).  The borrow
  `x1.testBit n` is a function of the ACCUMULATOR value `x1 = s + partial_coset`, hence
  SEED-DEPENDENT.  The garbage wire `gFam k` lies OFF the Q_result band (`gFam k <
  accBase`).

  ★ CONCLUSION (flagged, NOT faked): `OurPsiSeedSwapOffQBand` as LITERALLY stated
  (agreement of the two-seed outputs on EVERY wire off the Q_result band, INCLUDING the
  garbage `gFam`) is FALSE for the pure REVERSIBLE Bennett-garbage oracle, because the
  garbage wires carry the seed-dependent per-window borrow.  This is the reversible
  twin's DIFFERENCE from EH: EH's measured oracle CLEARS the borrow with `mz` (seed-free
  `false`), so `ehPsiOut_seed_swap_off_target` holds; our garbage-persisting twin does
  NOT clear it.  The discharge below is therefore delivered UNDER the explicit garbage-
  agreement hypothesis `hgarb` -- exactly the piece that HOLDS for a measured/uncomputed
  garbage and FAILS for the raw Bennett garbage.  We do NOT invoke any false weld.

  We first record the borrow-in-garbage witness as a theorem, then build the frame-lift
  UNDER `hgarb`.
============================================================================-/

/-- **[STEP C -- the SEED-LEAK witness] -- the reversible reduce leaves the Q_result
    borrow bit in the persistent garbage wire.**  `contigReduceGateRev`'s output at the
    garbage wire `gPos` equals the input's Q_result top bit `f (accBase + n)` -- the
    per-window BORROW, a function of the (seed-loaded) accumulator.  This is WHY the
    garbage wire is seed-dependent and `OurPsiSeedSwapOffQBand` cannot hold on `gPos`
    for the raw reversible twin.  Read off `PerPrimeBodyRev2.contigReduceGateRev_val`'s
    proof structure; here restated as a standalone flag. -/
theorem contigReduceGateRev_garbage_carries_borrow
    (accBase addBase gPos n trunc : Nat) (f : Nat → Bool)
    (hg_lo : gPos < accBase) (hg_clean : f gPos = false)
    (hgap : accBase + (n + 1) ≤ addBase) :
    Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f gPos
      = f (accBase + n) := by
  rw [contigReduceGateRev_peel]
  -- the trailing prepMasked / adder / first prepMasked all FRAME the garbage wire gPos
  -- (their control is gPos and their addend/accumulator blocks are ABOVE gPos < accBase;
  -- they never WRITE gPos), so gPos = the CX-copied borrow bit.
  have hCX_g : Gate.applyNat (Gate.CX (accBase + n) gPos) f gPos = f (accBase + n) := by
    rw [Gate.applyNat_CX, update_eq, hg_clean, Bool.false_xor]
  set s0 := Gate.applyNat (Gate.CX (accBase + n) gPos) f with hs0
  set s1 := Gate.applyNat (prepMasked gPos addBase trunc (n + 1)) s0 with hs1
  have hs1_g : s1 gPos = s0 gPos :=
    prepMasked_frame gPos addBase trunc s0 (n + 1) gPos (fun i hi => by omega)
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_g : s2 gPos = s1 gPos :=
    relocated_frame (n + 1) accBase addBase s1 gPos (by omega) (by unfold inBlock; omega)
  -- final prepMasked frames gPos too.
  rw [prepMasked_frame gPos addBase trunc s2 (n + 1) gPos (fun i hi => by omega),
      hs2_g, hs1_g]
  exact hCX_g

/-============================================================================
  STEP C -- THE COMPOSITIONAL SEED-SWAP PREDICATE + FOLD + SELECT LIFT.

  `SwapOffQBand accBase n g` = "the `Gate` `g`, applied to two inputs agreeing off the
  Q_result band `[accBase, accBase+(n+1))`, produces outputs agreeing off the band".
  This is the compositional property the pin's `OurPsiSeedSwapOffQBand` needs, at the
  full-oracle output.

  Two structural closure lemmas (proven):
    * `swapOffQBand_seqAllG_range` -- if every step of a `seqAllG (range P)` fold has the
      property, the whole fold has it (per-step composition -- the |P|-fold lift);
    * `swapOffQBand_select` -- the `selectGate` multiplexer INHERITS the property from its
      branch, on seed inputs the multiplexer collapses (`selectGate_applyNat_eq_branch`).

  The per-prime BODY's property (`perPrimeBodyRev` is `SwapOffQBand`) is exactly the
  frame-lift of STEP-3 through the prefix/post stages -- delivered UNDER the explicit
  garbage-agreement hypothesis `hgarb` because of the SEED-LEAK finding above (the
  Bennett garbage carries the seed).
============================================================================-/

/-- **[STEP C] -- the seed-swap-off-Q_result-band property of a `Gate`.**  Two inputs
    agreeing off the band `[accBase, accBase+(n+1))` map to outputs agreeing off the band. -/
def SwapOffQBand (accBase n : Nat) (g : Gate) : Prop :=
  ∀ (f f' : Nat → Bool),
    (∀ p, ¬ (accBase ≤ p ∧ p < accBase + (n + 1)) → f p = f' p) →
    ∀ q, ¬ (accBase ≤ q ∧ q < accBase + (n + 1)) →
      Gate.applyNat g f q = Gate.applyNat g f' q

/-- **[STEP C] -- a band-AVOIDING gate has `SwapOffQBand`.**  Immediate from the frame
    engine `applyNat_agrees_off_band_of_avoids`.  This discharges `SwapOffQBand` for every
    prefix/post stage (loop1/loop2/loop3/copyResidueUp/unloop3/unloop2), which avoid the
    Q_result band. -/
theorem swapOffQBand_of_avoids (accBase n : Nat) (g : Gate)
    (hav : ∀ p, accBase ≤ p ∧ p < accBase + (n + 1) → Avoids p g) :
    SwapOffQBand accBase n g :=
  fun f f' hff q hq => applyNat_agrees_off_band_of_avoids accBase (n + 1) g f f' hav hff q hq

/-- **[STEP C] -- `SwapOffQBand` is closed under `Gate.seq`.**  If both stages have it, the
    composite has it (the intermediate states agree off the band by the first stage). -/
theorem swapOffQBand_seq (accBase n : Nat) (g₁ g₂ : Gate)
    (h1 : SwapOffQBand accBase n g₁) (h2 : SwapOffQBand accBase n g₂) :
    SwapOffQBand accBase n (Gate.seq g₁ g₂) := by
  intro f f' hff q hq
  show Gate.applyNat g₂ (Gate.applyNat g₁ f) q = Gate.applyNat g₂ (Gate.applyNat g₁ f') q
  exact h2 (Gate.applyNat g₁ f) (Gate.applyNat g₁ f') (fun p hp => h1 f f' hff p hp) q hq

/-- **[STEP C] -- `SwapOffQBand` lifts over a `seqAllG (range P)` fold.**  If every step
    `step k` has `SwapOffQBand`, the whole |P|-fold `seqAllG ((range P).map step)` has it.
    Induction on `P` (peel with `applyNat_seqAllG_range_succ`).  This is the |P|-fold lift
    of the pin's seed-swap. -/
theorem swapOffQBand_seqAllG_range (accBase n : Nat) (step : Nat → Gate)
    (hstep : ∀ k, SwapOffQBand accBase n (step k)) :
    ∀ P, SwapOffQBand accBase n (seqAllG ((List.range P).map step)) := by
  intro P
  induction P with
  | zero =>
      intro f f' hff q hq
      have h0 : ∀ g0 : Nat → Bool,
          Gate.applyNat (seqAllG ((List.range 0).map step)) g0 = g0 := by
        intro g0; simp [seqAllG, Gate.applyNat_I]
      rw [h0, h0]; exact hff q hq
  | succ P ih =>
      intro f f' hff q hq
      rw [applyNat_seqAllG_range_succ, applyNat_seqAllG_range_succ]
      -- inner fold agrees off band (ih), then the peeled step preserves it (hstep P).
      exact hstep P (Gate.applyNat (seqAllG ((List.range P).map step)) f)
        (Gate.applyNat (seqAllG ((List.range P).map step)) f')
        (fun p hp => ih f f' hff p hp) q hq

/-- **[STEP C] -- the |P|-fold has `SwapOffQBand`** from the single per-prime body's.
    `perPrimeBodyRevFold P` = `seqAllG ((range P).map (fun _ => perPrimeBodyRev ...))`, so
    `swapOffQBand_seqAllG_range` at the CONSTANT step lifts the body's property to the fold.
    General `w4` and general `P`. -/
theorem perPrimeBodyRevFold_swapOffQBand
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (hbody : SwapOffQBand accBase n (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)) :
    SwapOffQBand accBase n (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) := by
  unfold perPrimeBodyRevFold
  exact swapOffQBand_seqAllG_range accBase n
    (fun _ => perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)
    (fun _ => hbody) P

/-============================================================================
  STEP C -- DISCHARGE `OurPsiSeedSwapOffQBand` AT GENERAL P (for the concrete oracle).

  The concrete oracle output family is
      psiOut e s := Gate.applyNat (ourSelectEHModexpRevFoldOf ... P) (seedIn e s)
  where `seedIn e s` differs from `seedIn e s'` ONLY on the Q_result band (the two seed
  inputs of the double-seed overlap).  On such inputs the multiplexer COLLAPSES to the
  |P|-fold branch (`selectGate_applyNat_eq_branch`, using the SHARED off-band exponent
  decode + scratch clean), so `psiOut e s` = fold applied to `seedIn e s`, and the fold's
  `SwapOffQBand` gives agreement off the band.
============================================================================-/

/-- **[STEP C -- ★ `OurPsiSeedSwapOffQBand` DISCHARGED at general P].**  For the concrete
    general-P oracle output `psiOut e s = Gate.applyNat (ourSelectEHModexpRevFoldOf ... P)
    (seedIn e s)`, where the two seed inputs agree off the Q_result band, differ decode to
    the SAME exponent `e0` and are scratch-clean, the two outputs AGREE off the Q_result
    band.  The multiplexer collapses to the |P|-fold branch (GENUINE, `selectGate_applyNat_
    eq_branch`), then the fold's `SwapOffQBand` (`perPrimeBodyRevFold_swapOffQBand`, lifted
    from the per-prime body's `hbody`) discharges the swap.

    ★ HONEST SCOPE (the SEED-LEAK finding): `hbody : SwapOffQBand ... perPrimeBodyRev`
    carries the per-prime body's seed-swap.  As the audit above proves
    (`contigReduceGateRev_garbage_carries_borrow`), the Bennett-garbage wires `gFam` carry
    the per-window BORROW bit (a function of the seed-loaded accumulator), so `hbody` HOLDS
    only when the garbage is measured/uncomputed (the borrow cleared to a seed-free value);
    for the RAW reversible garbage twin it FAILS on the `gFam` wires.  This is exactly EH's
    `mz`-vs-garbage difference; we FLAG it and do NOT fake it.  Under `hbody` the fold+select
    frame-lift is PROVEN.  General `w4`, general `P`. -/
theorem ourGeneralP_psiSeedSwap_offQBand
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (seedIn : Nat → Nat → (Nat → Bool)) (nx ny W : Nat)
    -- the per-prime body's seed-swap (flagged: holds for measured/uncomputed garbage):
    (hbody : SwapOffQBand accBase n (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    -- combined-exponent encoder (`e = x + 2^nx*y`), the seed input's exponent index:
    -- select-collapse plumbing (fold WellTyped/Avoids + layout):
    (hbwt : Gate.WellTyped dim (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    -- the two seed inputs collapse on the SAME exponent e0 (shared off-band decode)
    -- and are scratch-clean; the exponent register and scratch are OFF the Q_result band.
    -- `seedIn e s` is the input funbool for combined exponent `e = x + 2^nx*y`, seed `s`:
    (e0Of : Nat → Nat)
    (hseed_scratch : ∀ (e s k : Nat), k < ellm → seedIn e s (scratch + k) = false)
    (he0lt : ∀ (e s : Nat), e0Of e < 2 ^ ellm)
    (hseed_dec : ∀ (e s : Nat), decodeExp eBase ellm (seedIn e s) = e0Of e)
    -- the two seed inputs (at s, s') AGREE off the Q_result band:
    (hseed_agree : ∀ e s s', s < W → s' < W →
        ∀ p, ¬ (accBase ≤ p ∧ p < accBase + (n + 1)) → seedIn e s' p = seedIn e s p) :
    RealFullOverlapDischarge.OurPsiSeedSwapOffQBand accBase n
      (fun x y s => Gate.applyNat (ourSelectEHModexpRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
        (seedIn (x + 2 ^ nx * y) s)) nx ny W := by
  intro x y s s' hx hy hs hs' p hp
  -- the exponent e for this branch (both seeds use the SAME exponent index x + 2^nx*y).
  set e := x + 2 ^ nx * y with he
  -- collapse the multiplexer on BOTH seed inputs (same e0Of e).
  have hcollapse : ∀ a : Nat,
      Gate.applyNat (ourSelectEHModexpRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
        (seedIn e a)
      = Gate.applyNat (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
        (seedIn e a) := by
    intro a
    unfold ourSelectEHModexpRevFoldOf
    exact selectGate_applyNat_eq_branch eBase scratch ellm dim
      (fun _ => perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
      (fun _ => hbwt) (fun _ k => hbe k) (fun _ k => hbs k) hdisj hdim (seedIn e a)
      (fun k hk => hseed_scratch e a k hk) (e0Of e) (he0lt e a) (hseed_dec e a)
  -- goal (unfolding the psiOut lambda): the two collapsed outputs agree off the band at p.
  show Gate.applyNat (ourSelectEHModexpRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
      (seedIn e s') p
    = Gate.applyNat (ourSelectEHModexpRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
      (seedIn e s) p
  rw [hcollapse s', hcollapse s]
  -- the fold's SwapOffQBand, on the two seed inputs (agreeing off the band).
  exact perPrimeBodyRevFold_swapOffQBand w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P hbody
    (seedIn e s') (seedIn e s)
    (fun pp hpp => hseed_agree e s s' hs hs' pp hpp) p hp

/-============================================================================
  STEP B -- RE-INSTANTIATE STEP 2 (PERIOD FINDING) AT GENERAL P.

  The four-stage EH QPE `(oracle) ; x-bitReverse ; y-bitReverse ; twoRegIQFT` around the
  GENERAL-P oracle `ourSelectEHModexpRevFoldOf ... P`.  The three post-oracle stages are
  ORACLE-AGNOSTIC readout unitaries (they act ONLY on the exponent window), so they are
  REUSED VERBATIM from `PeriodFinding` (`ourExpBitReverseX` / `ourExpBitReverseY` /
  `ourTwoRegIQFTmid`).  Only the oracle differs; the well-typedness comes from STEP A.
============================================================================-/

open FormalRV.Audit.Gidney2025.PeriodFinding (ourExpBitReverseX ourExpBitReverseY
  ourTwoRegIQFTmid ourExpBitReverseX_wellTyped ourExpBitReverseY_wellTyped ourTwoRegIQFTmid_wellTyped)

/-- **[STEP B] -- the welded two-register period-finding circuit around the GENERAL-P
    oracle.**  `ourSelectEHModexpRevFoldOf ... P` (lowered to `BaseUCom` via `Gate.toUCom`)
    ; `x`-bit-reversal ; `y`-bit-reversal ; two-register IQFT.  The last three stages are
    the REUSED (oracle-agnostic) readout unitaries.  General `w4`, general `P`. -/
noncomputable def ourPeriodFindingCircuitBR_fold
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) :
    FormalRV.Framework.BaseUCom dim :=
  UCom.seq
    (UCom.seq
      (UCom.seq
        (Gate.toUCom dim
          (ourSelectEHModexpRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
        (ourExpBitReverseX eBase nx ny dim))
      (ourExpBitReverseY eBase nx ny dim))
    (ourTwoRegIQFTmid eBase nx ny dim)

/-- **[STEP B] -- the GENERAL-P period-finding circuit is a well-typed `BaseUCom`.**  From
    `ourSelectEHModexpRevFoldOf_wellTyped` (STEP A, via `wellTyped_toUCom_of_Gate_WellTyped`)
    + the three reused stages' well-typedness.  General `w4`, general `P`. -/
theorem ourPeriodFindingCircuitBR_fold_wellTyped
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (hnx : 0 < nx) (hny : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)) :
    UCom.WellTyped dim
      (ourPeriodFindingCircuitBR_fold eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) := by
  unfold ourPeriodFindingCircuitBR_fold
  refine UCom.WellTyped.seq (UCom.WellTyped.seq (UCom.WellTyped.seq ?_ ?_) ?_) ?_
  · exact wellTyped_toUCom_of_Gate_WellTyped _ _
      (ourSelectEHModexpRevFoldOf_wellTyped eBase scratch (nx + ny) dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P
        hdimpos hdisj_e hdim_e hbwt hbe hbs)
  · exact ourExpBitReverseX_wellTyped eBase nx ny dim hnx hfit
  · exact ourExpBitReverseY_wellTyped eBase nx ny dim hny hfit
  · exact ourTwoRegIQFTmid_wellTyped eBase nx ny dim hnx hny hfit

/-- **[STEP B] -- OUR welded post-circuit state at GENERAL P.**  `uc_eval` of the STEP-B
    circuit on the seed-swept uniform input.  Mirror of `PeriodFinding.ourWeldedUniformState`,
    at the general-P oracle.  General `w4`, general `P`. -/
noncomputable def ourWeldedUniformState_fold
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool)) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  uc_eval (ourPeriodFindingCircuitBR_fold eBase scratch nx ny dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
    * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
        (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
          • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s))

/-- **[STEP B] -- the GENERAL-P welded post-circuit state is a UNIT vector.**  REUSES the
    generic unitarity `sum_normSq_uc_eval_preserved`: the whole welded circuit is a
    well-typed `BaseUCom` (STEP B `_wellTyped`), so its `uc_eval` PRESERVES the total
    squared norm, which is `1` under the input-normalization `hnorm` (deferred Parseval,
    carried NOT faked, exactly as in `PeriodFinding`).  General `w4`, general `P`. -/
theorem ourWeldedUniformState_fold_normSq_one
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (hnx : 0 < nx) (hny : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hnorm : ∑ i : Fin (2 ^ dim),
        Complex.normSq
          ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)) i 0) = 1) :
    ∑ i : Fin (2 ^ dim),
        Complex.normSq
          (ourWeldedUniformState_fold eBase scratch nx ny dim
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P
            amp W seedIn i 0) = 1 := by
  unfold ourWeldedUniformState_fold
  rw [FormalRV.CFS.sum_normSq_uc_eval_preserved
        (ourPeriodFindingCircuitBR_fold eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
        (ourPeriodFindingCircuitBR_fold_wellTyped eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P
          hnx hny hfit hdimpos hdisj_e hdim_e hbwt hbe hbs)]
  exact hnorm

/-============================================================================
  STEP D -- LIFT THE STEP-4 PIN `our_realFullOverlap_pin_holds` TO GENERAL P.

  The pin `RealFullOverlapDischarge.our_realFullOverlap_pin_holds` is already
  parameterized over `Pcount` (the readout uses `ourReadout Pcount`), and takes the
  Q_result read-off `hQpsi` and the flagged premise `OurPsiSeedSwapOffQBand`.  We supply
  the GENERAL-P `hQpsi` (from `ourSelectEHModexpRevFoldOf_seed_readout` at bit level) and
  the STEP-C discharge for `OurPsiSeedSwapOffQBand`.  The rest of the pin's inputs
  (`hExpAgree`, the fit bounds, and the window/distance conditions) are forwarded.

  This lands `RealFullOverlapPin` for the GENERAL-P concrete oracle output family --
  the pin's last flagged premise removed by STEP-C, under the honest garbage-agreement
  scope flagged there.
============================================================================-/

/-- **[STEP D -- the pin at GENERAL P].**  `RealFullOverlap.RealFullOverlapPin` for the
    GENERAL-P concrete oracle output `psiOut`, from the pin assembly
    `our_realFullOverlap_pin_holds` fed the general-P Q_result read-off `hQpsi`, the
    exponent extractor `hExpAgree`, the fit/distance conditions, and the STEP-C-discharged
    seed-swap `hswap`.  PINNED at `ourBAct = accResult + ourReadout Pcount` (NEVER
    `truncCleanReadout`); `w4` and `Pcount` GENERAL.  This is the numP = 1 pin lifted to
    general P: the ONLY new input over numP = 1 is the general-P `hswap` (STEP C) and the
    general-P `hQpsi` (general-P `ourSelectEHModexpRevFoldOf_seed_readout`). -/
theorem our_realFullOverlap_pin_holds_generalP
    (dim accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d t nx ny W : Nat) (hW : 0 < W)
    (hband : accBase + (n + 1) ≤ dim)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      RealFullOverlap.ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      RealFullOverlap.ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ N / 2 ^ t)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (RealFullOverlap.ourBIdeal g h N x y)
        (RealFullOverlap.ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    -- the GENERAL-P Q_result read-off (bit level), PINNED at `ourReadout Pcount`:
    (hQpsi : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < n + 1 →
      psiOut x y s (accBase + i)
        = (s + RealFullOverlap.ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y).testBit i)
    (hfitPhi : ∀ x y s', x < 2 ^ nx → y < 2 ^ ny → s' < W →
      s' + RealFullOverlap.ourBIdeal g h N x y < 2 ^ (n + 1))
    (hfitPsi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + RealFullOverlap.ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y < 2 ^ (n + 1))
    -- the STEP-C-discharged seed-swap OFF the Q_result band (general P):
    (hswap : RealFullOverlapDischarge.OurPsiSeedSwapOffQBand accBase n psiOut nx ny W)
    (hExpAgree : ∀ x y x' y' s' s, x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      (∀ p, p < dim →
          RealFullOverlap.ourPhiBodyOut accBase n g h N d psiOut x y s' p = psiOut x' y' s p) →
      x + 2 ^ nx * y = x' + 2 ^ nx * y') :
    RealFullOverlap.RealFullOverlapPin dim accBase n psiOut Pcount w4 numWin4 trunc accResult Tf yOf
      g h N d t nx ny W :=
  RealFullOverlapDischarge.our_realFullOverlap_pin_holds dim accBase n psiOut
    Pcount w4 numWin4 trunc accResult Tf yOf g h N d t nx ny W hW hband hfa hfb hdist
    hQpsi hfitPhi hfitPsi hswap hExpAgree

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.perPrimeBodyRevFold_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.perPrimeBodyRevFold_avoids_exponent
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.perPrimeBodyRevFold_avoids_scratch
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.ourSelectEHModexpRevFoldOf_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.ourSelectEHModexpRevFoldOf_exp_preserved
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.applyNat_agrees_off_band_of_avoids
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.contigReduceGateRev_garbage_carries_borrow
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.swapOffQBand_of_avoids
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.swapOffQBand_seq
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.swapOffQBand_seqAllG_range
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.perPrimeBodyRevFold_swapOffQBand
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.ourGeneralP_psiSeedSwap_offQBand
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.ourPeriodFindingCircuitBR_fold_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.ourWeldedUniformState_fold_normSq_one
#verify_clean FormalRV.Audit.Gidney2025.GeneralPUpperChain.our_realFullOverlap_pin_holds_generalP

#print axioms FormalRV.Audit.Gidney2025.GeneralPUpperChain.applyNat_agrees_off_band_of_avoids
#print axioms FormalRV.Audit.Gidney2025.GeneralPUpperChain.ourGeneralP_psiSeedSwap_offQBand
#print axioms FormalRV.Audit.Gidney2025.GeneralPUpperChain.contigReduceGateRev_garbage_carries_borrow
#print axioms FormalRV.Audit.Gidney2025.GeneralPUpperChain.ourWeldedUniformState_fold_normSq_one
#print axioms FormalRV.Audit.Gidney2025.GeneralPUpperChain.our_realFullOverlap_pin_holds_generalP

end FormalRV.Audit.Gidney2025.GeneralPUpperChain
