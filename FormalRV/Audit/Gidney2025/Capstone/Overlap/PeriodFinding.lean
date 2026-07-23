/-
  FormalRV.Audit.Gidney2025.PeriodFinding
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 2: the TWO-REGISTER Ekera-
  Hastad period-finding QPE circuit wrapped around OUR complete coherent oracle
  `SelectEHModexpRev.ourSelectEHModexpRevOf` (STEP 1.5d), mirroring the way
  `FormalRV.CFS.ehPeriodFindingCircuitBR` wraps `selectTruncEHModexpOf`.

  ## Design (what is NEW vs what is REUSED)

  The EH circuit is a 4-stage QPE:

      (oracle : Gate.toUCom) ; bitReverse_x ; bitReverse_y ; twoRegQFT-mid

  Only STAGE 1 (the oracle) differs between EH and us: we lower OUR pure-`Gate`
  oracle `ourSelectEHModexpRevOf` to a `BaseUCom` with the SAME `Gate.toUCom`
  lowering, at OUR dimension `dim` (a free parameter, NOT `selectModexpDim`).

  Stages 2-4 are OUTPUT-REGISTER-AGNOSTIC readout unitaries: they act ONLY on the
  two-register EXPONENT window `[eBase, eBase+(nx+ny))` (bit reversal per sub-
  register, then the two-register inverse QFT `IQFT nx (X) IQFT ny`).  They never
  touch the modexp OUTPUT register, so OUR contiguous `Q_result` layout vs EH's
  Cuccaro-strided accumulator is IRRELEVANT to these stages (this is the layout
  question the STEP-2 prompt flagged: the IQFT/bitReverse act on the EXPONENT for
  period finding, hence oracle-output-agnostic).  We therefore REUSE the SAME
  generic building blocks `bit_reversal_swaps` / `twoRegQFT`, `map_qubits`-shifted
  to OUR exponent base `eBase` (in place of EH's `gidney25Dim`) with the SAME
  layout-agnostic well-typedness lemmas (`wellTyped_map_qubits_shift`,
  `wellTyped_map_qubits_id_embed`, `map_qubits_comp`, `bit_reversal_swaps_well_typed`,
  `twoRegQFT_wellTyped`).  The stage definitions are byte-for-byte the EH pattern
  with `eBase` for `gidney25Dim` and `dim` for `selectModexpDim`.

  ## Contents

    * `ourExpBitReverseX` / `ourExpBitReverseY` / `ourTwoRegIQFTmid` -- the three
      post-oracle stages, anchored at OUR exponent base `eBase`, on OUR dimension
      `dim`.  REUSED building blocks (`bit_reversal_swaps`, `twoRegQFT`).
    * `ourExpBitReverseX_wellTyped` / `ourExpBitReverseY_wellTyped` /
      `ourTwoRegIQFTmid_wellTyped` -- each stage is well-typed on `dim` when the
      exponent window fits (`eBase + (nx+ny) <= dim`).  Proofs mirror EH exactly.
    * `ourPeriodFindingCircuitBR` -- **[STEP A]** the welded `BaseUCom`: OUR oracle
      lowered via `Gate.toUCom`, then the three reused stages.
    * `ourPeriodFindingCircuitBR_wellTyped` -- **[STEP A]** the whole circuit is a
      well-typed `BaseUCom`, from `ourSelectEHModexpRevOf_wellTyped`
      (via `wellTyped_toUCom_of_Gate_WellTyped`) + the three stages' well-typedness.
    * `ourWeldedUniformState` -- **[STEP B]** `uc_eval(circuit)` applied to OUR
      seed-swept uniform input (a general per-basis amplitude family; the input's
      concrete `ourSeedInput` structure is NOT baked in, so no seed-normalization
      is faked -- see HONEST SCOPE).
    * `ourWeldedUniformState_normSq_one` -- **[STEP C]** the post-circuit state is a
      UNIT vector, REUSING the generic unitarity `sum_normSq_uc_eval_preserved`
      (a well-typed `BaseUCom`'s `uc_eval` preserves the total squared norm) fed
      OUR circuit's well-typedness and a normalized-input hypothesis.

  ## HONEST SCOPE

  STEP A (the circuit defined + well-typed) is the load-bearing deliverable, and it
  is UNCONDITIONAL modulo the oracle's own `Gate.WellTyped` (supplied verbatim as
  the mechanical select-plumbing hypothesis `ourSelectEHModexpRevOf` carries -- the
  same `hbwt`/`hbe`/`hbs` layout bundle STEP 1.5d already scoped as reducible) and
  the exponent-window fit `eBase + (nx+ny) <= dim`.

  STEP B/C: the raw two-register Born marginal (masking / fibre identification) is
  NOT attempted here; that is STEP 3+.  The input state is a GENERAL normalized
  vector family, so `ourWeldedUniformState_normSq_one` carries the input norm as a
  hypothesis rather than deriving it from a concrete `ourSeedInput` (whose
  accumulator-seed injectivity would need the same `funbool_inj`/`Parseval`
  machinery EH's `EHTwoRegNormalization` builds -- deferred, NOT faked).  What is
  proven is the genuine unitarity content: OUR whole welded circuit is
  norm-preserving because every stage (oracle permutation + bit reversals +
  two-register IQFT) is a well-typed unitary.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  NOT wired into any aggregate root; does NOT edit any
  existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexpRev
import FormalRV.Shor.CFS.EHPeriodFinding
import FormalRV.Shor.CFS.CoherentMaskedQPESuccess

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.PeriodFinding

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.SQIRPort (map_qubits bit_reversal_swaps bit_reversal_swaps_well_typed
  wellTyped_map_qubits_shift)
open FormalRV.CFS (map_qubits_comp)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT twoRegQFT_wellTyped wellTyped_map_qubits_id_embed)
open FormalRV.Audit.Gidney2025.SelectEHModexpRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose (perPrimeBodyRev)
open scoped BigOperators

/-! ## §1. The three post-oracle stages (REUSED building blocks, anchored at `eBase`).

  These are the SAME `bit_reversal_swaps` / `twoRegQFT` circuits the EH period-finder
  uses, `map_qubits`-shifted to OUR exponent base `eBase` instead of `gidney25Dim`,
  and typed at OUR dimension `dim` instead of `selectModexpDim`.  They act ONLY on the
  exponent window `[eBase, eBase+(nx+ny))`; they are output-register-agnostic. -/

/-- Bit-reversal on the `x` subregister `[eBase, eBase+nx)`.  REUSED `bit_reversal_swaps nx`. -/
noncomputable def ourExpBitReverseX (eBase nx ny dim : Nat) :
    FormalRV.Framework.BaseUCom dim :=
  map_qubits (fun q => eBase + q) (bit_reversal_swaps nx)

/-- Bit-reversal on the `y` subregister `[eBase+nx, eBase+nx+ny)`.  REUSED `bit_reversal_swaps ny`. -/
noncomputable def ourExpBitReverseY (eBase nx ny dim : Nat) :
    FormalRV.Framework.BaseUCom dim :=
  map_qubits (fun q => (eBase + nx) + q) (bit_reversal_swaps ny)

/-- The two-register inverse-QFT `IQFT nx (X) IQFT ny` on the exponent window
    `[eBase, eBase+nx+ny)`.  REUSED `twoRegQFT nx ny`. -/
noncomputable def ourTwoRegIQFTmid (eBase nx ny dim : Nat) :
    FormalRV.Framework.BaseUCom dim :=
  map_qubits (fun q => eBase + q) (twoRegQFT nx ny)

/-! ## §2. Well-typedness of the three stages (mirror the EH proofs; `eBase`/`dim` in place). -/

theorem ourExpBitReverseX_wellTyped (eBase nx ny dim : Nat) (hnx : 0 < nx)
    (hfit : eBase + (nx + ny) ≤ dim) :
    UCom.WellTyped dim (ourExpBitReverseX eBase nx ny dim) := by
  unfold ourExpBitReverseX
  have h1 : UCom.WellTyped (eBase + nx)
      (map_qubits (fun q => eBase + q) (bit_reversal_swaps nx)) :=
    wellTyped_map_qubits_shift (bit_reversal_swaps nx) (bit_reversal_swaps_well_typed nx hnx)
  rw [show (map_qubits (fun q => eBase + q) (bit_reversal_swaps nx)
          : FormalRV.Framework.BaseUCom dim)
        = map_qubits (fun q => q)
            (map_qubits (fun q => eBase + q) (bit_reversal_swaps nx))
      from (map_qubits_comp (fun q => q) (fun q => eBase + q) (bit_reversal_swaps nx)).symm]
  exact wellTyped_map_qubits_id_embed (by omega) _ h1

theorem ourExpBitReverseY_wellTyped (eBase nx ny dim : Nat) (hny : 0 < ny)
    (hfit : eBase + (nx + ny) ≤ dim) :
    UCom.WellTyped dim (ourExpBitReverseY eBase nx ny dim) := by
  unfold ourExpBitReverseY
  have h1 : UCom.WellTyped ((eBase + nx) + ny)
      (map_qubits (fun q => (eBase + nx) + q) (bit_reversal_swaps ny)) :=
    wellTyped_map_qubits_shift (bit_reversal_swaps ny) (bit_reversal_swaps_well_typed ny hny)
  rw [show (map_qubits (fun q => (eBase + nx) + q) (bit_reversal_swaps ny)
          : FormalRV.Framework.BaseUCom dim)
        = map_qubits (fun q => q)
            (map_qubits (fun q => (eBase + nx) + q) (bit_reversal_swaps ny))
      from (map_qubits_comp (fun q => q) (fun q => (eBase + nx) + q) (bit_reversal_swaps ny)).symm]
  exact wellTyped_map_qubits_id_embed (by omega) _ h1

theorem ourTwoRegIQFTmid_wellTyped (eBase nx ny dim : Nat) (hnx : 0 < nx) (hny : 0 < ny)
    (hfit : eBase + (nx + ny) ≤ dim) :
    UCom.WellTyped dim (ourTwoRegIQFTmid eBase nx ny dim) := by
  unfold ourTwoRegIQFTmid
  have h1 : UCom.WellTyped (eBase + (nx + ny))
      (map_qubits (fun q => eBase + q) (twoRegQFT nx ny)) :=
    wellTyped_map_qubits_shift (twoRegQFT nx ny) (twoRegQFT_wellTyped nx ny hnx hny)
  rw [show (map_qubits (fun q => eBase + q) (twoRegQFT nx ny)
          : FormalRV.Framework.BaseUCom dim)
        = map_qubits (fun q => q)
            (map_qubits (fun q => eBase + q) (twoRegQFT nx ny))
      from (map_qubits_comp (fun q => q) (fun q => eBase + q) (twoRegQFT nx ny)).symm]
  exact wellTyped_map_qubits_id_embed (by omega) _ h1

/-! ## §3. STEP A -- the welded two-register period-finding circuit around OUR oracle. -/

/-- **[STEP A] -- The welded two-register masked EH period-finding circuit on OUR oracle.**
    OUR complete coherent oracle `ourSelectEHModexpRevOf` (lowered to `BaseUCom` by the SAME
    `Gate.toUCom` the EH thread uses) ; `x`-bit-reversal ; `y`-bit-reversal ; two-register IQFT.
    The exponent register is `[eBase, eBase+(nx+ny))` (so the oracle's `ellm = nx + ny`); the
    last three stages are the REUSED readout unitaries anchored at `eBase`. -/
noncomputable def ourPeriodFindingCircuitBR
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) :
    FormalRV.Framework.BaseUCom dim :=
  UCom.seq
    (UCom.seq
      (UCom.seq
        (Gate.toUCom dim
          (ourSelectEHModexpRevOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
        (ourExpBitReverseX eBase nx ny dim))
      (ourExpBitReverseY eBase nx ny dim))
    (ourTwoRegIQFTmid eBase nx ny dim)

/-- **[STEP A] -- The welded two-register period-finding circuit around OUR oracle is a
    well-typed `BaseUCom`.**  From `ourSelectEHModexpRevOf_wellTyped` (via
    `wellTyped_toUCom_of_Gate_WellTyped`) and the three reused stages' well-typedness.
    The oracle's `Gate.WellTyped dim` is supplied through OUR oracle's own layout bundle
    (`hdimpos`/`hdisj_e`/`hdim_e`/`hbwt`/`hbe`/`hbs` -- the STEP-1.5d select plumbing);
    the stages need only the exponent-window fit `eBase + (nx+ny) <= dim`. -/
theorem ourPeriodFindingCircuitBR_wellTyped
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat)
    (hnx : 0 < nx) (hny : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)) :
    UCom.WellTyped dim
      (ourPeriodFindingCircuitBR eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) := by
  unfold ourPeriodFindingCircuitBR
  refine UCom.WellTyped.seq (UCom.WellTyped.seq (UCom.WellTyped.seq ?_ ?_) ?_) ?_
  · exact wellTyped_toUCom_of_Gate_WellTyped _ _
      (ourSelectEHModexpRevOf_wellTyped eBase scratch (nx + ny) dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3
        hdimpos hdisj_e hdim_e hbwt hbe hbs)
  · exact ourExpBitReverseX_wellTyped eBase nx ny dim hnx hfit
  · exact ourExpBitReverseY_wellTyped eBase nx ny dim hny hfit
  · exact ourTwoRegIQFTmid_wellTyped eBase nx ny dim hnx hny hfit

/-! ## §4. STEP B -- OUR welded uniform post-circuit state. -/

/-- **[STEP B] -- OUR welded post-circuit state.**  `uc_eval` of the STEP-A welded circuit applied
    to OUR seed-swept uniform input: a general per-basis exponent amplitude `amp (x + 2^nx * y)` with
    the uniform `1/sqrt W` mask-seed superposition over `s < W`, on the per-basis seed input `seedIn`.
    Mirror of `FormalRV.CFS.ehWeldedUniformState`, with OUR circuit and a GENERAL seed-input family
    `seedIn : Nat -> Nat -> Nat -> (Nat -> Bool)` (`seedIn e s` is the input funbool for exponent `e`,
    seed `s`) -- the concrete `ourSeedInput` accumulator structure is NOT baked in (see HONEST SCOPE);
    only the two-register `(x,y)` exponent sweep and the `s`-mask are. -/
noncomputable def ourWeldedUniformState
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool)) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  uc_eval (ourPeriodFindingCircuitBR eBase scratch nx ny dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)
    * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
        (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
          • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s))

/-! ## §5. STEP C -- the welded post-circuit state is a unit vector (REUSED unitarity). -/

/-- **[STEP C] -- OUR welded post-circuit state is normalized (unit vector).**  REUSES the generic
    unitarity `sum_normSq_uc_eval_preserved`: OUR whole welded circuit is a well-typed `BaseUCom`
    (`ourPeriodFindingCircuitBR_wellTyped` -- the oracle is a `Gate.WellTyped` permutation, the two
    bit reversals + two-register IQFT are well-typed unitaries), so its `uc_eval` PRESERVES the total
    squared norm.  Hence the post-circuit state's squared norm equals the input's, which is `1` under
    the input-normalization hypothesis `hnorm`.

    HONEST SCOPE: `hnorm` (the input two-register `(x,y,s)` state has squared norm `1`) is carried as
    a hypothesis rather than derived from a concrete `ourSeedInput` accumulator-seed injectivity; that
    Parseval derivation is EH's `EHTwoRegNormalization` machinery, deferred (NOT faked).  What is
    proven UNCONDITIONALLY (modulo the oracle's `Gate.WellTyped` bundle + fit) is the genuine content:
    the whole welded circuit is norm-preserving. -/
theorem ourWeldedUniformState_normSq_one
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (hnx : 0 < nx) (hny : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    -- input-state normalization (deferred Parseval; carried, NOT faked):
    (hnorm : ∑ i : Fin (2 ^ dim),
        Complex.normSq
          ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)) i 0) = 1) :
    ∑ i : Fin (2 ^ dim),
        Complex.normSq
          (ourWeldedUniformState eBase scratch nx ny dim
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3
            amp W seedIn i 0) = 1 := by
  unfold ourWeldedUniformState
  rw [FormalRV.CFS.sum_normSq_uc_eval_preserved
        (ourPeriodFindingCircuitBR eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)
        (ourPeriodFindingCircuitBR_wellTyped eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3
          hnx hny hfit hdimpos hdisj_e hdim_e hbwt hbe hbs)]
  exact hnorm

#verify_clean FormalRV.Audit.Gidney2025.PeriodFinding.ourExpBitReverseX_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.PeriodFinding.ourExpBitReverseY_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.PeriodFinding.ourTwoRegIQFTmid_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.PeriodFinding.ourPeriodFindingCircuitBR_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.PeriodFinding.ourWeldedUniformState_normSq_one

end FormalRV.Audit.Gidney2025.PeriodFinding
