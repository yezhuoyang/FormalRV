/-
  FormalRV.Audit.CainXu2026.QPEPrefixSupportPhys — G1 (the QPE-prefix support) + the FINAL
  UNCONDITIONAL physical Shor semantic correctness theorem.
  ════════════════════════════════════════════════════════════════════════════════════════════

  This module CLOSES the semantic weld.  It first proves the CONSTRUCTIVE CORE of G1 (the QPE-prefix
  support decomposition): the per-phase-branch evolution of the REVERSIBLE controlled-power ladder
  `controlled_powers (qpeOracle m (n+1) anc (cGcRevFamilyPhys …).family) j` on a single computational
  basis branch `F` whose QPE register `[0,m)` carries a fixed phase bitstring `e` and whose work slice
  `[m, m+physDim)` carries the canonical encoded-work state `cGcEncodedState … 1 0` (encoding `x = 1`):
  by induction on `j ≤ m` (`controlled_powers_evolves_encoded_branch`), the branch stays supported on a
  SINGLE basis vector — phase register untouched, work slice `cGcEncodedState … (prefixResiduePhys a N
  m j e) 0`, `prefixResiduePhys` the running modular product `∏_{i<j, e i} a^(2^(revIndex m i)) mod N`.
  The KEY reuse is HELPER A's per-stage lemmas (`ReversibleStagePhys.uc_eval_reversibleStage_toUCom_on_basis`
  + `revBody_on_workSlice`).  NO `EGate.toCom`; NO assumed `h_support`/`h_stage`.

  It then WELDS the full assembly (all proven here, none assumed): the layout bridge
  (`shor_work_seed_eq_cGcEncodedState_one_phys`), the H-prepared uniform branch sum
  (`hPrepared_eq_branch_sum`), the ACTUAL prefix density as an encoded support
  (`qpe_prefix_density_eq_support_phys`), the real per-stage obligation `h_stage`
  (`cainxu_routed_phys_h_stage`, via the linearity lift `c_eval_eq_of_agree_on_support` over the REAL
  support `Finset.univ (Fin (2^m))` + HELPER A per off-diagonal pair), and finally the transport
  discharge `cainxu_gidney_routed_phys_named_measuredQPE`.

  HEADLINE (`cainxu_gidney_routed_phys_named_measuredQPE`): the ACTUAL concrete physical `BaseCom`
  measured-QPE circuit `measuredQPE_var_lsb_from_stageAt m ((n+1)+cGcPhysAnc w (n+1))
  (cainxuGidneyRoutedStageAtPhys w n numWin N a m)` (built from the physical routed Cain/Xu stages —
  physical measured Gidney multiplier + ANDN carry uncomputes + concrete `flagComparePhaseU` fixup +
  both Babbush lookups + read-word clear, all residuals discharged, NEVER via `EGate.toCom`) factors
  `N` with success probability `≥ κ/(log₂ N)⁴`, on the real `Shor_initial_state`, with NO
  `h_stage`/`h_output`/`h_support` hypothesis — only the genuine number-theoretic Shor preconditions
  (`ShorSetting`, `Even r`, good base).  This is the full measured-QPE physical-circuit Shor SEMANTIC
  correctness above the QEC level.  (RESOURCE-faithfulness / direct compilation of this same circuit is
  a SEPARATE, still-open task — the physical circuit carries `flagComparePhaseU` Toffolis + the
  `cGcPhysScratch` width, so `EGate.toffoli` is not its count until a `BaseCom`-count bridge is proved.)

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.ReversibleStagePhys
import FormalRV.Audit.CainXu2026.GidneyRoutedStagePhysReversible
import FormalRV.Shor.MeasuredQPEOutputDecomp
import FormalRV.Shor.CEvalSupportLift
import FormalRV.Shor.GidneyInPlace.Ideal.Proof.InPlaceE2IdealTrajectory
import FormalRV.QPE.PhaseKickback.UniformSuperpositionEigenstate
import FormalRV.Core.PadAction.CCXToffoliComplete
import FormalRV.Arithmetic.MCPBridge
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.Shor.MeasuredQPECircuit
open FormalRV.Shor.MeasuredQPE
open VerifiedShor
open FormalRV.Shor.GidneyControlledEncode
open FormalRV.Shor.GidneyRoutedStagePhys
open FormalRV.Shor.ReversibleStagePhys
open Matrix

/-! ## §1. The prefix residue — the work value after `j` reversible stages on phase branch `e`. -/

/-- The running modular product after `j` reversible controlled-power stages on the phase branch `e`:
    stage `i` (the `(i+1)`-th, at index `i`) multiplies the accumulated residue by
    `a^(2^(revIndex m i))` iff the phase bit `e i` is set, then reduces mod `N`.  Base value `1`. -/
def prefixResiduePhys (a N m : Nat) : Nat → (Nat → Bool) → Nat
  | 0,     _ => 1
  | j + 1, e => if e j then (a ^ (2 ^ revIndex m j) * prefixResiduePhys a N m j e) % N
                else prefixResiduePhys a N m j e

/-- The prefix residue is always `< N` (given `1 < N`). -/
theorem prefixResiduePhys_lt (a N m : Nat) (hN1 : 1 < N) (j : Nat) (e : Nat → Bool) :
    prefixResiduePhys a N m j e < N := by
  induction j with
  | zero => simpa [prefixResiduePhys] using hN1
  | succ j ih =>
      simp only [prefixResiduePhys]
      by_cases hej : e j
      · rw [if_pos hej]; exact Nat.mod_lt _ (by omega)
      · rw [if_neg hej]; exact ih

/-! ## §2. The raw controlled-power stage unfolds to the shifted reversible body. -/

/-- The raw `control j`-wrapped QPE oracle stage of the reversible family equals `control j` of the
    `+m`-shifted `Gate.toUCom physDim (revBodyGate …)` — the un-embedded form of `revStage_unfold`.
    (`qpeOracle … j = map_qubits (m+·) (family (revIndex m j))` and the family entry is
    `Gate.toUCom physDim (revBodyGate …)`.) -/
theorem qpeOracleStage_unfold (w n numWin N a ainv0 m j : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) :
    FormalRV.Framework.BaseUCom.control j
        (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
          (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family j)
      = (FormalRV.Framework.BaseUCom.control j
          (map_qubits (fun q => m + q)
            (Gate.toUCom (physDim w n)
              (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0)))
          : Framework.BaseUCom (m + physDim w n)) := by
  rfl

/-! ## §3. ★ THE PER-BRANCH EVOLUTION — the constructive core of G1. -/

/-- The single-branch state after `j` reversible controlled-power stages: the phase register `[0,m)`
    carries `F`, the work slice `[m, m+physDim)` carries `cGcEncodedState … x 0`. -/
private def branchState (w n numWin m x : Nat) (F : Nat → Bool) : Nat → Bool :=
  fun q => if q < m then F q else cGcEncodedState w (n + 1) numWin x 0 (q - m)

/-- **★★ G1 CONSTRUCTIVE CORE — THE PER-BRANCH WORK-REGISTER EVOLUTION ★★** — on a computational
    basis branch `F` whose QPE register `[0,m)` carries the phase bitstring `e` and whose work slice
    `[m, m+physDim)` carries `cGcEncodedState … 1 0` (i.e. `x = 1`), the reversible controlled-power
    ladder `controlled_powers (qpeOracle m (n+1) anc (cGcRevFamilyPhys …).family) j` keeps the branch
    on a SINGLE computational basis vector: the phase register is untouched, and the work slice
    carries `cGcEncodedState … (prefixResiduePhys a N m j e) 0`.

    Proven by induction on `j ≤ m`, reusing HELPER A's per-stage lemmas
    (`uc_eval_reversibleStage_toUCom_on_basis`, `revBody_on_workSlice`).  NO `EGate.toCom`; NO assumed
    `h_support`/`h_stage`. -/
theorem controlled_powers_evolves_encoded_branch (w n numWin N a ainv0 m : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1))
    (h_inv0 : a * ainv0 % N = 1)
    (e : Nat → Bool) (F : Nat → Bool)
    (hphase : ∀ k, k < m → F k = e k)
    (hwork : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
      F (m + k) = cGcEncodedState w (n + 1) numWin 1 0 k) :
    ∀ j, j ≤ m →
      Framework.uc_eval (Framework.BaseUCom.controlled_powers
          (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
            (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family) j)
        * f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F
      = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
          (fun q => if q < m then F q
            else cGcEncodedState w (n + 1) numWin (prefixResiduePhys a N m j e) 0 (q - m)) := by
  intro j
  induction j with
  | zero =>
      intro _
      -- `controlled_powers … 0` uc_eval = 1; RHS glue with residue 1 = F on the read range.
      rw [FormalRV.Framework.BaseUCom.uc_eval_controlled_powers_zero_eq_one
            (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
              (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family)
            (by positivity),
          Matrix.one_mul]
      refine (f_to_vec_congr _ _ _ (fun q hq => ?_)).symm
      by_cases hqm : q < m
      · rw [if_pos hqm]
      · rw [if_neg hqm, prefixResiduePhys]
        have h := hwork (q - m) (by
          have : q < m + ((n + 1) + cGcPhysAnc w (n + 1)) := hq
          omega)
        rw [show m + (q - m) = q from by omega] at h
        exact h.symm
  | succ j ih =>
      intro hj1
      have hjm : j < m := by omega
      -- abbreviations
      set c : Nat := prefixResiduePhys a N m j e with hc
      set Fⱼ : Nat → Bool :=
        (fun q => if q < m then F q else cGcEncodedState w (n + 1) numWin c 0 (q - m)) with hFⱼ
      set g : Gate := revBodyGate w n numWin N a ainv0 m j hw hbw (by omega) hN1 hN2 h_inv0 with hg
      have hg_wt : Gate.WellTyped (physDim w n) g :=
        revBodyGate_wellTyped w n numWin N a ainv0 m j hw hbw hN1 hN2 h_inv0
      have hc_lt : c < N := prefixResiduePhys_lt a N m hN1 j e
      -- peel one stage, apply the IH, and unfold the raw stage
      rw [FormalRV.Framework.BaseUCom.uc_eval_controlled_powers_succ,
          Matrix.mul_assoc, ih (by omega), qpeOracleStage_unfold w n numWin N a ainv0 m j
            hw hbw hN1 hN2 h_inv0,
          uc_eval_reversibleStage_toUCom_on_basis m (physDim w n) j g hjm hg_wt Fⱼ]
      -- the control bit `Fⱼ j = e j`
      have hFⱼj : Fⱼ j = e j := by
        show (if j < m then F j else _) = e j
        rw [if_pos hjm]; exact hphase j hjm
      rw [hFⱼj]
      -- work-slice value law of the reversible body on `Fⱼ`
      have hslice : ∀ k, k < physDim w n → Fⱼ (m + k) = cGcEncodedState w (n + 1) numWin c 0 k := by
        intro k _
        show (if m + k < m then F (m + k) else cGcEncodedState w (n + 1) numWin c 0 (m + k - m)) = _
        rw [if_neg (by omega)]; congr 1; omega
      have hbody := revBody_on_workSlice w n numWin N a ainv0 m j c Fⱼ
        hw hbw hN1 hN2 h_inv0 hc_lt hslice
      by_cases hej : e j
      · -- QPE bit 1: work slice multiplies by the per-oracle power
        rw [if_pos hej]
        refine f_to_vec_congr _ _ _ (fun q hq => ?_)
        by_cases hqm : q < m
        · -- phase register: untouched
          rw [glueShift_lt m (physDim w n) g Fⱼ q hqm, if_pos hqm]
          show (if q < m then F q else _) = F q
          rw [if_pos hqm]
        · -- work register `q = m + r`
          obtain ⟨r, rfl⟩ : ∃ r, q = m + r := ⟨q - m, by omega⟩
          have hr : r < physDim w n := by simp only [physDim] at hq ⊢; omega
          rw [show glueShift m (physDim w n) g Fⱼ (m + r)
                = Gate.applyNat g (fun k => Fⱼ (m + k)) r from by
              simp only [glueShift, if_neg (show ¬ m + r < m by omega), Nat.add_sub_cancel_left],
            hbody r hr]
          show cGcEncodedState w (n + 1) numWin ((cainxuRoutedPower N a m j * c) % N) 0 r
            = if m + r < m then F (m + r)
              else cGcEncodedState w (n + 1) numWin (prefixResiduePhys a N m (j + 1) e) 0 (m + r - m)
          rw [if_neg (by omega), show m + r - m = r from by omega]
          -- residue match: prefixResiduePhys (j+1) = (a^(2^revIndex m j) * c) % N (bit set)
          have hres : prefixResiduePhys a N m (j + 1) e = (cainxuRoutedPower N a m j * c) % N := by
            simp only [prefixResiduePhys, hc]
            rw [if_pos hej]
            unfold cainxuRoutedPower
            rw [Nat.mod_mul_mod]
          rw [hres]
      · -- QPE bit 0: identity on the encoded work; residue unchanged
        rw [if_neg hej]
        refine f_to_vec_congr _ _ _ (fun q hq => ?_)
        by_cases hqm : q < m
        · show (if q < m then F q else _) = if q < m then F q else _
          rw [if_pos hqm, if_pos hqm]
        · show (if q < m then F q else cGcEncodedState w (n + 1) numWin c 0 (q - m))
            = if q < m then F q
              else cGcEncodedState w (n + 1) numWin (prefixResiduePhys a N m (j + 1) e) 0 (q - m)
          rw [if_neg hqm, if_neg hqm]
          have hres : prefixResiduePhys a N m (j + 1) e = c := by
            simp only [prefixResiduePhys, hc]; rw [if_neg hej]
          rw [hres]

/-! ## §4a. ★ THE LAYOUT BRIDGE (Lean, not comment) — the abstract data⊗anc seed IS the windowed
    encoded-work basis vector. -/

/-- **★ LAYOUT BRIDGE.**  The Shor data⊗anc seed `|1⟩_data ⊗ |0…0⟩_anc` COINCIDES — as a basis vector,
    with NO permutation — with the windowed encoded-work vector `f_to_vec … (cGcEncodedState … 1 0)`.
    Both reduce to `basis_vector (2^((n+1)+anc)) (2^anc)` under the big-endian `funbool_to_nat` /
    `kron_vec` convention: the RHS via `encodeDataZeroAnc_physWidth_eq_cGcEncodedState` +
    `f_to_vec_encodeDataZeroAnc`; the LHS via `kron_zeros = basis 0` + `kron_vec_of_basis_combine`. -/
theorem shor_work_seed_eq_cGcEncodedState_one_phys (w n numWin : Nat) (hbw : numWin * w = n + 1) :
    kron_vec (FormalRV.Framework.basis_vector (2 ^ (n + 1)) 1)
        (FormalRV.Framework.kron_zeros (cGcPhysAnc w (n + 1)))
      = f_to_vec ((n + 1) + cGcPhysAnc w (n + 1)) (cGcEncodedState w (n + 1) numWin 1 0) := by
  -- RHS: rewrite `cGcEncodedState … 1 0` back to `encodeDataZeroAnc`, then to a basis vector.
  have h1lt : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
  rw [f_to_vec_congr ((n + 1) + cGcPhysAnc w (n + 1))
        (cGcEncodedState w (n + 1) numWin 1 0)
        (encodeDataZeroAnc (n + 1) (cGcPhysAnc w (n + 1)) 1)
        (fun k hk => (encodeDataZeroAnc_physWidth_eq_cGcEncodedState w n numWin 1 hbw k hk).symm),
      f_to_vec_encodeDataZeroAnc (n := n + 1) (anc := cGcPhysAnc w (n + 1)) (y := 1) h1lt]
  -- LHS: `kron_zeros = basis 0`; combine two basis vectors into one.
  show kron_vec (FormalRV.Framework.basis_vector (2 ^ (n + 1)) 1)
        (FormalRV.Framework.basis_vector (2 ^ cGcPhysAnc w (n + 1)) 0)
      = _
  have hv1 : (1 : Fin (2 ^ (n + 1))).val = 1 := by simp [Nat.mod_eq_of_lt h1lt]
  have hv0 : (0 : Fin (2 ^ cGcPhysAnc w (n + 1))).val = 0 := rfl
  have hcombine := kron_vec_of_basis_combine (n + 1) (cGcPhysAnc w (n + 1))
    (1 : Fin (2 ^ (n + 1))) (0 : Fin (2 ^ cGcPhysAnc w (n + 1)))
  rw [hv1, hv0] at hcombine
  -- `(kron_vec_combine 1 0).val = 1·2^anc + 0 = 1·2^anc`.
  have hidx : (kron_vec_combine (1 : Fin (2 ^ (n + 1)))
      (0 : Fin (2 ^ cGcPhysAnc w (n + 1)))).val = 1 * 2 ^ cGcPhysAnc w (n + 1) := by
    show (1 : Fin (2 ^ (n + 1))).val * 2 ^ cGcPhysAnc w (n + 1)
        + (0 : Fin (2 ^ cGcPhysAnc w (n + 1))).val = 1 * 2 ^ cGcPhysAnc w (n + 1)
    rw [hv1, hv0, Nat.add_zero]
  rw [hidx] at hcombine
  exact hcombine

/-! ## §4b. THE H-PREPARED PREFIX VECTOR as a uniform branch sum. -/

/-- The phase-`e`, work-`1` computational-basis branch BEFORE the controlled-power ladder acts: the QPE
    register `[0,m)` carries the phase bits `nat_to_funbool m e.val` (so `f_to_vec m` of it is
    `basis_vector (2^m) e.val`), and the work slice `[m, m+physDim)` carries `cGcEncodedState … 1 0`. -/
def branchBefore (m w n numWin : Nat) (e : Fin (2 ^ m)) : Nat → Bool :=
  fun q => if q < m then FormalRV.Framework.nat_to_funbool m e.val q
           else cGcEncodedState w (n + 1) numWin 1 0 (q - m)

/-- **The per-branch identification of the H-prepared uniform-sum term.**  The `e`-th term of the
    Hadamard-prepared uniform superposition — the phase basis vector `|e⟩` tensored with the fixed data⊗anc
    seed — IS the single computational-basis branch `branchBefore … e`.  (`basis_vector … e.val =
    f_to_vec m (nat_to_funbool …)` by the decoder; the seed is the encoded-work vector by the LAYOUT
    BRIDGE §4a; reassemble by the reverse of `f_to_vec_kron_split`.) -/
theorem uniform_term_eq_branchBefore (w n numWin : Nat) (hbw : numWin * w = n + 1) (m : Nat)
    (e : Fin (2 ^ m)) :
    kron_vec (FormalRV.Framework.basis_vector (2 ^ m) e.val)
        (kron_vec (FormalRV.Framework.basis_vector (2 ^ (n + 1)) 1)
          (FormalRV.Framework.kron_zeros (cGcPhysAnc w (n + 1))))
      = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) (branchBefore m w n numWin e) := by
  -- decode the phase register and the seed into `f_to_vec`s
  rw [FormalRV.Framework.basis_vector_eq_f_to_vec_nat m e.val e.isLt,
      shor_work_seed_eq_cGcEncodedState_one_phys w n numWin hbw]
  -- reassemble: split the target and match both blocks (avoid slow `congr` on `⊗ᵥ`)
  rw [f_to_vec_kron_split m ((n + 1) + cGcPhysAnc w (n + 1)) (branchBefore m w n numWin e),
      f_to_vec_congr m (FormalRV.Framework.nat_to_funbool m e.val) (branchBefore m w n numWin e)
        (fun i hi => by simp only [branchBefore, if_pos hi]),
      f_to_vec_congr ((n + 1) + cGcPhysAnc w (n + 1))
        (fun j => branchBefore m w n numWin e (m + j)) (cGcEncodedState w (n + 1) numWin 1 0)
        (fun j _ => by
          simp only [branchBefore, if_neg (show ¬ m + j < m by omega), Nat.add_sub_cancel_left])]

/-- **THE H-PREPARED PREFIX VECTOR as a uniform branch sum.**  Applying the Hadamard layer `npar_H m` to
    the Shor initial state spreads the phase register into a uniform superposition over all `2^m` phase
    bitstrings, each a single computational-basis branch `branchBefore … e`.  `shorInitM_eq` reassociates
    the seed, `npar_H_kron_zeros_eq_uniform_sum` performs the H-spread, and each term is identified via
    `uniform_term_eq_branchBefore`. -/
theorem hPrepared_eq_branch_sum (w n numWin : Nat) (hbw : numWin * w = n + 1) (m : Nat) (hm : 0 < m) :
    SQIRPort.uc_eval
          (Framework.BaseUCom.npar_H m : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
          (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1)))
      = ((1 : ℂ) / Real.sqrt (2 ^ m : ℝ)) •
          ∑ e : Fin (2 ^ m),
            f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) (branchBefore m w n numWin e) := by
  unfold SQIRPort.uc_eval
  rw [show Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1))
        = kron_vec (FormalRV.Framework.kron_zeros m)
            (kron_vec (FormalRV.Framework.basis_vector (2 ^ (n + 1)) 1)
              (FormalRV.Framework.kron_zeros (cGcPhysAnc w (n + 1))))
        from FormalRV.Shor.GidneyInPlace.InPlaceE2IdealTrajectory.shorInitM_eq m (n + 1)
          (cGcPhysAnc w (n + 1)),
      npar_H_kron_zeros_eq_uniform_sum hm
        (kron_vec (FormalRV.Framework.basis_vector (2 ^ (n + 1)) 1)
          (FormalRV.Framework.kron_zeros (cGcPhysAnc w (n + 1))))]
  congr 1
  exact Finset.sum_congr rfl (fun e _ => uniform_term_eq_branchBefore w n numWin hbw m e)

/-! ## §4c. ★ THE ACTUAL PREFIX DENSITY as an encoded support (NOT assumed). -/

/-- The phase-`e` branch AFTER `j` reversible controlled-power stages: the QPE register still carries the
    phase bits `nat_to_funbool m e.val`, and the work slice carries `cGcEncodedState … (prefixResiduePhys
    a N m j (nat_to_funbool m e.val)) 0` — the running modular product accumulated by the first `j` stages. -/
def branchAfter (w n numWin N a m j : Nat) (e : Fin (2 ^ m)) : Nat → Bool :=
  fun q => if q < m then FormalRV.Framework.nat_to_funbool m e.val q
           else cGcEncodedState w (n + 1) numWin
                  (prefixResiduePhys a N m j (FormalRV.Framework.nat_to_funbool m e.val)) 0 (q - m)

/-- **The controlled-power ladder maps each H-prepared branch to its prefix-residue branch.**  Combines
    `hPrepared_eq_branch_sum` (the H-spread as a uniform branch sum) with the G1 CONSTRUCTIVE CORE
    `controlled_powers_evolves_encoded_branch` applied to each branch (phase = `nat_to_funbool m e.val`,
    work = `1`).  NO assumed `h_support`/`h_stage`. -/
theorem controlled_powers_on_hPrepared_branch_sum (w n numWin N a ainv0 m : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1))
    (h_inv0 : a * ainv0 % N = 1) (hm : 0 < m) (j : Nat) (hj : j < m) :
    SQIRPort.uc_eval (Framework.BaseUCom.controlled_powers
          (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
            (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family) j)
        (SQIRPort.uc_eval
          (Framework.BaseUCom.npar_H m : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
          (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1))))
      = ((1 : ℂ) / Real.sqrt (2 ^ m : ℝ)) •
          ∑ e : Fin (2 ^ m),
            f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) (branchAfter w n numWin N a m j e) := by
  rw [hPrepared_eq_branch_sum w n numWin hbw m hm]
  -- push `uc_eval(controlled_powers j)` through the scalar and the sum
  unfold SQIRPort.uc_eval
  rw [Matrix.mul_smul, Matrix.mul_sum]
  refine congrArg (fun s => ((1 : ℂ) / Real.sqrt (2 ^ m : ℝ)) • s) ?_
  refine Finset.sum_congr rfl (fun e _ => ?_)
  -- per-branch: the G1 constructive core with phase `nat_to_funbool m e.val`, work `1`
  rw [controlled_powers_evolves_encoded_branch w n numWin N a ainv0 m hw hbw hN1 hN2 h_inv0
        (FormalRV.Framework.nat_to_funbool m e.val) (branchBefore m w n numWin e)
        (fun k hk => by simp only [branchBefore, if_pos hk])
        (fun k hk => by
          simp only [branchBefore, if_neg (show ¬ m + k < m by omega), Nat.add_sub_cancel_left])
        j (le_of_lt hj)]
  -- the resulting glued branch IS `branchAfter … j e`
  refine f_to_vec_congr _ _ _ (fun q _ => ?_)
  by_cases hqm : q < m
  · simp only [branchBefore, branchAfter, if_pos hqm]
  · simp only [branchAfter, if_neg hqm]

/-- **★ THE ACTUAL PREFIX DENSITY as an encoded support (NOT assumed).**  The genuine QPE-prefix density
    at stage `j` — `c_eval` of the physical controlled-power ladder applied to the H-prepared Shor initial
    state's pure density — IS the pure density of the uniform sum of encoded prefix-residue branches
    `branchAfter … j e`.  Built from `c_eval_embedU_pureDensity` (twice) + `controlled_powers_on_hPrepared_
    branch_sum`; `pureDensity ψ = ψ ψᴴ`.  NO assumed `h_support`/`h_stage`. -/
theorem qpe_prefix_density_eq_support_phys (w n numWin N a ainv0 m : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hm : 0 < m) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1))
    (h_inv0 : a * ainv0 % N = 1) (j : Nat) (hj : j < m) :
    c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
          (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
            (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family) j))
        (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1)))))
      = (((1 : ℂ) / Real.sqrt (2 ^ m : ℝ)) •
            ∑ e : Fin (2 ^ m),
              f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) (branchAfter w n numWin N a m j e))
          * (((1 : ℂ) / Real.sqrt (2 ^ m : ℝ)) •
            ∑ e : Fin (2 ^ m),
              f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) (branchAfter w n numWin N a m j e))ᴴ := by
  rw [FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity,
      FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity,
      controlled_powers_on_hPrepared_branch_sum w n numWin N a ainv0 m hw hbw hN1 hN2 h_inv0 hm j hj]
  rfl

/-! ## §4d. ★★ THE REAL PER-STAGE DENSITY EQUALITY — `h_stage` (name has NO `_of_`). -/

/-- **★★ THE REAL PER-STAGE DENSITY EQUALITY `h_stage`.**  On the ACTUAL QPE-prefix density at each stage
    `j < m` — the physical controlled-power ladder on the H-prepared Shor initial state (NOT an assumed
    `h_stage`/`h_support`) — the physical routed Cain/Xu stage `cainxuGidneyRoutedStageAtPhys` agrees with
    the reversible ladder stage `reversibleStageAt`.  Proof: turn the prefix density into the encoded
    support outer product via `qpe_prefix_density_eq_support_phys`, then lift HELPER A's per-support-pair
    stage equality (`cainxuGidneyRoutedStageAtPhys_outer_eq_reversibleStageAt_on_encoded_work`) to the whole
    density by `c_eval_eq_of_agree_on_support`.  The branch pairs `e₁, e₂` are INDEPENDENT. -/
theorem cainxu_routed_phys_h_stage (w n numWin N a ainv0 m : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hm : 0 < m) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1))
    (h_inv0 : a * ainv0 % N = 1) :
    ∀ j, j < m →
      c_eval (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
                (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family)
              j))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
              (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1))))))
        = c_eval (reversibleStageAt m (n + 1) (cGcPhysAnc w (n + 1))
              (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcPhysAnc w (n + 1))
                (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family)
              j))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
              (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1)))))) := by
  intro j hj
  rw [qpe_prefix_density_eq_support_phys w n numWin N a ainv0 m hw hbw hm hN1 hN2 h_inv0 j hj,
      Finset.smul_sum]
  refine FormalRV.Shor.CEvalSupportLift.c_eval_eq_of_agree_on_support
    (dim := m + ((n + 1) + cGcPhysAnc w (n + 1)))
    (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)
    (reversibleStageAt m (n + 1) (cGcPhysAnc w (n + 1))
      (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family j)
    (Finset.univ : Finset (Fin (2 ^ m)))
    (fun _ => (1 : ℂ) / Real.sqrt (2 ^ m : ℝ))
    (fun e => branchAfter w n numWin N a m j e)
    (fun e₁ _ e₂ _ => ?_)
  exact
      cainxuGidneyRoutedStageAtPhys_outer_eq_reversibleStageAt_on_encoded_work
        w n numWin N a ainv0 m j
        (prefixResiduePhys a N m j (FormalRV.Framework.nat_to_funbool m e₁.val))
        (prefixResiduePhys a N m j (FormalRV.Framework.nat_to_funbool m e₂.val))
        (branchAfter w n numWin N a m j e₁) (branchAfter w n numWin N a m j e₂)
        hw hbw hN1 hN2 h_inv0 hj
        (prefixResiduePhys_lt a N m hN1 j _) (prefixResiduePhys_lt a N m hN1 j _)
        (fun k hk => by
          simp only [branchAfter, if_neg (show ¬ m + k < m by omega), Nat.add_sub_cancel_left])
        (fun k hk => by
          simp only [branchAfter, if_neg (show ¬ m + k < m by omega), Nat.add_sub_cancel_left])

/-! ## §4. THE FULL G1 ASSEMBLY (all proven below — §4a–§4e).

  The theorem above is the CONSTRUCTIVE CORE of G1 — the per-phase-branch evolution of the reversible
  controlled-power ladder, proven purely from `controlled_powers` (no assumed `h_support`/`h_stage`, no
  `EGate.toCom`).  §4a–§4e below WELD it into the full G1 and the final unconditional theorem:

  (a) THE LAYOUT BRIDGE (`shor_work_seed_eq_cGcEncodedState_one_phys`, §4a) — proven, not assumed.
      `Shor_initial_state`'s work register `basis_vector (2^(n+1)) 1 ⊗ kron_zeros (cGcPhysAnc w (n+1))`
      COINCIDES (no permutation) with the windowed `f_to_vec … (cGcEncodedState w (n+1) numWin 1 0)`:
      both reduce to `basis_vector (2^((n+1)+anc)) (2^anc)` — windowed via
      `encodeDataZeroAnc_physWidth_eq_cGcEncodedState` + `f_to_vec_encodeDataZeroAnc`, abstract via
      `kron_vec_of_basis_combine` (`kron_vec_combine 1 0 = 1·2^anc`).

  (b) THE UNIFORM-SUM STATE (`hPrepared_eq_branch_sum`, §4b) — `uc_eval (npar_H m) * Shor_initial_state
      = (1/√2^m) · ∑_e f_to_vec (branchBefore e)`, via `npar_H_kron_zeros_eq_uniform_sum` + (a) + the
      big-endian decoder `basis_vector_eq_f_to_vec_nat` (`bitsOf e = nat_to_funbool m e.val`).

  (c) THE ACTUAL PREFIX DENSITY AS AN ENCODED SUPPORT (`qpe_prefix_density_eq_support_phys`, §4c) —
      `ρ_j = (∑_e α • f_to_vec (branchAfter j e)) · (…)ᴴ`, via `c_eval_embedU_pureDensity` + (b) +
      `controlled_powers_evolves_encoded_branch` per term.  Constructed, not assumed.

  (d) THE REAL `h_stage` (`cainxu_routed_phys_h_stage`, §4d) — lifting HELPER A / G2's per-support-pair
      equality to the whole entangled prefix density via the linearity lift
      `c_eval_eq_of_agree_on_support` over the REAL support `Finset.univ (Fin (2^m))` (off-diagonal
      branch pairs independent).  The FULL G1 wall — now CLOSED.

  (e) THE FINAL UNCONDITIONAL THEOREM (`cainxu_gidney_routed_phys_named_measuredQPE`, §4e).
-/

/-! ## §4e. ★★★ THE FINAL NON-CONDITIONAL PHYSICAL SHOR CORRECTNESS THEOREM (NO `h_stage`/`h_output`/
    `h_support`). -/

/-- **★★★ THE FINAL NON-CONDITIONAL PHYSICAL-CIRCUIT SHOR SEMANTIC CORRECTNESS.**  The named measured-QPE
    object built from the PHYSICAL routed Cain/Xu stages factors `N` with density success probability
    `≥ κ/(log₂N)⁴` and a nontrivial factor exists — with NO assumed per-stage `h_stage`, output `h_output`,
    or support `h_support` hypothesis.  The only hypotheses are genuine Shor sizing/setting preconditions
    (`ShorSetting`, `r` even, good base, `0<w`, `numWin·w=n+1`, `0<m`, `1<N`, `2N≤2^(n+1)`, base modular
    inverse).  Obtained by discharging the transport's per-stage obligation with the REAL per-stage density
    equality `cainxu_routed_phys_h_stage` (which is itself derived, via the G1 constructive core + the layout
    bridge + HELPER A + superoperator-linearity support lift, from `controlled_powers` — never assumed).
    (The separate RESOURCE-COUNT bridge is orthogonal and NOT touched here.) -/
theorem cainxu_gidney_routed_phys_named_measuredQPE
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcPhysAnc w (n + 1)))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  cainxu_gidney_routed_phys_named_measuredQPE_of_stage_prefix w n numWin N a ainv0 r m
    hw hbits hN1 hN2 h_inv0 h_setting hr_even hgood
    (cainxu_routed_phys_h_stage w n numWin N a ainv0 m hw hbits hm hN1 hN2 h_inv0)

end FormalRV.Audit.CainXu2026

-- ✅ the prefix residue is always `< N` (base `1 < N`; step: mod-branch via `Nat.mod_lt`, else IH):
#verify_clean FormalRV.Audit.CainXu2026.prefixResiduePhys_lt
-- ✅ the raw `control j`-wrapped QPE oracle stage unfolds to the `+m`-shifted `Gate.toUCom (revBodyGate)`:
#verify_clean FormalRV.Audit.CainXu2026.qpeOracleStage_unfold
-- ✅ ★★ G1 CONSTRUCTIVE CORE: the reversible controlled-power ladder evolves a single encoded-work phase
--    branch by the prefix residue — phase register untouched, work slice carries `cGcEncodedState …
--    (prefixResiduePhys …) 0`.  Induction on `j ≤ m` reusing HELPER A (`uc_eval_reversibleStage_toUCom_
--    on_basis`, `revBody_on_workSlice`); NO EGate.toCom; NO assumed h_support/h_stage:
#verify_clean FormalRV.Audit.CainXu2026.controlled_powers_evolves_encoded_branch
-- ✅ (1) ★ LAYOUT BRIDGE: the abstract data⊗anc seed `|1⟩⊗|0…0⟩` IS the windowed encoded-work basis
--    vector `f_to_vec … (cGcEncodedState … 1 0)` (both = `basis_vector … (2^anc)`); a Lean theorem, not a
--    comment.  encodeDataZeroAnc bridge + f_to_vec_encodeDataZeroAnc + kron_vec_of_basis_combine:
#verify_clean FormalRV.Audit.CainXu2026.shor_work_seed_eq_cGcEncodedState_one_phys
-- ✅ (2) THE H-PREPARED PREFIX VECTOR as a uniform branch sum: `uc_eval(npar_H m) · Shor_initial_state`
--    = `(1/√2^m)·∑_e f_to_vec (branchBefore e)` via shorInitM_eq + npar_H_kron_zeros_eq_uniform_sum +
--    per-term identification (decoder basis_vector_eq_f_to_vec_nat + LAYOUT BRIDGE + f_to_vec_kron_split):
#verify_clean FormalRV.Audit.CainXu2026.hPrepared_eq_branch_sum
-- ✅ (3) ★ THE ACTUAL PREFIX DENSITY as an encoded support (NOT assumed): the genuine `c_eval` prefix
--    density = pureDensity of the uniform sum of encoded prefix-residue branches `branchAfter … j e`;
--    c_eval_embedU_pureDensity ×2 + the G1 core lifted over the branch sum:
#verify_clean FormalRV.Audit.CainXu2026.qpe_prefix_density_eq_support_phys
-- ✅ (4) ★★ THE REAL PER-STAGE DENSITY EQUALITY `h_stage` (name has NO `_of_`): the physical routed Cain/Xu
--    stage agrees with the reversible ladder stage on the ACTUAL prefix density (NOT assumed).  Support
--    outer product via (3) + HELPER A per-support-pair lift by c_eval_eq_of_agree_on_support (e₁,e₂ INDEP):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_routed_phys_h_stage
-- ✅ (5) ★★★ THE FINAL NON-CONDITIONAL PHYSICAL SHOR CORRECTNESS: measured-QPE factoring bound
--    `≥ κ/(log₂N)⁴` ∧ ∃ nontrivial factor — NO h_stage/h_output/h_support; only genuine Shor
--    setting/sizing preconditions.  Discharges the transport's per-stage obligation with (4):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_routed_phys_named_measuredQPE
