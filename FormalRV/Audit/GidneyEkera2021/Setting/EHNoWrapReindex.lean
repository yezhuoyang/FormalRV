import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHGroupFibreResidue
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHComposedCircuitWeld
import FormalRV.Shor.EkeraHastad.EkeraHastadCircuitMeasurement
import FormalRV.Shor.CFS.EHNoWrapInterval
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting ehModexpGroupTarget groupFibreSum EHNoWrap GroupDominatesEhProb)
open FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue
  (ehResidueTarget ehModexpGroupTarget_eq_gpow ehModexpGroupTarget_eq_gpow_iff_residue)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit
  (ehTarget ehInput ehCircuitMeasProb fiberCtrl_eq_conj_of_fibre_eq ehTarget_mem_ehE)
open FormalRV.CFS.EHNoWrapInterval (int_eq_of_modEq_of_window ehTarget_window)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl qft2FiberAmp)
open FormalRV.CFS.EkeraLemma7 (ehE)
open FormalRV.CFS.GroupResidue (gpow_mod_eq_injective_on_residues_of_minimal)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld
  (composedGoodMeasProb ehComposedCircuit_per_run_ge_eighth_of_domination)

/-- **Residue ↔ integer-target bridge.**  `ehResidueTarget S x y = (x + d·y·(r−1)) % r` is congruent
    mod `r` to the EH integer target `ehTarget d x y = x − y·d`. -/
theorem ehResidueTarget_modEq (S : EHWeldSetting) (x y : ℕ) :
    ((ehResidueTarget S x y : ℕ) : ℤ)
      ≡ FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.ehTarget S.d x y [ZMOD (S.r : ℤ)] := by
  have hr1 : 1 ≤ S.r := S.h_r_pos
  unfold ehResidueTarget FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.ehTarget
  rw [Int.natCast_mod]
  have h1 : ((↑(x + S.d * y * (S.r - 1)) : ℤ) % (S.r : ℤ))
      ≡ (↑(x + S.d * y * (S.r - 1)) : ℤ) [ZMOD (S.r : ℤ)] :=
    Int.emod_emod_of_dvd _ (dvd_refl _)
  refine h1.trans ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-(S.d * y : ℤ), ?_⟩
  push_cast [Nat.cast_sub hr1]
  ring

/-- **No-wrap residue fibre = integer-`e` fibre.**  For `x < 2^(ℓ+m)`, a residue `ρ < r` with
    `↑ρ = e % r`, and `e` in the EH window `(-(2^ℓ·d), 2^(ℓ+m))`, the residue-class column filter
    `{y : ehResidueTarget = ρ}` equals the integer-target column filter `{y : ehTarget = e}` — the
    no-wrap injectivity collapses the residue class to a single integer fibre. -/
theorem noWrap_residue_filter_eq (S : EHWeldSetting) (hnw : EHNoWrap S) (x : ℕ)
    (hx : x < 2 ^ (S.ℓ + S.m)) (e : ℤ)
    (hlo : -((2 : ℤ) ^ S.ℓ * S.d) < e) (hhi : e < (2 : ℤ) ^ (S.ℓ + S.m))
    (ρ : ℕ) (hρ : ρ < S.r) (hρe : (ρ : ℤ) = e % (S.r : ℤ)) :
    (Finset.range (2 ^ S.ℓ)).filter (fun y => ehResidueTarget S x y = ρ)
      = (Finset.range (2 ^ S.ℓ)).filter (fun y => ehTarget S.d x y = e) := by
  have hd0 : 0 < S.d := S.h_d0
  have hrZ : ((2 : ℤ) ^ (S.ℓ + S.m) + 2 ^ S.ℓ * (S.d : ℤ)) ≤ (S.r : ℤ) := by
    have := hnw; unfold EHNoWrap at this; exact_mod_cast this
  have hρmod : (ρ : ℤ) ≡ e [ZMOD (S.r : ℤ)] := by
    rw [hρe]; exact Int.emod_emod_of_dvd _ (dvd_refl _)
  apply Finset.filter_congr
  intro y hy
  have hy' : y < 2 ^ S.ℓ := Finset.mem_range.mp hy
  obtain ⟨wlo, whi⟩ := ehTarget_window S.ℓ S.m S.d x y hx hy' hd0
  have hwin : |ehTarget S.d x y - e| < (S.r : ℤ) := by
    show |((x : ℤ) - (y : ℤ) * (S.d : ℤ)) - e| < (S.r : ℤ)
    rw [abs_lt]; constructor <;> linarith
  constructor
  · intro h
    have hA := ehResidueTarget_modEq S x y
    rw [h] at hA
    exact int_eq_of_modEq_of_window (S.r : ℤ) _ e (hA.symm.trans hρmod) hwin
  · intro h
    have hA := ehResidueTarget_modEq S x y
    rw [h] at hA
    have hcong : (↑(ehResidueTarget S x y) : ℤ) ≡ (ρ : ℤ) [ZMOD (S.r : ℤ)] := hA.trans hρmod.symm
    have hres_lt : ehResidueTarget S x y < S.r := Nat.mod_lt _ S.h_r_pos
    have heq : (↑(ehResidueTarget S x y) : ℤ) % (S.r : ℤ) = (ρ : ℤ) % (S.r : ℤ) := hcong
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hres_lt),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hρ)] at heq
    exact_mod_cast heq

/-- The exponent residue `ρ_e := (e mod r)` carried by an integer target `e`. -/
noncomputable def rhoOf (S : EHWeldSetting) (e : ℤ) : ℕ := (e % (S.r : ℤ)).toNat

theorem rhoOf_lt (S : EHWeldSetting) (e : ℤ) : rhoOf S e < S.r := by
  unfold rhoOf
  have h0 : 0 ≤ e % (S.r : ℤ) := Int.emod_nonneg _ (by exact_mod_cast S.h_r_pos.ne')
  have h1 : e % (S.r : ℤ) < (S.r : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast S.h_r_pos)
  omega

theorem rhoOf_cast (S : EHWeldSetting) (e : ℤ) : (rhoOf S e : ℤ) = e % (S.r : ℤ) := by
  unfold rhoOf; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast S.h_r_pos.ne'))]

/-- The group index `g^(e mod r) % N` (a subgroup element) for an integer target `e`. -/
noncomputable def grpIdx (S : EHWeldSetting) (e : ℤ) : Fin (2 ^ S.bits) :=
  ⟨S.g ^ rhoOf S e % S.N, by
    have h1 : S.g ^ rhoOf S e % S.N < S.N := Nat.mod_lt _ (by have := S.h_N; omega)
    have h2 : S.N ≤ 2 ^ S.bits := S.h_bits
    omega⟩

/-- **Per-fibre conjugation (group target, no-wrap).**  For `e` in the EH window, the group control
    fibre at `grpIdx S e` equals `conj (qft2FiberAmp … e)` — same `normSq` as the EH integer fibre.
    Combines `fiberCtrl_eq_conj_of_fibre_eq` (reusable helper) with the no-wrap residue↔integer filter
    identity and the group-target↔residue characterization. -/
theorem group_fiberCtrl_eq_conj_of_noWrap (S : EHWeldSetting) (hnw : EHNoWrap S) (e : ℤ)
    (hlo : -((2 : ℤ) ^ S.ℓ * S.d) < e) (hhi : e < (2 : ℤ) ^ (S.ℓ + S.m))
    (j k : ℕ) (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) :
    fiberCtrl (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m) (ehModexpGroupTarget S.g S.y_inv S.N)
        (grpIdx S e)
        (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m))) (⟨k, hk⟩ : Fin (2 ^ S.ℓ))) 0
      = starRingEnd ℂ (qft2FiberAmp (S.ℓ + S.m) S.ℓ (ehInput S.ℓ S.m) (ehTarget S.d) j k e) := by
  refine fiberCtrl_eq_conj_of_fibre_eq S.ℓ S.m S.d S.bits e (ehModexpGroupTarget S.g S.y_inv S.N)
    (grpIdx S e) j k hj hk (fun x hx => ?_)
  have hival : (grpIdx S e).val = S.g ^ rhoOf S e % S.N := rfl
  rw [hival,
      show (Finset.range (2 ^ S.ℓ)).filter
            (fun y => ehModexpGroupTarget S.g S.y_inv S.N x y = S.g ^ rhoOf S e % S.N)
          = (Finset.range (2 ^ S.ℓ)).filter (fun y => ehResidueTarget S x y = rhoOf S e) from
        Finset.filter_congr (fun y _ =>
          ehModexpGroupTarget_eq_gpow_iff_residue S (rhoOf S e) (rhoOf_lt S e) x y)]
  exact noWrap_residue_filter_eq S hnw x hx e hlo hhi (rhoOf S e) (rhoOf_lt S e) (rhoOf_cast S e)

/-- The residue carried by the group target equals `rhoOf` of the integer target. -/
theorem ehResidueTarget_eq_rhoOf (S : EHWeldSetting) (x y : ℕ) :
    ehResidueTarget S x y = rhoOf S (ehTarget S.d x y) := by
  have hA := ehResidueTarget_modEq S x y
  have hB : (rhoOf S (ehTarget S.d x y) : ℤ) ≡ ehTarget S.d x y [ZMOD (S.r : ℤ)] := by
    rw [rhoOf_cast]; exact Int.emod_emod_of_dvd _ (dvd_refl _)
  have hcong : (↑(ehResidueTarget S x y) : ℤ) ≡ (↑(rhoOf S (ehTarget S.d x y)) : ℤ) [ZMOD (S.r : ℤ)] :=
    hA.trans hB.symm
  have h1 : ehResidueTarget S x y < S.r := Nat.mod_lt _ S.h_r_pos
  have h2 : rhoOf S (ehTarget S.d x y) < S.r := rhoOf_lt S _
  have heq : (↑(ehResidueTarget S x y) : ℤ) % (S.r : ℤ) = (↑(rhoOf S (ehTarget S.d x y)) : ℤ) % (S.r : ℤ) :=
    hcong
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h1),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h2)] at heq
  exact_mod_cast heq

/-- **Off the reachable window image the group fibre vanishes.**  If `i` is not `grpIdx` of any `e` in the
    reachable window, no domain column maps to it, so the group control fibre is `0`. -/
theorem group_fiberCtrl_eq_zero_off_image (S : EHWeldSetting) (j k : ℕ)
    (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) (i : Fin (2 ^ S.bits))
    (hi : i ∉ ((ehE S.ℓ S.m).filter (fun e => -((2 : ℤ) ^ S.ℓ * S.d) < e)).image (grpIdx S)) :
    fiberCtrl (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m) (ehModexpGroupTarget S.g S.y_inv S.N) i
        (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m))) (⟨k, hk⟩ : Fin (2 ^ S.ℓ))) 0
      = 0 := by
  rw [FormalRV.QFT.TwoRegisterQFT.fiberCtrl_apply_combine (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m)
        (ehModexpGroupTarget S.g S.y_inv S.N) i j k hj hk]
  apply Finset.sum_eq_zero; intro x hx
  apply Finset.sum_eq_zero; intro y hy
  exfalso
  have hxr : x < 2 ^ (S.ℓ + S.m) := Finset.mem_range.mp hx
  have hmem := Finset.mem_filter.mp hy
  have hyr : y < 2 ^ S.ℓ := Finset.mem_range.mp hmem.1
  have htgt : ehModexpGroupTarget S.g S.y_inv S.N x y = i.val := hmem.2
  apply hi
  rw [Finset.mem_image]
  refine ⟨ehTarget S.d x y, ?_, ?_⟩
  · rw [Finset.mem_filter]
    exact ⟨ehTarget_mem_ehE S.ℓ S.m S.d x y hxr hyr S.h_dlt,
      (ehTarget_window S.ℓ S.m S.d x y hxr hyr S.h_d0).1⟩
  · apply Fin.ext
    show S.g ^ rhoOf S (ehTarget S.d x y) % S.N = i.val
    rw [← htgt]
    exact ((ehModexpGroupTarget_eq_gpow_iff_residue S (rhoOf S (ehTarget S.d x y)) (rhoOf_lt S _) x y).mpr
            (ehResidueTarget_eq_rhoOf S x y)).symm

/-- **★ NO-WRAP REINDEX (headline).**  Under `EHNoWrap S`, the group-valued control fibre sum equals the
    analysed EH circuit measurement probability.  The group fibres (indexed by `e mod r`) biject with the
    EH integer-`e` fibres over the reachable window; off it both sides vanish.  Mirrors `eh_fiber_sum_eq`
    (`sum_subset` off-image + `sum_image` + per-fibre `conj`) with the no-wrap residue↔integer matching. -/
theorem groupFibreSum_eq_ehCircuitMeasProb_of_noWrap (S : EHWeldSetting) (hnw : EHNoWrap S)
    (j k : ℕ) (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) :
    groupFibreSum S j k hj hk = ehCircuitMeasProb S.ℓ S.m S.d j k := by
  unfold groupFibreSum ehCircuitMeasProb FormalRV.QFT.TwoRegisterQFT.qft2MeasProb
  trans (∑ e ∈ (ehE S.ℓ S.m).filter (fun e => -((2 : ℤ) ^ S.ℓ * S.d) < e),
          Complex.normSq (qft2FiberAmp (S.ℓ + S.m) S.ℓ (ehInput S.ℓ S.m) (ehTarget S.d) j k e))
  · -- group sum = ∑ over the reachable window
    rw [← Finset.sum_subset
          (Finset.subset_univ (((ehE S.ℓ S.m).filter (fun e => -((2 : ℤ) ^ S.ℓ * S.d) < e)).image (grpIdx S)))
          (fun i _ hi => by
            rw [group_fiberCtrl_eq_zero_off_image S j k hj hk i hi, Complex.normSq_zero])]
    rw [Finset.sum_image (fun a ha b hb hab => ?_)]
    · refine Finset.sum_congr rfl (fun e he => ?_)
      have heF := Finset.mem_filter.mp he
      have hhi : e < (2 : ℤ) ^ (S.ℓ + S.m) := by
        have h := heF.1; unfold ehE at h; rw [Finset.mem_Ioo] at h; exact h.2
      rw [group_fiberCtrl_eq_conj_of_noWrap S hnw e heF.2 hhi j k hj hk, Complex.normSq_conj]
    · -- grpIdx injective on the window
      have haF := Finset.mem_filter.mp ha
      have hbF := Finset.mem_filter.mp hb
      have ha2 : a < (2 : ℤ) ^ (S.ℓ + S.m) := by
        have h := haF.1; unfold ehE at h; rw [Finset.mem_Ioo] at h; exact h.2
      have hb2 : b < (2 : ℤ) ^ (S.ℓ + S.m) := by
        have h := hbF.1; unfold ehE at h; rw [Finset.mem_Ioo] at h; exact h.2
      have ha3 : -((2 : ℤ) ^ S.ℓ * S.d) < a := haF.2
      have hb3 : -((2 : ℤ) ^ S.ℓ * S.d) < b := hbF.2
      have hval : S.g ^ rhoOf S a % S.N = S.g ^ rhoOf S b % S.N := congrArg Fin.val hab
      have hρ : rhoOf S a = rhoOf S b :=
        gpow_mod_eq_injective_on_residues_of_minimal S.g S.r S.N S.h_r_period S.h_r_pos S.h_r_minimal
          (rhoOf S a) (rhoOf S b) (rhoOf_lt S a) (rhoOf_lt S b) hval
      have hmod : a ≡ b [ZMOD (S.r : ℤ)] := by
        have hc : (rhoOf S a : ℤ) = (rhoOf S b : ℤ) := by exact_mod_cast hρ
        rw [rhoOf_cast, rhoOf_cast] at hc
        exact hc
      have hrZ : ((2 : ℤ) ^ (S.ℓ + S.m) + 2 ^ S.ℓ * (S.d : ℤ)) ≤ (S.r : ℤ) := by
        have := hnw; unfold EHNoWrap at this; exact_mod_cast this
      refine int_eq_of_modEq_of_window (S.r : ℤ) a b hmod ?_
      rw [abs_lt]; constructor <;> linarith
  · -- ∑ over reachable window = ∑ over ehE (off-window fibre amplitude is 0)
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun e he hne => ?_)
    have hnotlo : ¬ (-((2 : ℤ) ^ S.ℓ * S.d) < e) := fun hlo => hne (Finset.mem_filter.mpr ⟨he, hlo⟩)
    rw [not_lt] at hnotlo
    rw [show qft2FiberAmp (S.ℓ + S.m) S.ℓ (ehInput S.ℓ S.m) (ehTarget S.d) j k e = 0 from ?_,
        Complex.normSq_zero]
    unfold qft2FiberAmp
    rw [Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => ?_)), mul_zero]
    exfalso
    have hxr : x < 2 ^ (S.ℓ + S.m) := Finset.mem_range.mp hx
    have hyr : y < 2 ^ S.ℓ := Finset.mem_range.mp (Finset.mem_of_mem_filter y hy)
    have htgte : (x : ℤ) - (y : ℤ) * (S.d : ℤ) = e := (Finset.mem_filter.mp hy).2
    have hwlo := (ehTarget_window S.ℓ S.m S.d x y hxr hyr S.h_d0).1
    linarith

/-- **★ The EH domination obligation holds under no-wrap.**  `GroupDominatesEhProb` follows from the
    no-wrap reindex (group fibre sum = EH circuit prob = `ehProb`) — the remaining EH analytic step,
    discharged for the paper-faithful regime `EHNoWrap` (GE2021's `ℓ = m − 20`). -/
theorem GroupDominatesEhProb_of_noWrap (S : EHWeldSetting) (hnw : EHNoWrap S) :
    GroupDominatesEhProb S := by
  intro j hj
  rw [groupFibreSum_eq_ehCircuitMeasProb_of_noWrap S hnw,
      FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.ehCircuitMeasProb_eq_ehProb]

/-- **★ ACTUAL COMPOSED CIRCUIT per-run `≥ 1/8`, no-wrap-conditional.**  The syntactic GE2021 EH circuit
    `ladderThenQFT` (modexp ladder ; lifted two-register QFT) on the all-ones footprint, measured in the
    control registers, observes a good outcome with summed probability `≥ 1/8` — UNDER the paper-faithful
    `EHNoWrap S` (satisfiable with GE2021's `ℓ = m − 20`).  Composes `GroupDominatesEhProb_of_noWrap` (the
    now-closed EH reindex) with the existing syntactic-circuit per-run bound.  Mentions the actual
    `ladderThenQFT` circuit (via `composedGoodMeasProb`), not merely the probability ledger. -/
theorem ehComposedCircuit_per_run_ge_eighth_of_noWrap
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : Nat)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1) (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, composedGoodMeasProb S w numWin ginv y_inv_inv j :=
  ehComposedCircuit_per_run_ge_eighth_of_domination S w numWin ginv y_inv_inv hw hbits hN2 hg hyi
    (GroupDominatesEhProb_of_noWrap S hnw)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.ehResidueTarget_modEq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.noWrap_residue_filter_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.group_fiberCtrl_eq_conj_of_noWrap
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.groupFibreSum_eq_ehCircuitMeasProb_of_noWrap
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.GroupDominatesEhProb_of_noWrap
#verify_clean FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.ehComposedCircuit_per_run_ge_eighth_of_noWrap

end FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex
