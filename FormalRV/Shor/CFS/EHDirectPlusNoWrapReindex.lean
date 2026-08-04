/-
  FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex — the DIRECT-PLUS GROUP no-wrap reindex.

  This is the direct-plus (Gidney25 `h = g^d`, target `g^x·h^y = g^{x+d·y} mod N`) analogue of the sibling
  `Audit/GidneyEkera2021/EHNoWrapReindex.lean`.  It proves that, UNDER the plus no-wrap window
  `2^(ℓ+m) + 2^ℓ·d ≤ r`, the two-register QFT Born marginal of the ACTUAL GROUP oracle `ehCfsTarget g h N`
  (a genuine `∑ i:Fin(2^bits) ‖fiberCtrl …‖²`) equals the concrete integer-target circuit Born probability
  `ehCircuitMeasProbPlus` (from `EHDirectPlusCircuitBorn`).  Composed with the proven all-pair circuit floor,
  this yields the `≥ 1/8` good-outcome floor ON THE GROUP-TARGET BORN OBJECT — a genuine group-element
  measurement probability, not an integer model, not an expression, not a free real.

  Convention decision (workflow-grounded): EXPLICIT loose parameters `(ℓ m d g h N bits r …)` with
  `h ≡ g^d [MOD N]` (the sign-free Gidney direct form) — NOT a new `EHWeldSetting` (which hard-forces the
  minus/inverse-base convention via `h_y_inv : g^d·y_inv ≡ 1`).  NO plus/minus convention bridge, NO sibling
  minus `groupFibreSum`.

  The one target-specific re-derivation: `fiberCtrl_eq_conj_of_fibre_eq_gen` — a target-GENERIC copy of the
  sibling `fiberCtrl_eq_conj_of_fibre_eq` parameterized by the reference integer target `f : ℕ → ℕ → ℤ`
  (the sibling hard-wires the MINUS `ehTarget d`; I cannot edit it).  Everything else mirrors the minus proof
  with `ehTarget d → ehTargetPlus d`, `ehModexpGroupTarget → ehCfsTarget`, `ehResidueTarget → ehResidueTargetDirect`.

  No `sorry`/`admit`/`native_decide`/axioms.
-/
import FormalRV.Shor.CFS.EHDirectPlusCircuitBorn
import FormalRV.Shor.CFS.EHFibreResidue
import FormalRV.Shor.CFS.EHNoWrapInterval
import FormalRV.Shor.EkeraHastad.EkeraHastadCircuitMeasurement
import FormalRV.Shor.CFS.GroupResidue
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS.EHDirectPlusNoWrapReindex

open scoped BigOperators Classical
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl qft2FiberAmp qftKernel fiberCtrl_apply_combine)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput iqft_entry conj_ehInput)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.CFS.EHFibreResidue (ehResidueTargetDirect ehCfsTarget_fibre_iff_residue_direct)
open FormalRV.CFS.EHNoWrapInterval (int_eq_of_modEq_of_window)
open FormalRV.CFS.GroupResidue (gpow_mod_eq_injective_on_residues_of_minimal)
open FormalRV.CFS.EHPlusConvention (ehEPlus)

/-! ## §0. The direct-plus integer-target window. -/

/-- **Direct-plus target window.**  For `x < 2^(ℓ+m)`, `y < 2^ℓ`, the integer `e = x + y·d` lies in the
    plus window `[0, 2^(ℓ+m) + 2^ℓ·d)`. -/
theorem ehTargetPlus_window (ℓ m d x y : ℕ) (hx : x < 2 ^ (ℓ + m)) (hy : y < 2 ^ ℓ) :
    0 ≤ ehTargetPlus d x y ∧ ehTargetPlus d x y < (2 : ℤ) ^ (ℓ + m) + 2 ^ ℓ * (d : ℤ) := by
  unfold ehTargetPlus
  have hxZ : (x : ℤ) < (2 : ℤ) ^ (ℓ + m) := by exact_mod_cast hx
  have hyZ : (y : ℤ) < (2 : ℤ) ^ ℓ := by exact_mod_cast hy
  have hx0 : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
  have hyd0 : (0 : ℤ) ≤ (y : ℤ) * (d : ℤ) := by positivity
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  refine ⟨by linarith, ?_⟩
  have hle : (y : ℤ) * (d : ℤ) ≤ (2 : ℤ) ^ ℓ * (d : ℤ) := mul_le_mul_of_nonneg_right (le_of_lt hyZ) hd0
  linarith

/-- `ehTargetPlus d x y ∈ ehEPlus ℓ m d` for a domain pair. -/
theorem ehTargetPlus_mem_ehEPlus (ℓ m d x y : ℕ) (hx : x < 2 ^ (ℓ + m)) (hy : y < 2 ^ ℓ) :
    ehTargetPlus d x y ∈ ehEPlus ℓ m d := by
  unfold ehEPlus; rw [Finset.mem_Ico]; exact ehTargetPlus_window ℓ m d x y hx hy

/-! ## §1. The target-generic fibre→conjugate helper (re-derived; sibling hard-wires the minus target). -/

/-- **★ Target-generic `fiberCtrl → conj` helper.**  Copy of the sibling `fiberCtrl_eq_conj_of_fibre_eq`
    parameterized by the reference integer target `f : ℕ → ℕ → ℤ` (the sibling hard-wires the MINUS
    `ehTarget d`).  The proof never uses any arithmetic property of `f`. -/
theorem fiberCtrl_eq_conj_of_fibre_eq_gen (ℓ m t : ℕ) (f : ℕ → ℕ → ℤ) (e : ℤ) (tgt : ℕ → ℕ → ℕ)
    (i : Fin (2 ^ t)) (j k : ℕ) (hj : j < 2 ^ (ℓ + m)) (hk : k < 2 ^ ℓ)
    (hfib : ∀ x, x < 2 ^ (ℓ + m) →
      (Finset.range (2 ^ ℓ)).filter (fun y => tgt x y = i.val)
        = (Finset.range (2 ^ ℓ)).filter (fun y => f x y = e)) :
    fiberCtrl (ℓ + m) ℓ t (ehInput ℓ m) tgt i
        (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (ℓ + m))) (⟨k, hk⟩ : Fin (2 ^ ℓ))) 0
      = starRingEnd ℂ (qft2FiberAmp (ℓ + m) ℓ (ehInput ℓ m) f j k e) := by
  rw [fiberCtrl_apply_combine (ℓ + m) ℓ t (ehInput ℓ m) tgt i j k hj hk]
  have hconst : (1 / (Real.sqrt (2 ^ (ℓ + m) : ℝ) : ℂ)) * (1 / (Real.sqrt (2 ^ ℓ : ℝ) : ℂ))
      = 1 / (Real.sqrt (2 ^ (ℓ + m) * 2 ^ ℓ : ℝ) : ℂ) := by
    rw [Real.sqrt_mul (by positivity)]; push_cast; rw [one_div_mul_one_div]
  have hLHS : (∑ x ∈ Finset.range (2 ^ (ℓ + m)),
        ∑ y ∈ (Finset.range (2 ^ ℓ)).filter (fun y => tgt x y = i.val),
          ehInput ℓ m x y
            * (FormalRV.SQIRPort.IQFT_matrix (ℓ + m) * FormalRV.Framework.basis_vector (2 ^ (ℓ + m)) x)
                (⟨j, hj⟩ : Fin (2 ^ (ℓ + m))) 0
            * (FormalRV.SQIRPort.IQFT_matrix ℓ * FormalRV.Framework.basis_vector (2 ^ ℓ) y)
                (⟨k, hk⟩ : Fin (2 ^ ℓ)) 0)
      = (1 / (Real.sqrt (2 ^ (ℓ + m) : ℝ) : ℂ)) * (1 / (Real.sqrt (2 ^ ℓ : ℝ) : ℂ))
          * ∑ x ∈ Finset.range (2 ^ (ℓ + m)),
              ∑ y ∈ (Finset.range (2 ^ ℓ)).filter (fun y => f x y = e),
                ehInput ℓ m x y * starRingEnd ℂ (qftKernel (ℓ + m) x j)
                  * starRingEnd ℂ (qftKernel ℓ y k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx' : x < 2 ^ (ℓ + m) := Finset.mem_range.mp hx
    rw [hfib x hx', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hy' : y < 2 ^ ℓ := Finset.mem_range.mp (Finset.mem_of_mem_filter y hy)
    rw [iqft_entry (ℓ + m) x j hx' hj, iqft_entry ℓ y k hy' hk]
    ring
  rw [hLHS]
  unfold qft2FiberAmp
  rw [map_mul, map_div₀, map_one, Complex.conj_ofReal, map_sum]
  rw [← hconst]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul, map_mul, conj_ehInput]

/-! ## §2. Residue ↔ integer-target bridge (plus) and the no-wrap filter identity. -/

/-- **Residue ↔ plus integer-target.**  `ehResidueTargetDirect d r x y = (x + d·y) % r` is congruent mod `r`
    to the plus integer target `ehTargetPlus d x y = x + y·d`. -/
theorem ehResidueTargetDirect_modEq (d r x y : ℕ) :
    ((ehResidueTargetDirect d r x y : ℕ) : ℤ) ≡ ehTargetPlus d x y [ZMOD (r : ℤ)] := by
  have heq : ehTargetPlus d x y = ((x + d * y : ℕ) : ℤ) := by unfold ehTargetPlus; push_cast; ring
  rw [heq]; unfold ehResidueTargetDirect; rw [Int.natCast_mod]
  exact Int.emod_emod_of_dvd _ (dvd_refl _)

/-- **No-wrap plus residue fibre = integer-`e` fibre.**  For `x < 2^(ℓ+m)`, a residue `ρ < r` with
    `↑ρ = e % r`, and `e` in the plus window `[0, 2^(ℓ+m)+2^ℓ·d)`, the residue-class column filter
    `{y : ehResidueTargetDirect = ρ}` equals the plus integer-target filter `{y : ehTargetPlus = e}`. -/
theorem noWrapPlus_residue_filter_eq (ℓ m d r : ℕ) (hnw : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (x : ℕ)
    (hx : x < 2 ^ (ℓ + m)) (e : ℤ) (hlo : 0 ≤ e) (hhi : e < (2 : ℤ) ^ (ℓ + m) + 2 ^ ℓ * (d : ℤ))
    (ρ : ℕ) (hρ : ρ < r) (hρe : (ρ : ℤ) = e % (r : ℤ)) :
    (Finset.range (2 ^ ℓ)).filter (fun y => ehResidueTargetDirect d r x y = ρ)
      = (Finset.range (2 ^ ℓ)).filter (fun y => ehTargetPlus d x y = e) := by
  have hr0 : 0 < r := by have h1 : 1 ≤ 2 ^ (ℓ + m) := Nat.one_le_two_pow; omega
  have hrZ : ((2 : ℤ) ^ (ℓ + m) + 2 ^ ℓ * (d : ℤ)) ≤ (r : ℤ) := by exact_mod_cast hnw
  have hρmod : (ρ : ℤ) ≡ e [ZMOD (r : ℤ)] := by rw [hρe]; exact Int.emod_emod_of_dvd _ (dvd_refl _)
  apply Finset.filter_congr
  intro y hy
  have hy' : y < 2 ^ ℓ := Finset.mem_range.mp hy
  obtain ⟨wlo, whi⟩ := ehTargetPlus_window ℓ m d x y hx hy'
  have hwin : |ehTargetPlus d x y - e| < (r : ℤ) := by rw [abs_lt]; constructor <;> linarith
  constructor
  · intro h
    have hA := ehResidueTargetDirect_modEq d r x y
    rw [h] at hA
    exact int_eq_of_modEq_of_window (r : ℤ) _ e (hA.symm.trans hρmod) hwin
  · intro h
    have hA := ehResidueTargetDirect_modEq d r x y
    rw [h] at hA
    have hcong : (↑(ehResidueTargetDirect d r x y) : ℤ) ≡ (ρ : ℤ) [ZMOD (r : ℤ)] := hA.trans hρmod.symm
    have hres_lt : ehResidueTargetDirect d r x y < r := Nat.mod_lt _ hr0
    have heq : (↑(ehResidueTargetDirect d r x y) : ℤ) % (r : ℤ) = (ρ : ℤ) % (r : ℤ) := hcong
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hres_lt),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hρ)] at heq
    exact_mod_cast heq

/-! ## §3. The exponent residue, group index (plus). -/

/-- The exponent residue `ρ_e := (e mod r)` carried by an integer target `e`. -/
noncomputable def rhoOfPlus (r : ℕ) (e : ℤ) : ℕ := (e % (r : ℤ)).toNat

theorem rhoOfPlus_lt (r : ℕ) (hr : 0 < r) (e : ℤ) : rhoOfPlus r e < r := by
  unfold rhoOfPlus
  have h0 : 0 ≤ e % (r : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hr.ne')
  have h1 : e % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hr)
  omega

theorem rhoOfPlus_cast (r : ℕ) (hr : 0 < r) (e : ℤ) : (rhoOfPlus r e : ℤ) = e % (r : ℤ) := by
  unfold rhoOfPlus; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hr.ne'))]

/-- The group index `g^(e mod r) % N` (a subgroup element) for an integer target `e`. -/
noncomputable def grpIdxPlus (g N bits r : ℕ) (hN : 0 < N) (hbits : N ≤ 2 ^ bits) (e : ℤ) :
    Fin (2 ^ bits) :=
  ⟨g ^ rhoOfPlus r e % N, by have h1 : g ^ rhoOfPlus r e % N < N := Nat.mod_lt _ hN; omega⟩

/-- The residue carried by the group target equals `rhoOfPlus` of the plus integer target. -/
theorem ehResidueTargetDirect_eq_rhoOfPlus (d r x y : ℕ) (hr : 0 < r) :
    ehResidueTargetDirect d r x y = rhoOfPlus r (ehTargetPlus d x y) := by
  have hA := ehResidueTargetDirect_modEq d r x y
  have hB : (rhoOfPlus r (ehTargetPlus d x y) : ℤ) ≡ ehTargetPlus d x y [ZMOD (r : ℤ)] := by
    rw [rhoOfPlus_cast r hr]; exact Int.emod_emod_of_dvd _ (dvd_refl _)
  have hcong : (↑(ehResidueTargetDirect d r x y) : ℤ)
      ≡ (↑(rhoOfPlus r (ehTargetPlus d x y)) : ℤ) [ZMOD (r : ℤ)] := hA.trans hB.symm
  have h1 : ehResidueTargetDirect d r x y < r := Nat.mod_lt _ hr
  have h2 : rhoOfPlus r (ehTargetPlus d x y) < r := rhoOfPlus_lt r hr _
  have heq : (↑(ehResidueTargetDirect d r x y) : ℤ) % (r : ℤ)
      = (↑(rhoOfPlus r (ehTargetPlus d x y)) : ℤ) % (r : ℤ) := hcong
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h1),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h2)] at heq
  exact_mod_cast heq

/-! ## §4. Per-fibre conjugation and off-image vanishing (plus group target). -/

/-- **Per-fibre conjugation (plus group target, no-wrap).**  For `e` in the plus window, the group control
    fibre at `grpIdxPlus … e` equals `conj (qft2FiberAmp … (ehTargetPlus d) … e)`. -/
theorem group_fiberCtrl_eq_conj_of_noWrapPlus
    (ℓ m d g h N bits r : ℕ) (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbits : N ≤ 2 ^ bits)
    (hnw : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (e : ℤ) (hlo : 0 ≤ e)
    (hhi : e < (2 : ℤ) ^ (ℓ + m) + 2 ^ ℓ * (d : ℤ)) (j k : ℕ) (hj : j < 2 ^ (ℓ + m)) (hk : k < 2 ^ ℓ) :
    fiberCtrl (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N) (grpIdxPlus g N bits r hN hbits e)
        (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (ℓ + m))) (⟨k, hk⟩ : Fin (2 ^ ℓ))) 0
      = starRingEnd ℂ (qft2FiberAmp (ℓ + m) ℓ (ehInput ℓ m) (ehTargetPlus d) j k e) := by
  refine fiberCtrl_eq_conj_of_fibre_eq_gen ℓ m bits (ehTargetPlus d) e (ehCfsTarget g h N)
    (grpIdxPlus g N bits r hN hbits e) j k hj hk (fun x hx => ?_)
  have hival : (grpIdxPlus g N bits r hN hbits e).val = g ^ rhoOfPlus r e % N := rfl
  rw [hival,
      show (Finset.range (2 ^ ℓ)).filter (fun y => ehCfsTarget g h N x y = g ^ rhoOfPlus r e % N)
          = (Finset.range (2 ^ ℓ)).filter (fun y => ehResidueTargetDirect d r x y = rhoOfPlus r e) from
        Finset.filter_congr (fun y _ =>
          ehCfsTarget_fibre_iff_residue_direct g h N d r h_pow h_period hr h_min
            (rhoOfPlus r e) (rhoOfPlus_lt r hr e) x y)]
  exact noWrapPlus_residue_filter_eq ℓ m d r hnw x hx e hlo hhi
    (rhoOfPlus r e) (rhoOfPlus_lt r hr e) (rhoOfPlus_cast r hr e)

/-- **Off the reachable window image the plus group fibre vanishes.** -/
theorem group_fiberCtrl_eq_zero_off_imagePlus
    (ℓ m d g h N bits r : ℕ) (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbits : N ≤ 2 ^ bits)
    (j k : ℕ) (hj : j < 2 ^ (ℓ + m)) (hk : k < 2 ^ ℓ) (i : Fin (2 ^ bits))
    (hi : i ∉ (ehEPlus ℓ m d).image (grpIdxPlus g N bits r hN hbits)) :
    fiberCtrl (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N) i
        (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (ℓ + m))) (⟨k, hk⟩ : Fin (2 ^ ℓ))) 0
      = 0 := by
  rw [fiberCtrl_apply_combine (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N) i j k hj hk]
  apply Finset.sum_eq_zero; intro x hx
  apply Finset.sum_eq_zero; intro y hy
  exfalso
  have hxr : x < 2 ^ (ℓ + m) := Finset.mem_range.mp hx
  have hmem := Finset.mem_filter.mp hy
  have hyr : y < 2 ^ ℓ := Finset.mem_range.mp hmem.1
  have htgt : ehCfsTarget g h N x y = i.val := hmem.2
  apply hi
  rw [Finset.mem_image]
  refine ⟨ehTargetPlus d x y, ehTargetPlus_mem_ehEPlus ℓ m d x y hxr hyr, ?_⟩
  apply Fin.ext
  show g ^ rhoOfPlus r (ehTargetPlus d x y) % N = i.val
  rw [← htgt]
  exact ((ehCfsTarget_fibre_iff_residue_direct g h N d r h_pow h_period hr h_min
          (rhoOfPlus r (ehTargetPlus d x y)) (rhoOfPlus_lt r hr _) x y).mpr
          (ehResidueTargetDirect_eq_rhoOfPlus d r x y hr)).symm

/-! ## §5. The group-target Born marginal and the no-wrap reindex headline. -/

/-- The DIRECT-PLUS group control-fibre sum (a genuine two-register-QFT Born marginal of the ACTUAL group
    oracle `ehCfsTarget g h N`). -/
noncomputable def groupFibreSumPlus (ℓ m g h N bits : ℕ) (j k : ℕ) (hj : j < 2 ^ (ℓ + m))
    (hk : k < 2 ^ ℓ) : ℝ :=
  ∑ i : Fin (2 ^ bits), Complex.normSq (fiberCtrl (ℓ + m) ℓ bits (ehInput ℓ m) (ehCfsTarget g h N) i
    (FormalRV.Framework.kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (ℓ + m))) (⟨k, hk⟩ : Fin (2 ^ ℓ))) 0)

/-- **★★★ DIRECT-PLUS GROUP NO-WRAP REINDEX (headline).**  Under the plus no-wrap window, the group-valued
    control-fibre sum of the ACTUAL group oracle `ehCfsTarget g h N` equals the concrete integer-target
    circuit Born probability `ehCircuitMeasProbPlus`.  Plus mirror of
    `groupFibreSum_eq_ehCircuitMeasProb_of_noWrap`; SIMPLER (the summation set IS the window `ehEPlus`, no
    second off-window `sum_subset`). -/
theorem groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap
    (ℓ m d g h N bits r : ℕ) (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbits : N ≤ 2 ^ bits)
    (hnw : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (j k : ℕ) (hj : j < 2 ^ (ℓ + m)) (hk : k < 2 ^ ℓ) :
    groupFibreSumPlus ℓ m g h N bits j k hj hk = ehCircuitMeasProbPlus ℓ m d j k := by
  unfold groupFibreSumPlus ehCircuitMeasProbPlus FormalRV.QFT.TwoRegisterQFT.qft2MeasProb
  rw [← Finset.sum_subset
        (Finset.subset_univ ((ehEPlus ℓ m d).image (grpIdxPlus g N bits r hN hbits)))
        (fun i _ hi => by
          rw [group_fiberCtrl_eq_zero_off_imagePlus ℓ m d g h N bits r h_pow h_period hr h_min hN hbits
            j k hj hk i hi, Complex.normSq_zero])]
  rw [Finset.sum_image (fun a ha b hb hab => ?_)]
  · refine Finset.sum_congr rfl (fun e he => ?_)
    obtain ⟨he0, he1⟩ := Finset.mem_Ico.mp he
    rw [group_fiberCtrl_eq_conj_of_noWrapPlus ℓ m d g h N bits r h_pow h_period hr h_min hN hbits hnw
        e he0 he1 j k hj hk, Complex.normSq_conj]
  · -- grpIdxPlus injective on ehEPlus
    obtain ⟨ha0, ha1⟩ := Finset.mem_Ico.mp ha
    obtain ⟨hb0, hb1⟩ := Finset.mem_Ico.mp hb
    have hval : g ^ rhoOfPlus r a % N = g ^ rhoOfPlus r b % N := congrArg Fin.val hab
    have hρ : rhoOfPlus r a = rhoOfPlus r b :=
      gpow_mod_eq_injective_on_residues_of_minimal g r N h_period hr h_min
        (rhoOfPlus r a) (rhoOfPlus r b) (rhoOfPlus_lt r hr a) (rhoOfPlus_lt r hr b) hval
    have hmod : a ≡ b [ZMOD (r : ℤ)] := by
      have hc : (rhoOfPlus r a : ℤ) = (rhoOfPlus r b : ℤ) := by exact_mod_cast hρ
      rw [rhoOfPlus_cast r hr, rhoOfPlus_cast r hr] at hc; exact hc
    have hrZ : ((2 : ℤ) ^ (ℓ + m) + 2 ^ ℓ * (d : ℤ)) ≤ (r : ℤ) := by exact_mod_cast hnw
    refine int_eq_of_modEq_of_window (r : ℤ) a b hmod ?_
    rw [abs_lt]; constructor <;> linarith

/-! ## §6. The `≥ 1/8` good-outcome floor ON THE GROUP-TARGET BORN OBJECT. -/

/-- **The ALL-PAIR direct-plus GROUP ideal good event** — the `EHGoodPairPlus`-sum of the ACTUAL group-oracle
    Born marginal `groupFibreSumPlus` (the same welded-marginal shape as `ehCircuitPlusGoodPairProbAll`). -/
noncomputable def ehGroupPlusGoodPairProbBornAll (ℓ m d g h N bits : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
    if EHGoodPairPlus ℓ m d j.val k.val then
      groupFibreSumPlus ℓ m g h N bits j.val k.val j.isLt k.isLt else 0

/-- The group ideal all-pair event equals the integer-target circuit all-pair event under no-wrap. -/
theorem ehGroupPlusGoodPairProbBornAll_eq_circuit
    (ℓ m d g h N bits r : ℕ) (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbits : N ≤ 2 ^ bits)
    (hnw : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) :
    ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits = ehCircuitPlusGoodPairProbAll ℓ m d := by
  unfold ehGroupPlusGoodPairProbBornAll ehCircuitPlusGoodPairProbAll
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  split_ifs with hg
  · exact groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap ℓ m d g h N bits r h_pow h_period hr h_min
      hN hbits hnw j.val k.val j.isLt k.isLt
  · rfl

/-- **★★★ DIRECT-PLUS GROUP-TARGET BORN FLOOR (`≥ 1/8`).**  On the ACTUAL group-oracle Born marginal
    `ehGroupPlusGoodPairProbBornAll` (a genuine group-element two-register-QFT measurement probability, NOT an
    integer model, NOT an expression, NOT a free real, NO chosen-`k`): the all-pair good-outcome sum is
    `≥ 1/8`, under the plus no-wrap window + order hypotheses.  Composes the no-wrap reindex with the proven
    all-pair circuit floor `ehCircuitPlusGoodPairProbAll_ge_eighth`. -/
theorem ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap
    (ℓ m d g h N bits r : ℕ) (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbits : N ≤ 2 ^ bits)
    (hnw : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) ≤ ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits := by
  rw [ehGroupPlusGoodPairProbBornAll_eq_circuit ℓ m d g h N bits r h_pow h_period hr h_min hN hbits hnw]
  exact ehCircuitPlusGoodPairProbAll_ge_eighth ℓ m d hℓ hm hd0 hdlt

/-! ## §7. The conditional welded success theorem on the DIRECT-PLUS GROUP ideal event. -/

/-- **★★★ WELDED EH CONDITIONAL SUCCESS on the DIRECT-PLUS GROUP ideal Born (`_directPlusGroupLegB`).**  The
    ideal good event is the CONCRETE all-pair GROUP-target Born `ehGroupPlusGoodPairProbBornAll` (the ACTUAL
    group oracle `ehCfsTarget = g^{x+d·y} mod N`), whose `≥ 1/8` floor is the just-proven no-wrap reindex
    (`ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap`).  NO plus/minus convention bridge, NO sibling minus
    `groupFibreSum`, NO free ideal real, NO chosen-`k`.  Remaining premises, all NAMED: plus no-wrap/order
    hypotheses (`h_pow`, `h_period`, `hr`, `h_min`, `hN`, `hbits`, `hnw`), window-fit (`hℓ`, `hm`, `hd0`,
    `hdlt`), Leg-A masking deficit (`hDeficit`, `hA2`), and the EMPIRICAL degradation `hdeg` (Assumption 2)
    from THIS concrete group ideal event to the actual `ehWeldedGoodPairProbPlus`.  ⚠ Still CONDITIONAL on
    `hdeg` (empirical) + full syntactic state-overlap; NO free ideal real remains. -/
theorem ehWeldedEHConditionalSuccess_directPlusGroupLegB
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ) (numP w numWin M accBits t : ℕ) (W : ℕ)
    (ℓ m d g h N bits r : ℕ) (pDeviant Sprop deficit εS : ℝ)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbits : N ≤ 2 ^ bits)
    (hnw : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m)
    (hDeficit : deficit ≤ εS) (hA2 : WeldedMaskingA2 pDeviant Sprop deficit)
    (hdeg : (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W)
    (_hSprop : 0 ≤ Sprop) (_hεS : 0 ≤ εS) (hsum_le : Sprop + εS ≤ 1) :
    (1 - (Sprop + εS)) * (1 / 8 : ℝ)
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W := by
  have hpD : pDeviant ≤ Sprop + εS := le_trans hA2 (by linarith [hDeficit])
  have hfloor : (1 / 8 : ℝ) ≤ ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits :=
    ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap ℓ m d g h N bits r h_pow h_period hr h_min hN hbits
      hnw hℓ hm hd0 hdlt
  have h1 : (1 - (Sprop + εS)) * (1 / 8 : ℝ)
      ≤ (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits :=
    mul_le_mul (by linarith [hpD]) hfloor (by norm_num) (by linarith [hpD, hsum_le])
  exact le_trans h1 hdeg

#verify_clean ehTargetPlus_window
#verify_clean fiberCtrl_eq_conj_of_fibre_eq_gen
#verify_clean ehResidueTargetDirect_modEq
#verify_clean noWrapPlus_residue_filter_eq
#verify_clean group_fiberCtrl_eq_conj_of_noWrapPlus
#verify_clean group_fiberCtrl_eq_zero_off_imagePlus
#verify_clean groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap
#verify_clean ehGroupPlusGoodPairProbBornAll_eq_circuit
#verify_clean ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap
#verify_clean ehWeldedEHConditionalSuccess_directPlusGroupLegB

end FormalRV.CFS.EHDirectPlusNoWrapReindex

#verify_clean FormalRV.CFS.EHDirectPlusNoWrapReindex.ehTargetPlus_mem_ehEPlus
#verify_clean FormalRV.CFS.EHDirectPlusNoWrapReindex.rhoOfPlus_lt
#verify_clean FormalRV.CFS.EHDirectPlusNoWrapReindex.rhoOfPlus_cast
#verify_clean FormalRV.CFS.EHDirectPlusNoWrapReindex.ehResidueTargetDirect_eq_rhoOfPlus
