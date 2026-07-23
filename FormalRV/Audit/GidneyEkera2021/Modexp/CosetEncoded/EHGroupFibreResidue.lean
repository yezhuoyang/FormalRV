/-
  FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue — thin EH specialization of the generic group-residue
  arithmetic in `FormalRV.CFS.GroupResidue` (Workstream A, layer 1–2).

  The generic content (group target = pure `g`-power; `g^·` mod `N` is `r`-periodic; residue↔element
  injection under minimality) lives in `Shor/CFS/GroupResidue.lean` and does NOT import
  `EkeraHastadFaithfulOracleWeld`.  Here we only specialize to `EHWeldSetting S`:

    • `ehModexpGroupTarget_eq_gpow` — `ehModexpGroupTarget S.g S.y_inv S.N x y = S.g^(x + d·y·(r-1)) % N`.
    • `ehModexpGroupTarget_residue_class` — the group target depends ONLY on the exponent
      `(x + d·y·(r-1)) % r` (≡ `x − d·y (mod r)`); equal residues ⇒ equal group elements.

  These residue-class lemmas feed the PAPER-FAITHFUL no-wrap route (EH 1702.00249 l.399, 466 assume
  `r ≥ 2^(ℓ+m) + 2^ℓ·d` to prevent reduction mod `r`; GE2021 picks `ℓ = m − 20`, `GE2021Params`, exactly
  so this holds).  Under `EHNoWrap` the residue class collapses to a single integer-`e` fibre
  (`EHNoWrapInterval.noWrap_ehTarget_inj`), so the group fibre sum equals the EH circuit probability — the
  honest closure path.  `GroupDominatesEhProb_of_noWrap` (the finite reindex) is now PROVED
  (`FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex`).  STILL OPEN: the GE2021 OPTIMIZED resource weld
  (nested exponent-window/coset/runway).
-/
import FormalRV.Shor.CFS.GroupResidue
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting ehModexpGroupTarget)
open FormalRV.CFS.GroupResidue (groupTarget_eq_gpow gpow_mod_eq_of_exp_mod gpow_mod_eq_iff_residue)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl qftCtrlAmp)

/-- **EH group target is a pure power of `g`.**  Specializes `groupTarget_eq_gpow` to `EHWeldSetting`. -/
theorem ehModexpGroupTarget_eq_gpow (S : EHWeldSetting) (x y : ℕ) :
    ehModexpGroupTarget S.g S.y_inv S.N x y = S.g ^ (x + S.d * y * (S.r - 1)) % S.N := by
  unfold ehModexpGroupTarget
  exact groupTarget_eq_gpow S.g S.y_inv S.N S.d S.r x y S.h_y_inv S.h_r_period S.h_r_pos

/-- **Layer 2.3 — the EH group target depends only on the exponent residue `(x + d·y·(r-1)) % r`.**
    (This residue `≡ x − d·y (mod r)`, the paper's exponent.)  Equal exponent residues ⇒ equal group
    elements; the bridge consumed by the layer-3 `fiberCtrl` residue reindex. -/
theorem ehModexpGroupTarget_residue_class (S : EHWeldSetting) (x₁ y₁ x₂ y₂ : ℕ)
    (h : (x₁ + S.d * y₁ * (S.r - 1)) % S.r = (x₂ + S.d * y₂ * (S.r - 1)) % S.r) :
    ehModexpGroupTarget S.g S.y_inv S.N x₁ y₁ = ehModexpGroupTarget S.g S.y_inv S.N x₂ y₂ := by
  rw [ehModexpGroupTarget_eq_gpow S x₁ y₁, ehModexpGroupTarget_eq_gpow S x₂ y₂]
  exact gpow_mod_eq_of_exp_mod S.g S.r S.N S.h_r_period _ _ h

/-- The exponent residue carried by the EH group target: `(x + d·y·(r-1)) % r` (≡ `x − d·y mod r`). -/
def ehResidueTarget (S : EHWeldSetting) (x y : ℕ) : ℕ := (x + S.d * y * (S.r - 1)) % S.r

/-- **Task 1 — group fibre ↔ residue class (EH).**  For `ρ < r`, the group target hits the subgroup
    element `g^ρ % N` exactly on the residue class `ehResidueTarget = ρ`.  Specializes the generic
    `gpow_mod_eq_iff_residue` (needs the true-order minimality `S.h_r_minimal`). -/
theorem ehModexpGroupTarget_eq_gpow_iff_residue (S : EHWeldSetting) (ρ : ℕ) (hρ : ρ < S.r) (x y : ℕ) :
    ehModexpGroupTarget S.g S.y_inv S.N x y = S.g ^ ρ % S.N ↔ ehResidueTarget S x y = ρ := by
  rw [ehModexpGroupTarget_eq_gpow S x y]
  unfold ehResidueTarget
  exact gpow_mod_eq_iff_residue S.g S.r S.N S.h_r_period S.h_r_pos S.h_r_minimal
    (x + S.d * y * (S.r - 1)) ρ hρ

/-- **Task 2 — the group `fiberCtrl` at a subgroup target IS the residue-class fibre amplitude.**
    For `ρ < r` and a target index `i` with `i.val = g^ρ % N`, the control fibre amplitude of the EH
    group oracle equals the sum over the residue-class fibre `{(x,y) : ehResidueTarget = ρ}` (same
    summand `c x y • qftCtrlAmp`).  The group-element filter collapses to the residue filter via
    `ehModexpGroupTarget_eq_gpow_iff_residue`.  Reusable; does NOT compute the probability. -/
theorem fiberCtrl_eh_at_gpow_eq_residue (S : EHWeldSetting) (c : ℕ → ℕ → ℂ)
    (ρ : ℕ) (hρ : ρ < S.r) (i : Fin (2 ^ S.bits)) (hi : i.val = S.g ^ ρ % S.N) :
    fiberCtrl (S.ℓ + S.m) S.ℓ S.bits c (ehModexpGroupTarget S.g S.y_inv S.N) i
      = ∑ x ∈ Finset.range (2 ^ (S.ℓ + S.m)),
          ∑ y ∈ (Finset.range (2 ^ S.ℓ)).filter (fun y => ehResidueTarget S x y = ρ),
            c x y • qftCtrlAmp (S.ℓ + S.m) S.ℓ x y := by
  unfold fiberCtrl
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr ?_ (fun y _ => rfl)
  apply Finset.filter_congr
  intro y _
  rw [hi]
  exact ehModexpGroupTarget_eq_gpow_iff_residue S ρ hρ x y

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue.ehModexpGroupTarget_eq_gpow
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue.ehModexpGroupTarget_residue_class
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue.ehModexpGroupTarget_eq_gpow_iff_residue
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue.fiberCtrl_eh_at_gpow_eq_residue

end FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue
