/-
  FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue — thin EH specialization of the generic group-residue
  arithmetic in `FormalRV.CFS.GroupResidue` (Workstream A, layer 1–2).

  The generic content (group target = pure `g`-power; `g^·` mod `N` is `r`-periodic; residue↔element
  injection under minimality) lives in `Shor/CFS/GroupResidue.lean` and does NOT import
  `EkeraHastadFaithfulOracleWeld`.  Here we only specialize to `EHWeldSetting S`:

    • `ehModexpGroupTarget_eq_gpow` — `ehModexpGroupTarget S.g S.y_inv S.N x y = S.g^(x + d·y·(r-1)) % N`.
    • `ehModexpGroupTarget_residue_class` — the group target depends ONLY on the exponent
      `(x + d·y·(r-1)) % r` (≡ `x − d·y (mod r)`); equal residues ⇒ equal group elements.

  Direct modulo-`r` route — NOT the RSA-incompatible no-wrap/`ehProb` shortcut.  STILL OPEN:
  `GoodGroupFibreSumBound` (layer 3: reindex `fiberCtrl` by the residue class and connect to
  `ekera_lemma7_unconditional`, handling the mod-`r` fibre merge) and the GE2021 optimized resource weld.
-/
import FormalRV.Shor.CFS.GroupResidue
import FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting ehModexpGroupTarget)
open FormalRV.CFS.GroupResidue (groupTarget_eq_gpow gpow_mod_eq_of_exp_mod)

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

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue.ehModexpGroupTarget_eq_gpow
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue.ehModexpGroupTarget_residue_class

end FormalRV.Audit.GidneyEkera2021.EHGroupFibreResidue
