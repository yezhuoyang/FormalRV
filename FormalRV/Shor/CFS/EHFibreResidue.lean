/-
  FormalRV.Shor.CFS.EHFibreResidue — the UNCONDITIONAL fibre-residue bridge for the two-register EH
  target: the measurement fibre `{(x,y) : ehCfsTarget g y_inv N x y = g^ρ % N}` IS the combined-exponent
  residue class `{(x,y) : (x + d·y·(r-1)) ≡ ρ [mod r]}`.

  This is the arithmetic glue between the masked oracle's OUTPUT fibres (what a computational-basis
  measurement of `g^x·h^y mod N` collapses the input registers to) and the Ekerå–Håstad good-pair
  probability machinery (`EkeraLemma7`), which reasons about residue classes of the combined exponent
  mod the order `r`.  Pure reuse of `GroupResidue.gpow_mod_eq_iff_residue` (the residue↔group-element
  bijection under order-minimality) composed with `EHCfsTarget.ehCfsTarget_eq_gpow`.

  Contents:
    • `ehResidueTarget d r x y` — the combined-exponent residue `(x + d·y·(r-1)) % r`
      (`≡ x − d·y mod r`, the paper's `[a − bd]g`).
    • `ehCfsTarget_fibre_iff_residue` — the output-fibre ↔ residue-class identity (UNCONDITIONAL given
      the order `r` with minimality).
    • `ehCfsTarget_fibre_eq_filter` — the fibre as a `Finset` filter over a pair range, ready for the
      good-pair counting of `EkeraLemma7`.

  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHCfsTarget

namespace FormalRV.CFS.EHFibreResidue

open FormalRV.CFS.EHCfsTarget FormalRV.CFS.GroupResidue

/-- **The EH combined-exponent residue.**  `ehCfsTarget g y_inv N x y = g^(x+d·y·(r-1)) % N` lands in
    the group fibre of residue `ρ` exactly when this residue is `ρ`.  Mod `r` it equals `x − d·y`
    (since `d·y·r ≡ 0`), the paper's `[a − bd]g` combined exponent. -/
def ehResidueTarget (d r x y : ℕ) : ℕ := (x + d * y * (r - 1)) % r

/-- **★ OUTPUT-FIBRE ↔ RESIDUE-CLASS (unconditional) ★.**  With `h = y_inv` an inverse of `g^d` and
    `g` of TRUE order `r` (period `+` minimality), the computational-basis output fibre of the EH target
    at the group element `g^ρ % N` (`ρ < r`) is EXACTLY the combined-exponent residue class:
    `ehCfsTarget g y_inv N x y = g^ρ % N  ↔  ehResidueTarget d r x y = ρ`.  Reuses
    `ehCfsTarget_eq_gpow` (product → single power) then `gpow_mod_eq_iff_residue` (residue bijection). -/
theorem ehCfsTarget_fibre_iff_residue (g y_inv N d r : ℕ)
    (h_inv : g ^ d * y_inv ≡ 1 [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N]))
    (ρ : ℕ) (hρ : ρ < r) (x y : ℕ) :
    ehCfsTarget g y_inv N x y = g ^ ρ % N ↔ ehResidueTarget d r x y = ρ := by
  rw [ehCfsTarget_eq_gpow g y_inv N d r x y h_inv h_period hr]
  exact gpow_mod_eq_iff_residue g r N h_period hr h_min (x + d * y * (r - 1)) ρ hρ

/-- The DIRECT (Gidney) combined-exponent residue `(x + d·y) % r` (`d = N-1`, `h = g^(N-1)`). -/
def ehResidueTargetDirect (d r x y : ℕ) : ℕ := (x + d * y) % r

/-- **★ OUTPUT-FIBRE ↔ RESIDUE-CLASS, DIRECT (Gidney) convention (unconditional) ★.**  With
    `h ≡ g^d [MOD N]` (Gidney's `h = g^(N-1)`, `d = N-1`) and `g` of TRUE order `r`, the output fibre
    of the EH target at `g^ρ % N` (`ρ < r`) is exactly the combined-exponent residue class
    `(x + d·y) % r = ρ`.  Reuses `ehCfsTarget_eq_gpow_direct` (Gidney reduction) then
    `gpow_mod_eq_iff_residue`.  This is the fibre the two-register QFT good-pair analysis measures. -/
theorem ehCfsTarget_fibre_iff_residue_direct (g h N d r : ℕ)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N]))
    (ρ : ℕ) (hρ : ρ < r) (x y : ℕ) :
    ehCfsTarget g h N x y = g ^ ρ % N ↔ ehResidueTargetDirect d r x y = ρ := by
  rw [ehCfsTarget_eq_gpow_direct g h N d x y h_pow]
  exact gpow_mod_eq_iff_residue g r N h_period hr h_min (x + d * y) ρ hρ

/-- **The output fibre as a `Finset` filter.**  Over any pair range `X ×ˢ Y`, the subset whose EH
    target equals `g^ρ % N` is exactly the residue-class filter — the counting object the good-pair
    analysis (`EkeraLemma7.ehBe` / `ehTtot`) sums over. -/
theorem ehCfsTarget_fibre_eq_filter (g y_inv N d r : ℕ)
    (h_inv : g ^ d * y_inv ≡ 1 [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N]))
    (ρ : ℕ) (hρ : ρ < r) (X Y : Finset ℕ) :
    (X ×ˢ Y).filter (fun p => ehCfsTarget g y_inv N p.1 p.2 = g ^ ρ % N)
      = (X ×ˢ Y).filter (fun p => ehResidueTarget d r p.1 p.2 = ρ) := by
  apply Finset.filter_congr
  intro p _
  simp only [ehCfsTarget_fibre_iff_residue g y_inv N d r h_inv h_period hr h_min ρ hρ p.1 p.2]

#verify_clean ehCfsTarget_fibre_iff_residue
#verify_clean ehCfsTarget_fibre_iff_residue_direct
#verify_clean ehCfsTarget_fibre_eq_filter

end FormalRV.CFS.EHFibreResidue
