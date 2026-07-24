/-
  FormalRV.Shor.CFS.EHCfsTarget — the TWO-REGISTER Ekerå–Håstad target for the MASKED CFS oracle:
  `ehCfsTarget g h N x y := (g^x * h^y) % N`.

  Two reductions to a single power of `g`, under the two conventions in the literature:

    • **DIRECT (Gidney 2025 arXiv:2505.15917 main.tex l.831–835): `h = g^(N-1) mod N`, computes
      `g^x h^y`.**  `ehCfsTarget_eq_gpow_direct`: with `h ≡ g^d [MOD N]` (Gidney's `d = N-1`),
      `ehCfsTarget g h N x y = g^(x + d·y) % N` — the combined exponent `E = x + d·y`.  This is the
      convention the welded circuit uses (the physical oracle applies `g^x` then `h^y`), and it is
      literally Gidney-faithful for `d = N-1`.
    • **INVERSE-BASE (Ekerå–Håstad 1702.00249 §quantum-part, the `[a-bd]g` form): `y_inv = g^{-d}`.**
      `ehCfsTarget_eq_gpow` (via `GroupResidue.groupTarget_eq_gpow`): with `g^d · y_inv ≡ 1 [MOD N]`,
      `ehCfsTarget g y_inv N x y = g^(x + d·y·(r-1)) % N` (`≡ x − d·y mod r`).  This is the EH
      inverse-base variant; NOT the same sign as Gidney's `h` unless one substitutes `y_inv` for `h`.

  This is the VALUE the two-register masked/truncated modexp oracle must approximate.  It is the
  two-exponent analogue of the single-register `modexpProd g N m e = g^e % N` used by the CFS
  `selectTruncModexpOf`, so the masked oracle and the EH probability machinery (`EkeraLemma7`,
  `GroupResidue`) speak a common target.

  Contents:
    • `ehCfsTarget`               — the target value function `(g^x·h^y) % N`.
    • `ehCfsTarget_lt`            — it is a residue `< N`.
    • `ehCfsTarget_eq_gpow_direct`— Gidney direct convention `h ≡ g^d`: `g^(x + d·y) % N`.
    • `ehCfsTarget_eq_gpow`       — EH inverse-base convention `y_inv = g^{-d}`: `g^(x + d·y·(r-1)) % N`.
    • `ehCfsTarget_residue_class` — the target depends only on the combined exponent residue mod `r`.

  Pure reuse of `FormalRV.CFS.GroupResidue`.  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.ArithPrelude
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.CFS.GroupResidue

namespace FormalRV.CFS.EHCfsTarget

open FormalRV.CFS.GroupResidue

/-- **Two-register Ekerå–Håstad target (Gidney 2025 l.835 / 1702.00249 §quantum-part).**  The value
    `g^x · h^y mod N` computed under superposition (then masked/discarded) by the EH period-finding
    oracle.  In the intended instantiation `x` ranges over `[0, 2^(ℓ+m))` and `y` over `[0, 2^ℓ)`. -/
def ehCfsTarget (g h N x y : ℕ) : ℕ := (g ^ x * h ^ y) % N

@[simp] theorem ehCfsTarget_def (g h N x y : ℕ) :
    ehCfsTarget g h N x y = (g ^ x * h ^ y) % N := rfl

/-- The EH target is a residue modulo `N`. -/
theorem ehCfsTarget_lt (g h N x y : ℕ) (hN : 0 < N) : ehCfsTarget g h N x y < N :=
  Nat.mod_lt _ hN

/-- **★ DIRECT (Gidney 2025) reduction ★.**  Gidney sets `h = g^(N-1) mod N` and computes `g^x h^y`
    (main.tex l.831–835).  With `h ≡ g^d [MOD N]` (Gidney's `d = N-1`), the EH target collapses to a
    single power of `g` at the COMBINED exponent `E = x + d·y`:
    `ehCfsTarget g h N x y = g^(x + d·y) % N`.  Elementary (`h^y ≡ (g^d)^y = g^{d·y}`); no period or
    inverse needed.  This is the convention the welded circuit reads out (`g^E mod N = ehCfsTarget`). -/
theorem ehCfsTarget_eq_gpow_direct (g h N d x y : ℕ) (h_pow : h ≡ g ^ d [MOD N]) :
    ehCfsTarget g h N x y = g ^ (x + d * y) % N := by
  unfold ehCfsTarget
  have key : g ^ x * h ^ y ≡ g ^ (x + d * y) [MOD N] := by
    calc g ^ x * h ^ y
        ≡ g ^ x * (g ^ d) ^ y [MOD N] := Nat.ModEq.mul_left _ (h_pow.pow y)
      _ = g ^ (x + d * y) := by rw [← pow_mul, ← pow_add]
  exact key

/-- **Reduction to a pure power of `g` — EH INVERSE-BASE variant (1702.00249 `[-b]` form).**  With
    `h = y_inv` an inverse of `g^d` (`g^d · y_inv ≡ 1 [MOD N]`) and `g` of period `r` (`g^r ≡ 1
    [MOD N]`, `0 < r`), the EH target collapses to `ehCfsTarget g y_inv N x y = g^(x + d·y·(r-1)) % N`
    (`≡ x − d·y mod r`).  Direct reuse of `GroupResidue.groupTarget_eq_gpow`.  ⚠ This is the EH
    inverse-base sign, NOT Gidney's `g^x h^y` unless `y_inv` is substituted for `h`; use
    `ehCfsTarget_eq_gpow_direct` for the Gidney `h = g^(N-1)` convention. -/
theorem ehCfsTarget_eq_gpow (g y_inv N d r x y : ℕ)
    (h_inv : g ^ d * y_inv ≡ 1 [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r) :
    ehCfsTarget g y_inv N x y = g ^ (x + d * y * (r - 1)) % N :=
  groupTarget_eq_gpow g y_inv N d r x y h_inv h_period hr

/-- **Residue-class collapse (fibre structure).**  The EH target depends only on the combined
    exponent `E = x + d·y·(r-1)` modulo the period `r`: equal combined-exponent residues give the
    same group element.  This is the arithmetic backbone of the good-pair fibre analysis. -/
theorem ehCfsTarget_residue_class (g y_inv N d r x₁ y₁ x₂ y₂ : ℕ)
    (h_inv : g ^ d * y_inv ≡ 1 [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h : (x₁ + d * y₁ * (r - 1)) % r = (x₂ + d * y₂ * (r - 1)) % r) :
    ehCfsTarget g y_inv N x₁ y₁ = ehCfsTarget g y_inv N x₂ y₂ := by
  rw [ehCfsTarget_eq_gpow g y_inv N d r x₁ y₁ h_inv h_period hr,
      ehCfsTarget_eq_gpow g y_inv N d r x₂ y₂ h_inv h_period hr]
  exact gpow_mod_eq_of_exp_mod g r N h_period _ _ h

#verify_clean ehCfsTarget_lt
#verify_clean ehCfsTarget_eq_gpow_direct
#verify_clean ehCfsTarget_eq_gpow
#verify_clean ehCfsTarget_residue_class

end FormalRV.CFS.EHCfsTarget
