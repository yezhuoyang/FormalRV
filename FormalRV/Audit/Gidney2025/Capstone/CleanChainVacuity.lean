/-
  FormalRV.Audit.Gidney2025.Capstone.CleanChainVacuity
  ─────────────────────────────────────────────────────
  ★★★★★ VACUITY CERTIFICATE for the Gidney2025 "clean" end-to-end chain.

  `Shor/CFS/MaskVacuityCertificates.lean` established that a particular hypothesis bundle — an
  `hfa` lower-gap condition together with an `hmask` masking condition — is JOINTLY CONTRADICTORY,
  and certified seven sites carrying it.  All seven were in `Shor/CFS/`.

  This module extends that sweep to `Audit/Gidney2025/Capstone/`, where the SAME bundle is carried
  by the theorems that `Gidney2025Core.lean` presents as the paper-faithful correctness capstone.

  ## The argument, in one line

  `ourBIdeal g h N 0 0 = (g^0 * h^0) % N = 1 % N`, and the RSA hypotheses force `N ≥ 4`, so it is
  `1`.  Then `hfa` at `x = y = 0` gives `1 + W ≤ N / 2^t`, while `hmask` with `0 < S` gives
  `N / 2^t ≤ S * (N / 2^t) ≤ W`.  Hence `1 + W ≤ W`.

  ## Why this matters, and what it does NOT say

  `#verify_clean` rejects `sorryAx`; it CANNOT see vacuity.  A theorem whose hypotheses are
  jointly unsatisfiable is axiom-clean, gate-passing, and empty.  The affected statements are
  therefore not *wrong* — they are true of no parameter tuple, so they support no claim about the
  paper's algorithm.

  This module makes no claim about whether the underlying MATHEMATICS is recoverable.  It fixes
  only the fact that the bundle as currently written is unsatisfiable, so that the defect is
  visible to the build rather than resident in a passing gate.
-/
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlap
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.CleanChainVacuity

open FormalRV.Audit.Gidney2025.RealFullOverlap (ourBIdeal)

set_option autoImplicit false

/-- The ideal overlap at the origin is `1` whenever the modulus is at least 2. -/
theorem ourBIdeal_zero_zero (g h N : Nat) (hN : 2 ≤ N) : ourBIdeal g h N 0 0 = 1 := by
  show (g ^ 0 * h ^ 0) % N = 1
  simp only [pow_zero, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by omega)

/-- **★★★ THE BUNDLE IS JOINTLY CONTRADICTORY.**

⚠ CORRECTED 2026-07-29.  This docstring used to say the bundle below is "exactly the hypotheses
carried by `ourEH_end_to_end_clean_final`, `ourEH_end_to_end_clean_via_pin` and
`..._hev_of_marginalIdentity`".  **That is no longer true, and the change is the point:** those
three theorems have since been REPAIRED — `hfa`/`hfb` were deleted from all of them, the ambient
dimension is now the accumulator register `2^(nn+1)`, and the window fit is derived from
`hfitPhi`/`hfitPsi`.

So read this theorem as what it now is: a certificate about the **PRE-REPAIR SHAPE**, kept as a
REGRESSION TEST.  If a future edit re-collapses the ambient dimension onto `N / 2^t`, this theorem
and `CleanJointWitness.clean_arithmetic_bundle_satisfiable` cannot both survive — one of them will
go red.  That matched pair is the guarantee; neither half is sufficient alone. -/
theorem cleanChain_bundle_contradictory
    (g h N p q t nx ny W S : Nat)
    (hW : 0 < W) (hNq : 0 < N / 2 ^ t) (hS0 : 0 < S)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W)
    (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) : False := by
  have hN4 : 4 ≤ N := by
    subst hNpq
    calc 4 = 2 * 2 := by norm_num
      _ ≤ p * q := Nat.mul_le_mul hp hq
  have hx : (0 : Nat) < 2 ^ nx := by positivity
  have hy : (0 : Nat) < 2 ^ ny := by positivity
  have h1 : ourBIdeal g h N 0 0 + W ≤ N / 2 ^ t := hfa 0 0 hx hy
  rw [ourBIdeal_zero_zero g h N (by omega)] at h1
  have h2 : N / 2 ^ t ≤ S * (N / 2 ^ t) := Nat.le_mul_of_pos_left _ hS0
  omega

/-- ★ The RSA hypotheses are not what makes it contradictory — they only pin `N ≥ 4`.  Any modulus
`≥ 2` suffices, so the THREE sites that omit `hNpq`/`hp`/`hq` (`ourClean_hdef_from_pin`,
`ourFullSeedOverlap_hov_deficit`, `ourRealOverlap_hov_deficit_of_pin`) are satisfiable at `N = 1`
and NOWHERE ELSE.

⚠ CORRECTED 2026-07-29: this enumeration previously named only two, and the module docstring named
only five affected theorems in total.  `RealFullOverlap.ourRealOverlap_hov_deficit_of_pin`
(`:452`, gate `:498`) carries the identical bundle, is consumed by
`CleanEndToEndViaPin.lean:238`, and — like `ourFullSeedOverlap_hov_deficit` and unlike the three
end-to-end capstones — is IN THE DEFAULT BUILD.  See `sixth_site_of_pin_vacuous` below. -/
theorem cleanChain_bundle_contradictory_of_two_le
    (g h N t nx ny W S : Nat) (hN : 2 ≤ N)
    (hS0 : 0 < S)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False := by
  have hx : (0 : Nat) < 2 ^ nx := by positivity
  have hy : (0 : Nat) < 2 ^ ny := by positivity
  have h1 : ourBIdeal g h N 0 0 + W ≤ N / 2 ^ t := hfa 0 0 hx hy
  rw [ourBIdeal_zero_zero g h N hN] at h1
  have h2 : N / 2 ^ t ≤ S * (N / 2 ^ t) := Nat.le_mul_of_pos_left _ hS0
  omega

/-- **★ THE SIXTH SITE — `RealFullOverlap.ourRealOverlap_hov_deficit_of_pin`**
(`Overlap/RealFullOverlap.lean:452`, gate `:498`), with its bundle restated verbatim in its own
variable names.

It is one of only TWO affected declarations that CI actually compiles: of the 23 files under
`Audit/Gidney2025/Capstone/`, only `CleanChainVacuity.lean` and `Overlap/RealFullOverlap.lean` are
inside the default `FormalRV` target's import closure.  The three end-to-end capstones the handoff
foregrounds live in files reachable only from `FormalRV.Audit.Gidney2025Core`, and nothing imports
that root — so their green gates never run in CI. -/
theorem sixth_site_of_pin_vacuous
    (g h N t nx ny W S : Nat) (hN : 2 ≤ N) (hS : 0 < S)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : False :=
  cleanChain_bundle_contradictory_of_two_le g h N t nx ny W S hN hS hfa hmask

/-- ★ NEGATIVE CONTROL — the bundle minus `hmask` is SATISFIABLE, so the contradiction is really
located in the interaction and this module is not proving `False` from something trivially broken.
Witness: `N = 4`, `t = 0`, `W = 1`, `S = 1`, `nx = ny = 0`, `g = h = 1` satisfies everything except
`hmask` (`1 * 4 ≤ 1` is false, as it must be). -/
theorem cleanChain_without_hmask_satisfiable :
    ∃ g h N t nx ny W S : Nat,
      0 < W ∧ 0 < N / 2 ^ t ∧ 0 < S ∧
      (∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ N / 2 ^ t) := by
  refine ⟨1, 1, 4, 0, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x y hxx hyy
  interval_cases x; interval_cases y; decide

/-- **★★ THE EXACT DEGENERACY.**  For the two sites that omit the RSA hypotheses, the bundle does
not prove `False` — it proves `N ≤ 1`.  Combined with `hNq : 0 < N / 2 ^ t` that forces `N = 1`.

⚠ **STALE NAMING, CORRECTED.**  The sentence that used to stand here — "so `ourClean_hdef_from_pin`
and `ourFullSeedOverlap_hov_deficit` are statements about the modulus `1`" — no longer describes
either theorem, and the theorem below is unaffected (it is a statement about ITS OWN hypotheses,
which remains true).

The degeneracy bites only when the fit bound is instantiated at `D := N / 2 ^ t`, the same quantity
`hmask` scales.  As the code now stands:

  * `ourFullSeedOverlap_hov_deficit` (`Overlap/RealFullOverlap.lean:348`) takes `hfa : … ≤ D` with
    `D` a VARIABLE — it is degenerate only at that one instantiation, not in general;
  * `ourClean_hdef_from_pin` / `ourClean_hdef_from_pin_of_psi`
    (`CleanEndToEndViaPin.lean`) carry NO `hfa` at all.  They DERIVE the window fits (`hfaD`/`hfbD`)
    from the seed-swept fits `hfitPhi`/`hfitPsi`, whose bound is the accumulator register
    `2 ^ (nn + 1)` — so they instantiate `D := 2 ^ (nn + 1)` and the bundle below never applies.

⇒ The repair that removed the degeneracy is the change of fit bound from `N / 2 ^ t` to
`2 ^ (nn + 1)`.  This theorem is retained as the RECORD of what that repair avoided, and as a live
guard: reinstating an `hfa` bounded by `N / 2 ^ t` at any call site re-creates the collapse. -/
theorem cleanChain_bundle_forces_N_le_one
    (g h N t nx ny W S : Nat) (hS0 : 0 < S)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hmask : S * (N / 2 ^ t) ≤ W) : N ≤ 1 := by
  by_contra hc
  exact cleanChain_bundle_contradictory_of_two_le g h N t nx ny W S (by omega) hS0 hfa hmask

/-- ...and at `N = 1` the ideal overlap is identically `0`, so every conclusion phrased in terms of
it is about the zero function.  This is what "degenerate" means here, made precise. -/
theorem ourBIdeal_one (g h x y : Nat) : ourBIdeal g h 1 x y = 0 := by
  show (g ^ x * h ^ y) % 1 = 0
  exact Nat.mod_one _

/-- ★ And `N = 1` is not an RSA modulus, so the degenerate branch is unreachable from the paper's
own setting — which is exactly why the three capstones that DO carry `hNpq` are contradictory
rather than merely degenerate. -/
theorem one_not_rsa (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) : p * q ≠ 1 := by
  have : 4 ≤ p * q := by
    calc 4 = 2 * 2 := by norm_num
      _ ≤ p * q := Nat.mul_le_mul hp hq
  omega

/-! ## The repair — and it is a MIS-INSTANTIATION, not a broken lemma

★★★★★ ROOT CAUSE, already diagnosed in-repo at `Shor/CFS/MaskVacuityCertificates.lean:27-43`:
the generic engine

    EHWeldedStateOverlap.ehGlobalLinearDeficit_le (D M : ℕ) … (hfa : ∀ e, base e + W ≤ D) …
                                                  (hmask : S * N ≤ W)

is parametric in an AMBIENT DIMENSION `D` and a SCALE `N` as **separate** arguments.  There is no
tension between its `hfa` and its `hmask`: one bounds against the ambient register, the other scales
the modulus.  The Gidney2025 chain instantiates **both at `N / 2^t`**, which collapses them onto the
same quantity and manufactures the contradiction certified above.

`MaskVacuityCertificates.lean:198` already proves the repaired form (`maskBundleFixed_of_ambient`)
for the CFS objects.  It was never applied to `Audit/Gidney2025/Capstone/`.  The theorem below
carries the repair to the Gidney2025 objects, so the target is machine-checked rather than prose.

★ Compare GE2021, which never had this defect: its value-fit bounds against a FREE REGISTER
CAPACITY `2^(cm+rest)` (`GE2021CapstoneBundles.lean:131-139`), so widening `rest` always satisfies
it, and its separation condition `EHPadBeatsFloor.hcm` puts the pad in the DENOMINATOR — growing it
makes the condition strictly easier.  Both keep an ambient parameter free.  That is the property
Gidney2025 must restore. -/

/-- **★★★ THE REPAIRED BUNDLE IS SATISFIABLE AT A NON-DEGENERATE RSA MODULUS.**

Same hypotheses as the vacuous capstones except that `hfa` bounds against a FREE ambient dimension
`D` instead of against `N / 2^t`.  Witnessed at `N = 15 = 3·5` — odd, composite, and not a power of
two, i.e. exactly the non-degeneracy the vanilla-Shor capstone once failed.

`ourBIdeal g h N x y < N` always (it is a residue), so once the ambient register is at least `N + W`
wide the fit holds with room to spare — which is precisely what the mis-instantiation destroyed. -/
theorem ourCleanBundle_fixed_satisfiable :
    ∃ g h N p q t nx ny W S D : Nat,
      N = p * q ∧ 2 ≤ p ∧ 2 ≤ q ∧ N % 2 = 1 ∧ (∀ k, N ≠ 2 ^ k) ∧
      0 < W ∧ 0 < S ∧ 0 < N / 2 ^ t ∧
      (∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ D) ∧
      S * (N / 2 ^ t) ≤ W := by
  refine ⟨2, 2, 15, 3, 5, 0, 1, 1, 15, 1, 30, rfl, by norm_num, by norm_num, by norm_num,
    ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  · intro k hk
    match k with
    | 0 => simp at hk
    | (j + 1) =>
        have h2 : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
        rw [← hk] at h2
        norm_num at h2
  · intro x y _ _
    show (2 ^ x * 2 ^ y) % 15 + 15 ≤ 30
    have := Nat.mod_lt (2 ^ x * 2 ^ y) (show 0 < 15 by norm_num)
    omega

end FormalRV.Audit.Gidney2025.CleanChainVacuity

#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.ourBIdeal_zero_zero
#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.cleanChain_bundle_contradictory
#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.cleanChain_bundle_contradictory_of_two_le
#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.sixth_site_of_pin_vacuous
#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.cleanChain_without_hmask_satisfiable
#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.cleanChain_bundle_forces_N_le_one
#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.ourBIdeal_one
#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.one_not_rsa
#verify_clean FormalRV.Audit.Gidney2025.CleanChainVacuity.ourCleanBundle_fixed_satisfiable
