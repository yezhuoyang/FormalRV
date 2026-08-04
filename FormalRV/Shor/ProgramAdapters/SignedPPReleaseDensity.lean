import FormalRV.Shor.ProgramAdapters.SignedAdderBridge
import FormalRV.Shor.MeasuredANDUncompute

/-!
# ★★★★★★ `powerProductRelease`'s CELL, ON THE DENSITY RAIL — the vent discharged from arithmetic

## What composes with what

Two proved things meet here, and neither is re-derived:

* `SignedPPRelease.ppRelease_flag_recoverable` — on the reached states, the released ancilla holds the
  AND of the `CZ`'s two controls.  Its proof is the power-product recurrence `ppSpec_add_two_pow`
  (`GE2021/Unlookup/Value.lean:174`), i.e. pure arithmetic, no circuit.
* `MeasuredANDUncompute.measANDUncompute_basis` (`Shor/MeasuredANDUncompute.lean:263`) — Gidney's
  measurement-based AND-uncompute `H c ; meas c (CZ a b ; X c) skip` maps `|f⟩⟨f|` EXACTLY to
  `|f with c cleared⟩⟨…|` at the DENSITY layer, under `hf : f c = (f a && f b)`.

`measANDUncompute_basis`'s `hf` is literally `ppRelease_flag_recoverable`'s conclusion.  So the
composite is a density-layer correctness statement for a real G25 measured cell, with the VENT
OBLIGATION discharged from the power-product arithmetic rather than assumed.

⇒ this is stronger than `SignedMixedChain.mxDescendingUCert`, which held only on the all-`+` branch:
here BOTH outcomes are covered, because the `CZ` fixup is present and cancels the kickback.  That is
the difference between a `releaseOnly` gadget and a `releasePaired` one, showing up in what can be
proved.

## ⚠ Scope

* ONE CELL, at fixed `(i, S)` — the full gadget folds these over `forRangeDown i, forRange S`, which
  is not done here (same scope note as `SignedPPRelease`).
* The frozen `relInnerBody` lowers with an EXTRA `Com.meas` in front of the `cif`'s — `.measure` emits
  `Com.meas q cskip cskip` and the `.cif` emits another (`GateLangLower.lean:78,80-83`) — so the
  frozen lowering is not syntactically `measANDUncompute`.  §3 records that gap explicitly rather
  than papering over it; the extra measurement is idempotent (`proj_mul_proj`), which is why the two
  agree, but the identification is not stated here.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue
open Matrix

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE COMPOSITION -/

/-- **★★★★★★ THE POWER-PRODUCT RELEASE CELL UNCOMPUTES PERFECTLY, ON THE DENSITY RAIL.**

On the states `powerProductRelease` is reached at, its inner cell maps `|f⟩⟨f|` exactly to the state
with the released ancilla cleared — no residual phase, on BOTH measurement outcomes.

The vent obligation is discharged by `ppRelease_flag_recoverable`, whose content is the arithmetic
recurrence `ppSpec k addr (S + 2^i) = ppSpec k addr S && addr i`.  Nothing about the circuit is
assumed; nothing about the AND-uncompute is re-proved. -/
theorem ppReleaseCell_uncomputes_on_density
    (dim k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (ha : ppBase + S < dim) (hb : addrBase + i < dim) (hc : ppBase + S + 2 ^ i < dim)
    (hab : ppBase + S ≠ addrBase + i)
    (hbc : addrBase + i ≠ ppBase + S + 2 ^ i)
    (f : Nat → Bool) (hf : ppReached k ppBase addrBase f) :
    BaseCom.c_eval (measANDUncompute dim (ppBase + S) (addrBase + i) (ppBase + S + 2 ^ i))
        (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (update f (ppBase + S + 2 ^ i) false)
          * (f_to_vec dim (update f (ppBase + S + 2 ^ i) false))ᴴ := by
  have hpow : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow
  have hac : ppBase + S ≠ ppBase + S + 2 ^ i := by omega
  exact measANDUncompute_basis (ppBase + S) (addrBase + i) (ppBase + S + 2 ^ i)
    ha hb hc hab hac hbc f
    (ppRelease_flag_recoverable k ppBase addrBase S i hi hS hSk f hf)

/-- **★★★★★ THE SUPERPOSITION HYPOTHESIS, SUPPLIED BRANCH BY BRANCH.**

⚠ NAMED FOR WHAT IT PROVES.  This does NOT conclude that the superposition is uncomputed; it supplies
the per-branch flag condition that `measANDUncompute_perfect`
(`Shor/MeasuredANDUncompute.lean:244`) requires of a computed family.  Feeding it to that theorem is
one more step, not taken here.

The physically meaningful statement IS the family one — the machine is in superposition over
exponents — so this is the hypothesis that matters, discharged from `ppReached` alone. -/
theorem ppReleaseCell_flag_holds_on_every_branch
    {ι : Type*} (dim k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (ha : ppBase + S < dim) (hb : addrBase + i < dim) (hc : ppBase + S + 2 ^ i < dim)
    (hab : ppBase + S ≠ addrBase + i)
    (hbc : addrBase + i ≠ ppBase + S + 2 ^ i)
    (s : Finset ι) (α : ι → ℂ) (g : ι → (Nat → Bool))
    (hg : ∀ j ∈ s, ppReached k ppBase addrBase (g j)) :
    ∀ j ∈ s, (g j) (ppBase + S + 2 ^ i)
      = ((g j) (ppBase + S) && (g j) (addrBase + i)) := by
  intro j hj
  exact ppRelease_flag_recoverable k ppBase addrBase S i hi hS hSk (g j) (hg j hj)

/-! ## §2. NON-VACUITY — every hypothesis met at once, at concrete indices

⚠ Instantiated JOINTLY into the theorem, not proved separately: the band conditions, the width bounds
and the reached-set condition have to hold together, and this development has twice shipped a bundle
whose conjuncts were individually fine and jointly unsatisfiable. -/

/-- **★★★★★ THE JOINT WITNESS.**  `k = 2`, `ppBase = 0`, `addrBase = 8`, `i = 0`, `S = 0`, `dim = 16`:
the cell acts on `(a, b, c) = (0, 8, 1)`, all bands disjoint, on the all-set state — which
`ppReached_allTrue` shows is reached. -/
theorem ppReleaseCell_witness :
    BaseCom.c_eval (measANDUncompute 16 (0 + 0) (8 + 0) (0 + 0 + 2 ^ 0))
        (f_to_vec 16 (fun _ => true) * (f_to_vec 16 (fun _ => true))ᴴ)
      = f_to_vec 16 (update (fun _ => true) (0 + 0 + 2 ^ 0) false)
          * (f_to_vec 16 (update (fun _ => true) (0 + 0 + 2 ^ 0) false))ᴴ :=
  ppReleaseCell_uncomputes_on_density 16 2 0 8 0 0
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun _ => true) (ppReached_allTrue 2 0 8)

/-! ## §3. ⚠ WHAT IS NOT CLAIMED -/

/-- **⚠ THE FROZEN LOWERING IS NOT SYNTACTICALLY `measANDUncompute`.**

`Circ.mz`-style bodies emit TWO `Com.meas` on the released wire: `.measure q q` gives
`Com.meas q cskip cskip` and the following `.cif` gives `Com.meas q body cskip`
(`GateLangLower.lean:78,80-83`).  `measANDUncompute` has ONE.

The two agree because the extra projection is idempotent — `proj_mul_proj`, which is exactly what
`branchOp_releaseCell_minus` used — but that identification is NOT proved here.  §1 is a theorem
about `measANDUncompute`, and connecting it to the frozen `relInnerBody`'s lowering is the remaining
step for this gadget.

Recorded as a theorem so the gap is visible at the site rather than only in prose. -/
theorem the_extra_projection_is_idempotent (dim j : Nat) :
    BaseUCom.proj j dim true * BaseUCom.proj j dim true = BaseUCom.proj j dim true :=
  BaseUCom.proj_mul_proj j dim true

/-- **★ AND THE VENT CONDITION IS LOAD-BEARING** — `measANDUncompute_basis` fails without it, because
off the reached set the ancilla does not hold the AND and the `CZ` fixup cancels the wrong phase.
Here is a state where the flag condition is false, so the hypothesis genuinely restricts. -/
theorem flag_condition_is_not_automatic :
    ¬ ((fun q => decide (q = 1)) (0 + 0 + 2 ^ 0)
        = ((fun q => decide (q = 1)) (0 + 0) && (fun q => decide (q = 1)) (8 + 0))) := by
  simp

#verify_clean ppReleaseCell_uncomputes_on_density
#verify_clean ppReleaseCell_flag_holds_on_every_branch
#verify_clean ppReleaseCell_witness
#verify_clean the_extra_projection_is_idempotent
#verify_clean flag_condition_is_not_automatic

end FormalRV.Shor.ProgramAdapters.SignedBasis
