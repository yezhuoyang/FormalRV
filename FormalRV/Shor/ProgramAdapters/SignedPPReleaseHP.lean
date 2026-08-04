import FormalRV.Shor.ProgramAdapters.SignedMxRzChannel
import FormalRV.Shor.MeasuredLookupUncompute

/-!
# ★★★★★★ `hP` DISCHARGED — the step `MeasuredRelease` named as outstanding

## The obligation, quoted

`Unlookup/MeasuredRelease.lean:159-161`:

> "The remaining hypothesis of those theorems is `hP`: that the correction `P` realises the diagonal
> `(-1)^(T[addr]_j)`.  For `powerProductRelease` that correction is a `CZ`, and **discharging `hP` is
> the next step**."

`measBitUncompute_perfect` (`MeasuredLookupUncompute.lean:207`) is the headline it refers to, and it
takes FOUR inputs:

    P   : BaseUCom dim                                        -- the correction
    φj  : (Nat → Bool) → Bool                                 -- the phase predicate
    hP  : ∀ f, uc_eval P * f_to_vec f = (-1)^{φj f} • f_to_vec f
    hφ  : ∀ f v, φj (update f q v) = φj f                     -- φj ignores the released wire
    hbit: ∀ i ∈ s, g i q = φj (g i)                           -- the ancilla HOLDS the predicate

## Every one of them is already proved

At `powerProductRelease`'s cell — released wire `q = ppBase + S + 2^i`, correction
`P = CZ (ppBase+S) (addrBase+i)`:

| input | discharged by | content |
|---|---|---|
| `φj` | `ppReleaseFlag ppBase addrBase S i` | `f (ppBase+S) && f (addrBase+i)` |
| `hP` | `f_to_vec_CZ` (`MeasuredANDUncompute.lean:92`) | `CZ` IS that diagonal |
| `hφ` | `ppReleaseFlag_ignoresWire` | needs only band disjointness |
| `hbit` | `ppRelease_flag_recoverable` | the power-product recurrence `ppSpec_add_two_pow` |

So the whole thing closes by composition, and the only genuinely new mathematics in the chain is
`hbit` — a statement about the power products, with no circuit in it.

⇒ §2 is the frozen release cell's density correctness on a SUPERPOSITION, obtained through the
library's own headline theorem rather than around it.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.MeasuredLookupUncompute
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue
open Matrix

set_option autoImplicit false

/-! ## §1. THE FOUR INPUTS -/

/-- **`hP` FOR `powerProductRelease`** — its correction is a `CZ`, and a `CZ` is exactly the diagonal
`(-1)^{f a ∧ f b}`.  This is `f_to_vec_CZ`, named at the obligation it discharges. -/
theorem ppRelease_hP (dim ppBase addrBase S i : Nat)
    (ha : ppBase + S < dim) (hb : addrBase + i < dim) (hab : ppBase + S ≠ addrBase + i) :
    ∀ f, uc_eval (BaseUCom.CZ (ppBase + S) (addrBase + i) : BaseUCom dim) * f_to_vec dim f
      = (if ppReleaseFlag ppBase addrBase S i f then (-1 : ℂ) else 1) • f_to_vec dim f :=
  fun f => f_to_vec_CZ dim (ppBase + S) (addrBase + i) ha hb hab f

/-- **`hφ`** — the phase predicate ignores the released wire.  Already proved; restated here at the
obligation's own shape (`∀ f v, φj (update f q v) = φj f`) so the match is visible. -/
theorem ppRelease_hφ (ppBase addrBase S i : Nat)
    (hdisj : addrBase + i ≠ ppBase + S + 2 ^ i) :
    ∀ f v, ppReleaseFlag ppBase addrBase S i (update f (ppBase + S + 2 ^ i) v)
      = ppReleaseFlag ppBase addrBase S i f :=
  ppReleaseFlag_ignoresWire ppBase addrBase S i hdisj

/-! ## §2. ★★★★★★ THE CELL, THROUGH THE LIBRARY'S HEADLINE THEOREM -/

/-- **★★★★★★ `powerProductRelease`'s CELL RELEASES A SUPERPOSITION PERFECTLY.**

Every hypothesis of `measBitUncompute_perfect` discharged: the correction is a `CZ` realising the
right diagonal, the predicate ignores the released wire, and the ancilla holds the predicate on the
reached states — that last by the power-product recurrence alone.

The address/data register is untouched (coefficients `α` intact) and the ancilla comes back as `|0⟩`,
with no relative phase and no which-path information. -/
theorem ppReleaseCell_perfect_via_library
    {ι : Type*} (dim k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (ha : ppBase + S < dim) (hb : addrBase + i < dim) (hq : ppBase + S + 2 ^ i < dim)
    (hab : ppBase + S ≠ addrBase + i)
    (hbc : addrBase + i ≠ ppBase + S + 2 ^ i)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hg : ∀ j ∈ s, ppReached k ppBase addrBase (g j)) :
    BaseCom.c_eval (measBitUncompute dim (ppBase + S + 2 ^ i)
        (BaseUCom.CZ (ppBase + S) (addrBase + i)))
        ((∑ j ∈ s, α j • f_to_vec dim (g j)) * (∑ j ∈ s, α j • f_to_vec dim (g j))ᴴ)
      = (∑ j ∈ s, α j • f_to_vec dim (update (g j) (ppBase + S + 2 ^ i) false))
          * (∑ j ∈ s, α j • f_to_vec dim (update (g j) (ppBase + S + 2 ^ i) false))ᴴ :=
  measBitUncompute_perfect (ppBase + S + 2 ^ i) hq
    (BaseUCom.CZ (ppBase + S) (addrBase + i))
    (ppReleaseFlag ppBase addrBase S i)
    (ppRelease_hP dim ppBase addrBase S i ha hb hab)
    (ppRelease_hφ ppBase addrBase S i hbc)
    s α g
    (fun j hj => ppRelease_flag_recoverable k ppBase addrBase S i hi hS hSk (g j) (hg j hj))

/-! ## §3. NON-VACUITY — the whole bundle at once -/

/-- **★★★★★ EVERY HYPOTHESIS MET JOINTLY**, at `k = 2`, `ppBase = 0`, `addrBase = 8`, `i = S = 0`,
`dim = 16`, on the single-element family at the all-set state.

⚠ Instantiated INTO the theorem, not checked one at a time: the band conditions, the width bounds and
the reached-set condition must hold together, and this development has twice shipped a premise bundle
whose conjuncts were individually satisfiable and jointly not. -/
theorem ppReleaseCell_perfect_witness :
    BaseCom.c_eval (measBitUncompute 16 (0 + 0 + 2 ^ 0) (BaseUCom.CZ (0 + 0) (8 + 0)))
        ((∑ _j ∈ ({0} : Finset Nat), (1 : ℂ) • f_to_vec 16 (fun _ => true))
          * (∑ _j ∈ ({0} : Finset Nat), (1 : ℂ) • f_to_vec 16 (fun _ => true))ᴴ)
      = (∑ _j ∈ ({0} : Finset Nat), (1 : ℂ) •
            f_to_vec 16 (update (fun _ => true) (0 + 0 + 2 ^ 0) false))
          * (∑ _j ∈ ({0} : Finset Nat), (1 : ℂ) •
            f_to_vec 16 (update (fun _ => true) (0 + 0 + 2 ^ 0) false))ᴴ :=
  ppReleaseCell_perfect_via_library 16 2 0 8 0 0
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    {0} (fun _ => 1) (fun _ => fun _ => true)
    (fun _ _ => ppReached_allTrue 2 0 8)

/-- **★ AND `hbit` IS THE ONLY NEW MATHEMATICS** — `hP` and `hφ` are structural (a `CZ` is diagonal;
a two-wire predicate ignores a third wire), while `hbit` is the power-product recurrence.  Recorded so
the division of labour is visible: the library supplied the physics, the arithmetic supplied the
obligation it could not discharge for itself. -/
theorem hbit_is_the_arithmetic_step (k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k) (f : Nat → Bool)
    (hf : ppReached k ppBase addrBase f) :
    f (ppBase + S + 2 ^ i) = ppReleaseFlag ppBase addrBase S i f :=
  ppRelease_flag_recoverable k ppBase addrBase S i hi hS hSk f hf

#verify_clean ppRelease_hP
#verify_clean ppRelease_hφ
#verify_clean ppReleaseCell_perfect_via_library
#verify_clean ppReleaseCell_perfect_witness
#verify_clean hbit_is_the_arithmetic_step

end FormalRV.Shor.ProgramAdapters.SignedBasis
