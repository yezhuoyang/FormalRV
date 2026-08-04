import FormalRV.Shor.ProgramAdapters.SignedLoop
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Release

/-!
# ★★★★★★ THE SIGN, ATTACHED TO THE REPO'S OWN RELEASE KRAUS OPERATORS

## Why this module exists rather than more of `SignedRelease`

`Direct/Release.lean` already carries the release cell as a genuine channel on an ARBITRARY `ρ`:

* `kPlus  dim j = P₀ · H`                      (`:181`)
* `kMinus dim j = X · P₁ · H`                  (`:184`)
* `mxChan_kraus`         (`:189`) — `c_eval (mxChan dim j) ρ = K₋ ρ K₋ᴴ + K₊ ρ K₊ᴴ`, no hypothesis
* `mxChan_kraus_complete` (`:247`) — `K₊ᴴK₊ + K₋ᴴK₋ = 1`, so it is trace-preserving
* `mxCorrChan_kraus`      (`:306`) — the same with an arbitrary correction `U`
* the whole `mxDescending` loop as an iterated channel (`:479`, `:497`)

None of that is re-derived here.  What that file does NOT have is any statement about a VECTOR — it
contains **zero** occurrences of `f_to_vec` — and a sign is invisible without one, for the reason
`pureOf_is_blind_to_the_sign` makes precise.  So the missing layer is exactly one thing: what
`kPlus` and `kMinus` do to a basis vector.

## What the answer says

Both branches RESET the wire — they send `f ↦ f[j := 0]` — and they differ **only** by the factor
`(-1)^(f j)` on the minus branch.  That is Gidney's phase kickback, now stated about the operators
the repo already proved form a channel:

    kPlus  · |f⟩ = (√2/2)            · |f[j := 0]⟩
    kMinus · |f⟩ = (√2/2)·(-1)^(f j) · |f[j := 0]⟩

`kraus_branches_differ_only_by_sign` is that comparison as one equation.  The `+` branch needs no
correction and the `−` branch needs `(-1)^(flag)`, which is precisely what the paper's vent records
and later discharges.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-- Resetting a wire twice is resetting it once: `f[j:=1][j:=0] = f[j:=0]`. -/
theorem update_update_self (f : Nat → Bool) (j : Nat) (a b : Bool) :
    update (update f j a) j b = update f j b := by
  funext i
  by_cases hi : i = j <;> simp [update, hi]

/-! ## §1. THE VECTOR ACTION OF THE TWO KRAUS BRANCHES -/

/-- The `+` branch resets the wire and contributes NO sign. -/
theorem kPlus_on_basis (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kPlus dim j * f_to_vec dim f
      = relAmp • f_to_vec dim (update f j false) := by
  show (proj j dim false * uc_eval (BaseUCom.H j : BaseUCom dim)) * f_to_vec dim f = _
  rw [Matrix.mul_assoc, release_branch_basis dim j hj false f]
  simp [sgn]

/-- **★★★★★★ THE `−` BRANCH RESETS THE WIRE *AND* KICKS BACK `(-1)^(f j)`.**

This is the paper's measurement-based-uncomputation phase, on the repo's own Kraus operator. -/
theorem kMinus_on_basis (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinus dim j * f_to_vec dim f
      = (sgn (f j) * relAmp) • f_to_vec dim (update f j false) := by
  show (uc_eval (BaseUCom.X j : BaseUCom dim) * proj j dim true
      * uc_eval (BaseUCom.H j : BaseUCom dim)) * f_to_vec dim f = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, release_branch_basis dim j hj true f,
    Matrix.mul_smul, f_to_vec_X_uc_eval dim j hj]
  have hj' : update f j true j = true := by simp [update]
  rw [hj', update_update_self]
  simp [sgn]

/-! ## §2. ★★★★★ THE COMPARISON — the two branches differ ONLY by the sign -/

/-- **Both Kraus branches send `|f⟩` to the same reset basis state; the only difference is the
factor `(-1)^(f j)` on the minus branch.**

⇒ the release is a reset (which `dSem` already records) TIMES a kickback (which it discards), and
the kickback is nontrivial exactly on the branches whose released wire was set. -/
theorem kraus_branches_differ_only_by_sign (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinus dim j * f_to_vec dim f
      = sgn (f j) • (FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kPlus dim j
          * f_to_vec dim f) := by
  rw [kMinus_on_basis dim j hj f, kPlus_on_basis dim j hj f, smul_smul]

/-- On a wire that is CLEAR, the two branches agree exactly — no kickback to correct. -/
theorem kraus_branches_agree_on_clear_wire (dim j : Nat) (hj : j < dim) (f : Nat → Bool)
    (hf : f j = false) :
    FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinus dim j * f_to_vec dim f
      = FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kPlus dim j * f_to_vec dim f := by
  rw [kraus_branches_differ_only_by_sign dim j hj f, hf]
  simp [sgn]

/-! ## §3. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — the kickback is NOT always trivial.**

On a wire that is SET the minus branch is the NEGATIVE of the plus branch.  Together with
`kraus_branches_agree_on_clear_wire` this attributes the difference to the flag and to nothing
else: same wire, same operators, opposite answers according to `f j` alone. -/
theorem kraus_branches_are_opposite_on_set_wire (dim j : Nat) (hj : j < dim) (f : Nat → Bool)
    (hf : f j = true) :
    FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinus dim j * f_to_vec dim f
      = -(FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kPlus dim j * f_to_vec dim f) := by
  rw [kraus_branches_differ_only_by_sign dim j hj f, hf]
  simp [sgn]

#verify_clean update_update_self
#verify_clean kPlus_on_basis
#verify_clean kMinus_on_basis
#verify_clean kraus_branches_differ_only_by_sign
#verify_clean kraus_branches_agree_on_clear_wire
#verify_clean kraus_branches_are_opposite_on_set_wire

end FormalRV.Shor.ProgramAdapters.SignedBasis
