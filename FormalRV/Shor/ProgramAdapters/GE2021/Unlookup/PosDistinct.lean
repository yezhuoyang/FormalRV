import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Verifier.ProofGate

/-!
# Injectivity of the segmented word layout of the QROM and unlookup

The sweep-level measurement deferral needs the blocks of different output bits to sit on different
wires. This module defines the shared layout function
`segPos posBase segStride posStride segLen i = posBase + segStride*(i/segLen) +
posStride*(i%segLen)` and proves it injective on all of `Nat` when segments do not overlap
(`segPos_inj`: `0 < segLen`, `0 < posStride`, `posStride * segLen ≤ segStride`), and injective on
indices below `segLen` for the flat layout with only `0 < posStride` (`segPos_inj_flat`).
`unlkPos_eval_eq_segPos` checks that the unlookup's `unlkPos` evaluates to `segPos`, so
`unlkPos_inj` gives a distinct wire per output bit; `shipped_layout_satisfies_segPos_inj` shows the
hypotheses hold and `segPos_not_inj_without_nonoverlap` that the non-overlap condition is needed. It
is a fact about emitted wire indices, not about their action.
-/

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease (unlkPos)

set_option autoImplicit false

/-! ## §1. The shared layout function -/

/-- The segmented word layout: bit `i` sits in segment `i / segLen` at offset `i % segLen`. -/
def segPos (posBase segStride posStride segLen i : Nat) : Nat :=
  posBase + segStride * (i / segLen) + posStride * (i % segLen)

/-! ## §2. Injectivity -/

/-- **The segmented layout is injective.**

Given `0 < segLen`, `0 < posStride` and non-overlapping segments (`posStride * segLen ≤ segStride`),
distinct bit indices land on distinct wires — at every index, with no upper bound.

The argument is uniqueness of division with remainder: the within-segment offset `posStride * (i %
segLen)` is strictly below one whole segment stride, so it can never bridge a segment boundary. -/
theorem segPos_inj (posBase segStride posStride segLen : Nat)
    (hlen : 0 < segLen) (hpos : 0 < posStride) (hstride : posStride * segLen ≤ segStride)
    {i j : Nat}
    (h : segPos posBase segStride posStride segLen i
       = segPos posBase segStride posStride segLen j) : i = j := by
  have hbi : i % segLen < segLen := Nat.mod_lt _ hlen
  have hbj : j % segLen < segLen := Nat.mod_lt _ hlen
  -- One within-segment offset is strictly less than a whole stride.
  have step : ∀ k : Nat, k % segLen < segLen →
      posStride * (k % segLen) + posStride ≤ segStride := by
    intro k hk
    have h1 : posStride * (k % segLen + 1) ≤ posStride * segLen :=
      Nat.mul_le_mul (Nat.le_refl posStride) hk
    rw [Nat.mul_succ] at h1
    exact Nat.le_trans h1 hstride
  have si := step i hbi
  have sj := step j hbj
  -- The segment indices must agree.
  have hseg : i / segLen = j / segLen := by
    by_contra hne
    rcases Nat.lt_or_ge (i / segLen) (j / segLen) with hlt | hge
    · have : segStride * (i / segLen) + segStride ≤ segStride * (j / segLen) := by
        have := Nat.mul_le_mul (Nat.le_refl segStride) hlt
        rwa [Nat.mul_succ] at this
      simp only [segPos] at h
      omega
    · have hgt : j / segLen < i / segLen := Nat.lt_of_le_of_ne hge (Ne.symm hne)
      have : segStride * (j / segLen) + segStride ≤ segStride * (i / segLen) := by
        have := Nat.mul_le_mul (Nat.le_refl segStride) hgt
        rwa [Nat.mul_succ] at this
      simp only [segPos] at h
      omega
  -- …and then so must the offsets.
  have hoff : i % segLen = j % segLen := by
    simp only [segPos, hseg] at h
    have : posStride * (i % segLen) = posStride * (j % segLen) := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos this
  calc i = segLen * (i / segLen) + i % segLen := (Nat.div_add_mod i segLen).symm
    _ = segLen * (j / segLen) + j % segLen := by rw [hseg, hoff]
    _ = j := Nat.div_add_mod j segLen

/-- **The flat layout is injective**, on indices below `segLen`.

The flat reader `unaryQROMCoh` needs this form: it calls the segmented reader with `segLen := W` and
`segStride := 0`, so every index has segment `0` and the hypothesis `posStride * segLen ≤ segStride`
of `segPos_inj` is false. -/
theorem segPos_inj_flat (posBase segStride posStride segLen : Nat) (hpos : 0 < posStride)
    {i j : Nat} (hi : i < segLen) (hj : j < segLen)
    (h : segPos posBase segStride posStride segLen i
       = segPos posBase segStride posStride segLen j) : i = j := by
  simp only [segPos, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  have : posStride * i = posStride * j := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos this

/-- **The hypotheses of `segPos_inj` are satisfiable.**  At the GE2021 window layout (`posBase = 2`,
`segStride = 9`, `posStride = 2`, `segLen = 3`) the five word bits land on `2, 4, 6, 11, 13` — five
distinct wires, and `posStride * segLen = 6 ≤ 9`. -/
theorem shipped_layout_satisfies_segPos_inj :
    (2 : Nat) * 3 ≤ 9 ∧ (List.range 5).map (fun j => segPos 2 9 2 3 j) = [2, 4, 6, 11, 13] :=
  ⟨by norm_num, by decide⟩

/-! ## §3. `segPos` is the unlookup's own position

This section identifies `segPos` with `MeasuredRelease.unlkPos`, which
`MeasuredRelease.ge2021Unlookup_shape` finds in the body of `ge2021Unlookup`. -/

/-- **`unlkPos` evaluates to `segPos`.**

Stated with the four parameter expressions' values supplied as hypotheses, because `unlkPos`
evaluates its parameters in the same extended environment as the loop index — so a parameter
expression that itself mentioned `"i"` would not be constant across bits.  In `ge2021Unlookup` they
are plain variables and each hypothesis is `rfl`. -/
theorem unlkPos_eval_eq_segPos (aenv : ArrEnv) (env : VarEnv)
    (posBaseE posStrideE segLenE segStrideE : GExpr) (pb ps sl ss k : Nat)
    (hpb : posBaseE.eval (("i", k) :: env) aenv = pb)
    (hps : posStrideE.eval (("i", k) :: env) aenv = ps)
    (hsl : segLenE.eval (("i", k) :: env) aenv = sl)
    (hss : segStrideE.eval (("i", k) :: env) aenv = ss) :
    (unlkPos posBaseE posStrideE segLenE segStrideE).eval (("i", k) :: env) aenv
      = segPos pb ss ps sl k := by
  show (posBaseE.eval (("i", k) :: env) aenv
        + segStrideE.eval (("i", k) :: env) aenv
          * (k / segLenE.eval (("i", k) :: env) aenv))
      + posStrideE.eval (("i", k) :: env) aenv
          * (k % segLenE.eval (("i", k) :: env) aenv) = _
  rw [hpb, hps, hsl, hss]
  rfl

/-- **Distinct output bits sit on distinct wires.**  With this layout fact the per-bit deferral rule
can be lifted across the whole `W`-bit sweep, because the blocks of different bits act on different
wires. -/
theorem unlkPos_inj (aenv : ArrEnv) (env : VarEnv)
    (posBaseE posStrideE segLenE segStrideE : GExpr) (pb ps sl ss : Nat)
    (hpb : ∀ k, posBaseE.eval (("i", k) :: env) aenv = pb)
    (hps : ∀ k, posStrideE.eval (("i", k) :: env) aenv = ps)
    (hsl : ∀ k, segLenE.eval (("i", k) :: env) aenv = sl)
    (hss : ∀ k, segStrideE.eval (("i", k) :: env) aenv = ss)
    (hlen : 0 < sl) (hpos : 0 < ps) (hstride : ps * sl ≤ ss)
    {k k' : Nat}
    (h : (unlkPos posBaseE posStrideE segLenE segStrideE).eval (("i", k) :: env) aenv
       = (unlkPos posBaseE posStrideE segLenE segStrideE).eval (("i", k') :: env) aenv) :
    k = k' := by
  rw [unlkPos_eval_eq_segPos aenv env _ _ _ _ pb ps sl ss k (hpb k) (hps k) (hsl k) (hss k),
    unlkPos_eval_eq_segPos aenv env _ _ _ _ pb ps sl ss k' (hpb k') (hps k') (hsl k') (hss k')] at h
  exact segPos_inj pb ss ps sl hlen hpos hstride h

/-- **Negative control: the non-overlap hypothesis is necessary.**  At `segStride = 2`,
`posStride = 2`, `segLen = 2`, bit `1` (segment 0, offset 1) and bit `2` (segment 1, offset 0) both
land on wire `2`. The third conjunct states that this configuration violates the hypothesis of
`segPos_inj`: `posStride * segLen = 4 > 2 = segStride`. -/
theorem segPos_not_inj_without_nonoverlap :
    segPos 0 2 2 2 1 = segPos 0 2 2 2 2 ∧ (1 : Nat) ≠ 2 ∧ ¬ ((2 : Nat) * 2 ≤ 2) :=
  ⟨by decide, by decide, by decide⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct.segPos_inj
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct.segPos_inj_flat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct.shipped_layout_satisfies_segPos_inj
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct.unlkPos_eval_eq_segPos
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct.unlkPos_inj
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct.segPos_not_inj_without_nonoverlap

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupPosDistinct
