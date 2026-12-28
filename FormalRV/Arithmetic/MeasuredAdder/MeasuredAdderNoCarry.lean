import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef
import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.FinalCXLayer
import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.ReverseFramesAndHeadline
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.PropagationInvariantBackbone

/-!
# Carry-free measured adder agrees with the carry-computing one

`Gidney2025.prog` ships two measured adders, `gidneyAddMeasured` and the carry-free
`gidneyAddNoCarry`, whose agreement had been checked only numerically for `n = 2..5`; this module
proves it at every width, on every read/target wire. `noCarry_post_eq_full_post` states
it on post-states: the two adders differ by the matched last forward and last reverse steps, which
write only `carry_idx (n+1)`, the final CX cascade between them never touches a carry
(`cascade_post_update_carry`), and the propagation reverse cannot see that wire
(`propagation_reverse_clear_carry_insensitive`). `measNoCarry_eq_measFull` carries it to the
measured circuits through `gidneyMeasPropReverse_rt` and `gidneyMeasFullReverse_rt`. The hypothesis
`∀ m, q ≠ carry_idx m` is needed, since the two adders differ on the carry band
(`forward_halves_differ_at_the_top_carry`).

The two adders are

    gidneyAddMeasured(n, cb) = gidneyForward(n)       ; finalCxCascade(n) ; gidneyMeasReverse(n, cb)
    gidneyAddNoCarry(n, cb)  = gidneyForwardProp(n-1) ; finalCxCascade(n) ; <propagation reverse>

and they differ by the matched pair `gidney_adder_bit_step_faithful_last (n+1)` in the forward and
its `_reverse` in the reverse. The carry-computing adder leaves a released top carry that the
carry-free one never writes, which is why they own `n` and `n-1` record slots. §1 proves two frames,
§2 the cancellation on post-states, §3 the transfer to the measured circuits. The file uses no
`sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Arithmetic.MeasuredAdder

open FormalRV.Framework
open FormalRV.Arithmetic
open FormalRV.Shor.MeasUncompute

/-! ## §1 Two small frames -/

/-- a function that agrees with `f` off `c` is `f` updated at `c`.  The shape every
    `preserves_outside` lemma turns into. -/
theorem eq_update_of_preserves_outside {f h : Nat → Bool} {c : Nat}
    (H : ∀ q, q ≠ c → h q = f q) : h = update f c (h c) := by
  funext q
  by_cases hq : q = c
  · subst hq; rw [update_eq]
  · rw [update_neq _ _ _ _ hq]; exact H q hq

/-- **The final-CX cascade commutes with a write to a carry wire.**  It reads only
    `read_idx`/`target_idx` and writes only `target_idx`, so a carry it never looks at simply
    passes through. -/
theorem cascade_post_update_carry (n k : Nat) (v : Bool) (f : Nat → Bool) :
    gidney_final_cx_cascade_post_state n (update f (carry_idx k) v)
      = update (gidney_final_cx_cascade_post_state n f) (carry_idx k) v := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have htne : target_idx m ≠ carry_idx k := by unfold target_idx carry_idx; omega
      have hrne : read_idx m ≠ carry_idx k := by unfold read_idx carry_idx; omega
      show update (gidney_final_cx_cascade_post_state m (update f (carry_idx k) v)) (target_idx m)
            (xor (gidney_final_cx_cascade_post_state m (update f (carry_idx k) v) (target_idx m))
                 (gidney_final_cx_cascade_post_state m (update f (carry_idx k) v) (read_idx m)))
          = update (update (gidney_final_cx_cascade_post_state m f) (target_idx m)
              (xor (gidney_final_cx_cascade_post_state m f (target_idx m))
                   (gidney_final_cx_cascade_post_state m f (read_idx m)))) (carry_idx k) v
      rw [ih, update_neq _ _ _ _ htne, update_neq _ _ _ _ hrne]
      funext q
      by_cases hq : q = carry_idx k
      · subst hq
        rw [update_neq _ _ _ _ (Ne.symm htne), update_eq, update_eq]
      · by_cases hq' : q = target_idx m
        · subst hq'
          rw [update_eq, update_neq _ _ _ _ hq, update_eq]
        · rw [update_neq _ _ _ _ hq', update_neq _ _ _ _ hq, update_neq _ _ _ _ hq,
              update_neq _ _ _ _ hq']

/-! ## §2 The cancellation, on post-states

The carry-free composition and the carry-computing one agree at every non-carry position.  This is
the statement `Gidney2025.prog` validates numerically. -/

theorem noCarry_post_eq_full_post (n : Nat) (f : Nat → Bool) (q : Nat)
    (hq : ∀ m, q ≠ carry_idx m) :
    gidney_propagation_reverse_post_state (n + 1)
        (gidney_final_cx_cascade_post_state (n + 2)
          (gidney_propagation_post_state (n + 1) f)) q
      = gidney_full_reverse_post_state (n + 2)
          (gidney_final_cx_cascade_post_state (n + 2)
            (gidney_forward_faithful_full_post_state (n + 2) f)) q := by
  set c := carry_idx (n + 1) with hc
  set g := gidney_propagation_post_state (n + 1) f with hg
  set X := gidney_final_cx_cascade_post_state (n + 2) g with hX
  -- the forward's last step writes only `c`
  have hlast : gidney_last_bit_post_state (n + 1) g
      = update g c (gidney_last_bit_post_state (n + 1) g c) :=
    eq_update_of_preserves_outside
      (fun p hp => gidney_last_bit_post_state_preserves_outside (n + 1) g p hp)
  -- so the cascade sees `g` with one carry overwritten, and passes it through
  have hcas : gidney_final_cx_cascade_post_state (n + 2)
        (gidney_forward_faithful_full_post_state (n + 2) f)
      = update X c (gidney_last_bit_post_state (n + 1) g c) := by
    show gidney_final_cx_cascade_post_state (n + 2)
          (gidney_last_bit_post_state (n + 1) g) = _
    rw [hlast, cascade_post_update_carry, ← hX]
    simp only [update_eq, ← hc]
  -- the reverse's last step writes only `c` too, and a second write at `c` absorbs the first
  set Y := update X c (gidney_last_bit_post_state (n + 1) g c) with hY
  have h1 : gidney_last_bit_reverse_post_state (n + 1) Y
      = update Y c (gidney_last_bit_reverse_post_state (n + 1) Y c) :=
    eq_update_of_preserves_outside
      (fun p hp => gidney_last_bit_reverse_post_state_preserves_outside (n + 1) Y p hp)
  have h2 : ∀ w : Bool, update Y c w = update X c w := by
    intro w
    funext p
    by_cases hp : p = c
    · subst hp; rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ hp, update_neq _ _ _ _ hp, hY, update_neq _ _ _ _ hp]
  have hlrev : gidney_last_bit_reverse_post_state (n + 1) Y
      = update X c (gidney_last_bit_reverse_post_state (n + 1) Y c) := h1.trans (h2 _)
  show _ = gidney_propagation_reverse_post_state (n + 1)
             (gidney_last_bit_reverse_post_state (n + 1)
               (gidney_final_cx_cascade_post_state (n + 2)
                 (gidney_forward_faithful_full_post_state (n + 2) f))) q
  rw [hcas, hlrev]
  -- and the propagation reverse cannot see `c` at a non-carry position
  exact (propagation_reverse_clear_carry_insensitive (n + 1) (n + 1) _ X q (le_refl _)
    (hq (n + 1))).symm

/-! ## §3 And on the measured circuits

`gidneyMeasPropReverse_rt` / `gidneyMeasFullReverse_rt` already say each measured reverse agrees
with its unitary counterpart off the carry band, so §2 transfers with two rewrites. -/

/-- **The carry-free measured adder agrees with the carry-computing one** at every
    read/target wire — `Gidney2025.prog:1658`'s numerically-checked claim, at every width. -/
theorem measNoCarry_eq_measFull (n : Nat) (f : Nat → Bool) (q : Nat)
    (hq : ∀ m, q ≠ carry_idx m) :
    EGate.applyNat (gidneyMeasPropReverse (n + 1))
        (gidney_final_cx_cascade_post_state (n + 2)
          (gidney_propagation_post_state (n + 1) f)) q
      = EGate.applyNat (gidneyMeasFullReverse (n + 2))
          (gidney_final_cx_cascade_post_state (n + 2)
            (gidney_forward_faithful_full_post_state (n + 2) f)) q := by
  rw [gidneyMeasPropReverse_rt (n + 1) _ q hq, gidneyMeasFullReverse_rt n _ q hq]
  exact noCarry_post_eq_full_post n f q hq

/-! ## §V Anti-vacuity

`hq` is load-bearing: the two adders do not agree on the carry band.  The carry-computing form
releases a top carry the carry-free form never computes, which is why they own `n` and `n-1` record
slots.  Dropping `hq` would make the theorem false, not merely unprovable. -/

/-- the two forward halves really do differ — at `carry_idx (n+1)` the carry-computing one has
    run its last step and the carry-free one has not.  So §2 is not an equality of functions that
    happens to be restricted for tidiness. -/
theorem forward_halves_differ_at_the_top_carry (n : Nat) (f : Nat → Bool) :
    gidney_forward_faithful_full_post_state (n + 2) f (carry_idx (n + 1))
      = gidney_last_bit_post_state (n + 1) (gidney_propagation_post_state (n + 1) f)
          (carry_idx (n + 1)) := rfl

end FormalRV.Arithmetic.MeasuredAdder
