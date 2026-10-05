/-
  FormalRV.Examples.Lookup.Depth — **THE CLIFFORD-REFRONT RUNG, AND WHY `Ripple` COULD NOT DO IT.**

  ## THE MEASUREMENT THAT FORCED THIS FILE

  `FormalRV.Examples.Lookup.Spec.lookupRdepth` asserts the shipped Lookup program has `toffoliDepth = 2^d−1`
  and `maxLayerWidth ≤ 1` — fully serial.  **That is TRUE**; it was measured on the real
  `lookupElab` (table `[1,2,3,0,3,1,2,2,…]` padded to 32 rows, `ab=0, nb=d, pb=2d, ps=1,
  ctrl=pb+W`): `d=0 → 0`, `d=1 → 1`, `d=2 → 3`, matching `2^d−1`.

  ⚠⚠ **WHAT IS FALSE IS THE INSTRUMENT, NOT THE OBLIGATION.**  `FormalRV/QParam/DepthOne.lean`'s
  `Ripple` walks the supports list carrying `p` = the support of the last **Toffoli-tagged**
  operation, and its `(false, s)` arm SKIPS Cliffords outright (`Ripple_false` is `Iff.rfl`).  For
  Lookup at `d = 4` that is unsatisfiable: the 8th tagged support is `[5,0,4]` and the 9th is
  `[7,2,6]`, which are **DISJOINT**.  The dependency between them is real, but it runs THROUGH the
  23 Cliffords in between — precisely the wires `Ripple` refuses to look at.

  ## WHY A NEW PREDICATE AND NOT A PATCH

  `Ripple` is a two-place `def` whose outgoing frontier is the FUNCTION `lastTagged`.  A Clifford
  that MOVES the frontier is not a function of the list prefix alone, so no amount of patching the
  two-place shape expresses it.  `RippleC` below is the same walk made **three-place** — it carries
  the outgoing frontier as an index — with one extra constructor, `refront`, for a Clifford that
  hands the frontier on.

  ★ **NOTHING IN `FormalRV/` IS TOUCHED.**  `Ripple_false` is `Iff.rfl` and ~15 shipped
  Grover/MeasAdder proofs close their supports goals by `simp; rfl` on it; changing it would break
  them for no gain.  The rungs are declared INTO `FormalRV.Shor.Program.Layering.Serial` from here,
  which is the precedent `FormalRV/QParamSpec/GroverDepth.lean:153` already set.  `RippleC_of_Ripple`
  makes every existing `Ripple` proof lift, so this is a WIDENING and not a second rail.
-/
import FormalRV.Core.FoldMax
import FormalRV.Examples.Lookup.Structure
import FormalRV.Examples.Grover.Depth
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Shor.Program.Layering.Serial

open FormalRV.QParam.DepthOne
open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.GateLang

/-! ## §1 THE MISSING RUNG — a Clifford that MEETS the frontier CARRIES it

`stepSched_ripple_cliff` (DepthOne.lean:438) proves a Clifford cannot HURT: it keeps `T` and keeps
the frontier `p`.  What it cannot say is that a Clifford sharing an in-range wire with the frontier
BECOMES the frontier.  That is the whole content of the Lookup schedule, and it is this rung. -/

/-- ★★★ **A CLIFFORD MEETING THE FRONTIER CARRIES IT.**  `T` is unchanged (no new layer), but the
    outgoing frontier moves from `l` to `s`.

    ⚠ The one structural difference from `stepSched_ripple_toff`: `counts` is NOT written, so `cnt`
    passes through untouched.  That is exactly why this rung adds no depth. -/
theorem stepSched_ripple_cliff_refront (bound T : Nat) (l s : List Nat) (st : SchedSt)
    (hinv : RippleInv bound T (some l) st)
    (hsh : ∃ w, w ∈ l ∧ w ∈ s ∧ w < bound) :
    RippleInv bound T (some s) (stepSched st (false, s)) := by
  obtain ⟨hsz, hdom, hcnt, hfront, _⟩ := hinv
  have hmle : s.foldl (fun m q => max m (st.ready.getD q 0)) 0 ≤ T :=
    FormalRV.Core.foldl_max_le_of_forall (fun q => st.ready.getD q 0) T hdom s 0
      (Nat.zero_le _)
  have hmge : T ≤ s.foldl (fun m q => max m (st.ready.getD q 0)) 0 := by
    obtain ⟨w, hwl, hws, hwb⟩ := hsh
    calc T = st.ready.getD w 0 := (hfront l rfl w hwl hwb).symm
    _ ≤ _ := mem_le_foldl_max (fun q => st.ready.getD q 0) s 0 w hws
  have hm : s.foldl (fun m q => max m (st.ready.getD q 0)) 0 = T := Nat.le_antisymm hmle hmge
  rw [stepSched_cliff, hm]
  refine ⟨?_, ?_, hcnt, ?_, ?_⟩
  · exact (foldl_modify_size T s st.ready).trans hsz
  · intro q
    rcases foldl_modify_cases T s st.ready q with h | h
    · exact Nat.le_of_eq h
    · exact Nat.le_trans (Nat.le_of_eq h) (hdom q)
  · intro l' hl' q hq hqb
    obtain rfl : s = l' := Option.some_inj.mp hl'
    exact foldl_modify_mem _ s st.ready q hq (by rw [hsz]; exact hqb)
  · intro h; exact absurd h (by simp)

/-! ## §2 `RippleC` — THE SAME WALK, WITH THE OUTGOING FRONTIER CARRIED

Three places, not two: `RippleC bound p L q` says "starting at frontier `p`, the tagged list `L`
ripples, and ends at frontier `q`".  `Ripple`'s outgoing frontier was the FUNCTION `lastTagged`,
which is exactly what a Clifford refront cannot be. -/

/-- ★★★★ **THE FRONTIER-CARRYING RIPPLE.**  Four constructors: `nil`, `toff` (as `Ripple`),
    `keep` (a Clifford that is ignored, as `Ripple`), and — the new one — `refront`, a Clifford
    that shares an in-range wire with the frontier and therefore BECOMES it. -/
inductive RippleC (bound : Nat) :
    Option (List Nat) → List (Bool × List Nat) → Option (List Nat) → Prop
  | nil {p} : RippleC bound p [] p
  | toff {p s r q} (hsh : ∀ l, p = some l → ∃ w, w ∈ l ∧ w ∈ s ∧ w < bound)
      (h : RippleC bound (some s) r q) : RippleC bound p ((true, s) :: r) q
  | keep {p s r q} (h : RippleC bound p r q) : RippleC bound p ((false, s) :: r) q
  | refront {l s r q} (hsh : ∃ w, w ∈ l ∧ w ∈ s ∧ w < bound)
      (h : RippleC bound (some s) r q) : RippleC bound (some l) ((false, s) :: r) q

/-- ★★★ **THE FOLD, WITH THE FRONTIER PINNED.**  Unlike `foldl_stepSched_ripple`, which can only
    produce `∃ p'`, this returns the frontier the derivation names — which is what makes `refront`
    usable at all. -/
theorem foldl_stepSched_rippleC (bound : Nat) :
    ∀ {p : Option (List Nat)} {sups : List (Bool × List Nat)} {q : Option (List Nat)},
      RippleC bound p sups q → ∀ (T : Nat) (st : SchedSt), RippleInv bound T p st →
        RippleInv bound (T + sups.countP (fun op => op.1)) q (sups.foldl stepSched st) := by
  intro p sups q h
  induction h with
  | nil => intro T st hinv; simpa using hinv
  | @toff p s r q hsh _ ih =>
      intro T st hinv
      have harith : T + ((true, s) :: r).countP (fun op => op.1)
          = (T + 1) + r.countP (fun op => op.1) := by simp; omega
      rw [List.foldl_cons, harith]
      exact ih (T + 1) _ (stepSched_ripple_toff bound T p st s hinv hsh)
  | @keep p s r q _ ih =>
      intro T st hinv
      have harith : T + ((false, s) :: r).countP (fun op => op.1)
          = T + r.countP (fun op => op.1) := by simp
      rw [List.foldl_cons, harith]
      exact ih T _ (stepSched_ripple_cliff bound T p st s hinv)
  | @refront l s r q hsh _ ih =>
      intro T st hinv
      have harith : T + ((false, s) :: r).countP (fun op => op.1)
          = T + r.countP (fun op => op.1) := by simp
      rw [List.foldl_cons, harith]
      exact ih T _ (stepSched_ripple_cliff_refront bound T l s st hinv hsh)

/-- ★★★★★ **THE WIDENED SERIALISATION RULE.**  Same conclusion as `layerWidthsOf_ripple`, from a
    hypothesis that Lookup can actually satisfy. -/
theorem layerWidthsOf_rippleC (bound : Nat) (sups : List (Bool × List Nat))
    (q : Option (List Nat)) (h : RippleC bound none sups q) :
    layerWidthsOf bound sups = List.replicate (sups.countP (fun op => op.1)) 1 := by
  have hinit : RippleInv bound 0 none { ready := Array.replicate bound 0, counts := #[] } := by
    refine ⟨Array.size_replicate .., fun q => ?_, ?_, ?_, fun _ => rfl⟩
    · exact Nat.le_of_eq (getD_replicate_zero bound q)
    · rfl
    · intro l hl; exact absurd hl (by simp)
  have hfin := foldl_stepSched_rippleC bound h 0 _ hinit
  show (sups.foldl stepSched { ready := Array.replicate bound 0, counts := #[] }).counts.toList = _
  rw [hfin.cnt, Nat.zero_add]

/-- ★★★★ **THE CIRCUIT-LEVEL READ-OFF**, widened.  Mirrors `depth_and_width_of_ripple`. -/
theorem depth_and_width_of_rippleC (env : VarEnv) (aenv : ArrEnv) (c : Circ)
    (q : Option (List Nat))
    (hrip : RippleC (Circ.wireBound env aenv c + 1) none (supportsOf env aenv c) q) :
    toffoliDepth env aenv c = (supportsOf env aenv c).countP (fun op => op.1)
      ∧ maxLayerWidth env aenv c ≤ 1 := by
  have h : layerWidths env aenv c
      = List.replicate ((supportsOf env aenv c).countP (fun op => op.1)) 1 :=
    layerWidthsOf_rippleC _ _ q hrip
  refine ⟨?_, ?_⟩
  · show (layerWidths env aenv c).length = _
    rw [h, List.length_replicate]
  · show (layerWidths env aenv c).foldl max 0 ≤ 1
    rw [h]; exact FormalRV.Core.foldl_max_replicate_one _ 0 (Nat.zero_le 1)

/-! ## §3 THIS IS A WIDENING, NOT A SECOND RAIL

★ Every existing `Ripple` proof lifts.  Without this, `RippleC` would be exactly the "second rail"
that `HANDOFF_QPARMSPEC.md` R1 forbids, and the ~15 shipped Grover/MeasAdder depth proofs would have
to be rewritten to use it. -/

/-- ★★★ **EVERY `Ripple` DERIVATION IS A `RippleC` DERIVATION**, at frontier `lastTagged`. -/
theorem RippleC_of_Ripple (bound : Nat) :
    ∀ (sups : List (Bool × List Nat)) (p : Option (List Nat)),
      Ripple bound p sups → RippleC bound p sups (lastTagged p sups) := by
  intro sups
  induction sups with
  | nil => intro p _; exact RippleC.nil
  | cons a t ih =>
      intro p hrip
      obtain ⟨b, s⟩ := a
      cases b with
      | true =>
          obtain ⟨hsh, hrest⟩ := (Ripple_true bound p s t).mp hrip
          exact RippleC.toff hsh (ih (some s) hrest)
      | false =>
          exact RippleC.keep (ih p ((Ripple_false bound p s t).mp hrip))

/-! ### §V THE CONTROL THAT SHOWS THE RUNG IS LOAD-BEARING

⚠ A widening that changes nothing provable is decoration.  This is the miniature of Lookup's real
schedule: two Toffolis whose supports are **DISJOINT**, joined only through an interposed Clifford.
`Ripple` cannot serialise it; `RippleC` can. -/

/-- ⚠ **`Ripple` FAILS on the Lookup shape** — `[0,1]` and `[2,3]` share no wire, so the `(true,·)`
    clause is unsatisfiable however the Clifford in between is scheduled. -/
theorem ripple_cannot_do_lookup :
    ¬ Ripple 10 none [(true, [0,1]), (false, [1,2]), (true, [2,3])] := by
  intro h
  obtain ⟨-, h⟩ := (Ripple_true 10 none [0,1] _).mp h
  have h2 := (Ripple_false 10 (some [0,1]) [1,2] _).mp h
  obtain ⟨hsh, -⟩ := (Ripple_true 10 (some [0,1]) [2,3] []).mp h2
  obtain ⟨w, hw1, hw2, -⟩ := hsh [0,1] rfl
  simp at hw1 hw2
  omega

/-- ★★★ …and `RippleC` DOES, because the Clifford `[1,2]` carries the frontier from `[0,1]` to
    `[2,3]`.  Three ops, ONE Toffoli layer per Toffoli — the schedule Lookup actually has. -/
theorem rippleC_does_lookup :
    layerWidthsOf 10 [(true, [0,1]), (false, [1,2]), (true, [2,3])] = [1, 1] :=
  layerWidthsOf_rippleC 10 _ (some [2,3])
    (RippleC.toff (fun l hl => absurd hl (by simp))
      (RippleC.refront ⟨1, by simp, by simp, by omega⟩
        (RippleC.toff (fun l hl => ⟨2, by cases hl; simp, by simp, by omega⟩) RippleC.nil)))

end FormalRV.Shor.Program.Layering.Serial
