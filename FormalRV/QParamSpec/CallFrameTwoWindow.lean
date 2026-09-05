/-
  FormalRV.QParamSpec.CallFrameTwoWindow —
  ★★★★★★ **THE CALL RULE WITH A READ WINDOW AND A WRITE WINDOW.**

  `CellStep.ofCall` (`SpecTripleCallFrame.lean` §4) has ONE window `W`, doing three jobs at once:

    * `hcongr`  — what the callee may **read**;
    * `hframe`  — what it may **not disturb**;
    * `hpostW`  — what the caller may conclude about its post **inside** `W`
                  (and, through `ofCallCells`'s `hM`, what must come out of the callee's OWN
                  `ensures` cell list `Mc`).

  Reading and writing are not the same set, and conflating them is what stops a band a callee only
  READS from riding a call.  The measured instance is `spec powerProduct` (GE2021): its `ensures`
  names one wire, `|ppSpec(k,a,S)⟩_q[ppBase + S]`, and says NOTHING about the address band
  `q[addrBase, addrBase + k)` — but its body READS that band (`CX(addrBase, ppBase+1)`,
  `CCX(ppBase+S, addrBase+i, …)`).  Under one window the address wires are inside `W`, so
  `ofCallCells`'s `hM : ∀ p ∈ M, W p.1 → p ∈ Mc` demands that the caller's post cells on the
  address band be members of the callee's post list — and the row is silent, so the caller
  `ge2021Unlookup` cannot reach its own `ensures |a⟩_q[addrBase, addrBase+w)`.

  Here the two jobs are separated:

      W  — the READ window:  everything `π` may look at            (feeds `hcongr`)
      V  — the WRITE window: everything `π` may change             (feeds `hframe`, `hpostV`)

  and a cell in `W \ V` **RIDES**: its post value is read off the CALLER's pre `L`, not off the
  callee's post `Mc`.  `hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L` now covers it.

  ⚠⚠ **NO SECOND PROOF PATH.**  Three things enforce that, all machine-checked below:

    1. §3 states the density-matrix argument ONCE, as `CellStep.ofMeet` ("π sends every label
       meeting `L` to a label meeting `M`").  That argument is currently INLINED twice — in
       `CellStep.ofCall` and in `CellStep.ofFrame`, whose docstring says outright that it "re-runs
       `ofCall`'s density-matrix argument with a different `hmeet`".  `ofMeet` is that shared core,
       and `CellStep.ofFrame_via_ofMeet` (§3) shows the second consumer is an instance of it.
       ⚠ TODO for whoever may edit `SpecTripleCallFrame.lean`: MOVE `ofMeet` there and re-prove
       `ofCall`/`ofFrame` from it, deleting the two inlined copies.  This file cannot: that module
       is registered and rebuilding it is not available here.
    2. §5 proves, for each of the FOUR existing one-window rules, a corollary whose statement is
       copied VERBATIM and whose proof is the new rule at `V := W`; and then
       `@CellStep.ofCall = @CellStep.ofCall_via_ofCallRW := rfl` — an equation that type-checks
       ONLY IF the two statements are the same proposition.  So the one-window rules are
       *instances*, not competitors.
    3. `WindowLocalRW W W π = WindowLocal W π` is `rfl` (§1): the locality predicate is not a new
       predicate either, it is the old one with the second window opened up.

  ★ `V ⊆ W` is the intended discipline (a callee cannot write what it may not touch), and it is
  where the two-window predicate meets the one-window one: `WindowLocalRW.toWindowLocal` and
  `WindowLocalRW.ofGate` both need it.  It is NOT needed for the soundness of the call rule, so it
  is not carried there as a dead hypothesis — `CellStep.ofCallRW` is stated without it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.GateLocality

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CallFrame

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf outerOf_self outerOf_self_ne_zero
  conj_outerOf_of_basisAction)
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework.BaseCom (c_eval c_eval_smul c_eval_finset_sum)
open Matrix

/-! ## §1  `WindowLocalRW` — LOCALITY WITH THE READ AND THE WRITE WINDOW SEPARATED

`WindowLocal W π` (`SpecTripleCallFrame.lean` §8) is

    (∀ f f', (∀ q, W q → f q = f' q) → ∀ q, W q → π f q = π f' q) ∧ (∀ f q, ¬ W q → π f q = f q).

Opening the second window means: the congruence conclusion and the frame both move to `V`, while
the congruence HYPOTHESIS stays at `W`.  At `V := W` the two definitions are the same term — that
is `WindowLocalRW_self_eq_WindowLocal`, proved by `rfl`. -/

/-- `π` READS only wires in `W` and WRITES only wires in `V`: agreeing on `W` fixes `π` on `V`,
    and off `V` nothing moves. -/
def WindowLocalRW (W V : Nat → Prop) (π : BasisFn → BasisFn) : Prop :=
  (∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, V q → π f q = π f' q) ∧
  (∀ (f : BasisFn) (q : Nat), ¬ V q → π f q = f q)

/-- ★★ **THE ONE-WINDOW PREDICATE IS THE TWO-WINDOW ONE WITH `V := W`** — the same term, not an
    equivalent one.  Nothing in this file introduces a second notion of locality. -/
theorem WindowLocalRW_self_eq_WindowLocal (W : Nat → Prop) (π : BasisFn → BasisFn) :
    WindowLocalRW W W π = WindowLocal W π := rfl

/-- …read left to right. -/
theorem WindowLocal.toRW {W : Nat → Prop} {π : BasisFn → BasisFn} (h : WindowLocal W π) :
    WindowLocalRW W W π := h

/-- widening both windows.  ⚠ the new write window must stay inside the new read window: a wire
    that `π` never touches but that `V'` claims is only pinned by an agreement hypothesis, and the
    agreement hypothesis lives on `W'`. -/
theorem WindowLocalRW.mono {W V W' V' : Nat → Prop} {π : BasisFn → BasisFn}
    (h : WindowLocalRW W V π) (hWW : ∀ q, W q → W' q) (hVV : ∀ q, V q → V' q)
    (hV'W' : ∀ q, V' q → W' q) : WindowLocalRW W' V' π := by
  refine ⟨fun f f' hff q hq => ?_, fun f q hq => h.2 f q (fun hv => hq (hVV q hv))⟩
  by_cases hv : V q
  · exact h.1 f f' (fun r hr => hff r (hWW r hr)) q hv
  · rw [h.2 f q hv, h.2 f' q hv]; exact hff q (hV'W' q hq)

/-- ★ **NOTHING IS LOST**: a two-window local map is one-window local on its READ window.  This is
    the arrow that lets every existing rule consume an `RW` hypothesis, and it is the one place
    `V ⊆ W` is genuinely needed. -/
theorem WindowLocalRW.toWindowLocal {W V : Nat → Prop} {π : BasisFn → BasisFn}
    (h : WindowLocalRW W V π) (hsub : ∀ q, V q → W q) : WindowLocal W π :=
  WindowLocalRW.mono h (fun _ hq => hq) hsub (fun _ hq => hq)

/-- a map that is one-window local on the SMALLER window, seen through a wider read window. -/
theorem WindowLocalRW.ofWindowLocal {W V : Nat → Prop} {π : BasisFn → BasisFn}
    (h : WindowLocal V π) (hsub : ∀ q, V q → W q) : WindowLocalRW W V π :=
  ⟨fun f f' hff q hq => h.1 f f' (fun r hr => hff r (hsub r hr)) q hq, h.2⟩

/-- ★ the identity WRITES NOTHING — the empty write window is inhabited, so `V` is not forced to
    be `W` by vacuity. -/
theorem WindowLocalRW.id (W : Nat → Prop) : WindowLocalRW W (fun _ => False) id :=
  ⟨fun _ _ _ _ hq => absurd hq (fun h => h), fun _ _ _ => rfl⟩

/-- two calls on the SAME pair of windows compose.  ⚠ the middle step is the one that needs the
    frame: `π₁ f` and `π₁ f'` agree on all of `W`, not just on `V`, because off `V` they ARE `f`
    and `f'`. -/
theorem WindowLocalRW.comp {W V : Nat → Prop} {π1 π2 : BasisFn → BasisFn}
    (h1 : WindowLocalRW W V π1) (h2 : WindowLocalRW W V π2) :
    WindowLocalRW W V (fun f => π2 (π1 f)) := by
  refine ⟨fun f f' hff q hq => ?_, fun f q hq => ?_⟩
  · have hmid : ∀ r, W r → π1 f r = π1 f' r := by
      intro r hr
      by_cases hv : V r
      · exact h1.1 f f' hff r hv
      · rw [h1.2 f r hv, h1.2 f' r hv]; exact hff r hr
    exact h2.1 (π1 f) (π1 f') hmid q hq
  · show π2 (π1 f) q = f q
    rw [h2.2 (π1 f) q hq, h1.2 f q hq]

/-! ## §2  `gOut` — THE WRITE FOOTPRINT OF A `Gate`, THE DUAL OF `gIn`

`gIn P g` (`GateLocality.lean` §1) says every wire the gate TOUCHES satisfies `P`.  `gOut P g` says
every wire it WRITES satisfies `P` — so a `CX`'s control and a `CCX`'s two controls are exempt.
That asymmetry is exactly the powerProduct situation: the address band is read by controls only. -/

/-- every wire a gate WRITES satisfies `P`.  ⚠ controls are NOT written: `gOut P (CX c t) = P t`. -/
def gOut (P : Nat → Prop) : Gate → Prop
  | .I         => True
  | .X q       => P q
  | .CX _ t    => P t
  | .CCX _ _ c => P c
  | .seq g h   => gOut P g ∧ gOut P h

/-- ★★ **A GATE FIXES EVERY WIRE OUTSIDE ITS WRITE FOOTPRINT** — the frame half of `WindowLocalRW`
    for a `Gate` tree, at the WRITE window. -/
theorem applyNat_frame_gOut (P : Nat → Prop) :
    ∀ g : Gate, gOut P g → ∀ (f : BasisFn) (q : Nat), ¬ P q → Gate.applyNat g f q = f q := by
  intro g
  induction g with
  | I => intro _ _ _ _; rfl
  | X t =>
      intro h f q hq
      show update f t (!f t) q = f q
      exact update_neq _ _ _ _ (fun e => hq (by rw [e]; exact h))
  | CX c t =>
      intro h f q hq
      show update f t (xor (f t) (f c)) q = f q
      exact update_neq _ _ _ _ (fun e => hq (by rw [e]; exact h))
  | CCX a b c =>
      intro h f q hq
      show update f c (xor (f c) (f a && f b)) q = f q
      exact update_neq _ _ _ _ (fun e => hq (by rw [e]; exact h))
  | seq g h ihg ihh =>
      intro hs f q hq
      show Gate.applyNat h (Gate.applyNat g f) q = f q
      rw [ihh hs.2 _ q hq, ihg hs.1 f q hq]

theorem gOut_mono {P Q : Nat → Prop} (hPQ : ∀ q, P q → Q q) :
    ∀ g : Gate, gOut P g → gOut Q g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; exact hPQ _ h
  | CX c t => intro h; exact hPQ _ h
  | CCX a b c => intro h; exact hPQ _ h
  | seq g h ihg ihh => intro hs; exact ⟨ihg hs.1, ihh hs.2⟩

/-- the write footprint of a gate is inside its full footprint. -/
theorem gOut_of_gIn (P : Nat → Prop) : ∀ g : Gate, gIn P g → gOut P g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; exact h
  | CX c t => intro h; exact h.2
  | CCX a b c => intro h; exact h.2.2
  | seq g h ihg ihh => intro hs; exact ⟨ihg hs.1, ihh hs.2⟩

/-! ### `gOut` through the loop families — the same four combinators as `gIn`, minus the controls -/

theorem gOut_ascGate (P : Nat → Prop) (gt : Nat → Gate) :
    ∀ m, (∀ k, k < m → gOut P (gt k)) → gOut P (ascGate gt m) := by
  intro m
  induction m with
  | zero => intro _; trivial
  | succ t ih =>
      intro h
      exact ⟨ih (fun k hk => h k (by omega)), h t (by omega)⟩

theorem gOut_downGate (P : Nat → Prop) (gt : Nat → Gate) :
    ∀ (m : Nat) (seed : Gate), gOut P seed → (∀ k, k < m → gOut P (gt k)) →
      gOut P (downGate gt seed m) := by
  intro m
  induction m with
  | zero => intro seed hs _; exact hs
  | succ t ih =>
      intro seed hs h
      exact ih (Gate.seq seed (gt t)) ⟨hs, h t (by omega)⟩ (fun k hk => h k (by omega))

/-- ★★★ **A `CCX` LEVEL WRITES ONLY ITS TARGET BAND** — the two control bands are read-only.  This
    is the shape `powerProduct`'s body has, and the reason its address band can ride. -/
theorem gOut_ccxLevel (P : Nat → Prop) (ca cs da ds ta ts : Nat) :
    ∀ m, (∀ k, k < m → P (ta + ts * k)) → gOut P (ccxLevel ca cs da ds ta ts m) :=
  gOut_ascGate P (ccxCell ca cs da ds ta ts)

/-- a `CX` level writes only its target band. -/
theorem gOut_cxLevel (P : Nat → Prop) (ca cs ta ts : Nat) :
    ∀ m, (∀ k, k < m → P (ta + ts * k)) → gOut P (cxLevel ca cs ta ts m) :=
  gOut_ascGate P (cxCell ca cs ta ts)

/-- an `X` level writes its band. -/
theorem gOut_xLevel (P : Nat → Prop) (ta ts : Nat) :
    ∀ m, (∀ k, k < m → P (ta + ts * k)) → gOut P (xLevel ta ts m) :=
  gOut_ascGate P (xCell ta ts)

/-- ★★★★★ **THE LEAF**: a gate whose wires are all in `W` and whose TARGETS are all in `V` is
    `WindowLocalRW W V`.  `gIn` is discharged by `GateLocality` §1–§2; `gOut` by the combinators
    just above. -/
theorem WindowLocalRW.ofGate (W V : Nat → Prop) (hsub : ∀ q, V q → W q) (g : Gate)
    (hin : gIn W g) (hout : gOut V g) : WindowLocalRW W V (Gate.applyNat g) :=
  ⟨fun f f' hff q hq => (WindowLocal.ofGIn W g hin).1 f f' hff q (hsub q hq),
   fun f q hq => applyNat_frame_gOut V g hout f q hq⟩

/-! ## §3  ★★★★★★ `CellStep.ofMeet` — THE DENSITY ARGUMENT, STATED ONCE

⚠⚠ This is NOT a new proof path; it is the one both existing rules already contain.  `ofCall`
computes an `hmeet` from a window and a canonical callee state and then runs the basis expansion;
`ofFrame`'s own docstring says it "re-runs `ofCall`'s density-matrix argument with a different
`hmeet`".  Everything below the `hmeet` line is common, so it is stated once here and
`CellStep.ofFrame_via_ofMeet` (immediately after) shows the second consumer is an instance.

★ Content: `satCells` is stabilisation by `cellsProj`; a pair channel moves the basis expansion of
`ρ` label-wise; an entry whose two labels are not both met by `L` is `0` (`entries_of_stab`).  So
the ONLY thing that can be asked of `π` is what it does to the labels `L` admits. -/

/-- ★★★★★★ **`π` MAPS LABELS-MEETING-`L` TO LABELS-MEETING-`M` ⟹ `CellStep`.** -/
theorem CellStep.ofMeet {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (L M : List (Nat × Bool))
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hmeet : ∀ f : BasisFn, cellsInd L f = 1 → cellsInd M (π f) = 1) :
    CellStep dim C L M := by
  intro ρ hρ
  have hPL := cellsProj_mul_f_to_vec dim L hLdim
  have hPM := cellsProj_mul_f_to_vec dim M hMdim
  unfold satCells at hρ ⊢
  have hexp : c_eval C ρ = ∑ i, ∑ j,
      ρ i j • outerOf dim (π (labelOf dim i)) (π (labelOf dim j)) := by
    have hp : ∀ f g, c_eval C (outerOf dim f g) = outerOf dim (π f) (π g) := hpair
    conv_lhs => rw [expand_outerOf dim ρ]
    simp only [c_eval_finset_sum, c_eval_smul, hp]
  rw [hexp]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : cellsInd L (labelOf dim i) = 1 ∧ cellsInd L (labelOf dim j) = 1
  · rw [conj_outerOf_of_scalarAction dim _ _ hPM, hmeet _ hij.1, hmeet _ hij.2, star_one,
      one_mul, one_smul]
  · have hz : ρ i j = 0 := by
      have he := entries_of_stab dim _ _ hPL ρ hρ i j
      rw [star_cellsInd] at he
      rcases not_and_or.mp hij with hi | hj
      · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he; exact he
      · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he; exact he
    rw [hz, zero_smul, zero_smul]

/-- ⚠ **THE SECOND CONSUMER, VERBATIM.**  The statement is copied character for character from
    `CellStep.ofFrame` (`GateLocality.lean` §5); the proof is `ofMeet` plus its one-line `hmeet`.
    Pinned by `ofFrame_is_an_ofMeet_instance` below. -/
theorem CellStep.ofFrame_via_ofMeet {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop) (hloc : WindowLocal W π)
    (L : List (Nat × Bool)) (hLdim : ∀ p ∈ L, p.1 < dim)
    (hout : ∀ p ∈ L, ¬ W p.1) :
    CellStep dim C L L :=
  CellStep.ofMeet C π hpair L L hLdim hLdim (by
    intro f hf
    rw [cellsInd_eq_one_iff] at hf ⊢
    intro p hp
    rw [hloc.2 f p.1 (hout p hp)]
    exact hf p hp)

/-- ★★ the `rfl` that makes the previous theorem meaningful: it inhabits the SAME proposition as
    the shipped `CellStep.ofFrame`, so `ofMeet` really does subsume it. -/
theorem ofFrame_is_an_ofMeet_instance :
    @CellStep.ofFrame = @CellStep.ofFrame_via_ofMeet := rfl

/-! ## §4  ★★★★★★ THE TWO-WINDOW CALL RULE

The `hmeet` of §3, computed from TWO windows.  A caller state in `L` is a combination of labels `f`
meeting `L`; each such `f` agrees with the callee's canonical input `g₀` on the READ window `W`
(that is `hW` + `hpre` + `hg₀`, unchanged).  Then, per post cell `p`:

  * `V p.1` — `π f` and `π g₀` agree there (`hcongr`, from agreement on `W`), so the value is read
    off the callee's row: `hpostV`;
  * `¬ V p.1` — `π f p.1 = f p.1` (`hframe`), so the value is read off the CALLER's pre: `hpostF`.

The second bullet is the new one: it now fires on all of `W \ V`, where `ofCall` would have sent
the cell to `hpostW`.  ★ `V ⊆ W` is NOT needed for soundness and is therefore not a hypothesis. -/

/-- ★★★★★★ **THE READ/WRITE CALL RULE.**  `W` feeds `hcongr`; `V` feeds `hframe` and the post
    split.  Cells of the caller's post inside `W \ V` RIDE: they are discharged from `L`. -/
theorem CellStep.ofCallRW {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W V : Nat → Prop)
    (hcongr : ∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, V q → π f q = π f' q)
    (hframe : ∀ (f : BasisFn) (q : Nat), ¬ V q → π f q = f q)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostV : ∀ p ∈ M, V p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofMeet C π hpair L M hLdim hMdim (by
    intro f hf
    rw [cellsInd_eq_one_iff] at hf ⊢
    have hagree : ∀ q, W q → f q = g0 q := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := hW q hq
      rw [hf p (hpre p hp), hg0 p hp]
    intro p hp
    by_cases hv : V p.1
    · rw [hcongr f g0 hagree p.1 hv]; exact hpostV p hp hv
    · rw [hframe f p.1 hv]; exact hf p (hpostF p hp hv))

/-- `CellStep.ofCallRW` with the two locality halves bundled — the `RW` twin of
    `CellStep.ofCallLocal`. -/
theorem CellStep.ofCallRWLocal {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W V : Nat → Prop) (hloc : WindowLocalRW W V π)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostV : ∀ p ∈ M, V p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCallRW C π hpair W V hloc.1 hloc.2 L M Lpre g0 hLdim hMdim hW hpre hg0 hpostV hpostF

/-- ★★★★★★ **THE RULE A LINK ACTUALLY CITES.**  The callee's post is the cell list `Mc` that
    `specTriple_meets` hands back; the caller's post is drawn from `Mc` only where the callee
    WRITES (`hM` at `V`), and from the caller's own pre everywhere else (`hpostF` at `¬V`).

⚠ Compare `CellStep.ofCallCells`: there `hM` is quantified over `W p.1`, so a read-only band inside
the footprint had to be a member of the callee's `ensures`.  That is the demand no `spec` block
satisfies, and it is what this rule removes. -/
theorem CellStep.ofCallCellsRW {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W V : Nat → Prop) (hloc : WindowLocalRW W V π)
    (L M Lpre Mc : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hMc : ∀ p ∈ Mc, π g0 p.1 = p.2)
    (hM : ∀ p ∈ M, V p.1 → p ∈ Mc)
    (hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCallRWLocal C π hpair W V hloc L M Lpre g0 hLdim hMdim hW hpre hg0
    (fun p hp hv => hMc p (hM p hp hv)) hpostF

/-- ★★★★★★ **THE `ofRow` FORM**: the READ window is fixed to the wires the callee's `assumes`
    names, so `hW` disappears, and only the WRITE window `V` is left to choose.  This is the
    two-window rule a paper-lane link should cite. -/
theorem CellStep.ofRowRW {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (V : Nat → Prop)
    (L M Lpre Mc : List (Nat × Bool)) (g0 : BasisFn)
    (hloc : WindowLocalRW (fun q => ∃ p ∈ Lpre, p.1 = q) V π)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hMc : ∀ p ∈ Mc, π g0 p.1 = p.2)
    (hM : ∀ p ∈ M, V p.1 → p ∈ Mc)
    (hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCallCellsRW C π hpair (fun q => ∃ p ∈ Lpre, p.1 = q) V hloc L M Lpre Mc g0
    hLdim hMdim (fun _ hq => hq) hpre hg0 hMc hM hpostF

/-! ## §5  ★★★★★★ THE GENERALISATION COROLLARIES — `V := W` GIVES BACK THE SHIPPED RULES

Each theorem here has the statement of an EXISTING rule, copied verbatim, and a proof that is the
new rule at `V := W`.  Each is then pinned by an equation `@<shipped> = @<here> := rfl`, which
type-checks only if the two are literally the same proposition (`Eq` needs one type; the two
proofs are then equal by definitional proof irrelevance).  Together they say: this file does not
add a rule beside the old ones, it adds the rule the old ones are instances of.

⚠ `WindowLocal W π` is passed where `WindowLocalRW W W π` is expected — legal because they are the
same term (§1). -/

/-- the shipped `CellStep.ofCall`, proved from `ofCallRW`. -/
theorem CellStep.ofCall_via_ofCallRW {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop)
    (hcongr : ∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, W q → π f q = π f' q)
    (hframe : ∀ (f : BasisFn) (q : Nat), ¬ W q → π f q = f q)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostW : ∀ p ∈ M, W p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ W p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCallRW C π hpair W W hcongr hframe L M Lpre g0 hLdim hMdim hW hpre hg0 hpostW hpostF

/-- ★★★★★★ **THE GENERALISATION PROOF.**  `CellStep.ofCall` IS `CellStep.ofCallRW` at `V := W`. -/
theorem ofCall_is_ofCallRW_at_V_eq_W :
    @CellStep.ofCall = @CellStep.ofCall_via_ofCallRW := rfl

/-- the shipped `CellStep.ofCallLocal`, proved from `ofCallRWLocal`. -/
theorem CellStep.ofCallLocal_via_ofCallRWLocal {dim : Nat} (C : BaseCom dim)
    (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop) (hloc : WindowLocal W π)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostW : ∀ p ∈ M, W p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ W p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCallRWLocal C π hpair W W hloc L M Lpre g0 hLdim hMdim hW hpre hg0 hpostW hpostF

theorem ofCallLocal_is_ofCallRWLocal_at_V_eq_W :
    @CellStep.ofCallLocal = @CellStep.ofCallLocal_via_ofCallRWLocal := rfl

/-- the shipped `CellStep.ofCallCells`, proved from `ofCallCellsRW`. -/
theorem CellStep.ofCallCells_via_ofCallCellsRW {dim : Nat} (C : BaseCom dim)
    (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W : Nat → Prop) (hloc : WindowLocal W π)
    (L M Lpre Mc : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hMc : ∀ p ∈ Mc, π g0 p.1 = p.2)
    (hM : ∀ p ∈ M, W p.1 → p ∈ Mc)
    (hpostF : ∀ p ∈ M, ¬ W p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofCallCellsRW C π hpair W W hloc L M Lpre Mc g0 hLdim hMdim hW hpre hg0 hMc hM hpostF

/-- ★★★★★★ **THE SECOND GENERALISATION PROOF** — the rule the links actually cite. -/
theorem ofCallCells_is_ofCallCellsRW_at_V_eq_W :
    @CellStep.ofCallCells = @CellStep.ofCallCells_via_ofCallCellsRW := rfl

/-- the shipped `CellStep.ofRow`, proved from `ofRowRW`. -/
theorem CellStep.ofRow_via_ofRowRW {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π)
    (L M Lpre Mc : List (Nat × Bool)) (g0 : BasisFn)
    (hloc : WindowLocal (fun q => ∃ p ∈ Lpre, p.1 = q) π)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hMc : ∀ p ∈ Mc, π g0 p.1 = p.2)
    (hM : ∀ p ∈ M, (∃ q ∈ Lpre, q.1 = p.1) → p ∈ Mc)
    (hpostF : ∀ p ∈ M, ¬ (∃ q ∈ Lpre, q.1 = p.1) → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofRowRW C π hpair (fun q => ∃ p ∈ Lpre, p.1 = q) L M Lpre Mc g0 hloc
    hLdim hMdim hpre hg0 hMc hM hpostF

theorem ofRow_is_ofRowRW_at_V_eq_W :
    @CellStep.ofRow = @CellStep.ofRow_via_ofRowRW := rfl

/-! ## §6  ⚠ ANTI-VACUITY AND STRICTNESS

§5 shows the new rule is at least as strong.  This section shows it is STRICTLY stronger, on the
smallest instance of the powerProduct shape: a `CX` whose control is a read-only "address" wire and
whose target is the callee's output.  All of `ofCallCellsRW`'s hypotheses hold, the step is TRUE,
and `ofCallCells`'s `hM` — quantified over the READ window — is FALSE for the same data. -/

/-- ⚠ `gOut` does not see controls (that is the whole asymmetry)… -/
theorem gOut_ignores_controls : gOut (fun q => q = 1) (Gate.CX 0 1) := rfl

/-- …but it does see targets, so it is not vacuous. -/
theorem gOut_is_refutable : ¬ gOut (fun q => q < 3) (Gate.CX 0 5) := by
  intro h
  have h5 : (5 : Nat) < 3 := h
  omega

/-- ★★★★★★ **STRICTLY STRONGER.**  `dim = 2`, `C = CX 0 1`: the read window is `{0,1}`, the write
    window is `{1}`.  The callee's post `Mc = [(1,1)]` is silent about wire `0` — exactly as
    `spec powerProduct`'s `ensures` is silent about the address band — yet the caller's post
    `M = [(0,1),(1,1)]` names it, because it RIDES.  `ofCallCellsRW` proves the step; the shipped
    `ofCallCells`'s `hM` is false on this data, so it cannot. -/
theorem ofCallCellsRW_is_strictly_stronger_than_ofCallCells :
    ∃ (C : BaseCom 2) (π : BasisFn → BasisFn) (W V : Nat → Prop)
      (L M Lpre Mc : List (Nat × Bool)) (g0 : BasisFn),
      IsPairChannel 2 C π ∧ (∀ q, V q → W q) ∧ WindowLocalRW W V π ∧
      (∀ p ∈ L, p.1 < 2) ∧ (∀ p ∈ M, p.1 < 2) ∧
      (∀ q, W q → ∃ p ∈ Lpre, p.1 = q) ∧ (∀ p ∈ Lpre, p ∈ L) ∧ (∀ p ∈ Lpre, g0 p.1 = p.2) ∧
      (∀ p ∈ Mc, π g0 p.1 = p.2) ∧
      (∀ p ∈ M, V p.1 → p ∈ Mc) ∧ (∀ p ∈ M, ¬ V p.1 → p ∈ L) ∧
      CellStep 2 C L M ∧
      ¬ (∀ p ∈ M, W p.1 → p ∈ Mc) := by
  have hwt : Gate.WellTyped 2 (Gate.CX 0 1) := ⟨by omega, by omega, by omega⟩
  have hpair : IsPairChannel 2 (gateCom 2 (Gate.CX 0 1)) (Gate.applyNat (Gate.CX 0 1)) :=
    IsPairChannel.gateCom 2 _ hwt
  have hsub : ∀ q, q = 1 → q < 2 := by omega
  have hloc : WindowLocalRW (fun q => q < 2) (fun q => q = 1)
      (Gate.applyNat (Gate.CX 0 1)) :=
    WindowLocalRW.ofGate _ _ hsub (Gate.CX 0 1) ⟨by omega, by omega⟩ rfl
  have hLdim : ∀ p ∈ [((0 : Nat), true), (1, false)], p.1 < 2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  have hMdim : ∀ p ∈ [((0 : Nat), true), (1, true)], p.1 < 2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  have hW : ∀ q, q < 2 → ∃ p ∈ [((0 : Nat), true), (1, false)], p.1 = q := by
    intro q hq
    have hq2 : q = 0 ∨ q = 1 := by omega
    rcases hq2 with rfl | rfl
    · exact ⟨(0, true), by simp, rfl⟩
    · exact ⟨(1, false), by simp, rfl⟩
  have hg0 : ∀ p ∈ [((0 : Nat), true), (1, false)], (fun q => q == 0) p.1 = p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  have hMc : ∀ p ∈ [((1 : Nat), true)],
      Gate.applyNat (Gate.CX 0 1) (fun q => q == 0) p.1 = p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    decide
  have hM : ∀ p ∈ [((0 : Nat), true), (1, true)], p.1 = 1 → p ∈ [((1 : Nat), true)] := by
    intro p hp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absurd hv (by decide)
    · simp
  have hpostF : ∀ p ∈ [((0 : Nat), true), (1, true)], ¬ p.1 = 1 →
      p ∈ [((0 : Nat), true), (1, false)] := by
    intro p hp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp
    · exact absurd rfl hv
  refine ⟨gateCom 2 (Gate.CX 0 1), Gate.applyNat (Gate.CX 0 1), (fun q => q < 2), (fun q => q = 1),
    [(0, true), (1, false)], [(0, true), (1, true)], [(0, true), (1, false)], [(1, true)],
    (fun q => q == 0), hpair, hsub, hloc, hLdim, hMdim, hW, (fun _ hp => hp), hg0, hMc, hM,
    hpostF, ?_, ?_⟩
  · exact CellStep.ofCallCellsRW (gateCom 2 (Gate.CX 0 1)) (Gate.applyNat (Gate.CX 0 1)) hpair
      (fun q => q < 2) (fun q => q = 1) hloc [(0, true), (1, false)] [(0, true), (1, true)]
      [(0, true), (1, false)] [(1, true)] (fun q => q == 0) hLdim hMdim hW (fun _ hp => hp)
      hg0 hMc hM hpostF
  · intro h
    have hmem := h (0, true) (by simp) (by decide)
    simp at hmem

#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocalRW_self_eq_WindowLocal
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocal.toRW
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocalRW.mono
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocalRW.toWindowLocal
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocalRW.ofWindowLocal
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocalRW.id
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocalRW.comp
#verify_clean FormalRV.QParamSpec.CallFrame.applyNat_frame_gOut
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_mono
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_of_gIn
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_ascGate
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_downGate
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_ccxLevel
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_cxLevel
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_xLevel
#verify_clean FormalRV.QParamSpec.CallFrame.WindowLocalRW.ofGate
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofMeet
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofFrame_via_ofMeet
#verify_clean FormalRV.QParamSpec.CallFrame.ofFrame_is_an_ofMeet_instance
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCallRW
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCallRWLocal
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCallCellsRW
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofRowRW
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCall_via_ofCallRW
#verify_clean FormalRV.QParamSpec.CallFrame.ofCall_is_ofCallRW_at_V_eq_W
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCallLocal_via_ofCallRWLocal
#verify_clean FormalRV.QParamSpec.CallFrame.ofCallLocal_is_ofCallRWLocal_at_V_eq_W
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofCallCells_via_ofCallCellsRW
#verify_clean FormalRV.QParamSpec.CallFrame.ofCallCells_is_ofCallCellsRW_at_V_eq_W
#verify_clean FormalRV.QParamSpec.CallFrame.CellStep.ofRow_via_ofRowRW
#verify_clean FormalRV.QParamSpec.CallFrame.ofRow_is_ofRowRW_at_V_eq_W
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_ignores_controls
#verify_clean FormalRV.QParamSpec.CallFrame.gOut_is_refutable
#verify_clean FormalRV.QParamSpec.CallFrame.ofCallCellsRW_is_strictly_stronger_than_ofCallCells

end FormalRV.QParamSpec.CallFrame
