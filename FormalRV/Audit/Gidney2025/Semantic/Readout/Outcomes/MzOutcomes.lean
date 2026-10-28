import FormalRV.Audit.Gidney2025.Semantic.Composition.SemanticProof
import FormalRV.QParamSpec.QParam.QParamBridge
import FormalRV.QParamSpec.Hoare
import FormalRV.QParamSpec.Basis.Arithmetic.MxLCFold

/-!
# The Born column of `mzDescending`

The parsed row of `mzDescending` in `Gidney2025.prog` carries the outcome clause

    outcomes  Pr[ c[cb, cb + W) = x ] = 1

and `specTriple` does not read it: `SemanticProof.mzDescending_correct` proves the state half only. This
module proves the other half, `mzDescending_outcomes`: the record band reads `x` with probability one, at
every width, stride, base and slot. It models one trip as `mzAct` and the descending sweep as the fold
`mzFold`, proves the channel through `mzCell` and `mzChain`, and binds the result to the parsed row
(`gMzDescOutRow_is_gMzDescendingReq`).

## Why it is tractable

An `outcomes` line needs the one-sided support `P * ρ = ρ`, where an `ensures` needs `P * ρ * Pᴴ = ρ`; the
docstring of `djC_outcomes` makes the same point. The measurement here is deterministic, so unlike a
released ancilla the channel is pure: `mzInto_channel_pureOf` says one trip sends a basis state `f` to
`update (update f (cb+k) (f (base+stride*k))) (base+stride*k) false` (the slot takes the bit, the wire goes
to `|0⟩`), provided the slot was clean. So the whole loop is a fold of basis functions, and three lemmas
suffice:

    mzFold_slot_above   slots at or above the trip count are untouched (so each trip's
                        precondition holds when it runs)
    mzFold_wire_above   the same for the qubit wires; this is where `0 < stride` is used
    mzFold_slot         slot `cb+i` ends holding `f (base + stride*i)`

`c_eval_loop_basis` does not apply: its `hcell` demands the cell channel at every input, and
`mzInto_channel_pureOf` needs the record slot clean. The invariant has to be carried, so the channel section
carries it through the common Hoare range rule.

## Section map

- §1 one trip and the fold (`mzAct`, `mzFold`);
- §2 the three fold lemmas above;
- §3 the channel, a fold of deterministic trips (`mzCell`, `mzChain`, `mzDescending_outcomes`);
- §V anti-vacuity: the separation and the stride are both used;
- §6 the ledger binding `gMzDescOutRow`, which makes the Born column visible to the corpus survey.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.MzOutcomes

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell writeCell_pair_pureOf)
open FormalRV.Framework.BaseCom
open FormalRV.Audit.Gidney2025.SemanticProof
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix

/-! ## §1 One trip, and the fold -/

/-- trip `k`: the slot takes the wire's bit, the wire goes to `|0⟩`. -/
def mzAct (base stride cb k : Nat) (g : BasisFn) : BasisFn :=
  update (update g (cb + k) (g (base + stride * k))) (base + stride * k) false

/-- the whole descending sweep, on basis functions. -/
def mzFold (base stride cb : Nat) (W : Nat) (f : BasisFn) : BasisFn :=
  (List.range W).foldl (fun g k => mzAct base stride cb k g) f

theorem mzFold_succ (base stride cb W : Nat) (f : BasisFn) :
    mzFold base stride cb (W + 1) f
      = mzAct base stride cb W (mzFold base stride cb W f) := by
  unfold mzFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## §2 The three facts

All three are stated inside a fixed total width `N`, because the separation hypothesis the
`.prog`'s `requires` supplies is itself bounded (`∀ a b < W`). -/

theorem mzFold_slot_above (base stride cb N : Nat)
    (hsep : ∀ a b : Nat, a < N → b < N → base + stride * a ≠ cb + b) :
    ∀ (W : Nat), W ≤ N → ∀ (f : BasisFn) (i : Nat), W ≤ i → i < N →
      mzFold base stride cb W f (cb + i) = f (cb + i) := by
  intro W
  induction W with
  | zero => intro _ f i _ _; rfl
  | succ M ih =>
      intro hM f i hi hiN
      rw [mzFold_succ]
      show update (update _ (cb + M) _) (base + stride * M) false (cb + i) = _
      rw [update_neq _ _ _ _ (fun he => hsep M i (by omega) hiN he.symm),
          update_neq _ _ _ _ (by omega : cb + i ≠ cb + M)]
      exact ih (by omega) f i (by omega) hiN

theorem mzFold_wire_above (base stride cb N : Nat) (hst : 0 < stride)
    (hsep : ∀ a b : Nat, a < N → b < N → base + stride * a ≠ cb + b) :
    ∀ (W : Nat), W ≤ N → ∀ (f : BasisFn) (i : Nat), W ≤ i → i < N →
      mzFold base stride cb W f (base + stride * i) = f (base + stride * i) := by
  intro W
  induction W with
  | zero => intro _ f i _ _; rfl
  | succ M ih =>
      intro hM f i hi hiN
      rw [mzFold_succ]
      show update (update _ (cb + M) _) (base + stride * M) false (base + stride * i) = _
      have hne : base + stride * i ≠ base + stride * M := by
        intro he
        exact absurd (Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel he)) (by omega)
      rw [update_neq _ _ _ _ hne,
          update_neq _ _ _ _ (fun he => hsep i M hiN (by omega) he)]
      exact ih (by omega) f i (by omega) hiN

/-- **THE SLOT ENDS HOLDING THE WIRE'S ORIGINAL BIT.** -/
theorem mzFold_slot (base stride cb N : Nat) (hst : 0 < stride)
    (hsep : ∀ a b : Nat, a < N → b < N → base + stride * a ≠ cb + b) :
    ∀ (W : Nat), W ≤ N → ∀ (f : BasisFn) (i : Nat), i < W →
      mzFold base stride cb W f (cb + i) = f (base + stride * i) := by
  intro W
  induction W with
  | zero => intro _ _ i hi; omega
  | succ M ih =>
      intro hM f i hi
      rw [mzFold_succ]
      show update (update _ (cb + M) _) (base + stride * M) false (cb + i) = _
      rw [update_neq _ _ _ _ (fun he => hsep M i (by omega) (by omega) he.symm)]
      by_cases hiM : i = M
      · subst hiM
        rw [update_eq]
        exact mzFold_wire_above base stride cb N hst hsep i (by omega) f i (le_refl i) (by omega)
      · rw [update_neq _ _ _ _ (by omega : cb + i ≠ cb + M)]
        exact ih (by omega) f i (by omega)

/-! ## §3 The channel — a fold of deterministic trips

One trip is `writeCell j r ⨾ writeCell r j`, whose channel is `writeCell_pair_pureOf`.  Its
precondition is that the RECORD SLOT is clean, which §2's `mzFold_slot_above` supplies at every
step — that is the invariant `c_eval_loop_basis` cannot carry. -/

noncomputable def mzCell (dim base stride cb k : Nat) : BaseCom dim :=
  Com.useq (writeCell dim (base + stride * k) (cb + k))
           (writeCell dim (cb + k) (base + stride * k))

/-- The existing ascending command fold used by the shipped lowering. -/
noncomputable abbrev mzChain (dim base stride cb : Nat) : Nat → BaseCom dim :=
  FormalRV.QParam.ExE.comAsc (mzCell dim base stride cb)

theorem mzDescChan (dim base stride cb N : Nat) (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < N → base + stride * k < dim) (hcd : cb + N ≤ dim)
    (hsep : ∀ a b : Nat, a < N → b < N → base + stride * a ≠ cb + b) :
    ∀ (W : Nat), W ≤ N → ∀ (f : BasisFn), (∀ i : Nat, i < N → f (cb + i) = false) →
      c_eval (mzChain dim base stride cb W) (pureOf dim f)
        = pureOf dim (mzFold base stride cb W f) := by
  intro W hW f hf
  have h := FormalRV.QParamSpec.Hoare.Triple.range
    (mzCell dim base stride cb)
    (fun k ρ ↦ ρ = pureOf dim (mzFold base stride cb k f)) W (fun k hk ↦
      FormalRV.QParamSpec.Hoare.Triple.exactState (by
        rw [mzFold_succ]
        have hclean : mzFold base stride cb k f (cb + k) = false := by
          rw [mzFold_slot_above base stride cb N hsep k (by omega) f k
            (le_refl k) (by omega)]
          exact hf k (by omega)
        exact writeCell_pair_pureOf dim (base + stride * k) (cb + k)
          (hwd k (by omega)) (by omega)
          (fun he ↦ hsep k k (by omega) (by omega) he.symm) _ hclean))
  rw [← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl] at h
  exact h _ rfl

/-! ## §4 The Born column

The record band's projector STABILISES the final state one-sidedly (§2's value lemma, wire by
wire), so the read collapses to the trace, which is `1`. -/

theorem mz_outcomes_pin :
    gMzDescendingReq.outcomes
      = Outcomes.prCmp (Band.range Space.c (SExpr.var "cb")
          ((SExpr.var "cb").add (SExpr.var "W"))) (SExpr.var "x") CmpOp.eq (SExpr.lit 1) := rfl

/-- a basis state is stabilised by the projector that agrees with it. -/
theorem proj_pureOf (dim q : Nat) (hq : q < dim) (b : Bool) (f : BasisFn) (hf : f q = b) :
    BaseUCom.proj q dim b * pureOf dim f = pureOf dim f := by
  show BaseUCom.proj q dim b * (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [← Matrix.mul_assoc, f_to_vec_proj_eq dim q hq b f hf]
  rfl

/-- the parsed RECORD band, as wires.  `Band.wires` adds `Ctx.recBase` for a `c`-space band,
while the gadget's own `cb` is already an ABSOLUTE slot index (`toBaseCom`'s `.measure` arm does
not shift the record), so the two line up exactly when `recBase = 0`. -/
theorem mz_c_wires (de : DefEnv) (F : Nat) (c : Ctx) (W cb : Nat)
    (hW : SExpr.evalF de F c (SExpr.var "W") = ((W : Nat) : ℂ))
    (hcb : SExpr.evalF de F c (SExpr.var "cb") = ((cb : Nat) : ℂ))
    (hRec : c.recBase = 0) :
    (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add (SExpr.var "W"))).wires de F c
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb W := by
  have hhi : SExpr.evalF de F c ((SExpr.var "cb").add (SExpr.var "W"))
      = ((cb + W : Nat) : ℂ) := evalF_add_nat de F c _ _ cb W hcb hW
  simp only [Band.wires, FormalRV.QParamSpec.QParamSpec.Bridge.recWires, hRec,
    beq_self_eq_true, if_pos, valN_toN hcb, valN_toN hhi, Nat.add_sub_cancel_left,
    Nat.zero_add]

/-- **`mzDescending`'s BORN COLUMN.**  The record band reads `x` with probability `1`,
at every width, stride, base and slot the block's `requires` admits. -/
theorem mzDescending_outcomes (de : DefEnv) (F : Nat) (c : Ctx)
    (dim W base stride cb x : Nat)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    (hW : SExpr.evalF de F (c.withVar "x" ((x : Nat) : ℂ)) (SExpr.var "W") = ((W : Nat) : ℂ))
    (hcb : SExpr.evalF de F (c.withVar "x" ((x : Nat) : ℂ)) (SExpr.var "cb") = ((cb : Nat) : ℂ))
    (hx : toN (SExpr.evalF de F (c.withVar "x" ((x : Nat) : ℂ)) (SExpr.var "x")) = x)
    (hRec : (c.withVar "x" ((x : Nat) : ℂ)).recBase = 0) :
    specOutcomes gMzDescendingReq de F (c.withVar "x" ((x : Nat) : ℂ)) dim
      (c_eval (mzChain dim base stride cb W) (pureOf dim (mzEnc base stride W x))) := by
  set cx : Ctx := c.withVar "x" ((x : Nat) : ℂ) with hcx
  -- the input's record band is clean, because `mzEnc` writes only the strided qubit band
  have hclean : ∀ i : Nat, i < W → mzEnc base stride W x (cb + i) = false :=
    fun i hi => mzEnc_offBand base stride W x cb i hi hsep
  -- the channel
  have hchan : c_eval (mzChain dim base stride cb W) (pureOf dim (mzEnc base stride W x))
      = pureOf dim (mzFold base stride cb W (mzEnc base stride W x)) :=
    mzDescChan dim base stride cb W hst hwd hcd hsep W (le_refl W) _ hclean
  -- the record slot `cb+i` ends holding bit `i` of `x`
  have hval : ∀ i : Nat, i < W →
      mzFold base stride cb W (mzEnc base stride W x) (cb + i) = Nat.testBit x i := by
    intro i hi
    rw [mzFold_slot base stride cb W hst hsep W (le_refl W) _ i hi]
    exact writeBits_stride_at base stride x hst W (fun _ => false) i hi
  -- …so the band projector stabilises the final state, one-sidedly
  have hsupp : bandProj dim (FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb W)
      (fun j => Nat.testBit x j)
      * pureOf dim (mzFold base stride cb W (mzEnc base stride W x))
      = pureOf dim (mzFold base stride cb W (mzEnc base stride W x)) :=
    FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support _ cb W _
      (fun i hi => proj_pureOf dim (cb + i) (by omega) _ _ (hval i hi))
  unfold specOutcomes
  rw [mz_outcomes_pin]
  show CmpOp.relR CmpOp.eq (bandReadsProb dim
      ((Band.range Space.c (SExpr.var "cb")
        ((SExpr.var "cb").add (SExpr.var "W"))).wires de F cx)
      (toN (SExpr.evalF de F cx (SExpr.var "x")))
      (c_eval (mzChain dim base stride cb W) (pureOf dim (mzEnc base stride W x)))).re
    (SExpr.evalF de F cx (SExpr.lit 1)).re
  -- `pureOf` is declared TWICE (`Corpus/Rail` and `CircTwoRailBridge`); `trace_pureOf` is
  --   stated over the second, the goal carries the first.  They are DEFEQ, so a `have` takes it
  --   and `rw` then matches syntactically -- the same trick §3 of `ModAddBackRow` needed.
  have htr : Matrix.trace (pureOf dim (mzFold base stride cb W (mzEnc base stride W x))) = 1 :=
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf dim _
  rw [hx, mz_c_wires de F cx W cb hW hcb hRec, hchan,
      bandReadsProb_of_support dim _ _ _ hsupp, htr]
  simp [CmpOp.relR, SExpr.evalF]

/-! ## §V ANTI-VACUITY — the separation and the stride are both spent

`hsep` is spent in ALL THREE lemmas (it is what keeps a trip's qubit write off the record band),
and `0 < stride` in exactly one — `mzFold_wire_above`, where two trips' wires must be distinct.
At `stride = 0` every trip writes the SAME wire and §2's third lemma is false. -/

section AntiVacuity

/-- CONTROL.  At `stride = 0` the two trips collide, so `mzFold_wire_above` cannot hold: trip `0`
writes wire `base`, and trip `1` would read it back already zeroed. -/
example (base cb : Nat) (f : BasisFn) :
    mzAct base 0 cb 0 f (base + 0 * 0) = false := by
  show update (update f (cb + 0) _) (base + 0 * 0) false (base + 0 * 0) = false
  rw [update_eq]

/-- CONTROL.  …whereas at a positive stride trip `0` leaves trip `1`'s wire alone. -/
example (base cb : Nat) (f : BasisFn)
    (hsep : ∀ a b : Nat, a < 2 → b < 2 → base + 3 * a ≠ cb + b) :
    mzFold base 3 cb 1 f (base + 3 * 1) = f (base + 3 * 1) :=
  mzFold_wire_above base 3 cb 2 (by omega) hsep 1 (by omega) f 1 (le_refl 1) (by omega)

end AntiVacuity

/-! ## §6 The ledger binding

The survey scans for a `<stem>_outcomes` theorem only in files that are IN the corpus set, and
that set is one directory plus every file carrying a `qparmspec_def`.  Without this the Born
column above is proved and INVISIBLE — the same rule that `ModAddBackRow` §8 records for the state
column. -/

qparmspec_def gMzDescOutRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "mzDescending"

theorem gMzDescOutRow_is_gMzDescendingReq : gMzDescOutRow = gMzDescendingReq := rfl

end FormalRV.Audit.Gidney2025.MzOutcomes
