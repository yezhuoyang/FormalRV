import FormalRV.Audit.Semantic.Shared.Lookup.PhaseAction

/-!
# `powerProductRelease`'s cell and body as an `MxLC` ledger: the part that reads no program

The declarations of `FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.PPReleaseCell` that read no
program: `relCell`, `wsum`, `Frames_actFold`, `Frames_update_false`, `relInnerCell`, `relInnerBlk`,
`relInnerAct`, `relW` and 9 more. Gidney2025, Gidney2025Fixed, GidneyEkera2021 and Pinnacle use them.
`FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.PPReleaseCell` keeps the rest.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.PPRelease

open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail (pureOf c_eval_x_pure c_eval_cx_pure)
open FormalRV.Examples.MeasAdder (MxLC MxLC_seq')
open FormalRV.Examples.MeasAdder.Spec (Frames)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Framework (update update_comm)
open FormalRV.Examples.MeasAdder.Spec (bandMix mxInto_chan_mixture)
open FormalRV.Framework.BaseCom (c_eval c_eval_smul)

/-! ## §2.  The cell, as an `MxLC`. -/

/-- one release cell: `H anc ; measure anc ↦ slot ; when slot : (CZ a b ; X anc)`. -/
noncomputable def relCell (dim a b anc slot : Nat) (lam : ℝ) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H anc))
    (Com.useq (Com.meas anc (Com.embedU (BaseUCom.X slot)) Com.cskip)
      (Com.meas slot
        (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz a b lam))
          (Com.embedU (BaseUCom.X anc)))
        Com.cskip))

/-! ## §3.  Generic `MxLC` loop rules — flat and variable-width.

`Corpus/MeasAdder/Proof.MxLC_revLoop` is the only loop rule in the tree and it is welded to the
measured adder's own `vMInt`/`vRevSeg` actions.  `powerProductRelease` needs two things it cannot
give: an arbitrary per-cell action, and — for the outer loop — blocks whose record bands have
different widths (outer trip `i` releases `2^(k-1-i) - 1` cells, so the width shrinks with `i`).

Both are proved here from `MxLC_seq'`, and both are generic: nothing below mentions `lookupPP`.
⇒ They belong upstream next to `MxLC`; they are here because that file is frozen for this session. -/

/-- prefix sum of the block widths. -/
def wsum (w : Nat → Nat) : Nat → Nat
  | 0     => 0
  | m + 1 => wsum w m + w m

theorem Frames_actFold {Bw : Nat} {act : Nat → BasisFn → BasisFn} :
    ∀ m, (∀ i, i < m → Frames Bw (act i)) → Frames Bw (actFold act m) := by
  intro m
  induction m with
  | zero => intro _ g s b _; rfl
  | succ m ih =>
      intro h g s b hs
      show act m (actFold act m (update g s b)) = update (act m (actFold act m g)) s b
      rw [ih (fun i hi => h i (by omega)) g s b hs, h m (by omega) _ s b hs]

/-! ## §4.  The whole measured phase of `powerProductRelease`, as one `MxLC`.

    for 0 ≤ i < k:
      for 1 ≤ S < 2^(k-1-i):
        <release cell>

The inner loop's length shrinks with `i` (`2^(k-1-i) - 1` cells), which is exactly why §3's rule is
variable-width.  The record band the whole phase owns is the concatenation, of total width

    Σ_{i<k} (2^(k-1-i) - 1)  =  2^k - k - 1  =  toffLk(k)

— the width `Gidney2025.prog` declares on the gadget (`c: cb + 2^k - k - 1`). -/

/-- releasing one ancilla clears it; that action frames anything above the qubit register. -/
theorem Frames_update_false (Bw q : Nat) (hq : q < Bw) :
    Frames Bw (fun f => update f q false) := by
  intro g s b hs
  show update (update g s b) q false = update (update g q false) s b
  exact FormalRV.Framework.update_comm g s q b false (by omega)

/-- the `s`-th cell of outer trip `i` (the loop is written `for 1 ≤ S`, so trip `s` is `S = 1+s`). -/
noncomputable def relInnerCell (dim k addrBase ppBase i sbase s : Nat) (lam : ℝ) : BaseCom dim :=
  relCell dim (ppBase + (1 + s)) (addrBase + (k - 1 - i))
    (ppBase + (1 + s) + 2 ^ (k - 1 - i)) (sbase + s) lam

/-- the whole inner loop of outer trip `i`. -/
noncomputable def relInnerBlk (dim k addrBase ppBase i sbase : Nat) (lam : ℝ) : BaseCom dim :=
  (List.range (2 ^ (k - 1 - i) - 1)).foldl
    (fun acc s => Com.useq acc (relInnerCell dim k addrBase ppBase i sbase s lam)) Com.cskip

/-- its basis action: every ancilla of trip `i` returns to `|0⟩`. -/
noncomputable def relInnerAct (ppBase k i : Nat) : BasisFn → BasisFn :=
  actFold (fun s f => update f (ppBase + (1 + s) + 2 ^ (k - 1 - i)) false)
    (2 ^ (k - 1 - i) - 1)

/-! ### §4b.  The outer loop, and the band width the `.prog` declares. -/

/-- outer trip `i` releases `2^(k-1-i) - 1` cells — the width shrinks with `i`. -/
def relW (k i : Nat) : Nat := 2 ^ (k - 1 - i) - 1

/-- **The prefix sum, in additive form** — stated as `+` so no ℕ-subtraction appears in the
induction.  `2^(k-1-m)` doubling to `2^(k-m)` is where `m < k` is spent. -/
theorem wsum_relW (k : Nat) : ∀ m : Nat, m ≤ k →
    wsum (relW k) m + 2 ^ (k - m) + m = 2 ^ k := by
  intro m
  induction m with
  | zero => intro _; show 0 + 2 ^ k + 0 = 2 ^ k; omega
  | succ m ih =>
      intro hm
      have hmk : m < k := by omega
      have hdbl : 2 ^ (k - m) = 2 * 2 ^ (k - 1 - m) := by
        rw [← pow_succ']
        congr 1
        omega
      have hone : 1 ≤ 2 ^ (k - 1 - m) := Nat.one_le_two_pow
      have hprev := ih (by omega)
      show wsum (relW k) m + relW k m + 2 ^ (k - (m + 1)) + (m + 1) = 2 ^ k
      have hks : k - (m + 1) = k - 1 - m := by omega
      rw [hks]
      show wsum (relW k) m + (2 ^ (k - 1 - m) - 1) + 2 ^ (k - 1 - m) + (m + 1) = 2 ^ k
      omega

/-- …hence the whole measured phase owns exactly `2^k - k - 1` record bits — `toffLk(k)`, the
width `Gidney2025.prog` declares on the gadget (`c: cb + 2^k - k - 1`). -/
theorem wsum_relW_full (k : Nat) : wsum (relW k) k + 1 + k = 2 ^ k := by
  have h := wsum_relW k k (le_refl k)
  rwa [Nat.sub_self, pow_zero] at h

/-- the whole measured phase of `powerProductRelease`. -/
noncomputable def relMeasPhase (dim k addrBase ppBase cb : Nat) (lam : ℝ) : BaseCom dim :=
  (List.range k).foldl
    (fun acc i => Com.useq acc
      (relInnerBlk dim k addrBase ppBase i (cb + wsum (relW k) i) lam)) Com.cskip

/-! ### §4c.  The trailing pure loops, and the whole gadget.

    for 0 ≤ i < k: CX(addrBase + i, ppBase + 2^i)
    X(ppBase)

These undo `powerProduct`'s own prefix.  They measure nothing, and a pure gadget is an `MxLC` of
record width `0` — so they compose onto the measured phase with `MxLC_seq'` at `k := 0`, with no
new machinery. -/

/-- the undo loop's per-trip action. -/
noncomputable def relUndoAct (addrBase ppBase : Nat) : Nat → BasisFn → BasisFn :=
  fun i f => update f (ppBase + 2 ^ i) (xor (f (ppBase + 2 ^ i)) (f (addrBase + i)))

/-- the two trailing loops, as one command. -/
noncomputable def relUndo (dim k addrBase ppBase : Nat) : BaseCom dim :=
  Com.useq
    ((List.range k).foldl
      (fun acc i => Com.useq acc
        (Com.embedU (BaseUCom.CNOT (addrBase + i) (ppBase + 2 ^ i)))) Com.cskip)
    (Com.embedU (BaseUCom.X ppBase))

/-- …and its basis action. -/
noncomputable def relUndoAll (k addrBase ppBase : Nat) : BasisFn → BasisFn :=
  fun f => update (actFold (relUndoAct addrBase ppBase) k f) ppBase
             (!(actFold (relUndoAct addrBase ppBase) k f ppBase))

/-! ### §4d.  The whole `powerProductRelease`, as one `MxLC`. -/

theorem Frames_relUndoAct (Bw addrBase ppBase i : Nat)
    (hw : ppBase + 2 ^ i < Bw) (ha : addrBase + i < Bw) :
    Frames Bw (relUndoAct addrBase ppBase i) := by
  intro g s b hs
  show update (update g s b) (ppBase + 2 ^ i)
        (xor ((update g s b) (ppBase + 2 ^ i)) ((update g s b) (addrBase + i)))
      = update (update g (ppBase + 2 ^ i) (xor (g (ppBase + 2 ^ i)) (g (addrBase + i)))) s b
  have h1 : (update g s b) (ppBase + 2 ^ i) = g (ppBase + 2 ^ i) := by
    show (if ppBase + 2 ^ i = s then b else g (ppBase + 2 ^ i)) = _
    rw [ite_eq_right (by omega)]
  have h2 : (update g s b) (addrBase + i) = g (addrBase + i) := by
    show (if addrBase + i = s then b else g (addrBase + i)) = _
    rw [ite_eq_right (by omega)]
  rw [h1, h2]
  exact FormalRV.Framework.update_comm g s (ppBase + 2 ^ i) b _ (by omega)

theorem Frames_relUndoAll (k addrBase ppBase : Nat) (haddr : addrBase + k ≤ ppBase) :
    Frames (ppBase + 2 ^ k) (relUndoAll k addrBase ppBase) := by
  have hfold : Frames (ppBase + 2 ^ k) (actFold (relUndoAct addrBase ppBase) k) := by
    refine Frames_actFold k (fun i hi => ?_)
    have h2 : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
    exact Frames_relUndoAct (ppBase + 2 ^ k) addrBase ppBase i (by omega)
      (Nat.lt_of_lt_of_le (by omega : addrBase + i < addrBase + k)
        (le_trans haddr (Nat.le_add_right _ _)))
  intro g s b hs
  have hone : (1:Nat) ≤ 2 ^ k := Nat.one_le_two_pow
  show update (actFold (relUndoAct addrBase ppBase) k (update g s b)) ppBase
        (!(actFold (relUndoAct addrBase ppBase) k (update g s b) ppBase))
      = update (update (actFold (relUndoAct addrBase ppBase) k g) ppBase
          (!(actFold (relUndoAct addrBase ppBase) k g ppBase))) s b
  rw [hfold g s b hs]
  have hread : (update (actFold (relUndoAct addrBase ppBase) k g) s b) ppBase
      = actFold (relUndoAct addrBase ppBase) k g ppBase := by
    show (if ppBase = s then b else _) = _
    rw [ite_eq_right (by omega)]
  rw [hread]
  exact FormalRV.Framework.update_comm _ s ppBase b _ (by omega)

/-- the gadget, as one command. -/
noncomputable def ppReleaseCom (dim k addrBase ppBase cb : Nat) (lam : ℝ) : BaseCom dim :=
  Com.useq (relMeasPhase dim k addrBase ppBase cb lam) (relUndo dim k addrBase ppBase)

end FormalRV.Audit.Gidney2025.PPRelease
