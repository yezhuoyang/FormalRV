import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupTableLoop
import FormalRV.Examples.MeasAdder.Proof
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Audit.Semantic.Shared.Lookup.PhaseAction
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseCell

/-!
# `powerProductRelease`'s cell and body as an `MxLC` ledger

This module gives the semantics of `powerProductRelease`, Gidney's measurement-based AND-uncompute, as an
`MxLC` mixture ledger. One cell per power-product ancilla is

  H(ppBase + S + 2^(k-1-i))
  measure (ppBase + S + 2^(k-1-i)) ↦ c[slot]
  when c[slot]:
    CZ(ppBase + S, addrBase + k - 1 - i)
    X(ppBase + S + 2^(k-1-i))

and `MxLC_relCell` states it, from `MeasAdderState.mxInto_chan_mixture`, whose `when`-body prefix must fix
every scaled basis state (`cphase_fixes_smul_pureOf`). The module gives generic `MxLC` loop rules, flat and
variable-width (`MxLC_loop`, `MxLC_loopVar`), the measured phase as one ledger (`MxLC_relMeasPhase`), and
the trailing pure loops (`relUndo`, `relUndo_pure`). `PPReleaseLowering` shows that the parsed body lowers
to the command described here.

## Notes

The `.prog`'s `CZ` lowers to `controlled_Rz`, not to `BaseUCom.CZ`: `Circ.CZ a b` is `.ctrl a (.Rz b 0)`,
which takes `Circ.toBaseCom`'s controlled-phase arm, so the fixup hypothesis is discharged by
`CircMzFragment.cphase_channel_pureOf`. The AND constraint `f c = f a && f b` that
`measANDUncompute_perfect` needs for coherence is not needed here: on a single basis state the released
ancilla lands at `|0⟩` in both branches and the phases are global, and `lookupPP`'s `assumes` is a basis
state.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseCell`.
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

/-! ## §1.  The fixup fixes every scaled basis state. -/

/-- the `when`-body's phase half is diagonal, so it returns every scaled basis state unchanged —
`mxInto_chan_mixture`'s one hypothesis, discharged for the term the `.prog` actually lowers to. -/
theorem cphase_fixes_smul_pureOf (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (lam : ℝ) (z : ℂ) (g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz a b lam) : BaseCom dim)
        (z • pureOf dim g) = z • pureOf dim g := by
  -- `pureOf` is declared twice (`Corpus/Rail` and `CircTwoRailBridge`); they are the same term,
  --   so the shipped lemma transports by an ascribed `have`, not by `rw`.
  have hfix : c_eval (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz a b lam) : BaseCom dim)
      (pureOf dim g) = pureOf dim g :=
    FormalRV.Shor.ProgramAdapters.CircMzFragment.cphase_channel_pureOf dim a b ha hb hab lam g
  rw [c_eval_smul, hfix]

/-! ## §2.  The cell, as an `MxLC`. -/

/-- **The release cell returns its ancilla to `|0⟩`, at the cost of one record bit.**

The output is a mixture over that bit — which is what `bandMix … 1` is — and the qubit register
lands on `update f anc false` in both branches.  This is the ledger `lookupPP`'s row consumes. -/
theorem MxLC_relCell (dim a b anc slot : Nat) (hanc : anc < dim) (hslot : slot < dim)
    (hne : anc ≠ slot) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (lam : ℝ) :
    MxLC dim slot 1 (relCell dim a b anc slot lam) (fun f => update f anc false) := by
  intro f hf
  have hfs : f slot = false := by simpa using! hf 0 (by omega)
  have hmix := mxInto_chan_mixture dim anc slot
    hanc hslot hne (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz a b lam))
    (fun z g => cphase_fixes_smul_pureOf dim a b ha hb hab lam z g) f hfs
  refine Eq.trans hmix ?_
  show _ = ((1 : ℂ) / 2) • (bandMix dim slot 0 (update f anc false)
      + bandMix dim slot 0 (update (update f anc false) (slot + 0) true))
  show _ = ((1 : ℂ) / 2) • (pureOf dim (update f anc false)
      + pureOf dim (update (update f anc false) (slot + 0) true))
  rw [Nat.add_zero, smul_add]
  exact add_comm _ _

/-! ## §3.  Generic `MxLC` loop rules — flat and variable-width.

`Corpus/MeasAdder/Proof.MxLC_revLoop` is the only loop rule in the tree and it is welded to the
measured adder's own `vMInt`/`vRevSeg` actions.  `powerProductRelease` needs two things it cannot
give: an arbitrary per-cell action, and — for the outer loop — blocks whose record bands have
different widths (outer trip `i` releases `2^(k-1-i) - 1` cells, so the width shrinks with `i`).

Both are proved here from `MxLC_seq'`, and both are generic: nothing below mentions `lookupPP`.
⇒ They belong upstream next to `MxLC`; they are here because that file is frozen for this session. -/

/-- **The variable-width `MxLC` loop rule.**  Block `i` owns the record band
`[base + wsum w i, base + wsum w i + w i)`; the loop owns their concatenation. -/
theorem MxLC_loopVar {dim : Nat} (Bw base : Nat) (hBw : Bw ≤ base)
    (w : Nat → Nat) (blk : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn) :
    ∀ m : Nat,
      (∀ i, i < m → MxLC dim (base + wsum w i) (w i) (blk i) (act i)) →
      (∀ i, i < m → Frames Bw (act i)) →
      MxLC dim base (wsum w m)
        ((List.range m).foldl (fun acc i => Com.useq acc (blk i)) Com.cskip)
        (actFold act m) := by
  intro m
  induction m with
  | zero => intro _ _ f _; rfl
  | succ m ih =>
      intro hblk hframe
      have hstep : (List.range (m+1)).foldl (fun acc i => Com.useq acc (blk i)) Com.cskip
          = Com.useq ((List.range m).foldl (fun acc i => Com.useq acc (blk i)) Com.cskip)
              (blk m) := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hstep]
      exact FormalRV.Examples.MeasAdder.MxLC_seq' Bw base (wsum w m) (w m)
        (wsum w (m+1)) _ _ (actFold act m) (act m) hBw rfl
        (ih (fun i hi => hblk i (by omega)) (fun i hi => hframe i (by omega)))
        (hblk m (by omega))
        (Frames_actFold m (fun i hi => hframe i (by omega))) (hframe m (by omega))

/-- the flat case — every block one record bit wide. -/
theorem MxLC_loop {dim : Nat} (Bw base : Nat) (hBw : Bw ≤ base)
    (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn) (m : Nat)
    (hcell : ∀ i, i < m → MxLC dim (base + i) 1 (cell i) (act i))
    (hframe : ∀ i, i < m → Frames Bw (act i)) :
    MxLC dim base m
        ((List.range m).foldl (fun acc i => Com.useq acc (cell i)) Com.cskip)
        (actFold act m) := by
  have hw : ∀ n, wsum (fun _ => 1) n = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => show wsum (fun _ => 1) n + 1 = n + 1; rw [ih]
  have := MxLC_loopVar Bw base hBw (fun _ => 1) cell act m
    (fun i hi => by rw [hw i]; exact hcell i hi) hframe
  rwa [hw m] at this

/-! ## §4.  The whole measured phase of `powerProductRelease`, as one `MxLC`.

    for 0 ≤ i < k:
      for 1 ≤ S < 2^(k-1-i):
        <release cell>

The inner loop's length shrinks with `i` (`2^(k-1-i) - 1` cells), which is exactly why §3's rule is
variable-width.  The record band the whole phase owns is the concatenation, of total width

    Σ_{i<k} (2^(k-1-i) - 1)  =  2^k - k - 1  =  toffLk(k)

— the width `Gidney2025.prog` declares on the gadget (`c: cb + 2^k - k - 1`). -/

theorem MxLC_relInnerBlk (dim k addrBase ppBase i sbase : Nat) (lam : ℝ)
    (hBw : ppBase + 2 ^ k ≤ sbase) (hpp : ppBase + 2 ^ k ≤ dim)
    (haddr : addrBase + k ≤ ppBase) (hsdim : sbase + (2 ^ (k - 1 - i) - 1) ≤ dim)
    (hik : i < k) :
    MxLC dim sbase (2 ^ (k - 1 - i) - 1) (relInnerBlk dim k addrBase ppBase i sbase lam)
      (relInnerAct ppBase k i) := by
  have hpow : ∀ s, s < 2 ^ (k - 1 - i) - 1 →
      ppBase + (1 + s) + 2 ^ (k - 1 - i) < ppBase + 2 ^ k := by
    intro s hs
    have h1 : 2 ^ (k - 1 - i) + 2 ^ (k - 1 - i) ≤ 2 ^ k := by
      have : (2:Nat) ^ (k - 1 - i) * 2 ≤ 2 ^ k := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  refine MxLC_loop (ppBase + 2 ^ k) sbase hBw _ _ (2 ^ (k - 1 - i) - 1)
    (fun s hs => ?_) (fun s hs => ?_)
  · have hp := hpow s hs
    exact MxLC_relCell dim (ppBase + (1 + s)) (addrBase + (k - 1 - i))
      (ppBase + (1 + s) + 2 ^ (k - 1 - i)) (sbase + s)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) lam
  · have hp := hpow s hs
    exact Frames_update_false _ _ (by omega)

/-! ### §4b.  The outer loop, and the band width the `.prog` declares. -/

/-- **The measured phase returns every power-product ancilla to `|0⟩`,
owning exactly the record band the artifact declares.** -/
theorem MxLC_relMeasPhase (dim k addrBase ppBase cb : Nat) (lam : ℝ)
    (hpp : ppBase + 2 ^ k ≤ dim) (haddr : addrBase + k ≤ ppBase)
    (hcb : ppBase + 2 ^ k ≤ cb) (hcbd : cb + (2 ^ k - k - 1) ≤ dim) :
    MxLC dim cb (wsum (relW k) k) (relMeasPhase dim k addrBase ppBase cb lam)
      (actFold (relInnerAct ppBase k) k) := by
  have hmono : ∀ i, i < k → wsum (relW k) i + relW k i ≤ wsum (relW k) k := by
    intro i hi
    have h1 := wsum_relW k (i+1) (by omega)
    have h2 := wsum_relW_full k
    -- omega cannot do `2^n ≥ n+1`; supply it.
    have h3 : k - i - 1 < 2 ^ (k - i - 1) := by
      exact Nat.lt_two_pow_self
    have h4 : k - (i+1) = k - i - 1 := by omega
    rw [h4] at h1
    show wsum (relW k) (i+1) ≤ wsum (relW k) k
    omega
  refine MxLC_loopVar (ppBase + 2 ^ k) cb hcb (relW k) _ _ k (fun i hi => ?_) (fun i hi => ?_)
  · refine MxLC_relInnerBlk dim k addrBase ppBase i (cb + wsum (relW k) i) lam
      (by omega) hpp haddr ?_ hi
    have := hmono i hi
    have := wsum_relW_full k
    show cb + wsum (relW k) i + (2 ^ (k - 1 - i) - 1) ≤ dim
    show cb + wsum (relW k) i + relW k i ≤ dim
    omega
  · refine Frames_actFold _ (fun s hs => Frames_update_false _ _ ?_)
    have h1 : 2 ^ (k - 1 - i) + 2 ^ (k - 1 - i) ≤ 2 ^ k := by
      have : (2:Nat) ^ (k - 1 - i) * 2 ≤ 2 ^ k := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega

/-! ### §4c.  The trailing pure loops, and the whole gadget.

    for 0 ≤ i < k: CX(addrBase + i, ppBase + 2^i)
    X(ppBase)

These undo `powerProduct`'s own prefix.  They measure nothing, and a pure gadget is an `MxLC` of
record width `0` — so they compose onto the measured phase with `MxLC_seq'` at `k := 0`, with no
new machinery. -/

/-- a pure gadget on the right of an `MxLC`.  (`MxLC_pure_seq` in `Corpus/MeasAdder/Proof` is the
mirror image — pure on the left — and does not cover this.) -/
theorem MxLC_pure_right {dim : Nat} (Bw base m : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (hBw : Bw ≤ base)
    (ha : MxLC dim base m A Fa)
    (hb : ∀ f, c_eval B (pureOf dim f) = pureOf dim (Fb f))
    (hFa : Frames Bw Fa) (hFb : Frames Bw Fb) :
    MxLC dim base m (Com.useq A B) (fun f => Fb (Fa f)) :=
  FormalRV.Examples.MeasAdder.MxLC_seq' Bw base m 0 m A B Fa Fb hBw (by omega)
    ha (fun f _ => hb f) hFa hFb

/-- a loop of pure cells is pure. -/
theorem pure_loop {dim : Nat} (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn) :
    ∀ (m : Nat),
      (∀ i, i < m → ∀ f, c_eval (cell i) (pureOf dim f) = pureOf dim (act i f)) →
      ∀ (f : BasisFn),
        c_eval ((List.range m).foldl (fun acc i => Com.useq acc (cell i)) Com.cskip) (pureOf dim f)
          = pureOf dim (actFold act m f) := by
  intro m
  induction m with
  | zero => intro _ f; rfl
  | succ m ih =>
      intro h f
      have hstep : (List.range (m+1)).foldl (fun acc i => Com.useq acc (cell i)) Com.cskip
          = Com.useq ((List.range m).foldl (fun acc i => Com.useq acc (cell i)) Com.cskip)
              (cell m) := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hstep]
      show c_eval (cell m) (c_eval _ (pureOf dim f)) = _
      rw [ih (fun i hi => h i (by omega)) f, h m (by omega)]
      rfl

theorem relUndo_pure (dim k addrBase ppBase : Nat) (hpp : ppBase + 2 ^ k ≤ dim)
    (haddr : addrBase + k ≤ ppBase) (f : BasisFn) :
    c_eval (relUndo dim k addrBase ppBase) (pureOf dim f)
      = pureOf dim (relUndoAll k addrBase ppBase f) := by
  have hone : (1:Nat) ≤ 2 ^ k := Nat.one_le_two_pow
  have hcell : ∀ i, i < k → ∀ g,
      c_eval (Com.embedU (BaseUCom.CNOT (addrBase + i) (ppBase + 2 ^ i)))
        (pureOf dim g) = pureOf dim (relUndoAct addrBase ppBase i g) := by
    intro i hi g
    have h2 : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
    have hone_i : (1:Nat) ≤ 2 ^ i := Nat.one_le_two_pow
    have hc : addrBase + i < dim := by omega
    have ht : ppBase + 2 ^ i < dim := by omega
    have hne : addrBase + i ≠ ppBase + 2 ^ i := by omega
    exact c_eval_cx_pure dim (addrBase + i) (ppBase + 2 ^ i) hc ht hne g
  show c_eval (Com.embedU (BaseUCom.X ppBase)) (c_eval _ (pureOf dim f)) = _
  rw [pure_loop _ (relUndoAct addrBase ppBase) k hcell f,
    c_eval_x_pure dim ppBase (by omega) _]
  rfl

/-! ### §4d.  The whole `powerProductRelease`, as one `MxLC`. -/

/-- **`powerProductRelease` returns the whole power-product register to `|0⟩`,
owning exactly the `2^k - k - 1` record bits the artifact declares.**

The measured phase (§4b) clears every AND ancilla into a mixture over its own record band; the two
trailing loops (§4c) undo `powerProduct`'s prefix and measure nothing.  This is the ledger
`lookupPP`'s row consumes for its third stage. -/
theorem MxLC_ppRelease (dim k addrBase ppBase cb : Nat) (lam : ℝ)
    (hpp : ppBase + 2 ^ k ≤ dim) (haddr : addrBase + k ≤ ppBase)
    (hcb : ppBase + 2 ^ k ≤ cb) (hcbd : cb + (2 ^ k - k - 1) ≤ dim) :
    MxLC dim cb (wsum (relW k) k) (ppReleaseCom dim k addrBase ppBase cb lam)
      (fun f => relUndoAll k addrBase ppBase (actFold (relInnerAct ppBase k) k f)) := by
  refine MxLC_pure_right (ppBase + 2 ^ k) cb (wsum (relW k) k) _ _ _ _ hcb
    (MxLC_relMeasPhase dim k addrBase ppBase cb lam hpp haddr hcb hcbd)
    (fun f => relUndo_pure dim k addrBase ppBase hpp haddr f)
    ?_ (Frames_relUndoAll k addrBase ppBase haddr)
  refine Frames_actFold k (fun i hi => Frames_actFold (2 ^ (k - 1 - i) - 1)
    (fun s hs => Frames_update_false (ppBase + 2 ^ k) _ ?_))
  have h1 : 2 ^ (k - 1 - i) + 2 ^ (k - 1 - i) ≤ 2 ^ k := by
    have : (2:Nat) ^ (k - 1 - i) * 2 ≤ 2 ^ k := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-! ## §4.  What remains of `powerProductRelease`.

Done here: the cell, which is the piece that carries the measurement and was the reason this stage
was costed as a fresh lane.  It turned out to be reuse: `mxInto_chan_mixture` is exactly the
`H ; measure ↦ slot ; when slot : (fixup ; X anc)` shape, and its one hypothesis is discharged by
`cphase_channel_pureOf` because the `.prog`'s `CZ` lowers to `controlled_Rz`.

Remaining:
  * the double loop over `(i, S)` — `MxLC_seq'` / `MxLC_revLoop` (`Corpus/MeasAdder/Proof`) are the
    fold rules; the record slot of trip `(i, S)` is `cb + (2^i - 1)*2^(k-i) - i + (S-1)`, and the
    spelling is load-bearing (the `.prog` comment at `Gidney2025.prog:2100` records that
    `normE` folds `(2^i - 1)*2^(k-i)` to `cb` at the first trip and refuses the arithmetically
    identical `2^k - 2^(k-i)`).
  * the two trailing pure loops (`CX(addrBase+i, ppBase+2^i)`, `X(ppBase)`) — `MxLC_pure_seq`.
  * the lowering of the whole gadget, and then `lookupPP`'s assembly.
-/

#verify_clean FormalRV.Audit.Gidney2025.PPRelease.cphase_fixes_smul_pureOf
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.MxLC_relCell
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.Frames_actFold
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.MxLC_loopVar
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.MxLC_loop
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.Frames_update_false
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.MxLC_relInnerBlk
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.wsum_relW
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.wsum_relW_full
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.MxLC_relMeasPhase
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.MxLC_pure_right
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pure_loop
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.relUndo_pure
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.Frames_relUndoAct
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.Frames_relUndoAll
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.MxLC_ppRelease

end FormalRV.Audit.Gidney2025.PPRelease
