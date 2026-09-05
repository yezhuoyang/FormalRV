/-
  FormalRV.Audit.Gidney2025.Semantic.PPReleaseCell —
  ★★★★★★ **STEP 4 OF `lookupPP`: `powerProductRelease`'s CELL, AS AN `MxLC` LEDGER.**

  The release is Gidney's measurement-based AND-uncompute, one cell per power-product ancilla:

      H(ppBase + S + 2^(k-1-i))
      measure (ppBase + S + 2^(k-1-i)) ↦ c[slot]
      when c[slot]:
        CZ(ppBase + S, addrBase + k - 1 - i)
        X(ppBase + S + 2^(k-1-i))

  ── WHAT MAKES THIS TRACTABLE, AND IT IS ALL REUSE ───────────────────────────
  `MeasAdderState.mxInto_chan_mixture` is EXACTLY this shape already — measured ancilla `j`,
  record slot `s`, and an arbitrary `when`-body prefix `Pc` subject to one hypothesis: that `Pc`
  FIXES every scaled basis state.  A `CZ` is diagonal, so it does.

  ⚠ AND THE `.prog`'s `CZ` LOWERS TO `controlled_Rz`, NOT TO `BaseUCom.CZ`.  `Circ.CZ a b` is
  DEFINED as `.ctrl a (.Rz b 0)` (`QParam/GateLang.lean:484`), which takes `Circ.toBaseCom`'s
  special controlled-phase arm — the 5-leaf `controlled_Rz` term.  So the fixup hypothesis is
  discharged by `CircMzFragment.cphase_channel_pureOf`, the lemma for the term that is actually
  emitted, and NOT by anything about `BaseUCom.CZ`.

  ★ THE AND CONSTRAINT IS NOT NEEDED HERE, AND THAT IS WORTH SAYING.  `MeasuredANDUncompute`'s
  `measANDUncompute_perfect` needs `f c = f a && f b` because it preserves COHERENCE across a
  superposition.  On a single basis state the released ancilla lands at `|0⟩` in BOTH branches
  whatever it held, and the phases are global.  `lookupPP`'s `assumes` is a basis state, so the
  weaker fact is the right one — and it is the one `MxLC` is stated in.
-/
import FormalRV.Audit.Gidney2025.Semantic.LookupTableLoop
import FormalRV.Examples.MeasAdder.Proof
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment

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

/-! ## §1.  THE FIXUP FIXES EVERY SCALED BASIS STATE. -/

/-- ★ the `when`-body's phase half is DIAGONAL, so it returns every scaled basis state unchanged —
`mxInto_chan_mixture`'s one hypothesis, discharged for the term the `.prog` actually lowers to. -/
theorem cphase_fixes_smul_pureOf (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (lam : ℝ) (z : ℂ) (g : Nat → Bool) :
    c_eval (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz a b lam) : BaseCom dim)
        (z • pureOf dim g) = z • pureOf dim g := by
  -- ⚠ `pureOf` is declared TWICE (`Corpus/Rail` and `CircTwoRailBridge`); they are the SAME term,
  --   so the shipped lemma transports by an ascribed `have`, not by `rw`.
  have hfix : c_eval (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz a b lam) : BaseCom dim)
      (pureOf dim g) = pureOf dim g :=
    FormalRV.Shor.ProgramAdapters.CircMzFragment.cphase_channel_pureOf dim a b ha hb hab lam g
  rw [c_eval_smul, hfix]

/-! ## §2.  THE CELL, AS AN `MxLC`. -/

/-- one release cell: `H anc ; measure anc ↦ slot ; when slot : (CZ a b ; X anc)`. -/
noncomputable def relCell (dim a b anc slot : Nat) (lam : ℝ) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H anc))
    (Com.useq (Com.meas anc (Com.embedU (BaseUCom.X slot)) Com.cskip)
      (Com.meas slot
        (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz a b lam))
          (Com.embedU (BaseUCom.X anc)))
        Com.cskip))

/-- ★★★★★★★ **THE RELEASE CELL RETURNS ITS ANCILLA TO `|0⟩`, AT THE COST OF ONE RECORD BIT.**

The output is a MIXTURE over that bit — which is what `bandMix … 1` is — and the qubit register
lands on `update f anc false` in both branches.  This is the ledger `lookupPP`'s row consumes. -/
theorem MxLC_relCell (dim a b anc slot : Nat) (hanc : anc < dim) (hslot : slot < dim)
    (hne : anc ≠ slot) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (lam : ℝ) :
    MxLC dim slot 1 (relCell dim a b anc slot lam) (fun f => update f anc false) := by
  intro f hf
  have hfs : f slot = false := by simpa using hf 0 (by omega)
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


/-! ## §3.  ★★★★★★ GENERIC `MxLC` LOOP RULES — flat and VARIABLE-WIDTH.

`Corpus/MeasAdder/Proof.MxLC_revLoop` is the only loop rule in the tree and it is welded to the
measured adder's own `vMInt`/`vRevSeg` actions.  `powerProductRelease` needs two things it cannot
give: an ARBITRARY per-cell action, and — for the outer loop — blocks whose record bands have
DIFFERENT WIDTHS (outer trip `i` releases `2^(k-1-i) - 1` cells, so the width SHRINKS with `i`).

Both are proved here from `MxLC_seq'`, and both are generic: nothing below mentions `lookupPP`.
⇒ They belong upstream next to `MxLC`; they are here because that file is frozen for this session. -/

/-- the accumulated basis action of the first `m` blocks. -/
def actFold (act : Nat → BasisFn → BasisFn) : Nat → BasisFn → BasisFn
  | 0,     f => f
  | m + 1, f => act m (actFold act m f)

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

/-- ★★★★★★★ **THE VARIABLE-WIDTH `MxLC` LOOP RULE.**  Block `i` owns the record band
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

/-- ★ the flat case — every block one record bit wide. -/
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

/-! ## §4.  ★★★★★★★ THE WHOLE MEASURED PHASE OF `powerProductRelease`, AS ONE `MxLC`.

    for 0 ≤ i < k:
      for 1 ≤ S < 2^(k-1-i):
        <release cell>

The inner loop's LENGTH SHRINKS with `i` (`2^(k-1-i) - 1` cells), which is exactly why §3's rule is
variable-width.  The record band the whole phase owns is the concatenation, of total width

    Σ_{i<k} (2^(k-1-i) - 1)  =  2^k - k - 1  =  toffLk(k)

— the width `70_Gidney2025.prog` declares on the gadget (`c: cb + 2^k - k - 1`). -/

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

/-! ### §4b.  THE OUTER LOOP, AND THE BAND WIDTH THE `.prog` DECLARES. -/

/-- outer trip `i` releases `2^(k-1-i) - 1` cells — the width SHRINKS with `i`. -/
def relW (k i : Nat) : Nat := 2 ^ (k - 1 - i) - 1

/-- ★ **THE PREFIX SUM, IN ADDITIVE FORM** — stated as `+` so no ℕ-subtraction appears in the
induction.  ⚠ `2^(k-1-m)` doubling to `2^(k-m)` is where `m < k` is spent. -/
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

/-- ★ …hence the whole measured phase owns exactly `2^k - k - 1` record bits — `toffLk(k)`, the
width `70_Gidney2025.prog` declares on the gadget (`c: cb + 2^k - k - 1`). -/
theorem wsum_relW_full (k : Nat) : wsum (relW k) k + 1 + k = 2 ^ k := by
  have h := wsum_relW k k (le_refl k)
  rwa [Nat.sub_self, pow_zero] at h

/-- the whole measured phase of `powerProductRelease`. -/
noncomputable def relMeasPhase (dim k addrBase ppBase cb : Nat) (lam : ℝ) : BaseCom dim :=
  (List.range k).foldl
    (fun acc i => Com.useq acc
      (relInnerBlk dim k addrBase ppBase i (cb + wsum (relW k) i) lam)) Com.cskip

/-- ★★★★★★★★ **THE MEASURED PHASE RETURNS EVERY POWER-PRODUCT ANCILLA TO `|0⟩`,
OWNING EXACTLY THE RECORD BAND THE ARTIFACT DECLARES.** -/
theorem MxLC_relMeasPhase (dim k addrBase ppBase cb : Nat) (lam : ℝ)
    (hpp : ppBase + 2 ^ k ≤ dim) (haddr : addrBase + k ≤ ppBase)
    (hcb : ppBase + 2 ^ k ≤ cb) (hcbd : cb + (2 ^ k - k - 1) ≤ dim) :
    MxLC dim cb (wsum (relW k) k) (relMeasPhase dim k addrBase ppBase cb lam)
      (actFold (relInnerAct ppBase k) k) := by
  have hmono : ∀ i, i < k → wsum (relW k) i + relW k i ≤ wsum (relW k) k := by
    intro i hi
    have h1 := wsum_relW k (i+1) (by omega)
    have h2 := wsum_relW_full k
    -- ⚠ omega cannot do `2^n ≥ n+1`; supply it.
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

/-! ### §4c.  THE TRAILING PURE LOOPS, AND THE WHOLE GADGET.

    for 0 ≤ i < k: CX(addrBase + i, ppBase + 2^i)
    X(ppBase)

These undo `powerProduct`'s own prefix.  They MEASURE NOTHING, and a pure gadget IS an `MxLC` of
record width `0` — so they compose onto the measured phase with `MxLC_seq'` at `k := 0`, with no
new machinery. -/

/-- ★ a pure gadget on the right of an `MxLC`.  (`MxLC_pure_seq` in `Corpus/MeasAdder/Proof` is the
mirror image — pure on the LEFT — and does not cover this.) -/
theorem MxLC_pure_right {dim : Nat} (Bw base m : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (hBw : Bw ≤ base)
    (ha : MxLC dim base m A Fa)
    (hb : ∀ f, c_eval B (pureOf dim f) = pureOf dim (Fb f))
    (hFa : Frames Bw Fa) (hFb : Frames Bw Fb) :
    MxLC dim base m (Com.useq A B) (fun f => Fb (Fa f)) :=
  FormalRV.Examples.MeasAdder.MxLC_seq' Bw base m 0 m A B Fa Fb hBw (by omega)
    ha (fun f _ => hb f) hFa hFb

/-- ★ a loop of PURE cells is pure. -/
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

/-! ### §4d.  ★★★★★★★★ THE WHOLE `powerProductRelease`, AS ONE `MxLC`. -/

theorem Frames_relUndoAct (Bw addrBase ppBase i : Nat)
    (hw : ppBase + 2 ^ i < Bw) (ha : addrBase + i < Bw) :
    Frames Bw (relUndoAct addrBase ppBase i) := by
  intro g s b hs
  show update (update g s b) (ppBase + 2 ^ i)
        (xor ((update g s b) (ppBase + 2 ^ i)) ((update g s b) (addrBase + i)))
      = update (update g (ppBase + 2 ^ i) (xor (g (ppBase + 2 ^ i)) (g (addrBase + i)))) s b
  have h1 : (update g s b) (ppBase + 2 ^ i) = g (ppBase + 2 ^ i) := by
    show (if ppBase + 2 ^ i = s then b else g (ppBase + 2 ^ i)) = _
    rw [if_neg (by omega)]
  have h2 : (update g s b) (addrBase + i) = g (addrBase + i) := by
    show (if addrBase + i = s then b else g (addrBase + i)) = _
    rw [if_neg (by omega)]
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
    rw [if_neg (by omega)]
  rw [hread]
  exact FormalRV.Framework.update_comm _ s ppBase b _ (by omega)

/-- the gadget, as one command. -/
noncomputable def ppReleaseCom (dim k addrBase ppBase cb : Nat) (lam : ℝ) : BaseCom dim :=
  Com.useq (relMeasPhase dim k addrBase ppBase cb lam) (relUndo dim k addrBase ppBase)

/-- ★★★★★★★★ **`powerProductRelease` RETURNS THE WHOLE POWER-PRODUCT REGISTER TO `|0⟩`,
OWNING EXACTLY THE `2^k - k - 1` RECORD BITS THE ARTIFACT DECLARES.**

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

/-! ## §4.  WHAT REMAINS OF `powerProductRelease`.


DONE here: the CELL, which is the piece that carries the measurement and was the reason this stage
was costed as a fresh lane.  It turned out to be reuse: `mxInto_chan_mixture` is exactly the
`H ; measure ↦ slot ; when slot : (fixup ; X anc)` shape, and its one hypothesis is discharged by
`cphase_channel_pureOf` because the `.prog`'s `CZ` lowers to `controlled_Rz`.

REMAINING:
  * the DOUBLE LOOP over `(i, S)` — `MxLC_seq'` / `MxLC_revLoop` (`Corpus/MeasAdder/Proof`) are the
    fold rules; the record slot of trip `(i, S)` is `cb + (2^i - 1)*2^(k-i) - i + (S-1)`, and the
    ⚠ SPELLING IS LOAD-BEARING (the `.prog` comment at `70_Gidney2025.prog:2100` records that
    `normE` folds `(2^i - 1)*2^(k-i)` to `cb` at the first trip and REFUSES the arithmetically
    identical `2^k - 2^(k-i)`).
  * the two trailing pure loops (`CX(addrBase+i, ppBase+2^i)`, `X(ppBase)`) — `MxLC_pure_seq`.
  * the LOWERING of the whole gadget, and then `lookupPP`'s assembly.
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
