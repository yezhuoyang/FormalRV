/-
  FormalRV.Audit.Gidney2025.Semantic.ConstAdders — **`addConstNoCarry` AND `conditionalAddPNC`,
  LOWERED.**

  These are the two gadgets `gLoop2Step` is built from, and each is a three-line conjugation:

      addConstNoCarry(W, d, cb)      = prepConst(W,d)      ; gidneyAddNoCarry(W,cb) ; prepConst(W,d)
      conditionalAddPNC(W, f, p, cb) = prepMaskedP(W,p,f)  ; gidneyAddNoCarry(W,cb) ; prepMaskedP(W,p,f)

  Every part is already lowered — `Semantic/PrepGadgets.lean` for the two preps (landing on
  `Arithmetic/ModularAdder/`'s own `prepareConstRead` / `prepareMaskedConstRead`) and
  `Semantic/MeasAdderShared.lean` for the adder (built from `MeasAdderLegacy.prog`'s `fpCell` and
  `relCom`).  So this file is assembly: three rewrites each, no new circuit reasoning.

  ⚠ **OFFSET `0`, AND THAT IS NOT A RESTRICTION HERE.**  `PrepGadgets`' lowerings are stated at
  offset `0` because the `Gate` they land on carries ABSOLUTE wire indices, and `gateCom` has no
  shifted form.  That is the right frame for these gadgets: `gLoop2Step` supplies the offset
  OUTSIDE them, with `@ shift(dlogBase)`, which is a `Circ.embed` and is applied by `toBaseCom`'s
  own `off` accumulator.

  ⚠ **FUEL IS MEASURED, NOT GUESSED.**  The body is `seq A (seq B C)`, so at top `F+23` the three
  parts land at `F+21`, `F+20`, `F+20` — pinned by `rfl` before anything was built on it.  The
  offsets are what they are because `gidneyAddNoCarry` itself needs `F+20` (its `Meas*Rev` cells
  are seven `Circ` levels deep, and a symbolic fuel stalls where a numeral would reduce to `0`).

  ⚠ These are LOWERINGS, not rows.  `Gidney2025.prog` declares no `spec` for either gadget; the
  row they feed is `gLoop2Step`.  What is still owed for that row is the SEMANTIC step — that this
  conjugation computes `(x + d) mod 2^W` — for which `gidney_modadd.prog`'s `maAddConst`/`maCondAdd`
  are a template over the UNMEASURED adder, not a source.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Preparation.PrepGadgets
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.MeasAdderShared
import FormalRV.Examples.MeasAdder.ShiftedLedger
import FormalRV.Arithmetic.GateShift
import FormalRV.Arithmetic.ModularAdder.Gidney.CondAddTightFlag

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

namespace FormalRV.Audit.Gidney2025.ConstAdders

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Framework
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)
open FormalRV.Audit.Gidney2025.PrepGadgets (g_prepConst_lower g_prepMaskedP_lower
  g_prepConst_lowerAt g_prepMaskedP_lowerAt)
open FormalRV.Audit.Gidney2025.MeasAdderShared (g_addNoCarry_lower ncCell)
open FormalRV.QParamSpec.BasisRail (gateCom toBaseCom_seq)
open FormalRV.Examples.MeasAdder (fpCell fpAct fpCell_zero_basis fpCell_succ_basis
  fpAct_fold cas_fold ma_cx_chan maCasCom maCasCom0 maCasCom_zero
  MxLC MxLC_pure_seq cxAct)
open FormalRV.QParamSpec.CorpusArithModularAdder (maPrepConst_wt)
-- ⚠ `shiftMap` and its algebra live in `MeasAdder` (MeasAdderShift); the `*At` cells live in
--   `CorpusMeasAdder` (ShiftedLedger).  Splitting them matters: ONE bad name kills a whole
--   `open` list.
open FormalRV.Examples.MeasAdder.Spec (shiftMap shiftMap_comp shiftMap_id Frames_shiftMap Frames_mono)
open FormalRV.Examples.MeasAdder (MxLC_seq')
open FormalRV.Examples.MeasAdder (fpCell_zero_basisAt fpCell_succ_basisAt
  fpAct_foldAt cxAct_foldAt cxAct_shift MxLC_ncTailAt)
open FormalRV.Examples.MeasAdder.Spec (vCas vFwd vMFirst vRevSeg vAll
  Frm Frm_vAll Frm_vMFirst Frm_vRevSeg Frm_vCas Frm_vFwd
  Frames_vCas Frames_vFwd vCas_eq vFwd_eq vRevSeg_eq_applyNat
  vAll_eq_unitary_off_carry)
open FormalRV.Arithmetic.MeasuredAdder (gidneyMeasPropReverse_rt noCarry_post_eq_full_post)
open FormalRV.BQAlgo (carry_idx)
open FormalRV.Audit.Gidney2025.MeasAdderShared (ncCell MxLC_ncTail)
open FormalRV.QParamSpec.BasisRail (pureOf c_eval_loop_basis c_eval_gateCom)
open FormalRV.Examples.MeasAdder.Spec (bandMix Frames Frames_id Frames_comp
  Frames_vFwd Frames_vCas Frames_vRevSeg Frames_vMFirst)
open FormalRV.BQAlgo (read_idx Gate.applyNat Gate.applyNat_X Gate.applyNat_I
  Gate.WellTyped)
open FormalRV.Framework.BaseCom (c_eval_add c_eval_smul)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo (prepareConstRead prepareMaskedConstRead
  applyNat_commute_update_above_dim prepareConstRead_wt_at)
open FormalRV.Arithmetic (shiftGate shiftGate_wellTyped)

/-- the carry-free adder's lowering, named once so the two conjugations below read. -/
noncomputable def addNoCarryCom (dim W CB : Nat) : BaseCom dim :=
  Com.useq ((List.range (W - 1)).foldl (fun acc k => Com.useq acc (fpCell dim 0 k)) Com.cskip)
    (Com.useq
      ((List.range W).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (0 + 3 * k) (0 + (3 * k + 1)))))
        Com.cskip)
      ((List.range (W - 1)).foldl (fun acc k => Com.useq acc (ncCell dim 0 W CB k)) Com.cskip))

/-- ★★★★★★★ **`addConstNoCarry` IS ITS CONJUGATION, LOWERED.**  `prepareConstRead` on both sides
    of the carry-free adder — the shape `Arithmetic/ModularAdder/`'s `maAddConst` has over the
    unmeasured adder. -/
theorem g_addConstNoCarry_lower (dim W D CB F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 23) env
        (Circ.call "addConstNoCarry" [GExpr.lit W, GExpr.lit D, GExpr.lit CB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (gateCom dim (prepareConstRead W D))
          (Com.useq (addNoCarryCom dim W CB) (gateCom dim (prepareConstRead W D)))) := by
  show (match (elabAt gGadgets [] (F + 21) env
                (Circ.call "prepConst" [GExpr.lit W, GExpr.lit D] MapExpr.idM)).toBaseCom
                  [] dim venv 0,
              (match (elabAt gGadgets [] (F + 20) env
                       (Circ.call "gidneyAddNoCarry" [GExpr.lit W, GExpr.lit CB]
                         MapExpr.idM)).toBaseCom [] dim venv 0,
                     (elabAt gGadgets [] (F + 20) env
                       (Circ.call "prepConst" [GExpr.lit W, GExpr.lit D]
                         MapExpr.idM)).toBaseCom [] dim venv 0 with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [g_prepConst_lower dim W D (F + 13) env venv,
      g_addNoCarry_lower dim 0 W CB F env venv,
      g_prepConst_lower dim W D (F + 12) env venv]
  rfl

/-- ★★★★★★★ **AND `conditionalAddPNC` IS THE FLAG-GATED TWIN.**  `prepareMaskedConstRead` writes
    the addend into the read band THROUGH the flag, so at `flag = 0` the band stays clean and the
    adder it conjugates adds zero — the gating is in the PREP, not in the adder. -/
theorem g_conditionalAddPNC_lower (dim W FL P CB F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 23) env
        (Circ.call "conditionalAddPNC" [GExpr.lit W, GExpr.lit FL, GExpr.lit P, GExpr.lit CB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (gateCom dim (prepareMaskedConstRead W P FL))
          (Com.useq (addNoCarryCom dim W CB)
                    (gateCom dim (prepareMaskedConstRead W P FL)))) := by
  show (match (elabAt gGadgets [] (F + 21) env
                (Circ.call "prepMaskedP" [GExpr.lit W, GExpr.lit P, GExpr.lit FL]
                  MapExpr.idM)).toBaseCom [] dim venv 0,
              (match (elabAt gGadgets [] (F + 20) env
                       (Circ.call "gidneyAddNoCarry" [GExpr.lit W, GExpr.lit CB]
                         MapExpr.idM)).toBaseCom [] dim venv 0,
                     (elabAt gGadgets [] (F + 20) env
                       (Circ.call "prepMaskedP" [GExpr.lit W, GExpr.lit P, GExpr.lit FL]
                         MapExpr.idM)).toBaseCom [] dim venv 0 with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [g_prepMaskedP_lower dim W P FL (F + 13) env venv,
      g_addNoCarry_lower dim 0 W CB F env venv,
      g_prepMaskedP_lower dim W P FL (F + 12) env venv]
  rfl

/-! ## §7 ★★★★★★★ `gidneyAddNoCarry`'s FULL MIXTURE LEDGER

The three parts of `ConstAdders.addNoCarryCom` line up EXACTLY with `Corpus/MeasAdder`'s, at
`W = J+2`:

  * the `fpCell` loop over `range (J+1)` is `maFwdCom`'s loop — `maFwdCom` is that loop followed
    by `glCell` (the top-carry step), which is precisely the step the carry-free adder drops;
  * the middle is `maCasCom dim 0 (J+2)`;
  * the tail is §6's.

⚠ The body associates as `A ; (B ; C)`, so `MxLC_pure_seq` applies TWICE — cascade onto tail, then
forward onto that — rather than once over a combined prefix.  The two pure halves are
`maPrefix_chan_gen`'s two `c_eval_loop_basis` steps, taken separately and WITHOUT its
`glCell_basis` step, which is the whole difference between the two adders on the forward side. -/

/-- ★★★★ the forward propagation loop is PURE, acting as `vFwd J`. -/
theorem ncFwd_chan (dim J : Nat) (hdim : 3 * J + 6 ≤ dim) (f : BasisFn) :
    c_eval ((List.range (J + 1)).foldl
        (fun acc k => Com.useq acc (fpCell dim 0 k)) Com.cskip) (pureOf dim f)
      = pureOf dim (vFwd J f) := by
  have hloop := c_eval_loop_basis (dim := dim) (fpCell dim 0) fpAct (List.range (J + 1))
    (fun k hk g => by
      have hkM := List.mem_range.mp hk
      cases k with
      | zero => exact fpCell_zero_basis dim (by omega) g
      | succ K => exact fpCell_succ_basis dim K (by omega) g) f
  rw [hloop, fpAct_fold J f]

/-- ★★★★ the final-CX cascade is PURE, acting as `vCas (J+2)`. -/
theorem ncCas_chan (dim J : Nat) (hdim : 3 * J + 6 ≤ dim) (f : BasisFn) :
    c_eval ((List.range (J + 2)).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CNOT (0 + 3 * k) (0 + (3 * k + 1))))) Com.cskip) (pureOf dim f)
      = pureOf dim (vCas (J + 2) f) := by
  have hloop := c_eval_loop_basis (dim := dim)
    (fun k => Com.embedU (BaseUCom.CNOT (0 + 3 * k) (0 + (3 * k + 1))))
    (fun k g => cxAct (3 * k) (3 * k + 1) g) (List.range (J + 2))
    (fun k hk g => by
      have hkM := List.mem_range.mp hk
      simp only [Nat.zero_add]
      exact ma_cx_chan dim (3 * k) (3 * k + 1) (by omega) (by omega) (by omega) g) f
  rw [hloop, cas_fold (J + 2) f]

/-- ★★★★★★★ **THE CARRY-FREE ADDER, AS ONE MIXTURE LEDGER ENTRY.**  `J+1` record slots from `CB`,
    data map `vMFirst ∘ vRevSeg J J ∘ vCas (J+2) ∘ vFwd J` — the carry-computing adder's `vAll`
    with BOTH its `vLast` and its `vMLast` dropped, which is exactly the matched pair
    `Arithmetic/MeasuredAdder/MeasuredAdderNoCarry.lean` proves cancels. -/
theorem MxLC_addNoCarry (dim J CB : Nat) (hdim : 3 * J + 6 ≤ dim) (hcb : 3 * J + 6 ≤ CB)
    (hcbd : CB + (J + 1) ≤ dim) :
    MxLC dim CB (J + 1)
      (addNoCarryCom dim (J + 2) CB)
      (fun f => vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f)))) := by
  have hinner : MxLC dim CB (J + 1)
      (Com.useq ((List.range (J + 2)).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.CNOT (0 + 3 * k) (0 + (3 * k + 1))))) Com.cskip)
        ((List.range (J + 1)).foldl
          (fun acc k => Com.useq acc (ncCell dim 0 (J + 2) CB k)) Com.cskip))
      (fun f => vMFirst (vRevSeg J J (vCas (J + 2) f))) :=
    MxLC_pure_seq (dim := dim) CB CB (J + 1) _ _ (vCas (J + 2)) _ (le_refl CB)
      (fun f => ncCas_chan dim J hdim f)
      (MxLC_ncTail dim J CB hdim hcb hcbd)
      (Frames_vCas CB (J + 2) (by omega))
  show MxLC dim CB (J + 1)
      (Com.useq ((List.range (J + 2 - 1)).foldl
          (fun acc k => Com.useq acc (fpCell dim 0 k)) Com.cskip) _) _
  rw [show J + 2 - 1 = J + 1 from by omega]
  exact MxLC_pure_seq (dim := dim) CB CB (J + 1) _ _ (vFwd J) _ (le_refl CB)
    (fun f => ncFwd_chan dim J hdim f) hinner (Frames_vFwd CB J (by omega))


/-! ## §8 ★★★★★★★ THE CARRY-FREE ADDER'S DATA MAP **IS** THE CARRY-COMPUTING ONE'S, OFF THE CARRIES

§7 gives `gidneyAddNoCarry`'s data map as `vMFirst ∘ vRevSeg J J ∘ vCas (J+2) ∘ vFwd J`.  This
identifies it with `vAll J` — the map `MeasAdderLegacy.prog`'s row is about, and the one whose
addition property is proved — at every wire that is not a carry.

★ EVERY STEP IS A CITATION:

  vFwd_eq / vCas_eq                    the two `.prog` defines ARE the Gate post-states
  vRevSeg_eq_applyNat                  `vMFirst ∘ vRevSeg j j` IS `gidneyMeasPropReverse (j+1)`
                                       — the carry-free tail, already welded in `MeasAdderClassical`
  gidneyMeasPropReverse_rt             that measured cascade = the unitary one off the carries
  noCarry_post_eq_full_post            the matched `last`/`last_reverse` pair cancels
                                       (`Arithmetic/MeasuredAdder/MeasuredAdderNoCarry.lean`)
  vAll_eq_unitary_off_carry            and `vAll J` is that unitary chain, off the carries

⚠ OFF THE CARRIES, and that is the honest claim — the two adders differ exactly on the top carry
wire, which is why they own `n` and `n-1` record slots.  See `MeasuredAdderNoCarry` §V. -/

theorem ncAll_eq_vAll_off_carry (J : Nat) (f : BasisFn) (q : Nat)
    (hq : ∀ m, q ≠ carry_idx m) :
    vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))) q = vAll J f q := by
  -- the forward half: the two `.prog` defines ARE the Gate post-states
  rw [vCas_eq, vFwd_eq]
  -- the tail: `vMFirst ∘ vRevSeg J J` IS the measured propagation reverse
  rw [vRevSeg_eq_applyNat J _]
  -- measured = unitary off the carries, then the matched pair cancels
  rw [gidneyMeasPropReverse_rt (J + 1) _ q hq,
      noCarry_post_eq_full_post J f q hq,
      ← vAll_eq_unitary_off_carry J f q hq]


/-! ## §8b ★★★★★★ …AND OFF THE **IN-BAND** CARRIES ONLY — which is what a real flag needs

§8's hypothesis excludes EVERY carry index, and that is stronger than the truth.  The two maps
agree at every wire ABOVE the band as well, because both fix it: `Frm_vAll` for one and
`Frm_ncChain` for the other.

⚠⚠ **AND THE STRONGER FORM IS UNUSABLE WHERE IT MATTERS.**  `gidneyModAddBack` puts its flag at
`3*(J+2)+2`, which IS `carry_idx (J+2)` — a carry index, sitting one slot above the width-`J+2`
adder.  §8 as stated cannot speak about it, so a row over that gadget cannot use §8 at all.  The
refinement below is what unblocks it: only carries with `m < J+2` are excluded. -/

theorem Frm_ncChain (J : Nat) :
    Frm (3 * (J + 2)) (fun f => vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f)))) := by
  intro f k hk
  show vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))) k = f k
  rw [Frm_vMFirst (B := 3 * (J + 2)) (by omega) _ k hk,
    Frm_vRevSeg (B := 3 * (J + 2)) J (by omega) J _ k hk,
    Frm_vCas (B := 3 * (J + 2)) (J + 2) (fun p hp => by omega) _ k hk,
    Frm_vFwd (B := 3 * (J + 2)) J (by omega) f k hk]

theorem ncAll_eq_vAll_off_band (J : Nat) (f : BasisFn) (q : Nat)
    (hq : ∀ m, m < J + 2 → q ≠ carry_idx m) :
    vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))) q = vAll J f q := by
  by_cases hb : 3 * (J + 2) ≤ q
  · -- ⚠ ascribe the type: `Frm_ncChain`'s statement is under a `fun`, so `rw` sees an unreduced
    --   redex and does not match the goal's beta-reduced form.
    have h1 : vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))) q = f q := Frm_ncChain J f q hb
    rw [h1, Frm_vAll J f q hb]
  · refine ncAll_eq_vAll_off_carry J f q (fun m => ?_)
    rcases Nat.lt_or_ge m (J + 2) with h | h
    · exact hq m h
    · unfold carry_idx; omega

/-! ## §9 ★★★★★★ A PURE GATE **AFTER** A MIXTURE — the one composition rule `MxLC` lacked

`Corpus/MeasAdder` has `MxLC_pure_seq` (pure BEFORE a mixture) and `MxLC_seq'` (mixture before
mixture).  A conjugation `prep ; adder ; prep` needs the third case: PURE AFTER.

★ It is a four-line induction, because `bandMix` peels one record slot at a time and `c_eval` is
linear (`c_eval_add`, `c_eval_smul`).  The only side condition is `Frames Bw Fb`, and `Frames` is
LITERALLY the commutation the peel step needs —
`∀ g s b, Bw ≤ s → F (update g s b) = update (F g) s b`.

⚠ GENERAL, not Gidney-specific: nothing below mentions an adder.  It belongs beside `MxLC` in
`Corpus/MeasAdder/Proof.lean` and should move there if a second lane needs it; it is here to keep
a 5,500-line shared file out of this session's diff. -/

theorem cEval_bandMix_pure {dim : Nat} (B : BaseCom dim) (Fb : BasisFn → BasisFn)
    (Bw base : Nat) (hBw : Bw ≤ base)
    (hb : ∀ f, c_eval B (pureOf dim f) = pureOf dim (Fb f))
    (hFb : Frames Bw Fb) :
    ∀ (m : Nat) (g : BasisFn),
      c_eval B (bandMix dim base m g) = bandMix dim base m (Fb g) := by
  intro m
  induction m with
  | zero => intro g; exact hb g
  | succ p ih =>
      intro g
      show c_eval B (((1 : ℂ) / 2) •
          (bandMix dim base p g + bandMix dim base p (update g (base + p) true))) = _
      rw [c_eval_smul, c_eval_add, ih g, ih (update g (base + p) true),
          hFb g (base + p) true (by omega)]
      rfl

/-- ★★★★★★ **A PURE GATE AFTER A MIXTURE.**  The `MxLC` companion of `MxLC_pure_seq`. -/
theorem MxLC_seq_pure {dim : Nat} (Bw base m : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (hBw : Bw ≤ base)
    (ha : MxLC dim base m A Fa)
    (hb : ∀ f, c_eval B (pureOf dim f) = pureOf dim (Fb f))
    (hFb : Frames Bw Fb) :
    MxLC dim base m (Com.useq A B) (fun f => Fb (Fa f)) := by
  intro f hf
  show c_eval B (c_eval A (pureOf dim f)) = _
  rw [ha f hf]
  exact cEval_bandMix_pure B Fb Bw base hBw hb hFb m (Fa f)


/-! ## §10 ★★★★★ `prepareConstRead` FRAMES THE RECORD BAND

The conjugation's two outer gates write only READ wires `3k`, `k < W`, so they leave every wire
`≥ 3W` alone — in particular the whole record band, which starts at `CB ≥ 3W`.  That is the
`Frames` side condition §9's rule asks for, and it is what makes the mixture pass through the
outer `prepConst` untouched. -/

theorem Frames_applyNat_X (B w : Nat) (hw : w < B) :
    Frames B (Gate.applyNat (Gate.X w)) := by
  intro g s b hs
  have hne : w ≠ s := by omega
  show update (update g s b) w (!(update g s b) w) = update (update g w (!g w)) s b
  rw [update_neq g s w b hne]
  funext p
  by_cases hp : p = w
  · subst hp
    rw [update_eq, update_neq _ _ _ _ hne, update_eq]
  · by_cases hp2 : p = s
    · subst hp2
      rw [update_neq _ _ _ _ hp, update_eq, update_eq]
    · rw [update_neq _ _ _ _ hp, update_neq _ _ _ _ hp2, update_neq _ _ _ _ hp2,
          update_neq _ _ _ _ hp]

theorem Frames_prepareConstRead (B : Nat) :
    ∀ (n c : Nat), 3 * n ≤ B → Frames B (Gate.applyNat (prepareConstRead n c)) := by
  intro n
  induction n with
  | zero =>
      intro c _
      exact Frames_id B
  | succ p ih =>
      intro c h
      have hstep : Frames B
          (Gate.applyNat (if c.testBit p then Gate.X (read_idx p) else Gate.I)) := by
        by_cases hb : c.testBit p
        · rw [if_pos hb]
          exact Frames_applyNat_X B (read_idx p) (by unfold read_idx; omega)
        · rw [if_neg hb]; exact Frames_id B
      show Frames B (fun f => Gate.applyNat (if c.testBit p then Gate.X (read_idx p) else Gate.I)
        (Gate.applyNat (prepareConstRead p c) f))
      exact Frames_comp B _ _ (ih c (by omega)) hstep


/-! ## §11 ★★★★★★★ `addConstNoCarry`'s MIXTURE LEDGER — the conjugation, composed

`g_addConstNoCarry_lower` (§2) puts the gadget at `prep ; (adder ; prep)`.  §7 gives the adder's
ledger, §9 the pure-AFTER rule and §10 the `Frames` side condition, so the two conjugates go on
with one rule each:

    inner  = adder ; prep      `MxLC_seq_pure`   (mixture, then pure)
    outer  = prep  ; inner     `MxLC_pure_seq`   (pure, then mixture)

⚠ THE DATA MAP IS THE CONJUGATE, NOT YET "ADDITION".  §8 says the middle factor is `vAll J` off
the carries, and `Corpus/CorpusArithModularAdder.maAddConstG_applyNat` is the same conjugation
identified with `addConstGate` for the UNMEASURED adder — that identification is the next step,
and it is the one `.recycle_design/validate_gLoop2Step_spec.py` has already checked numerically
(40,096 states, and the mutation test rejects four wrong readings of it). -/

theorem MxLC_addConstNoCarry (dim J D CB : Nat) (hdim : 3 * J + 6 ≤ dim)
    (hcb : 3 * J + 6 ≤ CB) (hcbd : CB + (J + 1) ≤ dim) :
    MxLC dim CB (J + 1)
      (Com.useq (gateCom dim (prepareConstRead (J + 2) D))
        (Com.useq (addNoCarryCom dim (J + 2) CB)
                  (gateCom dim (prepareConstRead (J + 2) D))))
      (fun f => Gate.applyNat (prepareConstRead (J + 2) D)
        (vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J
          (Gate.applyNat (prepareConstRead (J + 2) D) f)))))) := by
  have hprepFr : Frames CB (Gate.applyNat (prepareConstRead (J + 2) D)) :=
    Frames_prepareConstRead CB (J + 2) D (by omega)
  have hprepWT : Gate.WellTyped dim (prepareConstRead (J + 2) D) :=
    maPrepConst_wt dim (J + 2) D (by omega) (by omega)
  have hprepCh : ∀ f, c_eval (gateCom dim (prepareConstRead (J + 2) D)) (pureOf dim f)
      = pureOf dim (Gate.applyNat (prepareConstRead (J + 2) D) f) :=
    fun f => c_eval_gateCom _ hprepWT f
  have hinner : MxLC dim CB (J + 1)
      (Com.useq (addNoCarryCom dim (J + 2) CB)
                (gateCom dim (prepareConstRead (J + 2) D)))
      (fun f => Gate.applyNat (prepareConstRead (J + 2) D)
        (vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))))) :=
    MxLC_seq_pure (dim := dim) CB CB (J + 1) _ _ _ _ (le_refl CB)
      (MxLC_addNoCarry dim J CB hdim hcb hcbd) hprepCh hprepFr
  exact MxLC_pure_seq (dim := dim) CB CB (J + 1) _ _
    (Gate.applyNat (prepareConstRead (J + 2) D)) _ (le_refl CB) hprepCh hinner hprepFr


/-! ## §12 ★★★★★ `prepareMaskedConstRead` FRAMES THE RECORD BAND TOO — but needs ONE MORE THING

§10's argument for `prepConst` was "it writes only read wires".  The masked prep writes only read
wires as well, but it also READS the flag, and `Frames` is about what a map does to an update at a
slot `s` ABOVE the band -- so the flag must not BE such a slot.  Hence `hfl : FL < B`, which §10's
statement had no counterpart for.

⚠ THAT IS NOT A TECHNICALITY.  If the flag sat in the record band, the prep would read a record
slot, the mixture would not pass through it, and the ledger below would be false. -/

theorem Frames_applyNat_CX (B ctl tgt : Nat) (hc : ctl < B) (ht : tgt < B) :
    Frames B (Gate.applyNat (Gate.CX ctl tgt)) := by
  intro g s b hs
  have hts : tgt ≠ s := by omega
  have hcs : ctl ≠ s := by omega
  show update (update g s b) tgt (xor (update g s b tgt) (update g s b ctl))
      = update (update g tgt (xor (g tgt) (g ctl))) s b
  rw [update_neq _ _ _ _ hts, update_neq _ _ _ _ hcs]
  exact FormalRV.BQAlgo.update_update_comm g s tgt b _ (Ne.symm hts)

theorem Frames_prepareMaskedConstRead (B FL : Nat) (hfl : FL < B) :
    ∀ (n P : Nat), 3 * n ≤ B → Frames B (Gate.applyNat (prepareMaskedConstRead n P FL)) := by
  intro n
  induction n with
  | zero => intro _ _; exact Frames_id B
  | succ p ih =>
      intro P h
      have hstep : Frames B
          (Gate.applyNat (if P.testBit p then Gate.CX FL (read_idx p) else Gate.I)) := by
        by_cases hb : P.testBit p
        · rw [if_pos hb]
          exact Frames_applyNat_CX B FL (read_idx p) hfl (by unfold read_idx; omega)
        · rw [if_neg hb]; exact Frames_id B
      -- ⚠ both factors pinned: with `_ _` the unifier takes `F := id` (same trap as
      --   `AddConstIsAddition` §3).
      exact Frames_comp B (Gate.applyNat (prepareMaskedConstRead p P FL))
        (Gate.applyNat (if P.testBit p then Gate.CX FL (read_idx p) else Gate.I))
        (ih P (by omega)) hstep

/-! ## §13 ★★★★★★★ `conditionalAddPNC`'s MIXTURE LEDGER — §11's mirror

Same two rules, same order; only the prep changes.  ⚠ The band bound is `3*J + 9`, not §11's
`3*J + 6`: `gidneyModAddBack` puts the flag at `3*(J+2)+2 = 3*J+8`, the top carry slot of the
width-`J+2` layout, so the record band has to start ABOVE it and `Frames` needs `FL < CB`.
That is exactly the gadget's own declared width `q: 3*(bits+2)`. -/

theorem MxLC_condAddPNC (dim J P FL CB : Nat) (hdim : 3 * J + 6 ≤ dim)
    (hcb : 3 * J + 9 ≤ CB) (hcbd : CB + (J + 1) ≤ dim) (hfl : FL < CB)
    (hflw : Gate.WellTyped dim (prepareMaskedConstRead (J + 2) P FL)) :
    MxLC dim CB (J + 1)
      (Com.useq (gateCom dim (prepareMaskedConstRead (J + 2) P FL))
        (Com.useq (addNoCarryCom dim (J + 2) CB)
                  (gateCom dim (prepareMaskedConstRead (J + 2) P FL))))
      (fun f => Gate.applyNat (prepareMaskedConstRead (J + 2) P FL)
        (vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J
          (Gate.applyNat (prepareMaskedConstRead (J + 2) P FL) f)))))) := by
  have hprepFr : Frames CB (Gate.applyNat (prepareMaskedConstRead (J + 2) P FL)) :=
    Frames_prepareMaskedConstRead CB FL hfl (J + 2) P (by omega)
  have hprepCh : ∀ f, c_eval (gateCom dim (prepareMaskedConstRead (J + 2) P FL)) (pureOf dim f)
      = pureOf dim (Gate.applyNat (prepareMaskedConstRead (J + 2) P FL) f) :=
    fun f => c_eval_gateCom _ hflw f
  have hinner : MxLC dim CB (J + 1)
      (Com.useq (addNoCarryCom dim (J + 2) CB)
                (gateCom dim (prepareMaskedConstRead (J + 2) P FL)))
      (fun f => Gate.applyNat (prepareMaskedConstRead (J + 2) P FL)
        (vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))))) :=
    MxLC_seq_pure (dim := dim) CB CB (J + 1) _ _ _ _ (le_refl CB)
      (MxLC_addNoCarry dim J CB hdim (by omega) hcbd) hprepCh hprepFr
  exact MxLC_pure_seq (dim := dim) CB CB (J + 1) _ _
    (Gate.applyNat (prepareMaskedConstRead (J + 2) P FL)) _ (le_refl CB) hprepCh hinner hprepFr

/-! ## §14 THE WHOLE CARRY-FREE ADDER, AT A BASE

`Gidney2025.prog` calls `addConstNoCarry` under `@ shift(dlogBase)`, so `gLoop2Step` needs the
ledger at an offset.  With `Corpus/MeasAdder/ShiftedLedger` supplying the reverse sweep (§3-§4),
the forward actions (§5-§6) and the forward cell's channel (§7), this is §7's own proof with
`off + ·` wires and every map read through `shiftMap`.

★ NOTHING NEW IS PROVED HERE.  The two `MxLC_pure_seq` steps are unchanged; only the maps move,
and they move by `shiftMap_comp`, which has no side condition. -/

noncomputable def addNoCarryComAt (dim off W CB : Nat) : BaseCom dim :=
  Com.useq ((List.range (W - 1)).foldl (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip)
    (Com.useq
      ((List.range W).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))) Com.cskip)
      ((List.range (W - 1)).foldl (fun acc k => Com.useq acc (ncCell dim off W CB k)) Com.cskip))

theorem addNoCarryComAt_zero (dim W CB : Nat) :
    addNoCarryComAt dim 0 W CB = addNoCarryCom dim W CB := rfl

theorem ncFwd_chanAt (dim off J : Nat) (hdim : off + (3 * J + 6) ≤ dim) (f : BasisFn) :
    c_eval ((List.range (J + 1)).foldl
        (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip) (pureOf dim f)
      = pureOf dim (shiftMap off (vFwd J) f) := by
  have hloop := c_eval_loop_basis (dim := dim) (fpCell dim off)
    (fun k => shiftMap off (fpAct k)) (List.range (J + 1))
    (fun k hk g => by
      have hkM := List.mem_range.mp hk
      cases k with
      | zero => exact fpCell_zero_basisAt dim off (by omega) g
      | succ K => exact fpCell_succ_basisAt dim off K (by omega) g) f
  rw [hloop, fpAct_foldAt off J f]

theorem ncCas_chanAt (dim off J : Nat) (hdim : off + (3 * J + 6) ≤ dim) (f : BasisFn) :
    c_eval ((List.range (J + 2)).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))) Com.cskip)
        (pureOf dim f)
      = pureOf dim (shiftMap off (vCas (J + 2)) f) := by
  have hloop := c_eval_loop_basis (dim := dim)
    (fun k => Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))
    (fun k => shiftMap off (cxAct (3 * k) (3 * k + 1))) (List.range (J + 2))
    (fun k hk g => by
      have hkM := List.mem_range.mp hk
      -- ⚠ the act argument arrives as an unreduced redex `(fun k => …) k g`; `rw` will not match
      --   through it, so beta-reduce with a `show` first.
      show c_eval (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1)))) (pureOf dim g)
        = pureOf dim (shiftMap off (cxAct (3 * k) (3 * k + 1)) g)
      rw [ma_cx_chan dim (off + 3 * k) (off + (3 * k + 1)) (by omega) (by omega) (by omega) g,
          ← cxAct_shift off (3 * k) (3 * k + 1)]
      congr 1
      show FormalRV.Examples.MeasAdder.Spec.cxA (off + 3 * k) (off + (3 * k + 1)) g
        = cxAct (3 * k + off) (3 * k + 1 + off) g
      rw [Nat.add_comm off (3 * k), Nat.add_comm off (3 * k + 1)]
      rfl) f
  rw [hloop, cxAct_foldAt off (J + 2) f]

/-- ★★★★★★★ **THE CARRY-FREE ADDER'S LEDGER, AT AN ARBITRARY BASE.** -/
theorem MxLC_addNoCarryAt (dim off J CB : Nat) (hdim : off + (3 * J + 6) ≤ dim)
    (hcb : off + (3 * J + 6) ≤ CB) (hcbd : CB + (J + 1) ≤ dim) :
    MxLC dim CB (J + 1) (addNoCarryComAt dim off (J + 2) CB)
      (shiftMap off (fun f => vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))))) := by
  have hinner : MxLC dim CB (J + 1)
      (Com.useq ((List.range (J + 2)).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))) Com.cskip)
        ((List.range (J + 1)).foldl
          (fun acc k => Com.useq acc (ncCell dim off (J + 2) CB k)) Com.cskip))
      (shiftMap off (fun f => vMFirst (vRevSeg J J (vCas (J + 2) f)))) := by
    rw [shiftMap_comp off (vCas (J + 2)) (fun f => vMFirst (vRevSeg J J f))]
    exact MxLC_pure_seq (dim := dim) CB CB (J + 1) _ _
      (shiftMap off (vCas (J + 2))) _ (le_refl CB)
      (fun f => ncCas_chanAt dim off J hdim f)
      (MxLC_ncTailAt dim off J CB hdim hcb hcbd)
      (Frames_mono (Frames_shiftMap off (3 * (J + 2)) (vCas (J + 2))
        (Frames_vCas (3 * (J + 2)) (J + 2) (by omega))) (by omega))
  show MxLC dim CB (J + 1)
      (Com.useq ((List.range (J + 2 - 1)).foldl
          (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip) _) _
  rw [show J + 2 - 1 = J + 1 from by omega,
      shiftMap_comp off (vFwd J) (fun f => vMFirst (vRevSeg J J (vCas (J + 2) f)))]
  exact MxLC_pure_seq (dim := dim) CB CB (J + 1) _ _ (shiftMap off (vFwd J)) _ (le_refl CB)
    (fun f => ncFwd_chanAt dim off J hdim f) hinner
    (Frames_mono (Frames_shiftMap off (3 * J + 5) (vFwd J)
      (Frames_vFwd (3 * J + 5) J (by omega))) (by omega))

/-! ## §15 THE CONJUGATION, AT A BASE

The last piece `gLoop2Step`'s first statement needs.  Two observations make it short.

★★ **`Frames` IS `applyNat_commute_update_above_dim`.**  `Frames B F` unfolds to
`∀ g s b, B ≤ s → F (update g s b) = update (F g) s b`, and that lemma has EXACTLY that statement
for `F = Gate.applyNat g` under `Gate.WellTyped B g`.  So §10's and §12's hand-rolled inductions
(`Frames_prepareConstRead`, `Frames_prepareMaskedConstRead`) are both instances of a one-liner —
and the SHIFTED preps need no new induction at all.

★ The shifted prep's `WellTyped` comes from `shiftGate_wellTyped` composed with
`prepareConstRead_wt_at` (the tight bound from `CondAddTightFlag` §1), so the band is
`off + 3*(J+2)`, exactly what `hcb` covers. -/

theorem Frames_of_wellTyped (B : Nat) (g : Gate) (h : Gate.WellTyped B g) :
    Frames B (Gate.applyNat g) :=
  fun f s v hs => applyNat_commute_update_above_dim B g h f s v hs

/-- ★★★★★★★ **`addConstNoCarry`'s LEDGER AT AN ARBITRARY BASE.**  §11 with `off`. -/
theorem MxLC_addConstNoCarryAt (dim off J D CB : Nat) (hdim : off + (3 * J + 6) ≤ dim)
    (hcb : off + (3 * J + 6) ≤ CB) (hcbd : CB + (J + 1) ≤ dim) :
    MxLC dim CB (J + 1)
      (Com.useq (gateCom dim (shiftGate off (prepareConstRead (J + 2) D)))
        (Com.useq (addNoCarryComAt dim off (J + 2) CB)
                  (gateCom dim (shiftGate off (prepareConstRead (J + 2) D)))))
      (fun f => Gate.applyNat (shiftGate off (prepareConstRead (J + 2) D))
        (shiftMap off (fun g => vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J g))))
          (Gate.applyNat (shiftGate off (prepareConstRead (J + 2) D)) f))) := by
  have hwtBand : Gate.WellTyped (off + 3 * (J + 2))
      (shiftGate off (prepareConstRead (J + 2) D)) :=
    shiftGate_wellTyped off (3 * (J + 2)) _
      (prepareConstRead_wt_at (3 * (J + 2)) (J + 2) D (by omega) (by omega))
  have hprepFr : Frames CB (Gate.applyNat (shiftGate off (prepareConstRead (J + 2) D))) :=
    Frames_mono (Frames_of_wellTyped (off + 3 * (J + 2)) _ hwtBand) (by omega)
  have hprepWT : Gate.WellTyped dim (shiftGate off (prepareConstRead (J + 2) D)) :=
    Gate.WellTyped.mono hwtBand (by omega)
  have hprepCh : ∀ f, c_eval (gateCom dim (shiftGate off (prepareConstRead (J + 2) D)))
      (pureOf dim f)
      = pureOf dim (Gate.applyNat (shiftGate off (prepareConstRead (J + 2) D)) f) :=
    fun f => c_eval_gateCom _ hprepWT f
  have hinner : MxLC dim CB (J + 1)
      (Com.useq (addNoCarryComAt dim off (J + 2) CB)
                (gateCom dim (shiftGate off (prepareConstRead (J + 2) D))))
      (fun f => Gate.applyNat (shiftGate off (prepareConstRead (J + 2) D))
        (shiftMap off (fun g => vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J g)))) f)) :=
    MxLC_seq_pure (dim := dim) CB CB (J + 1) _ _ _ _ (le_refl CB)
      (MxLC_addNoCarryAt dim off J CB hdim hcb hcbd) hprepCh hprepFr
  exact MxLC_pure_seq (dim := dim) CB CB (J + 1) _ _
    (Gate.applyNat (shiftGate off (prepareConstRead (J + 2) D))) _ (le_refl CB)
    hprepCh hinner hprepFr

/-! ## §16 THE MASKED CONJUGATION, AT A BASE

`gLoop2Step`'s SECOND statement.  §15 with the masked prep, and — as in §13 — the prep's
`WellTyped` arrives as a HYPOTHESIS at its own band `B`, so the caller picks the bound.  That is
what keeps this usable at `gLoop2Step`'s flag, which sits at `3*n+1` and would fail any bound
phrased through `adder_n_qubits`. -/

theorem MxLC_condAddPNCAt (dim off J P FL B CB : Nat) (hdim : off + (3 * J + 6) ≤ dim)
    (hcb : off + (3 * J + 6) ≤ CB) (hcbd : CB + (J + 1) ≤ dim)
    (hwtB : Gate.WellTyped B (prepareMaskedConstRead (J + 2) P FL))
    (hBcb : off + B ≤ CB) (hBd : off + B ≤ dim) :
    MxLC dim CB (J + 1)
      (Com.useq (gateCom dim (shiftGate off (prepareMaskedConstRead (J + 2) P FL)))
        (Com.useq (addNoCarryComAt dim off (J + 2) CB)
                  (gateCom dim (shiftGate off (prepareMaskedConstRead (J + 2) P FL)))))
      (fun f => Gate.applyNat (shiftGate off (prepareMaskedConstRead (J + 2) P FL))
        (shiftMap off (fun g => vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J g))))
          (Gate.applyNat (shiftGate off (prepareMaskedConstRead (J + 2) P FL)) f))) := by
  have hwtBand : Gate.WellTyped (off + B) (shiftGate off (prepareMaskedConstRead (J + 2) P FL)) :=
    shiftGate_wellTyped off B _ hwtB
  have hprepFr : Frames CB (Gate.applyNat (shiftGate off (prepareMaskedConstRead (J + 2) P FL))) :=
    Frames_mono (Frames_of_wellTyped (off + B) _ hwtBand) (by omega)
  have hprepWT : Gate.WellTyped dim (shiftGate off (prepareMaskedConstRead (J + 2) P FL)) :=
    Gate.WellTyped.mono hwtBand (by omega)
  have hprepCh : ∀ f,
      c_eval (gateCom dim (shiftGate off (prepareMaskedConstRead (J + 2) P FL))) (pureOf dim f)
      = pureOf dim (Gate.applyNat (shiftGate off (prepareMaskedConstRead (J + 2) P FL)) f) :=
    fun f => c_eval_gateCom _ hprepWT f
  have hinner : MxLC dim CB (J + 1)
      (Com.useq (addNoCarryComAt dim off (J + 2) CB)
                (gateCom dim (shiftGate off (prepareMaskedConstRead (J + 2) P FL))))
      (fun f => Gate.applyNat (shiftGate off (prepareMaskedConstRead (J + 2) P FL))
        (shiftMap off (fun g => vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J g)))) f)) :=
    MxLC_seq_pure (dim := dim) CB CB (J + 1) _ _ _ _ (le_refl CB)
      (MxLC_addNoCarryAt dim off J CB hdim hcb hcbd) hprepCh hprepFr
  exact MxLC_pure_seq (dim := dim) CB CB (J + 1) _ _
    (Gate.applyNat (shiftGate off (prepareMaskedConstRead (J + 2) P FL))) _ (le_refl CB)
    hprepCh hinner hprepFr

/-- and `gLoop2Step`'s own flag placement satisfies the masked prep's disjointness: the flag is
`3*n+1`, every read wire is `3*j`. -/
theorem gLoop2Step_flag_not_read (n : Nat) :
    ∀ j, j < n → 3 * n + 1 ≠ FormalRV.BQAlgo.read_idx j := by
  intro j _; unfold FormalRV.BQAlgo.read_idx; omega

/-! ## §17 THE TWO GADGETS, LOWERED AT A BASE

§2's two lowerings with `venv off` in place of `venv 0`.  The fuel accounting is unchanged — the
offset rides in `toBaseCom`'s accumulator and never touches `elabAt` — so these are the same
`toBaseCom_seq` spines with the `…At` lowerings substituted. -/

theorem g_addConstNoCarry_lowerAt (dim off W D CB F : Nat) (env venv : List (String × Nat))
    (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (F + 23) env
        (Circ.call "addConstNoCarry" [GExpr.lit W, GExpr.lit D, GExpr.lit CB]
          MapExpr.idM)).toBaseCom aenv dim venv off
      = some (Com.useq (gateCom dim (shiftGate off (prepareConstRead W D)))
          (Com.useq (addNoCarryComAt dim off W CB)
                    (gateCom dim (shiftGate off (prepareConstRead W D))))) := by
  show (Circ.seq
          (elabAt gGadgets aenv (F + 21) env
            (Circ.call "prepConst" [GExpr.lit W, GExpr.lit D] MapExpr.idM))
          (Circ.seq
            (elabAt gGadgets aenv (F + 20) env
              (Circ.call "gidneyAddNoCarry" [GExpr.lit W, GExpr.lit CB] MapExpr.idM))
            (elabAt gGadgets aenv (F + 20) env
              (Circ.call "prepConst" [GExpr.lit W, GExpr.lit D]
                MapExpr.idM)))).toBaseCom aenv dim venv off = _
  exact toBaseCom_seq aenv venv off _ _ _ _
    (g_prepConst_lowerAt dim off W D (F + 13) env venv aenv)
    (toBaseCom_seq aenv venv off _ _ _ _
      (g_addNoCarry_lower dim off W CB F env venv aenv)
      (g_prepConst_lowerAt dim off W D (F + 12) env venv aenv))

theorem g_conditionalAddPNC_lowerAt (dim off W FL P CB F : Nat)
    (env venv : List (String × Nat))
    (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (F + 23) env
        (Circ.call "conditionalAddPNC" [GExpr.lit W, GExpr.lit FL, GExpr.lit P, GExpr.lit CB]
          MapExpr.idM)).toBaseCom aenv dim venv off
      = some (Com.useq (gateCom dim (shiftGate off (prepareMaskedConstRead W P FL)))
          (Com.useq (addNoCarryComAt dim off W CB)
                    (gateCom dim (shiftGate off (prepareMaskedConstRead W P FL))))) := by
  show (Circ.seq
          (elabAt gGadgets aenv (F + 21) env
            (Circ.call "prepMaskedP" [GExpr.lit W, GExpr.lit P, GExpr.lit FL] MapExpr.idM))
          (Circ.seq
            (elabAt gGadgets aenv (F + 20) env
              (Circ.call "gidneyAddNoCarry" [GExpr.lit W, GExpr.lit CB] MapExpr.idM))
            (elabAt gGadgets aenv (F + 20) env
              (Circ.call "prepMaskedP" [GExpr.lit W, GExpr.lit P, GExpr.lit FL]
                MapExpr.idM)))).toBaseCom aenv dim venv off = _
  exact toBaseCom_seq aenv venv off _ _ _ _
    (g_prepMaskedP_lowerAt dim off W P FL (F + 13) env venv aenv)
    (toBaseCom_seq aenv venv off _ _ _ _
      (g_addNoCarry_lower dim off W CB F env venv aenv)
      (g_prepMaskedP_lowerAt dim off W P FL (F + 12) env venv aenv))

/-! ## §18 `gLoop2Step`, LOWERED

⚠ **FUEL: THE CALLS SIT THREE LEVELS DOWN, NOT TWO.**  `Circ.instantiate`'s `.embed` arm recurses
at `fuel` (one less), exactly like `.seq`, so the spine is

    call gLoop2Step   G     ->  body at G-1
    seq               G-1   ->  each statement at G-2
    embed             G-2   ->  each CALL at G-3

and `addConstNoCarry` needs `F+23`, forcing `G = F+26`.  MEASURED: at fuel 3 the probe still shows
`embed[5](CALL addConstNoCarry)` un-inlined, because the call lands at fuel `0`, where elaboration
is the identity.

⚠ And `toBaseCom` reads the embed as `off + o`, so at top level the offset arrives as
`0 + dlogBase` — NOT defeq to `dlogBase` for a symbolic `dlogBase`, hence the `Nat.zero_add`. -/

/-- the constant `gLoop2Step`'s first statement subtracts, as a `Nat`. -/
def l2D (n cl modulus : Nat) : Nat := 2 ^ (n + 1) - modulus * 2 ^ (n - cl)

/-- …and the threshold its second statement conditionally adds. -/
def l2P (n cl modulus : Nat) : Nat := modulus * 2 ^ (n - cl)

theorem gLoop2Step_lower (dim n cl modulus dlogBase cb F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 26) env
        (Circ.call "gLoop2Step"
          [GExpr.lit n, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq
          (Com.useq (gateCom dim (shiftGate dlogBase (prepareConstRead (n + 1) (l2D n cl modulus))))
            (Com.useq (addNoCarryComAt dim dlogBase (n + 1) cb)
              (gateCom dim (shiftGate dlogBase (prepareConstRead (n + 1) (l2D n cl modulus))))))
          (Com.useq
            (gateCom dim (shiftGate dlogBase
              (prepareMaskedConstRead n (l2P n cl modulus) (3 * n + 1))))
            (Com.useq (addNoCarryComAt dim dlogBase n (cb + n))
              (gateCom dim (shiftGate dlogBase
                (prepareMaskedConstRead n (l2P n cl modulus) (3 * n + 1))))))) := by
  have h1 : (Circ.embed (GExpr.lit dlogBase)
        (elabAt gGadgets [] (F + 23) env
          (Circ.call "addConstNoCarry"
            [GExpr.lit (n + 1), GExpr.lit (l2D n cl modulus), GExpr.lit cb]
            MapExpr.idM))).toBaseCom [] dim venv 0
      = some (Com.useq (gateCom dim (shiftGate dlogBase (prepareConstRead (n + 1) (l2D n cl modulus))))
          (Com.useq (addNoCarryComAt dim dlogBase (n + 1) cb)
            (gateCom dim (shiftGate dlogBase (prepareConstRead (n + 1) (l2D n cl modulus)))))) := by
    show (elabAt gGadgets [] (F + 23) env
        (Circ.call "addConstNoCarry"
          [GExpr.lit (n + 1), GExpr.lit (l2D n cl modulus), GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv (0 + dlogBase) = _
    rw [Nat.zero_add]
    exact g_addConstNoCarry_lowerAt dim dlogBase (n + 1) (l2D n cl modulus) cb F env venv
  have h2 : (Circ.embed (GExpr.lit dlogBase)
        (elabAt gGadgets [] (F + 23) env
          (Circ.call "conditionalAddPNC"
            [GExpr.lit n, GExpr.lit (3 * n + 1), GExpr.lit (l2P n cl modulus), GExpr.lit (cb + n)]
            MapExpr.idM))).toBaseCom [] dim venv 0
      = some (Com.useq
          (gateCom dim (shiftGate dlogBase
            (prepareMaskedConstRead n (l2P n cl modulus) (3 * n + 1))))
          (Com.useq (addNoCarryComAt dim dlogBase n (cb + n))
            (gateCom dim (shiftGate dlogBase
              (prepareMaskedConstRead n (l2P n cl modulus) (3 * n + 1)))))) := by
    show (elabAt gGadgets [] (F + 23) env
        (Circ.call "conditionalAddPNC"
          [GExpr.lit n, GExpr.lit (3 * n + 1), GExpr.lit (l2P n cl modulus), GExpr.lit (cb + n)]
          MapExpr.idM)).toBaseCom [] dim venv (0 + dlogBase) = _
    rw [Nat.zero_add]
    exact g_conditionalAddPNC_lowerAt dim dlogBase n (3 * n + 1) (l2P n cl modulus) (cb + n) F
      env venv
  show (Circ.seq
          (Circ.embed (GExpr.lit dlogBase)
            (elabAt gGadgets [] (F + 23) env
              (Circ.call "addConstNoCarry"
                [GExpr.lit (n + 1), GExpr.lit (l2D n cl modulus), GExpr.lit cb] MapExpr.idM)))
          (Circ.embed (GExpr.lit dlogBase)
            (elabAt gGadgets [] (F + 23) env
              (Circ.call "conditionalAddPNC"
                [GExpr.lit n, GExpr.lit (3 * n + 1), GExpr.lit (l2P n cl modulus),
                 GExpr.lit (cb + n)] MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _ h1 h2

/-! ## §19 `gLoop2Step`'s WHOLE LEDGER

The two statements own DISJOINT record bands — `n` slots from `cb` for the width-`n+1` constant
subtract, then `n-1` from `cb+n` for the width-`n` conditional add, totalling `2n-1`, which is
exactly the gadget's declared `c: cb + 2*n - 1`.  So `MxLC_seq'` composes them.

★ Written at `n = m + 2` so every width is positive without a subtraction; the block's own
`requires` opens with `2 ≤ n`, so nothing is lost.

⚠ The masked prep's band is `3*m+8`, NOT `3*(m+2)`: its flag sits at `3*n+1 = 3*m+7`, ABOVE the
read wires, so the band has to reach the flag.  `prepareMaskedConstRead_wt_at` takes exactly that
plus the flag/read disjointness, and `3*m+7 ≠ 3*j` settles the latter.

⚠⚠ THE FOUR PIECES ARE NAMED, NOT INLINED, AND THAT IS LOAD-BEARING.  With `MxLC_seq' … _ _ _ _`
the higher-order unifier splits the composite map at the WRONG point — it took
`Fb := applyNat prepMasked` and swept the rest into `Fa`.  Naming them pins the split. -/

noncomputable def l2sCom1 (dim dlogBase m cl modulus cb : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus))))
    (Com.useq (addNoCarryComAt dim dlogBase (m + 1 + 2) cb)
      (gateCom dim (shiftGate dlogBase
        (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)))))

noncomputable def l2sCom2 (dim dlogBase m cl modulus cb : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1))))
    (Com.useq (addNoCarryComAt dim dlogBase (m + 2) (cb + (m + 2)))
      (gateCom dim (shiftGate dlogBase
        (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)))))

noncomputable def l2sMap1 (dlogBase m cl modulus : Nat) : BasisFn → BasisFn :=
  fun g => Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)))
    (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus))) g))

noncomputable def l2sMap2 (dlogBase m cl modulus : Nat) : BasisFn → BasisFn :=
  fun g => Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)))
    (shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))
      (Gate.applyNat (shiftGate dlogBase
        (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1))) g))

/-! ## §18b THE STEP'S TWO MAPS FRAME AT ANY SEPARATED BOUND

⚠ **WHY THIS EXISTS: ONE VARIABLE WAS PLAYING TWO ROLES.**  `MxLC_gLoop2Step` uses its record base
`cb` for BOTH the mixture ledger's band AND the `Frames` bound of its two maps.  For a single step
those coincide.  For `gLoop2` they do not: the loop composes trips through
`Corpus.MxLCFold.MxLC_foldl`, whose `Frames` hypothesis is at the LOOP's base `cb`, while trip `k`'s
own band sits at `cb + bandOffset k`.  `Frames` is ANTITONE in its bound — a smaller bound is the
STRONGER statement — so the trip-local facts do NOT transport upward.

★ Same shape as the Gidney-2025 mask defect: a variable serving two roles reads fine until a
consumer needs them apart.  Here the fix is to give the `Frames` bound its own name.

★ THEY HOLD AT THE LOOP'S BASE PRECISELY BECAUSE OF THE `.prog` REPAIR (`dlogBase + 3*(D+2) ≤ cb`),
which makes the separation available at EVERY trip, since each trip's `m` is at most `D-3`. -/

theorem Frames_l2sMap1 (dlogBase m cl modulus B : Nat)
    (hqcb : dlogBase + (3 * m + 12) ≤ B) :
    Frames B (l2sMap1 dlogBase m cl modulus) := by
  have hpC : Frames B (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)))) :=
    Frames_mono (Frames_of_wellTyped (dlogBase + 3 * (m + 1 + 2)) _
      (shiftGate_wellTyped dlogBase (3 * (m + 1 + 2)) _
        (prepareConstRead_wt_at (3 * (m + 1 + 2)) (m + 1 + 2) _ (by omega) (by omega))))
      (by omega)
  have hcC : Frames B (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))) := by
    refine Frames_mono (Frames_shiftMap dlogBase (3 * (m + 1) + 6) _ ?_) (by omega)
    exact Frames_comp (3 * (m + 1) + 6) (fun h => vCas (m + 1 + 2) (vFwd (m + 1) h))
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) h))
      (Frames_comp (3 * (m + 1) + 6) (vFwd (m + 1)) (vCas (m + 1 + 2))
        (Frames_vFwd (3 * (m + 1) + 6) (m + 1) (by omega))
        (Frames_vCas (3 * (m + 1) + 6) (m + 1 + 2) (by omega)))
      (Frames_comp (3 * (m + 1) + 6) (vRevSeg (m + 1) (m + 1)) vMFirst
        (Frames_vRevSeg (3 * (m + 1) + 6) (m + 1) (by omega) (m + 1))
        (Frames_vMFirst (3 * (m + 1) + 6) (by omega)))
  have hFrA1 : Frames B (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h)))) (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus))) f)) :=
    Frames_comp B (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)))) (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))) hpC hcC
  exact Frames_comp B (fun f => shiftMap dlogBase
    (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h)))) (Gate.applyNat (shiftGate dlogBase
    (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus))) f)) (Gate.applyNat (shiftGate dlogBase
    (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)))) hFrA1 hpC

/-- …and the masked half, at the same arbitrary bound. -/
theorem Frames_l2sMap2 (dlogBase m cl modulus B : Nat)
    (hqcb : dlogBase + (3 * m + 12) ≤ B) :
    Frames B (l2sMap2 dlogBase m cl modulus) := by
  have hmaskWT : Gate.WellTyped (3 * m + 8)
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)) :=
    FormalRV.BQAlgo.prepareMaskedConstRead_wt_at (3 * m + 8) (m + 2) _ (3 * (m + 2) + 1)
      (by omega) (by omega) (by omega)
      (fun j _ => by unfold FormalRV.BQAlgo.read_idx; omega)
  have hpM : Frames B (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)))) :=
    Frames_mono (Frames_of_wellTyped (dlogBase + (3 * m + 8)) _
      (shiftGate_wellTyped dlogBase (3 * m + 8) _ hmaskWT)) (by omega)
  have hcM : Frames B (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))) := by
    refine Frames_mono (Frames_shiftMap dlogBase (3 * m + 6) _ ?_) (by omega)
    exact Frames_comp (3 * m + 6) (fun h => vCas (m + 2) (vFwd m h))
      (fun h => vMFirst (vRevSeg m m h))
      (Frames_comp (3 * m + 6) (vFwd m) (vCas (m + 2))
        (Frames_vFwd (3 * m + 6) m (by omega)) (Frames_vCas (3 * m + 6) (m + 2) (by omega)))
      (Frames_comp (3 * m + 6) (vRevSeg m m) vMFirst
        (Frames_vRevSeg (3 * m + 6) m (by omega) m) (Frames_vMFirst (3 * m + 6) (by omega)))
  have hFrB1 : Frames B (fun f => shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h)))) (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1))) f)) :=
    Frames_comp B (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)))) (shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))) hpM hcM
  exact Frames_comp B (fun f => shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h)))) (Gate.applyNat (shiftGate dlogBase
    (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1))) f)) (Gate.applyNat (shiftGate dlogBase
    (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)))) hFrB1 hpM

theorem MxLC_gLoop2Step (dim m cl modulus dlogBase cb : Nat)
    (hqcb : dlogBase + (3 * m + 12) ≤ cb) (hcbd : cb + (2 * m + 3) ≤ dim) :
    MxLC dim cb (2 * m + 3)
      (Com.useq (l2sCom1 dim dlogBase m cl modulus cb) (l2sCom2 dim dlogBase m cl modulus cb))
      (fun f => l2sMap2 dlogBase m cl modulus (l2sMap1 dlogBase m cl modulus f)) := by
  have hmaskWT : Gate.WellTyped (3 * m + 8)
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)) :=
    FormalRV.BQAlgo.prepareMaskedConstRead_wt_at (3 * m + 8) (m + 2) _ (3 * (m + 2) + 1)
      (by omega) (by omega) (by omega)
      (fun j _ => by unfold FormalRV.BQAlgo.read_idx; omega)
  have hA : MxLC dim cb (m + 2) (l2sCom1 dim dlogBase m cl modulus cb)
      (l2sMap1 dlogBase m cl modulus) :=
    MxLC_addConstNoCarryAt dim dlogBase (m + 1) (l2D (m + 2) cl modulus) cb
      (by omega) (by omega) (by omega)
  have hB : MxLC dim (cb + (m + 2)) (m + 1) (l2sCom2 dim dlogBase m cl modulus cb)
      (l2sMap2 dlogBase m cl modulus) :=
    MxLC_condAddPNCAt dim dlogBase m (l2P (m + 2) cl modulus) (3 * (m + 2) + 1) (3 * m + 8)
      (cb + (m + 2)) (by omega) (by omega) (by omega) hmaskWT (by omega) (by omega)
  have hpC : Frames cb (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)))) :=
    Frames_mono (Frames_of_wellTyped (dlogBase + 3 * (m + 1 + 2)) _
      (shiftGate_wellTyped dlogBase (3 * (m + 1 + 2)) _
        (prepareConstRead_wt_at (3 * (m + 1 + 2)) (m + 1 + 2) _ (by omega) (by omega))))
      (by omega)
  have hpM : Frames cb (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)))) :=
    Frames_mono (Frames_of_wellTyped (dlogBase + (3 * m + 8)) _
      (shiftGate_wellTyped dlogBase (3 * m + 8) _ hmaskWT)) (by omega)
  have hcC : Frames cb (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))) := by
    refine Frames_mono (Frames_shiftMap dlogBase (3 * (m + 1) + 6) _ ?_) (by omega)
    exact Frames_comp (3 * (m + 1) + 6) (fun h => vCas (m + 1 + 2) (vFwd (m + 1) h))
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) h))
      (Frames_comp (3 * (m + 1) + 6) (vFwd (m + 1)) (vCas (m + 1 + 2))
        (Frames_vFwd (3 * (m + 1) + 6) (m + 1) (by omega))
        (Frames_vCas (3 * (m + 1) + 6) (m + 1 + 2) (by omega)))
      (Frames_comp (3 * (m + 1) + 6) (vRevSeg (m + 1) (m + 1)) vMFirst
        (Frames_vRevSeg (3 * (m + 1) + 6) (m + 1) (by omega) (m + 1))
        (Frames_vMFirst (3 * (m + 1) + 6) (by omega)))
  have hcM : Frames cb (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))) := by
    refine Frames_mono (Frames_shiftMap dlogBase (3 * m + 6) _ ?_) (by omega)
    exact Frames_comp (3 * m + 6) (fun h => vCas (m + 2) (vFwd m h))
      (fun h => vMFirst (vRevSeg m m h))
      (Frames_comp (3 * m + 6) (vFwd m) (vCas (m + 2))
        (Frames_vFwd (3 * m + 6) m (by omega)) (Frames_vCas (3 * m + 6) (m + 2) (by omega)))
      (Frames_comp (3 * m + 6) (vRevSeg m m) vMFirst
        (Frames_vRevSeg (3 * m + 6) m (by omega) m) (Frames_vMFirst (3 * m + 6) (by omega)))
  -- ⚠ BOTH FACTORS PINNED at EVERY `Frames_comp`: with `_ _` the higher-order unifier takes
  --   `F := id` and the composite is about a different pair of maps than the one written.
  have hFrA1 : Frames cb (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h)))) (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus))) f)) :=
    Frames_comp cb (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)))) (shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h))))) hpC hcC
  have hFrA : Frames cb (l2sMap1 dlogBase m cl modulus) :=
    Frames_comp cb (fun f => shiftMap dlogBase
      (fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h)))) (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus))) f)) (Gate.applyNat (shiftGate dlogBase
      (prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)))) hFrA1 hpC
  have hFrB1 : Frames cb (fun f => shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h)))) (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1))) f)) :=
    Frames_comp cb (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)))) (shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h))))) hpM hcM
  have hFrB : Frames cb (l2sMap2 dlogBase m cl modulus) :=
    Frames_comp cb (fun f => shiftMap dlogBase (fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h)))) (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1))) f)) (Gate.applyNat (shiftGate dlogBase
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)))) hFrB1 hpM
  exact MxLC_seq' (dim := dim) cb cb (m + 2) (m + 1) (2 * m + 3)
    (l2sCom1 dim dlogBase m cl modulus cb) (l2sCom2 dim dlogBase m cl modulus cb)
    (l2sMap1 dlogBase m cl modulus) (l2sMap2 dlogBase m cl modulus)
    (le_refl cb) (by omega) hA hB hFrA hFrB

/-! ## §V ANTI-VACUITY

⚠ The conjugation is `prep ; adder ; prep` with the SAME prep on both sides, so a lowering that
collapsed the preps to `Circ.skip` would still typecheck and would say nothing about the addend.
`PrepGadgets` §V already pins that the preps are non-trivial at a constant with bits set; what is
checked here is that the ASSEMBLED gadget is not the identity either. -/

theorem g_addConstNoCarry_is_not_trivial :
    elabAt gGadgets [] 25 []
        (Circ.call "addConstNoCarry" [GExpr.lit 3, GExpr.lit 5, GExpr.lit 40] MapExpr.idM)
      ≠ Circ.skip := by
  intro h; exact Circ.noConfusion h

theorem g_conditionalAddPNC_is_not_trivial :
    elabAt gGadgets [] 25 []
        (Circ.call "conditionalAddPNC" [GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 40]
          MapExpr.idM)
      ≠ Circ.skip := by
  intro h; exact Circ.noConfusion h

end FormalRV.Audit.Gidney2025.ConstAdders
