/-
  FormalRV.Audit.Gidney2025.Semantic.ConstAdders — **`addConstNoCarry` AND `conditionalAddPNC`,
  LOWERED.**

  These are the two gadgets `gLoop2Step` is built from, and each is a three-line conjugation:

      addConstNoCarry(W, d, cb)      = prepConst(W,d)      ; gidneyAddNoCarry(W,cb) ; prepConst(W,d)
      conditionalAddPNC(W, f, p, cb) = prepMaskedP(W,p,f)  ; gidneyAddNoCarry(W,cb) ; prepMaskedP(W,p,f)

  Every part is already lowered — `Semantic/PrepGadgets.lean` for the two preps (landing on
  `Arithmetic/ModularAdder/`'s own `prepareConstRead` / `prepareMaskedConstRead`) and
  `Semantic/MeasAdderShared.lean` for the adder (built from `30_MeasAdder.prog`'s `fpCell` and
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

  ⚠ These are LOWERINGS, not rows.  `70_Gidney2025.prog` declares no `spec` for either gadget; the
  row they feed is `gLoop2Step`.  What is still owed for that row is the SEMANTIC step — that this
  conjugation computes `(x + d) mod 2^W` — for which `gidney_modadd.prog`'s `maAddConst`/`maCondAdd`
  are a template over the UNMEASURED adder, not a source.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.PrepGadgets
import FormalRV.Audit.Gidney2025.Semantic.MeasAdderShared

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

namespace FormalRV.Audit.Gidney2025.ConstAdders

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Framework
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)
open FormalRV.Audit.Gidney2025.PrepGadgets (g_prepConst_lower g_prepMaskedP_lower)
open FormalRV.Audit.Gidney2025.MeasAdderShared (g_addNoCarry_lower ncCell)
open FormalRV.QParamSpec.CorpusRail (gateCom)
open FormalRV.QParamSpec.CorpusMeasAdder (fpCell fpAct fpCell_zero_basis fpCell_succ_basis
  fpAct_fold cas_fold ma_cx_chan maCasCom maCasCom0 maCasCom_zero
  MxLC MxLC_pure_seq cxAct)
open FormalRV.QParamSpec.MeasAdder (vCas vFwd vMFirst vRevSeg vAll
  Frames_vCas Frames_vFwd vCas_eq vFwd_eq vRevSeg_eq_applyNat
  vAll_eq_unitary_off_carry)
open FormalRV.Arithmetic.MeasuredAdder (gidneyMeasPropReverse_rt noCarry_post_eq_full_post)
open FormalRV.BQAlgo (carry_idx)
open FormalRV.Audit.Gidney2025.MeasAdderShared (ncCell MxLC_ncTail)
open FormalRV.QParamSpec.CorpusRail (pureOf c_eval_loop_basis)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo (prepareConstRead prepareMaskedConstRead)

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
identifies it with `vAll J` — the map `30_MeasAdder.prog`'s row is about, and the one whose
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
