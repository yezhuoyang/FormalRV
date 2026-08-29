/-
  FormalRV.Audit.Gidney2025.Semantic.ModAddBackRow — **`gidneyModAddBack`, LOWERED.**

  `70_Gidney2025.prog`'s `gidneyModAddBack` is the leaf-most of the eleven STRIDED rows, and the
  only one whose flag placement does NOT hit the off-by-one recorded in `AddConstIsAddition` §8:
  it puts the flag at `3*(bits+1)+2`, which is `adder_n_qubits (bits+1)` EXACTLY, so
  `conditionalAddConstGate_state_eq` applies as shipped.

      CX(3*bits+1, F)                       copy bit `bits` of the target register onto the flag
      conditionalAddPNC(bits+1, F, p, cb)   add `p` if the flag is set
      H(F) ; measure F ↦ c[cb+bits] ; when: X(F)      release the flag

  with `F = 3*(bits+1)+2`.  That is `modAddBackVal(bits, p, b) = (b + bit(b,bits)*p) % 2^(bits+1)`.

  ★★ **THE SHAPE WAS MEASURED, NOT GUESSED.**  `#eval` of the elaborated `Circ` at
  `bits=2, p=3, cb=20` gives the flag at wire `11 = 3*(2+1)+2`, the copy from wire `7 = 3*2+1`,
  and the release writing record slot `22 = cb + bits` — and it shows the outer `when` body is a
  BARE `X(11)`, where the adder's own three releases carry the full `X;CZ;X;X` fixup.  That bare
  case is `mxInto_chan_mixture` at `Pc = Com.cskip`, so the release needs no new channel lemma.

  ⚠ **THE RECORD SLOT IS AN ABSOLUTE WIRE.**  `c[cb+bits]` lowers to wire `cb+bits` in the same
  index space as the qubits — `Com.meas F (X (cb+bits)) cskip` then `Com.meas (cb+bits) … cskip`.
  That is the convention `MxLC dim CB m` already assumes (`CB` is a wire), and it is why the
  ledger's band bound and the gadget's `q: 3*(bits+2)` have to be compared directly.

  ⚠ **FUEL IS COUNTED, NOT GUESSED.**  A five-statement body parses `s₁ ⨾ (s₂ ⨾ (s₃ ⨾ (s₄ ⨾ s₅)))`,
  so from an outer `G` the call costs 1 and each `.seq` one more down the spine: `s₁` at `G-2`,
  `s₂` at `G-3`, `s₃` at `G-4`, `s₄` and `s₅` at `G-5`.  `conditionalAddPNC` needs `F+23` at
  position 2, which forces `G = F+26`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.ConstAdders
import FormalRV.QParamSpec.Corpus.StridedBand

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.ModAddBackRow

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)
open FormalRV.Audit.Gidney2025.ConstAdders (g_conditionalAddPNC_lower addNoCarryCom)
open FormalRV.QParamSpec.CorpusRail (gateCom toBaseCom_seq)
open FormalRV.BQAlgo (prepareMaskedConstRead Gate.applyNat Gate.WellTyped)
open FormalRV.QParamSpec.MeasAdder (vCas vFwd vMFirst vRevSeg cxA bandMix bandMix_zero
  Frames Frames_id Frames_comp Frames_vFwd Frames_vCas Frames_vRevSeg Frames_vMFirst
  mxInto_chan_mixture)
open FormalRV.QParamSpec.CorpusMeasAdder (MxLC MxLC_seq' MxLC_pure_seq ma_cx_chan)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Audit.Gidney2025.ConstAdders (MxLC_condAddPNC Frames_applyNat_CX
  Frames_prepareMaskedConstRead)

/-- the flag wire: the top carry slot of the width-`bits+1` layout. -/
def flagW (BITS : Nat) : Nat := 3 * (BITS + 1) + 2

/-- the release, as a `BaseCom` — `mxInto_chan_mixture`'s shape at the EMPTY fixup. -/
noncomputable def releaseCell (dim F S : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H F))
    (Com.useq (Com.meas F (Com.embedU (BaseUCom.X S)) Com.cskip)
      (Com.meas S (Com.embedU (BaseUCom.X F)) Com.cskip))

/-- the whole gadget, as a `BaseCom`. -/
noncomputable def modAddBackCom (dim BITS P CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (3 * BITS + 1) (flagW BITS)))
    (Com.useq
      (Com.useq (gateCom dim (prepareMaskedConstRead (BITS + 1) P (flagW BITS)))
        (Com.useq (addNoCarryCom dim (BITS + 1) CB)
          (gateCom dim (prepareMaskedConstRead (BITS + 1) P (flagW BITS)))))
      (releaseCell dim (flagW BITS) (CB + BITS)))

/-! ## §1 ★★★★★ THE TWO PRIMITIVE LEGS

⚠ `rfl` does NOT close either.  `Circ.toBaseCom` carries an offset accumulator and emits
`off + q.eval env aenv`, so at `off = 0` every wire is `0 + w` — and `0 + w` is NOT defeq to `w`
for a SYMBOLIC `w`, because `Nat.add` recurses on its second argument.  `marFix_toBaseCom0` hit
exactly this and normalised the zero first; so does this.

★ Note the record index is deliberately NOT shifted by `off` (`Circ.toBaseCom`'s `.measure` arm
says so in as many words), which is why `S` appears bare on both sides while `F` needs the rewrite. -/

theorem cx_lower (dim a b : Nat) (venv : List (String × Nat)) :
    (Circ.CX (GExpr.lit a) (GExpr.lit b)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.CNOT a b)) := by
  simp only [Circ.toBaseCom, GExpr.eval, Nat.zero_add]

theorem release_lower (dim F S : Nat) (venv : List (String × Nat)) :
    (Circ.seq (Circ.H (GExpr.lit F))
      (Circ.seq (Circ.measure (GExpr.lit F) (GExpr.lit S))
        (Circ.cif (GExpr.lit S) (Circ.X (GExpr.lit F))))).toBaseCom [] dim venv 0
      = some (releaseCell dim F S) := by
  simp only [Circ.toBaseCom, GExpr.eval, Nat.zero_add, releaseCell]

/-! ## §2 ★★★★★★ THE LOWERING -/

theorem gModAddBack_lower (dim BITS P CB F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 26) env
        (Circ.call "gidneyModAddBack"
          [GExpr.lit BITS, GExpr.lit P, GExpr.lit CB] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (modAddBackCom dim BITS P CB) := by
  show (Circ.seq
          (Circ.CX (GExpr.lit (3 * BITS + 1)) (GExpr.lit (flagW BITS)))
          (Circ.seq
            (elabAt gGadgets [] (F + 23) env
              (Circ.call "conditionalAddPNC"
                [GExpr.lit (BITS + 1), GExpr.lit (flagW BITS), GExpr.lit P, GExpr.lit CB]
                MapExpr.idM))
            (Circ.seq (Circ.H (GExpr.lit (flagW BITS)))
              (Circ.seq (Circ.measure (GExpr.lit (flagW BITS)) (GExpr.lit (CB + BITS)))
                (Circ.cif (GExpr.lit (CB + BITS))
                  (Circ.X (GExpr.lit (flagW BITS)))))))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _ (cx_lower dim (3 * BITS + 1) (flagW BITS) venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (g_conditionalAddPNC_lower dim (BITS + 1) (flagW BITS) P CB F env venv)
      (release_lower dim (flagW BITS) (CB + BITS) venv))

/-! ## §3 ★★★★★★★ THE CHANNEL — a `J+2`-slot MIXTURE

`gidneyModAddBack` writes `bits+1` record slots: `bits` of them inside `conditionalAddPNC`'s own
adder, and ONE more for its own release.  So the ledger composes as

    CX                  PURE          `MxLC_pure_seq`
    conditionalAddPNC   J+1 slots     `MxLC_condAddPNC`      (`ConstAdders` §13)
    release             1 slot        `MxLC_release` below   split by `MxLC_seq'`

★ Writing `bits = J+1` keeps every width positive without a subtraction: the gadget's own
`requires 1 ≤ bits` is then automatic, and `conditionalAddPNC`'s width is `J+2`. -/

/-- the carry-free adder's data map, named once. -/
noncomputable def ncMap (J : Nat) (f : BasisFn) : BasisFn :=
  vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f)))

theorem Frames_ncMap (B J : Nat) (h : 3 * J + 9 ≤ B) : Frames B (ncMap J) :=
  Frames_comp B (fun f => vCas (J + 2) (vFwd J f)) (fun f => vMFirst (vRevSeg J J f))
    (Frames_comp B (vFwd J) (vCas (J + 2)) (Frames_vFwd B J (by omega))
      (Frames_vCas B (J + 2) (by omega)))
    (Frames_comp B (vRevSeg J J) vMFirst (Frames_vRevSeg B J (by omega) J)
      (Frames_vMFirst B (by omega)))

theorem Frames_updateAt (B w : Nat) (b : Bool) (hw : w < B) :
    Frames B (fun f => update f w b) := by
  intro g s v hs
  exact FormalRV.BQAlgo.update_update_comm g s w v b (by omega)

/-- ★★★★★ THE RELEASE IS A ONE-SLOT MIXTURE.  `mxInto_chan_mixture` at the EMPTY fixup — the
`when` body here is a bare `X(F)`, where the adder's own releases carry `X;CZ;X` before it. -/
theorem MxLC_release (dim F S : Nat) (hF : F < dim) (hS : S < dim) (hFS : F ≠ S) :
    MxLC dim S 1 (releaseCell dim F S) (fun f => update f F false) := by
  intro f hf
  have hfS : f S = false := by simpa using hf 0 (by omega)
  -- ⚠⚠ TWO OBSTACLES, BOTH ABOUT SYNTAX RATHER THAN CONTENT, AND ONE ANSWER TO BOTH.
  --   (i) `Com.useq` is a CONSTRUCTOR, so `Com.useq Com.cskip A` is NOT the term `A` -- only
  --       `c_eval` of the two agree, which is what `marCell_channel`'s docstring calls the
  --       association bridge.
  --   (ii) `pureOf` is declared TWICE (`Corpus/Rail` and `CircTwoRailBridge`); `MxLC` is stated
  --       with the first and `mxInto_chan_mixture` with the second.
  --   `rw` needs a SYNTACTIC match and fails on both.  `refine`/`exact` check up to DEFEQ and
  --   see through both at once -- which is exactly why `marCell_channel` is a `:=` and not a
  --   tactic proof.
  refine Eq.trans (mxInto_chan_mixture dim F S hF hS hFS Com.cskip (fun _ _ => rfl) f hfS) ?_
  show _ = ((1 : ℂ) / 2) • (bandMix dim S 0 (update f F false)
      + bandMix dim S 0 (update (update f F false) (S + 0) true))
  rw [bandMix_zero, bandMix_zero, Nat.add_zero, smul_add]
  exact add_comm _ _

/-- ★★★★★★★ **THE WHOLE GADGET'S LEDGER.** -/
theorem MxLC_modAddBack (dim J P CB : Nat)
    (hdim : 3 * J + 6 ≤ dim) (hcb : 3 * J + 9 ≤ CB) (hcbd : CB + (J + 2) ≤ dim)
    (hflw : Gate.WellTyped dim (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))) :
    MxLC dim CB (J + 2) (modAddBackCom dim (J + 1) P CB)
      (fun f => update
        (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))
          (ncMap J (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))
            (cxA (3 * (J + 1) + 1) (flagW (J + 1)) f))))
        (flagW (J + 1)) false) := by
  -- ⚠ UNFOLD THE CIRCUIT FIRST.  Left folded, `MxLC_pure_seq`'s `Com.useq A B` has to be unified
  --   against `modAddBackCom`, and the elaborator drives `whnf` through `addNoCarryCom`'s fold
  --   until it times out.  Naming the structure up front makes the match syntactic.
  unfold modAddBackCom
  have hflt : flagW (J + 1) < CB := by unfold flagW; omega
  have hcxA : 3 * (J + 1) + 1 < dim := by omega
  have hcxB : flagW (J + 1) < dim := by unfold flagW; omega
  have hcxAB : 3 * (J + 1) + 1 ≠ flagW (J + 1) := by unfold flagW; omega
  have hFrCond : Frames CB
      (fun f => Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))
        (ncMap J (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1))) f))) :=
    Frames_comp CB
      (fun f => ncMap J (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1))) f))
      (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1))))
      (Frames_comp CB (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))) (ncMap J)
        (Frames_prepareMaskedConstRead CB (flagW (J + 1)) hflt (J + 2) P (by omega))
        (Frames_ncMap CB J hcb))
      (Frames_prepareMaskedConstRead CB (flagW (J + 1)) hflt (J + 2) P (by omega))
  have hMid : MxLC dim CB (J + 2)
      (Com.useq
        (Com.useq (gateCom dim (prepareMaskedConstRead (J + 2) P (flagW (J + 1))))
          (Com.useq (addNoCarryCom dim (J + 2) CB)
            (gateCom dim (prepareMaskedConstRead (J + 2) P (flagW (J + 1))))))
        (releaseCell dim (flagW (J + 1)) (CB + (J + 1))))
      (fun f => update
        (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))
          (ncMap J (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1))) f)))
        (flagW (J + 1)) false) :=
    MxLC_seq' (dim := dim) CB CB (J + 1) 1 (J + 2) _ _ _ _ (le_refl CB) rfl
      (MxLC_condAddPNC dim J P (flagW (J + 1)) CB hdim hcb (by omega) hflt hflw)
      (MxLC_release dim (flagW (J + 1)) (CB + (J + 1)) (by omega) (by omega) (by omega))
      hFrCond (Frames_updateAt CB (flagW (J + 1)) false hflt)
  exact MxLC_pure_seq (dim := dim) CB CB (J + 2) _ _
    (cxA (3 * (J + 1) + 1) (flagW (J + 1))) _ (le_refl CB)
    (fun f => ma_cx_chan dim (3 * (J + 1) + 1) (flagW (J + 1)) hcxA hcxB hcxAB f)
    hMid
    (Frames_applyNat_CX CB (3 * (J + 1) + 1) (flagW (J + 1)) (by omega) hflt)

end FormalRV.Audit.Gidney2025.ModAddBackRow
