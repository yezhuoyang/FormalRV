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
import FormalRV.Audit.Gidney2025.Semantic.AddConstIsAddition
import FormalRV.QParamSpec.Corpus.StridedBand
import FormalRV.Audit.Gidney2025.Resource.Adders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.ModAddBackRow

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets gDefs gBackReq gBit_app_value)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusRail (valN_var valN_lit valN_add valN_mul valN_pow valN_mod)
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
open FormalRV.Audit.Gidney2025.AddConstIsAddition (condAddAll_eq_condAddGate_off_band
  modAddBack_flag_off_band adder_input_F_target)
open FormalRV.BQAlgo (adder_input_F conditionalAddConstGate conditionalAddConstGate_state_eq
  target_idx carry_idx read_idx adder_n_qubits)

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

/-! ## §4 ★★★★★★★ THE ARITHMETIC — the data map IS `modAddBackVal`

`70_Gidney2025.prog` defines

    modAddBackVal(bits, p, b) = (b + bit(b, bits) * p) % 2^(bits+1)

and at `bits = J+1` that is `modAddBackValNat J P b` below.  §3's data map computes it on the
target register, and every step is a citation:

    the CX             writes `bit(b, J+1)` onto the flag, which is `carry_idx (J+2)` and reads
                       `target_idx (J+1)` -- so the input becomes exactly the shape
                       `conditionalAddConstGate_state_eq` takes
    §9                 the conjugation IS `conditionalAddConstGate`, off the IN-BAND carries
    the shipped lemma  `(x + (if flag then N else 0)) % 2^bits` on the target register

⚠⚠ **THIS IS WHY §9 HAD TO EXIST.**  The flag is `carry_idx (J+2)`, so `AddConstIsAddition` §7 --
which excludes EVERY carry index -- cannot speak about this gadget at all.  §9 excludes only
`m < J+2`, and `modAddBack_flag_off_band` is the discharge.

★ And the flag placement is the one that WORKS: `adder_n_qubits (J+2) = 3*(J+2)+2` IS the flag, so
`conditionalAddConstGate_state_eq` applies with equality and none of the off-by-one recorded in
`AddConstIsAddition` §8 is in play. -/

/-- the `.prog`'s `modAddBackVal(bits, p, b)` as a `Nat`, at `bits = J+1`. -/
def modAddBackValNat (J P b : Nat) : Nat :=
  (b + (if b.testBit (J + 1) then P else 0)) % 2 ^ (J + 2)

theorem adder_input_F_carry (n a v i : Nat) : adder_input_F n a v (carry_idx i) = false := by
  have h1 : (3 * i + 2) % 3 = 2 := by omega
  show (match (3 * i + 2) % 3 with
        | 0 => decide ((3 * i + 2) / 3 < n) && Nat.testBit a ((3 * i + 2) / 3)
        | 1 => decide ((3 * i + 2) / 3 < n) && v.testBit ((3 * i + 2) / 3)
        | _ => false) = _
  rw [h1]

/-- the CX turns the assumed state into `conditionalAddConstGate_state_eq`'s input shape. -/
theorem cx_makes_the_flag (J b : Nat) :
    cxA (3 * (J + 1) + 1) (flagW (J + 1)) (adder_input_F (J + 2) 0 b)
      = update (adder_input_F (J + 2) 0 b) (flagW (J + 1)) (b.testBit (J + 1)) := by
  show update (adder_input_F (J + 2) 0 b) (flagW (J + 1))
      (xor (adder_input_F (J + 2) 0 b (flagW (J + 1)))
           (adder_input_F (J + 2) 0 b (3 * (J + 1) + 1))) = _
  have hf : adder_input_F (J + 2) 0 b (flagW (J + 1)) = false := by
    show adder_input_F (J + 2) 0 b (carry_idx (J + 2)) = false
    exact adder_input_F_carry (J + 2) 0 b (J + 2)
  have ht : adder_input_F (J + 2) 0 b (3 * (J + 1) + 1) = b.testBit (J + 1) :=
    adder_input_F_target (J + 2) b (J + 1) (by omega)
  rw [hf, ht, Bool.false_xor]

/-- ★★★★★★★ **THE DATA MAP, AT EVERY TARGET WIRE.** -/
theorem dataMap_target (J P b j : Nat) (hP : P < 2 ^ (J + 2)) (hb : b < 2 ^ (J + 2))
    (hj : j < J + 2) :
    update
      (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))
        (ncMap J (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))
          (cxA (3 * (J + 1) + 1) (flagW (J + 1)) (adder_input_F (J + 2) 0 b)))))
      (flagW (J + 1)) false (target_idx j)
      = (modAddBackValNat J P b).testBit j := by
  have htf : target_idx j ≠ flagW (J + 1) := by unfold target_idx flagW; omega
  rw [update_neq _ _ _ _ htf]
  have hnc : ncMap J (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))
        (cxA (3 * (J + 1) + 1) (flagW (J + 1)) (adder_input_F (J + 2) 0 b)))
      = vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J
          (Gate.applyNat (prepareMaskedConstRead (J + 2) P (flagW (J + 1)))
            (cxA (3 * (J + 1) + 1) (flagW (J + 1)) (adder_input_F (J + 2) 0 b)))))) := rfl
  rw [hnc, condAddAll_eq_condAddGate_off_band J P (flagW (J + 1))
        (by unfold flagW; exact modAddBack_flag_off_band J)
        (cxA (3 * (J + 1) + 1) (flagW (J + 1)) (adder_input_F (J + 2) 0 b)) (target_idx j)
        (by intro m _; unfold target_idx carry_idx; omega),
      cx_makes_the_flag J b,
      conditionalAddConstGate_state_eq (J + 2) P (flagW (J + 1)) b (b.testBit (J + 1))
        (by omega) hP hb (by unfold flagW adder_n_qubits; omega),
      update_neq _ _ _ _ htf]
  exact adder_input_F_target (J + 2) _ j hj

/-! ## §5 ★★★★★★ THE `.prog`'s `modAddBackVal` EVALUATES TO `modAddBackValNat`

The row's `ensures` names `modAddBackVal(bits, p, b)`, an `SExpr` in `70_Gidney2025.prog`'s own
`DefEnv`.  §4 computed a `Nat`.  This is the bridge, and it is the standard `evalF_app_any` +
`valN_*` descent -- with `gBit_app_value` (already in `Resource/Adders`) for the inner
`bit(b, bits) = (b >> bits) % 2`.

★ TWO defines deep, so TWO fuels: `bit` costs one and `modAddBackVal` one. -/

theorem gModAddBackVal_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "modAddBackVal") = some ("modAddBackVal", d)
      ∧ d.params = ["bits", "p", "b"]
      ∧ d.body = SExpr.mod
          (SExpr.add (SExpr.var "b")
            (SExpr.mul (SExpr.app "bit" [SExpr.var "b", SExpr.var "bits"]) (SExpr.var "p")))
          (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gModAddBackVal_value (F : Nat) (c : Ctx) (BE PE VE : SExpr) (J P b : Nat)
    (hB : SExpr.evalF gDefs (F + 1) c BE = ((J + 1 : Nat) : ℂ))
    (hP : SExpr.evalF gDefs (F + 1) c PE = ((P : Nat) : ℂ))
    (hV : SExpr.evalF gDefs (F + 1) c VE = ((b : Nat) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "modAddBackVal" [BE, PE, VE])
      = ((modAddBackValNat J P b : Nat) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gModAddBackVal_lookup
  rw [evalF_app_any gDefs (F + 1) c "modAddBackVal" "modAddBackVal" [BE, PE, VE] d hfind,
      hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hB, hP, hV]
  set c2 : Ctx := { c with vars := [("bits", ((J + 1 : Nat) : ℂ)), ("p", ((P : Nat) : ℂ)),
      ("b", ((b : Nat) : ℂ))] ++ c.vars } with hc2
  have vb : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "bits") = ((J + 1 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vp : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "p") = ((P : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have vv : ∀ f, SExpr.evalF gDefs f c2 (SExpr.var "b") = ((b : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hbitv : SExpr.evalF gDefs (F + 1) c2 (SExpr.app "bit" [SExpr.var "b", SExpr.var "bits"])
      = ((if b.testBit (J + 1) then 1 else 0 : Nat) : ℂ) :=
    gBit_app_value F c2 _ _ b (J + 1) (vv _) (vb _)
  have hnum : SExpr.evalF gDefs (F + 1) c2
      (SExpr.add (SExpr.var "b")
        (SExpr.mul (SExpr.app "bit" [SExpr.var "b", SExpr.var "bits"]) (SExpr.var "p")))
      = ((b + (if b.testBit (J + 1) then 1 else 0) * P : Nat) : ℂ) :=
    valN_add _ _ _ _ _ _ _ (vv _) (valN_mul _ _ _ _ _ _ _ hbitv (vp _))
  have hj2 : SExpr.evalF gDefs (F + 1) c2 (SExpr.add (SExpr.var "bits") (SExpr.lit 1))
      = ((J + 2 : Nat) : ℂ) := by
    -- ⚠ `simpa` normalises the cast to `↑J + 1 + 1`; `J+1+1` and `J+2` are already defeq as
    --   Nats, so the ascription alone does it.
    exact valN_add gDefs (F + 1) c2 (SExpr.var "bits") (SExpr.lit 1) (J + 1) 1 (vb _)
      (valN_lit _ _ _ _)
  have hden : SExpr.evalF gDefs (F + 1) c2
      (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
      = ((2 ^ (J + 2) : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) hj2
  rw [valN_mod _ _ _ _ _ _ _ hnum hden (by positivity)]
  unfold modAddBackValNat
  by_cases h : b.testBit (J + 1) <;> simp [h]

end FormalRV.Audit.Gidney2025.ModAddBackRow
