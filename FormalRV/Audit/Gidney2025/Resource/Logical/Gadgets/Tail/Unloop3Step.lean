import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.Loop4

/-!
# Gidney2025 resource proof: `gUnloop3Step`

The column of `gUnloop3Step`, the vent ledger's third and last call site: the source binding
(`u3StepBody`, `gUnloop3Step_defines`) and the circuit half (`u3StepCost`, `flipLoop_elab_cost`,
`strictCmpBlock_elab_cost`, `gUnloop3Step_elab_cost`); the spec half, three `define`s the last of
which is an eleven-summand chain (`toffU3Step_app_value`, `measU3Step_app_value`,
`cliffU3Step_app_value`); the weld (`gUnloop3Step_R_count_parsed_holds`); and the controls.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ## §29 `gUnloop3Step` — THE VENT LEDGER'S THIRD AND LAST CALL SITE

**THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25):
`--only gUnloop3Step --pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3` → **AGREES**,
`165 tried / 162 DISCARDED / 0 undecidable / 3 kept` at `w3 = 2, 3, 4`, all five keys, every point
GROUND and fuel-stable.

The current source has twenty-three statements; flattening the five-operation add-back
block increased the spine by four. Compared with `gLoop4Step` there are six extra operations: two extra `cxCascade`s (this step
uncomputes BOTH the dlog and the residue address halves, where `gLoop4Step` has one address), three
`when c[…]: X` fixups and one bare `measure`.  Those four are exactly the `+ 3` Cliffords and the
`+ 1` measurement that separate `cliffU3Step`/`measU3Step` from `cliffL4Step`/`measL4Step`.

AND THE LOOKUP IS AT ADDRESS WIDTH `2*w3`, NOT `w3`.  The two power-product brackets are BOTH
`w3` wide (not `w3//2` and `w3 − w3//2`), so `toffVent(2*w3)` collapses to `2·(2^w3 − w3 − 1)` here
and does not there.  `toffVentN_two_mul` is that step, and it is a THEOREM rather than a `rfl`
because `2*w3/2` and `w3` are DIFFERENT ATOMS to `omega` — a fact that stays invisible until the
final arithmetic fails and reports itself as a counterexample. -/

theorem toffVentN_two_mul (w : Nat) : toffVentN (2 * w) = 2 * (2 ^ w - w - 1) := by
  have h1 : 2 * w / 2 = w := by omega
  have h2 : 2 * w - w = w := by omega
  simp only [toffVentN, h1, h2]
  omega

/-- **`gUnloop3Step`'s LEDGER**, written at `ell = e + 1` — the block's own `2 ≤ ell`, and the
    same device §26d uses at `f = e + 1`: it is what makes `cliffAdd(ell+1)`'s `14·(e+2) − 15` and
    `cliffCmp(ell+1)`'s `11·(e+2) − 3` honest ℕ subtractions rather than clamped ones, so they are
    written here as `14·e + 13` and `13·e + 23` where they are produced. -/
def u3StepCost (w3 e md tv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
  , toff  := 2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)
  , cliff := 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tanf).cliff + (14 * e + 13)
             + 2 * (e + 2) + (2 * popCount md (e + 2) + 14 * (e + 1) + 2) + 3
             + (lookupPPCost (2 * w3) (e + 2) (tv + 2 ^ (2 * w3)) tanf).cliff + (11 * e + 19)
             + 2 * (e + 2)
             + (cliffPPTotalN w3 + cliffPPTotalN w3 + 3 * (2 ^ w3 * 2 ^ w3))
             + 3 * (2 ^ w3 * 2 ^ w3)
             + 2 * (e + 2)
  , meas  := 2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1) }

/-- the `when c[…]: X` fixup, as a leaf.  Three of them in this body. -/
theorem cost_elab_cif_X {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e q : GExpr) :
    (elabAt gGadgets aenv (f + 2) env (Circ.cif e (Circ.X q))).costN? 0 lenv aenv
      = some { cliff := 1 } := rfl

theorem cost_elab_measure {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (q s : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.measure q s)).costN? 0 lenv aenv
      = some { meas := 1 } := rfl

/-! ### §29a The source binding

The readable syntax below is checked against the loaded gadget by `rfl`. Its expression
parentheses preserve the source's natural-number subtraction and record-slot arithmetic.
-/

/-- The current source spine. The add-back operations are five separate statements;
only the conditional adder itself is embedded at `helpBase`. The conditional arm flips the
second helper rail around the comparator (the strict-comparison repair). -/
def u3StepBody : Circ :=
  let w : GExpr := .var "w3"
  let e : GExpr := .var "ell"
  let hb : GExpr := .var "helpBase"
  let ab : GExpr := .var "addrBase"
  let pb : GExpr := .var "ppBase"
  let cb : GExpr := .var "cb"
  let toff : GExpr := .var "tOff"
  let width := e.add (.lit 1)
  let poww := (GExpr.lit 2).pow w
  let pow2w := (GExpr.lit 2).pow ((GExpr.lit 2).mul w)
  let release := ((cb.add pow2w).sub ((GExpr.lit 2).mul w)).sub (.lit 1)
  let records := cb.add ((GExpr.lit 2).mul
    ((pow2w.sub ((GExpr.lit 2).mul w)).sub (.lit 1)))
  let fixup := ((release.add ((GExpr.lit 2).mul e)).add (.lit 1)).add e
  let flag := (hb.add ((GExpr.lit 3).mul width)).add (.lit 2)
  let call := fun name args => Circ.call name args MapExpr.idM
  let flip := Circ.forRange "b" (.lit 0) width
    (Circ.X ((hb.add ((GExpr.lit 3).mul (.var "b"))).add (.lit 1)))
  let grid := fun (rec tb : GExpr) =>
    Circ.forRange "mL" (.lit 0) poww (Circ.forRange "mH" (.lit 0) poww
      (Circ.cifPar "i" width (rec.add (.var "i"))
        (GPred.testBit (GExpr.idx "Tbar" ((tb.add ((GExpr.var "i").mul poww)).add (.var "mL")))
          (.var "mH"))
        (Circ.ctrl (pb.add (.var "mL")) (Circ.Rz ((pb.add poww).add (.var "mH")) (.lit 0)))))
  let cxD := call "cxCascade" [w, .lit 3,
    ((GExpr.var "dlogBase").add ((GExpr.lit 3).mul ((GExpr.var "j").mul w))).add (.lit 1),
    .lit 1, ab.add w]
  let cxR := call "cxCascade" [w, .lit 3,
    ((GExpr.var "resBase").add ((GExpr.lit 3).mul ((GExpr.var "k").mul w))).add (.lit 1),
    .lit 1, ab]
  cxD ⨾ cxR ⨾
  call "lookupPP" [(GExpr.lit 2).mul w, width, ab, pb, hb, .lit 3, toff, cb] ⨾
  Circ.embed hb (call "gidneyModAddSub" [e, release]) ⨾
  call "mxDescending" [width, hb, .lit 3, release.add e] ⨾
  Circ.CX ((hb.add ((GExpr.lit 3).mul e)).add (.lit 1)) flag ⨾
  Circ.embed hb (call "conditionalAddPNC" [width,
    ((GExpr.lit 3).mul width).add (.lit 2), .var "modulus",
    (release.add ((GExpr.lit 2).mul e)).add (.lit 1)]) ⨾
  Circ.H flag ⨾ Circ.measure flag fixup ⨾ Circ.cif fixup (Circ.X flag) ⨾
  Circ.cif fixup (Circ.X flag) ⨾
  Circ.cif (cb.add (.var "rOff")) (Circ.X flag) ⨾
  Circ.measure flag (fixup.add (.lit 1)) ⨾
  Circ.cif (fixup.add (.lit 1)) (Circ.X flag) ⨾
  Circ.cif (fixup.add (.lit 1))
    (call "lookupPP" [(GExpr.lit 2).mul w, width, ab, pb, hb, .lit 3, toff.add pow2w,
      (release.add ((GExpr.lit 3).mul e)).add (.lit 3)] ⨾
     flip ⨾
     Circ.embed hb (call "gidneyCompare" [width,
       (records.add ((GExpr.lit 3).mul e)).add (.lit 3)]) ⨾
     flip ⨾
     call "mxDescending" [width, hb, .lit 3,
       (records.add ((GExpr.lit 4).mul e)).add (.lit 4)]) ⨾
  call "powerProduct" [w, ab, pb] ⨾
  call "powerProduct" [w, ab.add w, pb.add poww] ⨾
  grid (release.add e) (toff.mul (.lit 4096)) ⨾
  grid ((records.add ((GExpr.lit 4).mul e)).add (.lit 4)) ((toff.add pow2w).mul (.lit 4096)) ⨾
  call "powerProductRelease" [w, ab, pb,
    (records.add ((GExpr.lit 5).mul e)).add (.lit 5)] ⨾
  call "powerProductRelease" [w, ab.add w, pb.add poww,
    ((((records.add ((GExpr.lit 5).mul e)).add (.lit 5)).add poww).sub w).sub (.lit 1)] ⨾
  cxR ⨾ cxD

theorem gUnloop3Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Step" = some d
      ∧ d.params = ["w3", "ell", "modulus", "dlogBase", "resBase", "addrBase", "ppBase",
        "helpBase", "j", "k", "tOff", "rOff", "cb"]
      ∧ d.body = u3StepBody :=
  ⟨_, rfl, rfl, rfl⟩

/-- The resource ledger for the current source spine, separated from elaboration and
caller environments. Its terms are exactly the existing per-operation costs. -/
theorem u3StepCost_of_parts (w e md tv : Nat) (tanf tbar : Nat → Nat) :
    cxCascadeCost w +
      (cxCascadeCost w +
      (lookupPPCost (2 * w) (e + 2) tv tanf +
      (({ t := 7 * (e + 1), toff := e + 1, cliff := 14 * e + 13, meas := e + 1 } : Cost) +
      (mxDescCost (e + 2) +
      (({ cliff := 1 } : Cost) +
      (condAddCost e md +
      (({ cliff := 1 } : Cost) +
      (({ meas := 1 } : Cost) +
      (({ cliff := 1 } : Cost) +
      (({ cliff := 1 } : Cost) +
      (({ cliff := 1 } : Cost) +
      (({ meas := 1 } : Cost) +
      (({ cliff := 1 } : Cost) +
      ((lookupPPCost (2 * w) (e + 2) (tv + 2 ^ (2 * w)) tanf +
        (({ cliff := e + 2 } : Cost) + (compareCost (e + 2) +
          (({ cliff := e + 2 } : Cost) + mxDescCost (e + 2))))) +
      (ppCost w +
      (ppCost w +
      (({ cliff := 3 * (2 ^ w * 2 ^ w) } : Cost) +
      (({ cliff := 3 * (2 ^ w * 2 ^ w) } : Cost) +
      (ppRelCost w +
      (ppRelCost w +
      (cxCascadeCost w +
      (cxCascadeCost w)))))))))))))))))))))) = u3StepCost w e md tv tanf tbar := by
  have hlk : 2 * w < 2 ^ (2 * w) := pp_lt_two_pow (2 * w)
  have hlk2 : w < 2 ^ w := pp_lt_two_pow w
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, u3StepCost, cxCascadeCost,
    mxDescCost, compareCost, condAddCost, ppCost, ppRelCost, lookupPPCost,
    cliffPPTotalN, Cost.mk.injEq]
  and_intros <;> first | omega | trivial

/-- One flip loop of the strict arm: `ell + 1` X gates. -/
def flipLoopC (hbE wE : GExpr) : Circ :=
  Circ.forRange "b" (.lit 0) wE (Circ.X ((hbE.add ((GExpr.lit 3).mul (.var "b"))).add (.lit 1)))

theorem flipLoop_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (hbE wE : GExpr)
    (n : Nat) (hn : wE.eval eenv aenv = n) :
    (elabAt gGadgets aenv (f + 2) eenv (flipLoopC hbE wE)).costN? 0 lenv aenv
      = some { cliff := n } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 1) eenv "b" (.lit 0) wE _
    (fun _ ↦ ({ cliff := 1 } : Cost)) n (by simp [hn, nexpr_eval]) ?_) ?_
  · intro k _
    exact cost_elab_X lenv _ f _
  · simp

/-- The strict conditional arm: lookup, flip, comparator, flip, readout. The comparator sits
one statement deeper than in the non-strict arm, so the arm needs 25 levels. -/
theorem strictCmpBlock_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (F : Nat) (hF : 25 ≤ F)
    (lkA lkW lkAb lkPb lkPos lkPs lkT lkCb obase cmpN cmpCb mxW mxB mxS mxCb hbE fW : GExpr)
    (av Wv tv j : Nat) (tanf : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (haE : lkA.eval eenv aenv = av) (hWE : lkW.eval eenv aenv = Wv)
    (htE : lkT.eval eenv aenv = tv) (ha : 1 ≤ av)
    (hcN : cmpN.eval eenv aenv = j + 2) (hmx : mxW.eval eenv aenv = j + 2)
    (hfW : fW.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv F eenv
        (Circ.seq
          (Circ.call "lookupPP" [lkA, lkW, lkAb, lkPb, lkPos, lkPs, lkT, lkCb] MapExpr.idM)
          (Circ.seq (flipLoopC hbE fW)
            (Circ.seq (Circ.embed obase (Circ.call "gidneyCompare" [cmpN, cmpCb] MapExpr.idM))
              (Circ.seq (flipLoopC hbE fW)
                (Circ.call "mxDescending" [mxW, mxB, mxS, mxCb] MapExpr.idM)))))).costN?
          0 lenv aenv
      = some (lookupPPCost av Wv tv tanf + (({ cliff := j + 2 } : Cost) +
          (compareCost (j + 2) + (({ cliff := j + 2 } : Cost) + mxDescCost (j + 2))))) := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 25 := ⟨F - 25, by omega⟩
  rw [show f + 25 = f + 21 + 1 + 1 + 1 + 1 from by omega]
  exact FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 8) lkA lkW lkAb lkPb lkPos lkPs lkT lkCb MapExpr.idM rfl
      av Wv tv tanf hanf haE hWE htE ha)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (flipLoop_elab_cost eenv lenv (f + 21) hbE fW (j + 2) hfW)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (cost_embed eenv lenv (f + 21) obase _ _
          (gidneyCompare_elab_cost eenv lenv f cmpN cmpCb MapExpr.idM rfl j hcN))
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (flipLoop_elab_cost eenv lenv (f + 19) hbE fW (j + 2) hfW)
          (mxDescending_elab_cost eenv lenv (f + 14) mxW mxB mxS mxCb MapExpr.idM rfl (j + 2)
            hmx))))

set_option maxHeartbeats 4000000 in
/-- The current 23-statement source spine needs total fuel at least 42. Its conditional
comparison is statement 14 (zero-based): it receives `F₀ - 16` and needs 26 levels.
The historical `f + 37` interface is retained with the explicit bound `5 ≤ f`.
Every operation is priced by its existing resource theorem. -/
theorem gUnloop3Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hw : 1 ≤ w3v) (hf : 5 ≤ f) :
    (elabAt gGadgets aenv (f + 37) eenv
        (Circ.call "gUnloop3Step"
          [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] mm)).costN? 0 lenv aenv
      = some (u3StepCost w3v e mdv tv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop3Step_defines
  rw [show f + 37 = f + 36 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 36) eenv hfind
        [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] hm,
      hparams, hbody]
  simp only [u3StepBody]
  rw [show f + 36 = f + 14 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
        from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 32) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 17) _ _ _ _ _ _ _ _ MapExpr.idM rfl
      (2 * w3v) (e + 2) tv tanf hanf ?_ ?_ ?_ (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 31) _ _ _
      (gidneyModAddSub_elab_cost eenv lenv (f + 13) _ _ MapExpr.idM rfl e ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mxDescending_elab_cost eenv lenv (f + 24) _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 28) _ _ _
      (gConditionalAddPNC_elab_cost eenv lenv (f + 8) _ _ _ _ MapExpr.idM rfl e mdv ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_cif_X lenv eenv (f + 23) _ _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_cif_X lenv eenv (f + 22) _ _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_measure lenv eenv (f + 22) _ _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_elab_cif_X lenv eenv (f + 20) _ _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_cif_body lenv eenv (f + 20) _ _ _
      (strictCmpBlock_elab_cost eenv lenv (f + 20) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ (2 * w3v) (e + 2) (tv + 2 ^ (2 * w3v)) e tanf hanf ?_ ?_ ?_ (by omega) ?_ ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 13) _ _ _ MapExpr.idM rfl w3v ?_ hw)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 12) _ _ _ MapExpr.idM rfl w3v ?_ hw)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gParityGrid_cost eenv lenv (f + 13) _ _ _ _ _ _ _ w3v w3v ?_ ?_ rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gParityGrid_cost eenv lenv (f + 12) _ _ _ _ _ _ _ w3v w3v ?_ ?_ rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 3) _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 2) _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 11) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (cxCascade_elab_cost eenv lenv (f + 11) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    )))))))))))))))))))))) ?_
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))).eval _ aenv = 2 * w3v
    simp only [nexpr_eval, hwE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using htE
  · show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using helE
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv
    simpa using hmdE
  · show (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))).eval _ aenv = 2 * w3v
    simp only [nexpr_eval, hwE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · show (GExpr.add (.lit (tE.eval eenv aenv))
      (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))))).eval _ aenv
      = tv + 2 ^ (2 * w3v)
    simp only [nexpr_eval, hwE, htE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, helE]
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro s
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro s
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · exact congrArg some (u3StepCost_of_parts w3v e mdv tv tanf tbar)

#print axioms gUnloop3Step_defines
#print axioms gUnloop3Step_elab_cost
#print axioms toffVentN_two_mul


/-! ### §29b THE SPEC HALF — three `define`s, the last of them an ELEVEN-summand chain

EVERY LEAF IS ALREADY `Ctx`-GENERAL.  `cliffLk` (§20), `cliffAdd`/`cliffCmp` (§14/§26),
`cliffBack` (§22), `cliffVent`/`czParity` (§26), `toffLk`/`toffVent` (§21/§26).  Nothing new is
built here; what is built is the ASSEMBLY, and the one thing the assembly needs that `gLoop4Step`'s
did not is `2*w3/2 = w3`. -/

theorem gToffU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU3Step") = some ("toffU3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")]))
              (SExpr.mul (.lit 3) (.var "ellW")))
            (.lit 1))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measU3Step") = some ("measU3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")]))
              (SExpr.mul (.lit 5) (.var "ellW")))
            (.lit 5))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffU3Step_app_value (F : Nat) (c : Ctx) (wE elE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 2) c elE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "toffU3Step" [wE, elE])
      = ((2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 1 + 2 * (2 ^ wv - wv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffU3Step" "toffU3Step" [wE, elE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, elE].map
        (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have h2w : SExpr.evalF gDefs (F + 1) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 1) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  refine Eq.trans (evalF_add_nat gDefs (F + 2) c1 _ _
    (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 1) (toffVentN (2 * wv))
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1)) (3 * ev)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ (2 * wv) - 2 * wv - 1)
          (evalF_lit_any _ _ _ _) (toffLk_app_value (F + 1) c1 _ (2 * wv) h2w))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 3 ev (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, he1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ (2 * wv) h2w)) ?_
  rw [toffVentN_two_mul]

theorem measU3Step_app_value (F : Nat) (c : Ctx) (wE elE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 2) c elE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "measU3Step" [wE, elE])
      = ((2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev + 5 + 2 * (2 ^ wv - wv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measU3Step" "measU3Step" [wE, elE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, elE].map
        (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have h2w : SExpr.evalF gDefs (F + 1) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 1) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  refine Eq.trans (evalF_add_nat gDefs (F + 2) c1 _ _
    (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev + 5) (toffVentN (2 * wv))
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev) 5
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1)) (5 * ev)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ (2 * wv) - 2 * wv - 1)
          (evalF_lit_any _ _ _ _) (toffLk_app_value (F + 1) c1 _ (2 * wv) h2w))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 5 ev (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, he1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ (2 * wv) h2w)) ?_
  rw [toffVentN_two_mul]

theorem gCliffU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU3Step") = some ("cliffU3Step", d)
      ∧ d.params = ["wW", "ellW", "md", "tOff"]
      ∧ d.body = SExpr.add (SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.add
                      (SExpr.add
                        (SExpr.add
                          (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                            (SExpr.app "cliffLk"
                              [SExpr.mul (.lit 2) (.var "wW"),
                               SExpr.add (.var "ellW") (.lit 1), .var "tOff"]))
                          (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)]))
                        (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
                      (SExpr.app "cliffBack" [.var "ellW", .var "md"]))
                    (.lit 3))
                  (SExpr.app "cliffLk"
                    [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
                     SExpr.add (.var "tOff")
                       (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))]))
                (SExpr.app "cliffCmp" [SExpr.add (.var "ellW") (.lit 1)]))
              (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
            (SExpr.app "cliffVent" [SExpr.mul (.lit 2) (.var "wW")]))
          (SExpr.mul (.lit 3) (SExpr.app "czParity" [SExpr.mul (.lit 2) (.var "wW")])))
          (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **`cliffU3Step(wW, ellW, md, tOff)` — TWELVE SUMMANDS, ELEVEN NESTED `evalF_add_nat`s, AT
    AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s, WITH BOTH TABLES ON `Ctx.arrs`.**

THE ANSWER IS `u3StepCost`'s OWN `cliff` FIELD — the very vector §29's `gUnloop3Step_elab_cost`
proves of the elaborated circuit, so the two halves meet on a TERM and not on a transcription.

WRITTEN AT `ellW = e + 1`, the block's own `2 ≤ ell`.  That is what makes `cliffAdd(ellW+1)`'s
`14·(e+2) − 15` and `cliffCmp(ellW+1)`'s `11·(e+2) − 3` honest ℕ subtractions; both are restated as
`14·e + 13` / `13·e + 23` right where they are produced.

AND THE ONE STEP `gLoop4Step`'s CHAIN DID NOT NEED: `cliffVent`/`czParity` answer in `nv/2` and
`nv − nv/2`, and here `nv = 2·w3`.  `2*w3/2` is `w3` and `omega` does not know it inside an
exponent, so `hdiv`/`hsub` are rewritten INTO the two answers before they are spent. -/
theorem cliffU3Step_app_value (F : Nat) (c : Ctx) (wE elE mdE tE : SExpr)
    (wv e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 4) c elE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffU3Step" [wE, elE, mdE, tE])
      = (((u3StepCost wv e mdv tv tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3Step_lookup
  have hdiv : 2 * wv / 2 = wv := by omega
  have hsub : 2 * wv - wv = wv := by omega
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffU3Step" "cliffU3Step" [wE, elE, mdE, tE] d hfind,
      hparams, hbody, u3StepCost]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW", "md", "tOff"].zip
        ([wE, elE, mdE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have hm1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  -- the sub-expressions, each at the ONE fuel it is read at
  have h2w3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  have he3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    -- `norm_num` PUSHES THE CASTS AND THEN CANNOT CLOSE `↑e + 1 + 1 = ↑e + 2`; the ℕ-level
    -- identity `e + 1 + 1 = e + 2` is `rfl`, so the cast identity is too.  Pushing was the error.
    rfl
  have he4 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    -- `norm_num` PUSHES THE CASTS AND THEN CANNOT CLOSE `↑e + 1 + 1 = ↑e + 2`; the ℕ-level
    -- identity `e + 1 + 1 = e + 2` is `rfl`, so the cast identity is too.  Pushing was the error.
    rfl
  have hcube : SExpr.evalF gDefs (F + 3) c1
      (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
      = ((tv + 2 ^ (2 * wv) : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 3) c1 _ _ tv (2 ^ (2 * wv)) (by rw [evalF_var_any, ht1])
      (evalF_pow_nat gDefs (F + 3) c1 _ _ 2 (2 * wv) (evalF_lit_any _ _ _ _) h2w3)
  have hvent : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffVent" [SExpr.mul (.lit 2) (.var "wW")])
      = ((cliffPPTotalN wv + cliffPPTotalN wv + 3 * (2 ^ wv * 2 ^ wv) : ℕ) : ℂ) := by
    simpa only [hdiv, hsub] using cliffVent_app_value F c1 _ (2 * wv) h2w3
  have hcz : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "czParity" [SExpr.mul (.lit 2) (.var "wW")])
      = ((2 ^ wv * 2 ^ wv : ℕ) : ℂ) := by
    simpa only [hdiv, hsub] using czParity_app_value (F + 3) c1 _ (2 * wv) h2w3
  have hback : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "cliffBack" [.var "ellW", .var "md"])
      = ((2 * popCount mdv (e + 1 + 1) + 14 * (e + 1) + 2 : ℕ) : ℂ) :=
    cliffBack_app_value (F + 1) c1 _ _ (e + 1) mdv (by rw [evalF_var_any, he1])
      (by rw [evalF_var_any, hm1])
  have hadd : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)])
      = ((14 * e + 13 : ℕ) : ℂ) := by
    have h14 : 14 * (e + 2) - 15 = 14 * e + 13 := by omega
    simpa only [h14] using cliffAdd_app_value (F + 3) c1 _ (e + 2) he3 (by omega)
  have hcmp : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffCmp" [SExpr.add (.var "ellW") (.lit 1)])
      = ((11 * e + 19 : ℕ) : ℂ) := by
    have h13 : 11 * (e + 2) - 3 = 11 * e + 19 := by omega
    simpa only [h13] using cliffCmp_app_value (F + 3) c1 _ (e + 2) he3 (by omega)
  have hpc : popCount mdv (e + 1 + 1) = popCount mdv (e + 2) := rfl
  rw [← hpc]
  refine evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2)) ?_
    (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4)
  exact evalF_add_nat gDefs (F + 4) c1 _ _ _
    (3 * (2 ^ wv * 2 ^ wv))
    (evalF_add_nat gDefs (F + 4) c1 _ _ _
      (cliffPPTotalN wv + cliffPPTotalN wv + 3 * (2 ^ wv * 2 ^ wv))
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ (11 * e + 19)
          (evalF_add_nat gDefs (F + 4) c1 _ _ _
            ((lookupPPCost (2 * wv) (e + 2) (tv + 2 ^ (2 * wv)) tanf).cliff)
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ 3
              (evalF_add_nat gDefs (F + 4) c1 _ _ _
                (2 * popCount mdv (e + 1 + 1) + 14 * (e + 1) + 2)
                (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
                  (evalF_add_nat gDefs (F + 4) c1 _ _ _ (14 * e + 13)
                    (evalF_add_nat gDefs (F + 4) c1 _ _ (4 * wv)
                      ((lookupPPCost (2 * wv) (e + 2) tv tanf).cliff)
                      (evalF_mul_nat gDefs (F + 4) c1 _ _ 4 wv (evalF_lit_any _ _ _ _)
                        (by rw [evalF_var_any, hw1]))
                      (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) tv tanf hanf1
                        h2w3 he3 (by rw [evalF_var_any, ht1])))
                    hadd)
                  (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
                hback)
              (evalF_lit_any _ _ _ _))
            (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) (tv + 2 ^ (2 * wv)) tanf hanf1
              h2w3 he3 hcube))
          hcmp)
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
      hvent)
    (evalF_mul_nat gDefs (F + 4) c1 _ _ 3 (2 ^ wv * 2 ^ wv) (evalF_lit_any _ _ _ _) hcz)

/-! ### §29c **`gUnloop3Step` — THE TWENTY-FIRST COLUMN, WELDED** -/

noncomputable def gCtxU3S (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("ell", ell), ("modulus", modulus), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxU3S_vars (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ))
      , ("modulus", ((modulus : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxU3S_arrs (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxU3S]

theorem look_u3w (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "w3" = ((w3 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3e (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "ell" = ((ell : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3m (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "modulus" = ((modulus : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3t (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

qparmspec_def gU3SReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3Step"

theorem gUnloop3Step_resource_is_the_parse :
    gU3SReq.resource =
      [ (ResKey.toffoli, .app "toffU3Step" [.var "w3", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffU3Step" [.var "w3", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measU3Step" [.var "w3", .var "ell"])
      , (ResKey.clifford,
          .app "cliffU3Step" [.var "w3", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED, and — as in §26g — **no hypothesis at all on
    the SPEC side**.  Writing `ell = e + 1` is what buys that. -/
theorem gUnloop3Step_R_count_parsed (dim w3 e mdv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gU3SReq gDefs 64 (gCtxU3S dim w3 (e + 1) mdv tv tanf tbar)
      (u3StepCost w3 e mdv tv tanf tbar) := by
  intro key val hmem
  rw [gUnloop3Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF gDefs 64 (gCtxU3S dim w3 (e + 1) mdv tv tanf tbar)
      (.app "toffU3Step" [.var "w3", .var "ell"])
      = (((u3StepCost w3 e mdv tv tanf tbar).toff : ℕ) : ℂ) := by
    simp only [u3StepCost]
    exact toffU3Step_app_value 61 _ _ _ w3 (e + 1)
      (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [u3StepCost]
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).rot) ?_
    rw [evalF_lit_any]
    simp [u3StepCost]
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).meas) ?_
    simp only [u3StepCost]
    exact measU3Step_app_value 61 _ _ _ w3 (e + 1)
      (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
  · exact toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).cliff)
      (cliffU3Step_app_value 59 _ _ _ _ _ w3 e mdv tv tanf tbar
        (fun j => (gCtxU3S_arrs dim w3 (e + 1) mdv tv tanf tbar j).1)
        (fun j => (gCtxU3S_arrs dim w3 (e + 1) mdv tv tanf tbar j).2)
        (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
        (by rw [evalF_var_any, look_u3m]) (by rw [evalF_var_any, look_u3t]))

/-- **`gUnloop3Step`'s COLUMN HOLDS** — five keys, on the ELABORATED call, against a real
    `Tanf` AND a real `Tbar`.

FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only — Gidney 2025 publishes
Toffolis and qubits, and Additions|Lookups|Phaseups|Toffolis; no Clifford, T or measurement column
exists in the paper. -/
theorem gUnloop3Step_R_count_parsed_holds (dim w3v e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w3v) (helE : elE.eval env aenv = e + 1)
    (hmdE : mdE.eval env aenv = mdv) (htE : tE.eval env aenv = tv)
    (hw : 1 ≤ w3v) (hf : 5 ≤ off) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 37) env
        (Circ.call "gUnloop3Step"
          [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] mm))
      gU3SReq gDefs 64 (gCtxU3S dim w3v (e + 1) mdv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gUnloop3Step_elab_cost env env off wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE mm hm
      w3v e mdv tv tanf tbar hanf hbar hwE helE hmdE htE hw hf)
    (gUnloop3Step_R_count_parsed dim w3v e mdv tv tanf tbar)

/-! ### §29d THE CONTROLS -/

/-- A concrete cost-column witness at the corrected minimum fuel 42. This old resource
point is not a semantic-admissibility witness; no parsed `requires` proof is claimed. -/
theorem gUnloop3Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (5 + 37) []
        (Circ.call "gUnloop3Step"
          [.lit 2, .lit 2, .lit 3, .lit 20480, .lit 4096, .lit 32768, .lit 36864, .lit 24576,
           .lit 2, .lit 0, .lit 69632, .lit 16384, .lit 4096] MapExpr.idM))
      gU3SReq gDefs 64
      (gCtxU3S 131072 2 2 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gUnloop3Step_R_count_parsed_holds 131072 2 1 3 69632
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 5
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    (.lit 2) (.lit 2) (.lit 3) (.lit 20480) (.lit 4096) (.lit 32768) (.lit 36864) (.lit 24576)
    (.lit 2) (.lit 0) (.lit 69632) (.lit 16384) (.lit 4096) MapExpr.idM rfl rfl rfl rfl rfl rfl
    rfl (by norm_num) (by omega)

/-- The strict width-three step costs 416 Cliffords: the comparator repair's 428 plus the two
three-gate flip loops gave 434, and the two parity grids (`3·16` each, 2026-10-09) replace two
per-bit vent bands that priced `114` together at these tables. The Toffoli, T and measurement
counts remain 31, 217 and 39. -/
theorem gUnloop3Step_witness_cost_is_nonzero :
    u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 217, toff := 31, cliff := 416, rot := 0, meas := 39 } := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **`Tanf` IS LOAD-BEARING; `Tbar` IS NOT (2026-10-09).**  `Tanf ≡ 0` drops `clifford` by
    `48` — the two `cxTable` terms inside the two `lookupPP`s.  `Tbar ≡ 0` changes nothing: the two
    phaseups are record-parity grids, `3·16` Cliffords each whatever the table.  (The per-bit vent
    bands they replaced priced `114` at these tables and `0` at `Tbar ≡ 0`.) -/
theorem gUnloop3Step_column_reads_Tanf_not_Tbar :
    (u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 416
  ∧ (u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 416
  ∧ (u3StepCost 2 1 3 69632 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 368
  ∧ (u3StepCost 2 1 3 69632 (fun _ => 0) (fun _ => 0)).cliff = 368 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN]
      decide

theorem gUnloop3Step_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gUnloop3Step"
        [.lit 2, .lit 2, .lit 3, .lit 20480, .lit 4096, .lit 32768, .lit 36864, .lit 24576,
         .lit 2, .lit 0, .lit 69632, .lit 16384, .lit 4096] MapExpr.idM) = none :=
  rfl

#print axioms gUnloop3Step_resource_is_the_parse
#print axioms gUnloop3Step_R_count_parsed
#print axioms gUnloop3Step_R_count_parsed_holds
#print axioms gUnloop3Step_column_is_satisfiable
#print axioms gUnloop3Step_witness_cost_is_nonzero
#print axioms gUnloop3Step_column_reads_Tanf_not_Tbar
#print axioms gUnloop3Step_unelaborated_call_refuses_to_price
#print axioms gToffU3Step_lookup
#print axioms gMeasU3Step_lookup
#print axioms gCliffU3Step_lookup
#print axioms cliffU3Step_app_value

end FormalRV.Audit.Gidney2025.ResourceProof
