import FormalRV.Audit.Textbook.Semantic.Composition.Proof
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops
import FormalRV.QParamSpec.QParam.QParamCompose
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.IdealIQFTRead

/-!
# One trip of the semi-classical inverse QFT: `gIdealIQFTRead`

The unit is the gadget of `GE2021.prog`

    gadget gIdealIQFTRead[q: expWire + (m + 1)*wExp](wExp, expWire, m, nA):
      for 0 ≤ i < wExp:
        for (m*wExp//nA)*nA ≤ u < m*wExp + i:
          ctrl expWire + u:
            Rz(expWire + m*wExp + i, m*wExp + i - u)
        H(expWire + m*wExp + i)

with its block `spec gIdealIQFTRead` in the same source. The circuit is a suffix of the inverse-QFT
ladder of the textbook audit, so nothing new is proved about rotations: `iqrCom` and `iqrMat` are
`ascCom` and `ascMat` over the `QftInv` stages based at `expWire + L`, with
`L = iqrFloor wExp m nA`, running stages `D … D + wExp - 1` with
`D = iqrDepth wExp m nA = m*wExp - L`. This module proves the lowering of the parsed call rung by
rung, stage by stage and loop by loop (`iqr_rung_lower`, `iqr_stage_lower`, `iqr_lower`), that the
three-band input and two-band output writers are one `bandOverW` over the background
(`iqr_writeBits_splice`, `iqr_writeBits_eq_bandOverW`), that the ladder acts on the window
(`iqr_ladder_acts`, `iqr_acts`), and the value chain of the `rev` define (`ge_rev_lookup`,
`ge_rev_value`).

## The block

Its three binders split the exponent register into a settled prefix `p`, the already-transformed
middle `x` of width `ladderLen(wExp, nA, m, 0)`, and this trip's fresh window `z` of width `wExp`;
the `ensures` is the `Σ y < 2^wExp` with coefficient
`(1/sqrt(2^wExp)) * ω(-rev(z, wExp)*(x + 2^ladderLen*y), 2^(ladderLen + wExp))`.

## Scope

The module states the parse's expressions (`iqrLE`, `iqrLAD`) and parameter lookups (`IQRParamsAt`),
but the sections for the bands' wires, the coefficient, the row, the meeting of parse and call, and
the `resource` column (§8–§12) hold no theorem about the row; this module does not prove the row.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.IdealIQFTRead`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.QftInv
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1W (bandOverW)
open FormalRV.Framework.BaseCom
open Matrix

/-! ## §1a The substituted body -/

variable {aenv : ArrEnv}

theorem iqr_body_subst (wExp expWire mv nA : Nat) (eenv : VarEnv)
    (wExpE expWireE mE nAE : GExpr)
    (hw : wExpE.eval eenv aenv = wExp) (he : expWireE.eval eenv aenv = expWire)
    (hmv : mE.eval eenv aenv = mv) (hn : nAE.eval eenv aenv = nA) :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFTRead" = some d
      ∧ d.body.substE (d.params.zip
          ([wExpE, expWireE, mE, nAE].map
            (fun e => GExpr.lit (e.eval eenv aenv))))
        = Circ.forRange "i" (.lit 0) (.lit wExp)
            (Circ.seq
              (Circ.forRange "u"
                (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
                (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                (Circ.ctrl (GExpr.add (.lit expWire) (.var "u"))
                  (Circ.Rz
                    (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp)))
                      (.var "i"))
                    (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                      (.var "u")))))
              (Circ.H (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp)))
                        (.var "i")))) :=
  ⟨_, rfl, by rw [← hw, ← he, ← hmv, ← hn]; rfl⟩

/-! ## §1b The per-stage lowering -/

/-- the body of one outer trip, with `i` still a variable. -/
def iqrCell (wExp expWire mv nA : Nat) : Circ :=
  Circ.seq
    (Circ.forRange "u"
      (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
      (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
      (Circ.ctrl (GExpr.add (.lit expWire) (.var "u"))
        (Circ.Rz
          (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
          (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i")) (.var "u")))))
    (Circ.H (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp))) (.var "i")))

theorem iqr_rung_lower (dim wExp expWire mv nA k f : Nat) (venv eenv : VarEnv) :
    Circ.toBaseCom aenv dim
      (unrollAsc (fun j =>
        elabAt geGadgets aenv (f + 2)
          (("u", iqrFloor wExp mv nA + j) :: ("i", k) :: eenv)
          (Circ.ctrl (GExpr.add (.lit expWire) (.var "u"))
            (Circ.Rz
              (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
              (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i")) (.var "u")))))
        (iqrDepth wExp mv nA + k))
      venv 0
    = some (ascCom (rungCell dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + k))
              (iqrDepth wExp mv nA + k)) := by
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc aenv dim venv 0 _
    (rungCell dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + k)) (fun j => ?_) _
  have hfl : iqrFloor wExp mv nA ≤ mv * wExp := iqrFloor_le wExp mv nA
  have hc : (GExpr.add (GExpr.lit expWire) (GExpr.var "u")).eval
        (("u", iqrFloor wExp mv nA + j) :: ("i", k) :: eenv) aenv =
        expWire + (iqrFloor wExp mv nA + j) := rfl
  have ht : (GExpr.add (GExpr.add (GExpr.lit expWire) (GExpr.mul (.lit mv) (.lit wExp)))
        (GExpr.var "i")).eval (("u", iqrFloor wExp mv nA + j) :: ("i", k) :: eenv) aenv
      = expWire + mv * wExp + k := rfl
  have hd : (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (GExpr.var "i"))
        (GExpr.var "u")).eval (("u", iqrFloor wExp mv nA + j) :: ("i", k) :: eenv) aenv
      = mv * wExp + k - (iqrFloor wExp mv nA + j) := rfl
  rw [show f + 2 = (f + 1) + 1 from rfl, FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz,
      hc, ht, hd]
  show (some (Com.embedU (BaseUCom.controlled_Rz (0 + (expWire + (iqrFloor wExp mv nA + j)))
        (0 + (expWire + mv * wExp + k))
        (-(Real.pi / (2 : ℝ) ^ (mv * wExp + k - (iqrFloor wExp mv nA + j)))))) : Option
          (BaseCom dim))
      = _
  rw [Nat.zero_add, Nat.zero_add, rungCell]
  have e1 : expWire + (iqrFloor wExp mv nA + j) = expWire + iqrFloor wExp mv nA + j := by omega
  have e2 : expWire + mv * wExp + k = expWire + iqrFloor wExp mv nA +
    (iqrDepth wExp mv nA + k) := by
    simp only [iqrDepth, iqrFloor] at hfl ⊢; omega
  have e3 : mv * wExp + k - (iqrFloor wExp mv nA + j) = iqrDepth wExp mv nA + k - j := by
    simp only [iqrDepth, iqrFloor] at hfl ⊢; omega
  rw [e1, e2, e3]

theorem iqr_stage_lower (dim wExp expWire mv nA k f : Nat) (venv eenv : VarEnv) :
    Circ.toBaseCom aenv dim
      (elabAt geGadgets aenv (f + 4) (("i", k) :: eenv) (iqrCell wExp expWire mv nA))
      venv 0
    = some (stageCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + k)) := by
  have hfl : iqrFloor wExp mv nA ≤ mv * wExp := iqrFloor_le wExp mv nA
  have htrip : (GExpr.add (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.var "i")).eval
        (("i", k) :: eenv) aenv
      - (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.lit nA))
          (GExpr.lit nA)).eval (("i", k) :: eenv) aenv
      = iqrDepth wExp mv nA + k := by
    show mv * wExp + k - mv * wExp / nA * nA = iqrDepth wExp mv nA + k
    simp only [iqrDepth, iqrFloor] at hfl ⊢; omega
  have hlo : (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.lit nA))
          (GExpr.lit nA)).eval (("i", k) :: eenv) aenv = iqrFloor wExp mv nA := rfl
  have hH : (GExpr.add (GExpr.add (GExpr.lit expWire) (GExpr.mul (.lit mv) (.lit wExp)))
              (GExpr.var "i")).eval (("i", k) :: eenv) aenv
      = (expWire + iqrFloor wExp mv nA) + (iqrDepth wExp mv nA + k) := by
    show expWire + mv * wExp + k = _
    simp only [iqrDepth, iqrFloor] at hfl ⊢; omega
  rw [show f + 4 = (f + 3) + 1 from rfl, iqrCell, FormalRV.QParam.elab_seq,
      show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_forRange,
      FormalRV.QParam.elab_H, htrip, hlo, hH]
  show (match Circ.toBaseCom aenv dim _ venv 0, Circ.toBaseCom aenv dim _ venv 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [iqr_rung_lower dim wExp expWire mv nA k f venv eenv]
  show (match (some (Com.embedU (BaseUCom.H
          (0 + ((expWire + iqrFloor wExp mv nA) + (iqrDepth wExp mv nA + k))))) : Option
          (BaseCom dim)) with
        | some y => some (Com.useq (ascCom (rungCell dim (expWire + iqrFloor wExp mv nA)
            (iqrDepth wExp mv nA + k)) (iqrDepth wExp mv nA + k)) y) | _ => none) = _
  rw [Nat.zero_add]
  rfl

theorem iqr_lower (dim wExp expWire mv nA f : Nat) (venv eenv : VarEnv)
    (wExpE expWireE mE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (hw : wExpE.eval eenv aenv = wExp) (he : expWireE.eval eenv aenv = expWire)
    (hmv : mE.eval eenv aenv = mv) (hn : nAE.eval eenv aenv = nA) :
    Circ.toBaseCom aenv dim
      (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp))
      venv 0
    = some (iqrCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp) := by
  obtain ⟨d, hfind, hsub⟩ := iqr_body_subst wExp expWire mv nA eenv wExpE expWireE mE nAE
    hw he hmv hn
  rw [show f + 6 = (f + 5) + 1 from rfl,
      FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := f + 5)
        (env := eenv) (h := hfind) (args := [wExpE, expWireE, mE, nAE]) (hm := hmp), hsub,
      show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_forRange]
  show Circ.toBaseCom aenv dim
      (unrollAsc (fun k => elabAt geGadgets aenv (f + 4) (("i", 0 + k) :: eenv)
        (iqrCell wExp expWire mv nA)) (wExp - 0)) venv 0 = _
  simp only [Nat.sub_zero, Nat.zero_add]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc aenv dim venv 0 _
    (fun j => stageCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + j))
    (fun k => ?_) _
  exact iqr_stage_lower dim wExp expWire mv nA k f venv eenv

/-! ## §5 The two `define` value chains the block spends -/

theorem ge_rev_lookup : geDefs.find? (fun p => p.1 == "rev")
    = some ("rev", { params := ["x","n"], body := geRevBody }) := rfl

theorem ge_rev_value (F : Nat) (c : Ctx) (Z W : SExpr) (z w : Nat)
    (hZ : SExpr.evalF geDefs (F+1) c Z = (z : ℂ))
    (hW : SExpr.evalF geDefs (F+1) c W = (w : ℂ)) :
    SExpr.evalF geDefs (F+2) c (SExpr.app "rev" [Z, W]) = ((revN w z : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F+2) c (SExpr.app "rev" [Z, W])
      = SExpr.evalF geDefs (F+1)
          { c with vars := [("x", SExpr.evalF geDefs (F+1) c Z),
                            ("n", SExpr.evalF geDefs (F+1) c W)] ++ c.vars }
          geRevBody := by
    show SExpr.evalF geDefs ((F+1)+1) c (SExpr.app "rev" [Z, W]) = _
    conv_lhs => rw [SExpr.evalF]
    rw [ge_rev_lookup]
    rfl
  rw [hunf, hZ, hW, geRevBody]
  set c' : Ctx := { c with vars := [("x", ((z : Nat) : ℂ)), ("n", ((w : Nat) : ℂ))] ++ c.vars }
    with hc'
  have hn' : c'.lookupVar "n" = ((w : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hx' : ∀ (zz : ℂ), (c'.withVar "i" zz).lookupVar "x" = ((z : Nat) : ℂ) := by
    intro zz; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  have hn2 : ∀ (zz : ℂ), (c'.withVar "i" zz).lookupVar "n" = ((w : Nat) : ℂ) := by
    intro zz; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  have hi2 : ∀ (k : Nat), (c'.withVar "i" ((k : Nat) : ℂ)).lookupVar "i" = ((k : Nat) : ℂ) := by
    intro k; simp [Ctx.withVar, Ctx.lookupVar]
  rw [valN_sum geDefs (F+1) c' "i" (.var "n") _ w (fun k => bitN z k * 2 ^ (w - 1 - k))
        (valN_var _ _ _ _ _ hn')
        (fun k hk => by
          refine evalF_mul_nat _ _ _ _ _ (bitN z k) (2 ^ (w - 1 - k)) ?_ ?_
          · exact bit_value_gen geDefs ge_bit_lookup F (c'.withVar "i" ((k : Nat) : ℂ))
              (.var "x") (.var "i") z k (valN_var _ _ _ _ _ (hx' _))
              (valN_var _ _ _ _ _ (hi2 k))
          · refine valN_pow _ _ _ _ _ 2 (w - 1 - k) (evalF_lit_any _ _ _ _) ?_
            refine valN_sub _ _ _ _ _ (w - 1) k ?_ (valN_var _ _ _ _ _ (hi2 k)) (by omega)
            exact valN_sub _ _ _ _ _ w 1 (valN_var _ _ _ _ _ (hn2 _))
              (evalF_lit_any _ _ _ _) (by omega))]
  rw [revN, ge_revBitsN_foldl]

open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (idealReadCost gIdealIQFTRead_elab_cost tIdealRead_value cliffIdealRead_value rotIdealRead_value)

end FormalRV.Audit.GidneyEkera2021.SemanticProof

/-! ## The gate — every theorem in this file, axiom-checked. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrFloor_le
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_body_subst
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_rung_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_stage_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_writeBits_eq_bandOverW
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_writeBits_splice
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_revN_zero
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_ladder_acts
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.c_eval_iqrCom
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_acts
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_rev_lookup
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_revBitsN_foldl
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_rev_value
