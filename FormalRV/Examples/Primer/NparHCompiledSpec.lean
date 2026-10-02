import FormalRV.Examples.Primer.NparHPPMSpecSat
import FormalRV.Examples.Primer.NparHCompilerCertificate

/-!
# The actual nparH specification from local compilation certificates

The parsed target row and source quantum-row proof are reused. The compiled-loop equation
comes from the compositional PendingCertificate built from local Hadamard rotation rules.
The existing cleanliness and junk-forgetting lemmas provide the end-of-gadget responsibility.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.NparHCompiledSpec

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.HLoopEncapsulation FormalRV.QParamPPM.JunkForget
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpecPPM.KetStabTransport
open FormalRV.Examples.Primer.NparHPin FormalRV.Examples.Primer.NparHSpecReads
open FormalRV.Examples.Primer.NparHClean
open FormalRV.Examples.Primer.SpecTargets (nparH nparH_defs)
open Matrix

/-- Reuse the source's parsed Σ row at any valid placement, with compilation supplied by
local certificates rather than an enclosing loop-semantic assumption. -/
theorem pointwise (b : SpecBlock) (de : DefEnv) (F : Nat)
    (genv : PPMGadgetEnv) (aenv : ArrEnv) (ab mb ma : GExpr)
    (hbind : b.binders = []) (hA : b.assumes = nparH.assumes) (hE : b.ensures = nparH.ensures)
    (dim : Nat) (env : VarEnv)
    (hab : ∀ k : Nat, ab.eval (("i", k) :: env) aenv = ab.eval env aenv)
    (hmb : ∀ k : Nat, mb.eval (("i", k) :: env) aenv = mb.eval env aenv)
    (hma : ∀ k : Nat, ma.eval (("i", k) :: env) aenv = ma.eval env aenv)
    (hn : 0 < (GExpr.var "n").eval env aenv)
    (hfit : (GExpr.var "base").eval env aenv + (GExpr.var "n").eval env aenv ≤ dim)
    (H : LoopWires dim ((GExpr.var "n").eval env aenv)
      (fun i => (GExpr.var "base").eval env aenv + i) (ma.eval env aenv)
      (fun i j => ab.eval env aenv + 3 * i + j) (fun i m => mb.eval env aenv + 9 * i + m)) :
    ∃ C : BaseCom dim,
      ppmDenote genv 8 aenv dim ab mb ma env nparHBodyP = some C
        ∧ specTriple b de F (ctxOfEnv dim env) dim C := by
  refine ⟨_, nparH_lowers genv aenv dim env ab mb ma, ?_⟩
  -- the block's input is the all-zero ket
  have hρ : Ket.toVec de F (ctxOfEnv dim env) dim nparHPreKet = f_to_vec dim (fun _ => false) :=
    FormalRV.QParamSpec.QParamSpec.Meaning.toVec_ketConst_false de F (ctxOfEnv dim env) dim _
  have hlow0 := NparHCompilerCertificate.locally_derived_lowering dim env aenv ab mb ma hab hmb hma H
  rw [← hBandCom_eq_foldl dim ((GExpr.var "base").eval env aenv)
        ((GExpr.var "n").eval env aenv)] at hlow0
  -- the `.prog` row of `nparH`, read as a row of `b`
  have hCs : specTriple b de F (ctxOfEnv dim env) dim
      (FormalRV.QParam.Ex1.hBandCom dim ((GExpr.var "base").eval env aenv)
        ((GExpr.var "n").eval env aenv)) :=
    specTriple_congr_fields (hbind.trans nparH_binders_pin.symm).symm hA.symm hE.symm
      (nparH_prog_row de F dim env aenv hfit)
  refine specTriple_of_junk_forgotten b de F (ctxOfEnv dim env) dim _
    (FormalRV.QParam.Ex1.hBandCom dim ((GExpr.var "base").eval env aenv)
      ((GExpr.var "n").eval env aenv))
    (junkFoldL (hCellJ dim (fun i j => ab.eval env aenv + 3 * i + j)
                  (fun i m => mb.eval env aenv + 9 * i + m))
      (List.range ((GExpr.var "n").eval env aenv)) id)
    hbind nparHPreKet nparHPostKet (hA.trans nparH_assumes_pin) (hE.trans nparH_ensures_pin)
    nparH_asWriter_none hCs ?_ ?_
  · -- `hlow`: the junk-lowering read at the block's input, which is clean on the loop's clean
    -- set because it is the all-zero state
    rw [hρ]
    exact hlow0 _ (hLoopClean_clean_zero H hn)
  · -- `hJ`: the junk is invisible after forgetting the unnamed wires
    rw [hρ]
    exact forgetRest_hLoopJunk dim _ _ _ _ _ H _
      (priv_mem_restWires H _ (nparH_post_wires_in_band de F dim env aenv)) _
      (fun i hi => hCellPriv_clean_after_hBandCom H hi)

/-- The original parsed precondition discharges the canonical placement at every admitted
parameter assignment. No compiled-state or enclosing loop-error premise remains. -/
theorem artifact_spec (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv) (aenv : ArrEnv) :
    ppmSpecSat nparH de F genv 8 aenv
      (GExpr.add (.var "base") (.var "n"))
      (GExpr.add (.var "base") (GExpr.mul (.lit 4) (.var "n")))
      (GExpr.add (.var "base") (GExpr.mul (.lit 13) (.var "n")))
      nparHBodyP := by
  intro dim env hpre
  obtain ⟨hn, hfit, _⟩ := nparH_pre_reads de F dim env aenv hpre
  exact pointwise nparH de F genv aenv _ _ _ nparH_binders_pin rfl rfl dim env
    (fun k => by simp only [eval_add, eval_var_base, NparHPPMSpecSat.eval_var_n])
    (fun k => by simp only [eval_add, eval_mul, lit_eval, eval_var_base,
      NparHPPMSpecSat.eval_var_n])
    (fun k => by simp only [eval_add, eval_mul, lit_eval, eval_var_base,
      NparHPPMSpecSat.eval_var_n]) hn hfit
    (by simpa only [eval_add, eval_mul, lit_eval] using
      NparHPPMSpecSat.nparH_loopWires_of_pre de F aenv dim env hpre)

theorem artifact_nonvacuous (de : DefEnv) (F : Nat) :
    ppmSpecSat_nonvacuous nparH de F := nparH_is_satisfiable de F

#verify_clean FormalRV.Examples.Primer.NparHCompiledSpec.pointwise
#verify_clean FormalRV.Examples.Primer.NparHCompiledSpec.artifact_spec

end FormalRV.Examples.Primer.NparHCompiledSpec
