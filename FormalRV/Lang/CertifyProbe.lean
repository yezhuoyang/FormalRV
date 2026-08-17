/-
  FormalRV.Lang.CertifyProbe — AUDIT SCRATCH for the LANE CERTIFY pass.

  Not part of the suite: it proves nothing and is imported by nothing. It exists so that the
  certifier gets a module that ACTUALLY ELABORATES (every `lake build` of the suite proper was a
  cache replay), and so that two claims made in prose can be checked by the kernel:

    1. `#print axioms` on the headline theorem of every exercise, read from the OLEANS.
    2. Whether the FOUR ASAP depth analyses the suite defines are the same function.
-/
import FormalRV.Lang.ExA_Reversible
import FormalRV.Lang.ExB_HPhase
import FormalRV.Lang.ExC_MeasCif
import FormalRV.Lang.ExD_CtrlEmbedIte
import FormalRV.Lang.ExE_Loops
import FormalRV.Lang.ExF_CallInvPrim
import FormalRV.Lang.ExG_NestedShape
import FormalRV.Lang.ExH_QFT
import FormalRV.Lang.ExI_Adder
import FormalRV.Lang.ExJK_ModExp
import FormalRV.Lang.Ex2_AdderCorrect

namespace FormalRV.Lang.CertifyProbe

open FormalRV.Shor.Program.GateLang

/-! ## 1. Axiom census of the headline theorems -/

#print axioms FormalRV.Lang.ExA.CCX_S
#print axioms FormalRV.Lang.ExA.seq_S
#print axioms FormalRV.Lang.ExB.rzLadder_S
#print axioms FormalRV.Lang.ExB.hLayer_S_and_R
#print axioms FormalRV.Lang.ExC.gadgetPaper_C_spec
#print axioms FormalRV.Lang.ExD.ctrl_S_matrix
#print axioms FormalRV.Lang.ExD.embed_S
#print axioms FormalRV.Lang.ExD.ite_S
#print axioms FormalRV.Lang.ExE.forRangeH_same_unitary
#print axioms FormalRV.Lang.ExF.inv_then_forward_is_identity
#print axioms FormalRV.Lang.ExF.costN?_reverse
#print axioms FormalRV.Lang.ExG.nested_S
#print axioms FormalRV.Lang.ExG.nested_A_program
#print axioms FormalRV.Lang.ExH.qft_S_entry
#print axioms FormalRV.Lang.ExH.qft_R_depth_eq_gateCount
#print axioms FormalRV.Lang.ExI.adder_S
#print axioms FormalRV.Lang.ExI.adder_A
#print axioms FormalRV.Lang.ExJK.ladder_eq_pow
#print axioms FormalRV.Lang.ExJK.modExpStage_toBaseCom_eq_none
#print axioms FormalRV.Lang.circUnitary?_sound

/-! ## 2. ARE THE FOUR DEPTH ANALYSES ONE FUNCTION?  Nobody in the suite says. -/

-- ExA vs ExB: both are ASAP over the SHIPPED `Layering.opSupports`.  NOT definitionally equal,
-- and NO theorem in the suite relates them.  (`rfl` here fails — kept as a comment so the file
-- still builds; the numeric probes below are the evidence.)
-- example (env aenv c) : ExA.circDepth? env aenv c = ExB.gateDepth env aenv c := by rfl

private def lit (n : Nat) : GExpr := .lit n

/-- Three disjoint H's: ExA/ExB/ExE should all say 1; ExH's total version too. -/
private def hDisj : Circ := Circ.H (lit 0) ⨾ Circ.H (lit 1) ⨾ Circ.H (lit 2)
/-- A measurement + a classical-conditioned X on a DIFFERENT wire. -/
private def measCif : Circ := Circ.measure (lit 0) (lit 5) ⨾ Circ.cif (lit 5) (Circ.X (lit 1))
/-- An un-inlined call: the refusal test. -/
private def callC : Circ := Circ.X (lit 0) ⨾ Circ.call "f" [] MapExpr.idM

#eval (ExA.circDepth? [] [] hDisj, ExB.gateDepth [] [] hDisj,
       ExE.circLayerDepth [] [] hDisj, ExH.circDepth [] [] hDisj)
#eval (ExA.circDepth? [] [] measCif, ExB.gateDepth [] [] measCif,
       ExE.circLayerDepth [] [] measCif, ExH.circDepth [] [] measCif)
#eval (ExA.circDepth? [] [] callC, ExB.gateDepth [] [] callC,
       ExE.circLayerDepth [] [] callC, ExH.circDepth [] [] callC)

-- Does `ctrl` over a two-gate block lower at all?  (ExD's `ctrl_S` needs `toGate? = some g`.)
#eval Circ.toGate? [] [] (Circ.ctrl (lit 0) (Circ.X (lit 1) ⨾ Circ.X (lit 2)))
-- …and over a Toffoli body?  (`Gate.ctrlBy` has no 3-control gate — the ExJK blocker.)
#eval Circ.toGate? [] [] (Circ.ctrl (lit 0) (Circ.CCX (lit 1) (lit 2) (lit 3)))

end FormalRV.Lang.CertifyProbe
