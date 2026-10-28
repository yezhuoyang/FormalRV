import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Readout.HoareLoop3FinalReadout

/-!
# Basis gLoop3 output writer

This module interprets the basis `gLoop3` output writer `output` (the basis-state form of the `gLoop3` output,
not the coherent row's `ensures`). The modular power `value` uses the existing source-expression evaluators
(`value_eval`); all bands use the shared cell bridge (`output_cells`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Output

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs pAt_app_value)
open HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open HoareDlogTables (Tables)
open HoareLoop3TableAgreement (fuel)
open HoareLoop1CopyCells (wordCells)

def band (base : String) (width : SExpr) : Band := .strided .q
  (.add (.var base) (.lit 1))
  (.add (.add (.var base) (.mul (.lit 3) width)) (.lit 1)) (.lit 3)

def value : SExpr := .app "powMod" [.app "gpAt" [.var "i"], .var "dlog",
  .app "pAt" [.var "i"]]

def output : Writer :=
  .tensor
    (.tensor
      (.tensor
        (.tensor (.ketE (.var "dlog") (band "dlogBase" (.var "D")))
          (.ketE value (band "resBase" (.add (.var "ell") (.lit 1)))))
        (.ketConst false (band "helpBase" (.add (.var "ell") (.lit 1)))))
      (.ketConst false (.range .q (.var "addrBase")
        (.add (.var "addrBase") (.mul (.lit 2) (.var "w3"))))))
    (.ketConst false (.range .q (.var "ppBase")
      (.add (.var "ppBase") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))))

theorem value_eval (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c)
    (hp1 : 1 < T.pr (v "i")) :
    SExpr.evalF gDefs (fuel F v) c value =
      ((T.gr (v "i") ^ v "dlog" % T.pr (v "i") : Nat) : ℂ) := by
  have hf : fuel F v = (fuel F v - 3) + 3 := by unfold fuel; omega
  rw [hf]
  exact powMod_app_value (fuel F v - 3 + 2) c _ _ _ _ _ _
    (gpAt_app_value (fuel F v - 3) c _ _ (valN_var _ _ _ _ _ (hv "i")) T.gr hT.2.1)
    (valN_var _ _ _ _ _ (hv "dlog"))
    (pAt_app_value (fuel F v - 3) c _ _ (valN_var _ _ _ _ _ (hv "i")) T.pr hT.1)
    hp1

theorem output_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c)
    (hp1 : 1 < T.pr (v "i")) :
    writerCells gDefs (fuel F v) c output = HoareLoop3FinalReadout.output v (v "dlog")
      (T.gr (v "i") ^ v "dlog" % T.pr (v "i")) := by
  have vv (s : String) := valN_var gDefs (fuel F v) c s (v s) (hv s)
  have wires (base : String) (W : SExpr) (n : Nat)
      (hn : SExpr.evalF gDefs (fuel F v) c W = (n : ℂ)) :
      Band.wires gDefs (fuel F v) c (band base W) = strideWires (v base + 1) 3 n := by
    rw [band, wires_strided_q _ _ _ _ _ _ _ _ 3
      (evalF_add_nat _ _ _ _ _ _ 1 (vv base) (evalF_lit_any _ _ _ _))
      (evalF_add_nat _ _ _ _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _ (vv base)
        (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _) hn)) (evalF_lit_any _ _ _ _))
      (evalF_lit_any _ _ _ _) (by decide)]
    rw [show v base + 3 * n + 1 - (v base + 1) = 3 * n by omega,
      stride_cells _ _ (by decide)]
  have hn := evalF_add_nat gDefs (fuel F v) c _ _ _ 1 (vv "ell") (evalF_lit_any _ _ _ _)
  have wa := evalF_mul_nat gDefs (fuel F v) c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (vv "w3")
  simp only [output, writerCells_tensor]
  rw [cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (wires "dlogBase" _ _ (vv "D"))
      (valN_toN (vv "dlog")),
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (wires "resBase" _ _ hn)
      (valN_toN (value_eval F c v hv T hT hp1)),
    cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (wires "helpBase" _ _ hn),
    HoareLoop1Contract.range_zero _ _ _ _ _ _ (vv "addrBase")
      (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") wa),
    HoareLoop1Contract.range_zero _ _ _ _ _ _ (vv "ppBase")
      (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase")
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) wa))]
  simp only [HoareLoop3FinalReadout.output, HoareLoop3InitState.exponent,
    HoareLoop3InitState.residue, HoareLoop3InitState.address, HoareLoop3InitState.products,
    HoareLoop3RoundState.helperValue, wordCells, zeroBandCells, Nat.zero_testBit,
    Nat.one_mul, Nat.add_sub_cancel_left]

#verify_clean value_eval
#verify_clean output_cells

end FormalRV.Audit.Gidney2025.HoareLoop3Output
