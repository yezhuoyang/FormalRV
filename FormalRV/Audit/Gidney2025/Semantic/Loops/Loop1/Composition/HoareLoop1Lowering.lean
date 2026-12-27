import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Readout.HoareLoop1ReadoutContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CopyContract
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCoherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoarePowerProductRelease
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopLowering
import FormalRV.QParamSpec.Hoare.LoweringEnv

/-! # The first loop, lowered

The parsed `gLoop1` window is eight statements: the copy of the exponent slice, the power
product, the ANF table into rail 0, the placed measured adder, the X-readout of rail 0, the
vent (for every set readout bit `b`, a `Z` on every product wire whose cube entry has bit `b`),
the release of the tree, and the uncopy.  Every statement is pinned off the parse
(`iteration_shape`, `parsed_pp`, `parsed_table`, `parsed_vent`, `parsed_release`) and lowered at
the loop's own call environment (`iteration_lower`); the whole body is the canonical range fold
(`body_lower`). -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop1Lowering

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open ResourceProof (gGadgets)
open HoareLoop1LookupContract (callEnv parentEnv recordStride)
open HoareLoop1CopyContract (iteration copyStatement uncopyStatement)
open HoareLoop1AdderContract (recordBase adderStatement adderArgs)
open HoareLoop1ReadoutContract (readoutStatement readoutArgs)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_cif)
open FormalRV.Audit.Gidney2025.TableLoop (tblAllCom tblLoopCirc tbl_loop_lower)
open FormalRV.Audit.Gidney2025.LookupPP (ppLoopE g25_pp_lower)
open FormalRV.Audit.Gidney2025.PPRelease (ppReleaseCom lamCZ)

def body : Circ := match GadgetEnv.find gGadgets "gLoop1" with
  | some d => d.body
  | none => .skip

theorem body_shape : body = .forRange "j" (.lit 0) (.var "W1") iteration := rfl

/-! ## §1 The eight statements, pinned -/

def ppStatement : Circ := match iteration with
  | .seq _ (.seq pp _) => pp
  | _ => .skip

def tableStatement : Circ := match iteration with
  | .seq _ (.seq _ (.seq tbl _)) => tbl
  | _ => .skip

def ventStatement : Circ := match iteration with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq vent _))))) => vent
  | _ => .skip

def releaseStatement : Circ := match iteration with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq rel _)))))) => rel
  | _ => .skip

/-- the trip's record stride, as parsed -/
def strideE : GExpr :=
  .sub (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1")) (.mul (.lit 2) (.var "D"))) (.lit 2)
/-- trip `j`'s record base (the adder's slots come first in time) -/
def recE : GExpr := .add (.var "cb") (.mul (.var "j") strideE)
/-- trip `j`'s table cube -/
def cubeE : GExpr := .add (.var "tOff") (.mul (.var "j") (.pow (.lit 2) (.var "w1")))
/-- the readout's record base -/
def mxRecE : GExpr := .sub (.add recE (.var "D")) (.lit 1)
/-- the release's record base -/
def relRecE : GExpr := .sub (.add recE (.mul (.lit 2) (.var "D"))) (.lit 1)

theorem parsed_pp : ppStatement =
    .call "powerProduct" [.var "w1", .var "addrBase", .var "ppBase"] .idM := rfl

theorem parsed_table : tableStatement =
    tblLoopCirc (.var "w1") (.var "D") (.var "ppBase") (.var "dlogBase") (.lit 3) cubeE := rfl

/-- the vent's inner cell: `Z` on product wire `S` when bit `b` of the cube entry is set -/
def zCell : Circ :=
  .ite (GPred.testBit (.idx "Tanf" (.add cubeE (.var "S"))) (.var "b"))
    (.Rz (.add (.var "ppBase") (.var "S")) (.lit 0)) .skip

theorem parsed_vent : ventStatement =
    .forRange "b" (.lit 0) (.var "D") (.cif (.add mxRecE (.var "b"))
      (.forRange "S" (.lit 0) (.pow (.lit 2) (.var "w1")) zCell)) := rfl

theorem parsed_release : releaseStatement =
    .call "powerProductRelease" [.var "w1", .var "addrBase", .var "ppBase", relRecE] .idM := rfl

theorem iteration_shape : iteration = .seq copyStatement (.seq ppStatement (.seq tableStatement
    (.seq adderStatement (.seq readoutStatement (.seq ventStatement
      (.seq releaseStatement uncopyStatement)))))) := rfl

/-! ## §2 The lowered commands -/

noncomputable def copyCommand (v : String → Nat) (j : Nat) : BaseCom (v "dim") :=
  HoareCascadeContract.command (HoareLoop1CopyContract.values v j)

noncomputable def ppCommand (v : String → Nat) : BaseCom (v "dim") :=
  GidneyEkera2021.HoarePowerProductCoh.command (v "dim") (v "addrBase") (v "ppBase") (v "w1")

noncomputable def tableCommand (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    BaseCom (v "dim") :=
  tblAllCom (v "dim") (arrAt aenv "Tanf") (v "tOff" + j * 2 ^ v "w1") (v "ppBase") (v "dlogBase")
    3 (v "D") (2 ^ v "w1")

noncomputable def adderCommand (v : String → Nat) (j : Nat) : BaseCom (v "dim") :=
  ConstAdders.addNoCarryComAt (v "dim") (v "dlogBase") (v "D") (recordBase v j)

/-- the readout's record base of trip `j` -/
def mxBase (v : String → Nat) (j : Nat) : Nat := recordBase v j + (v "D" - 1)

noncomputable def mxCommand (v : String → Nat) (j : Nat) : BaseCom (v "dim") :=
  HoareReadoutContracts.mxChain (v "dim") (v "dlogBase") 3 (mxBase v j) (v "D")

/-- the vent's `Z` row for readout bit `b` -/
noncomputable def zRow (v : String → Nat) (j : Nat) (aenv : ArrEnv) (b : Nat) :
    BaseCom (v "dim") :=
  (List.range (2 ^ v "w1")).foldl (fun acc S ↦ Com.useq acc
    (if (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b
      then Com.embedU (BaseUCom.Rz (-Real.pi) (v "ppBase" + S)) else Com.cskip)) Com.cskip

/-- the vent: each readout record guards its `Z` row -/
noncomputable def ventCommand (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    BaseCom (v "dim") :=
  (List.range (v "D")).foldl (fun acc b ↦ Com.useq acc
    (Com.meas (mxBase v j + b) (zRow v j aenv b) Com.cskip)) Com.cskip

/-- the release's record base of trip `j` -/
def relBase (v : String → Nat) (j : Nat) : Nat := recordBase v j + (2 * v "D" - 1)

noncomputable def releaseCommand (v : String → Nat) (j : Nat) : BaseCom (v "dim") :=
  ppReleaseCom (v "dim") (v "w1") (v "addrBase") (v "ppBase") (relBase v j) lamCZ

noncomputable def iterationCommand (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    BaseCom (v "dim") :=
  .useq (copyCommand v j) (.useq (ppCommand v) (.useq (tableCommand v j aenv)
    (.useq (adderCommand v j) (.useq (mxCommand v j) (.useq (ventCommand v j aenv)
      (.useq (releaseCommand v j) (copyCommand v j)))))))

noncomputable def command (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  (List.range (v "W1")).foldl (fun C j ↦ .useq C (iterationCommand v j aenv)) .cskip

/-! ## §3 Each statement lowers at the call environment -/

theorem copy_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 3) (callEnv v j) copyStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (copyCommand v j) := by
  rw [HoareLoop1CopyContract.parsed_copy]
  exact HoareCascadeContract.call_lower G (HoareLoop1CopyContract.values v j) aenv
    (callEnv v j) _ (HoareLoop1CopyContract.argument_values v j aenv)

theorem pp_defines : ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProduct" = some d :=
  ⟨_, rfl⟩

theorem release_defines : ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProductRelease" = some d
    := ⟨_, rfl⟩

/-- the power-product call at general argument expressions -/
theorem pp_call_lower (G dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (kE abE pbE : GExpr) (k ab pb : Nat) (hk : kE.eval env aenv = k)
    (hab : abE.eval env aenv = ab) (hpb : pbE.eval env aenv = pb) :
    (elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [kE, abE, pbE] .idM)).toBaseCom
      aenv dim env 0 = some (GidneyEkera2021.HoarePowerProductCoh.command dim ab pb k) := by
  obtain ⟨d, hd⟩ := pp_defines
  have hc : elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [kE, abE, pbE] .idM)
      = elabAt gGadgets aenv (G + 7) env (.call "powerProduct" [.lit k, .lit ab, .lit pb]
          .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 6) env hd _ rfl,
      elab_call_idM gGadgets aenv (G + 6) env hd _ rfl]
    simp only [List.map_cons, List.map_nil, hk, hab, hpb, nexpr_eval]
  rw [hc]
  change (elabAt gGadgets aenv (G + 6) env
    (ppLoopE (.lit k) (.lit ab) (.lit pb))).toBaseCom aenv dim env 0 = _
  exact g25_pp_lower dim ab pb k G (.lit k) (.lit ab) (.lit pb) aenv env rfl rfl rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- the release call at general argument expressions -/
theorem release_call_lower (G dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (kE abE pbE cbE : GExpr) (k ab pb cbv : Nat) (hk : kE.eval env aenv = k)
    (hab : abE.eval env aenv = ab) (hpb : pbE.eval env aenv = pb) (hcb : cbE.eval env aenv = cbv) :
    (elabAt gGadgets aenv (G + 10) env
      (.call "powerProductRelease" [kE, abE, pbE, cbE] .idM)).toBaseCom aenv dim env 0
      = some (ppReleaseCom dim k ab pb cbv lamCZ) := by
  obtain ⟨d, hd⟩ := release_defines
  have hc : elabAt gGadgets aenv (G + 10) env (.call "powerProductRelease" [kE, abE, pbE, cbE] .idM)
      = elabAt gGadgets aenv (G + 10) env
        (.call "powerProductRelease" [.lit k, .lit ab, .lit pb, .lit cbv] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 9) env hd _ rfl,
      elab_call_idM gGadgets aenv (G + 9) env hd _ rfl]
    simp only [List.map_cons, List.map_nil, hk, hab, hpb, hcb, nexpr_eval]
  rw [hc]
  exact HoarePowerProductRelease.parsed_call_lower G dim k ab pb cbv aenv env

theorem pp_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 7) (callEnv v j) ppStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (ppCommand v) := by
  rw [parsed_pp]
  exact pp_call_lower G (v "dim") aenv (callEnv v j) _ _ _ (v "w1") (v "addrBase") (v "ppBase")
    (by simp [callEnv, parentEnv, nexpr_eval]) (by simp [callEnv, parentEnv, nexpr_eval])
    (by simp [callEnv, parentEnv, nexpr_eval])

theorem table_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 4) (callEnv v j) tableStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (tableCommand v j aenv) := by
  rw [parsed_table]
  exact tbl_loop_lower (v "dim") (v "w1") (v "tOff" + j * 2 ^ v "w1") (v "ppBase")
    (v "dlogBase") 3 (v "D") G _ _ _ _ _ _ aenv (callEnv v j) (callEnv v j)
    (by simp [callEnv, parentEnv, nexpr_eval])
    (fun x ↦ by simp [callEnv, parentEnv, nexpr_eval])
    (fun x y ↦ by simp [cubeE, callEnv, parentEnv, nexpr_eval])
    (fun x y ↦ by simp [callEnv, parentEnv, nexpr_eval])
    (fun x y ↦ by simp [callEnv, parentEnv, nexpr_eval])
    (fun x y ↦ by simp [callEnv, parentEnv, nexpr_eval])

theorem adder_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 21) (callEnv v j) adderStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (adderCommand v j) :=
  HoareLoop1AdderContract.adder_lower G v j aenv

theorem mx_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 6) (callEnv v j) readoutStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (mxCommand v j) := by
  rw [HoareLoop1ReadoutContract.parsed_readout]
  exact HoareLoop1ReadoutContract.call_lower _ _ _ _ _ G _ _ _
    (HoareLoop1ReadoutContract.argument_values v j hD aenv)

/-- one `Z` cell of the vent, at an elaboration environment reading `S`, `b` and the cube -/
theorem z_cell_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) (eenv : VarEnv)
    (b S : Nat) (hS : (GExpr.var "S").eval eenv aenv = S) (hb : (GExpr.var "b").eval eenv aenv = b)
    (hcube : cubeE.eval eenv aenv = v "tOff" + j * 2 ^ v "w1")
    (hpb : (GExpr.var "ppBase").eval eenv aenv = v "ppBase") :
    (elabAt gGadgets aenv (G + 2) eenv zCell).toBaseCom aenv (v "dim") (callEnv v j) 0
      = some (if (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b
          then Com.embedU (BaseUCom.Rz (-Real.pi) (v "ppBase" + S)) else Com.cskip) := by
  have hguard : (GPred.testBit (.idx "Tanf" (.add cubeE (.var "S"))) (.var "b")).eval eenv aenv
      = (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b := by
    show Nat.testBit (arrAt aenv "Tanf" (cubeE.eval eenv aenv + (GExpr.var "S").eval eenv aenv))
      ((GExpr.var "b").eval eenv aenv) = _
    rw [hcube, hS, hb]
  rw [zCell, elab_ite, hguard]
  by_cases h : (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + S)).testBit b
  · rw [ite_eq_left h, ite_eq_left h, elab_Rz]
    have h1 : (GExpr.add (.var "ppBase") (.var "S")).eval eenv aenv = v "ppBase" + S := by
      show (GExpr.var "ppBase").eval eenv aenv + (GExpr.var "S").eval eenv aenv = _
      rw [hpb, hS]
    rw [h1]
    show some (Com.embedU (BaseUCom.Rz
      (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit ((GExpr.lit 0).eval eenv aenv)).eval (callEnv v j) aenv)))
      (0 + (GExpr.lit (v "ppBase" + S)).eval (callEnv v j) aenv))) = _
    simp only [nexpr_eval, pow_zero, div_one, Nat.zero_add]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem zrow_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) (b : Nat) :
    (elabAt gGadgets aenv (G + 3) (("b", b) :: callEnv v j)
      (.forRange "S" (.lit 0) (.pow (.lit 2) (.var "w1")) zCell)).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some (zRow v j aenv b) := by
  rw [elab_forRange]
  have hcnt : (GExpr.pow (.lit 2) (.var "w1")).eval (("b", b) :: callEnv v j) aenv
      - (GExpr.lit 0).eval (("b", b) :: callEnv v j) aenv = 2 ^ v "w1" := by
    simp [callEnv, parentEnv, nexpr_eval]
  rw [hcnt, zRow, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine ExE.toBaseCom_unrollAsc_lt aenv (callEnv v j) 0 _ _ (2 ^ v "w1") (fun S _ ↦ ?_)
  exact z_cell_lower G v j aenv _ b S (by simp [nexpr_eval]) (by simp [nexpr_eval])
    (by simp [cubeE, callEnv, parentEnv, nexpr_eval]) (by simp [callEnv, parentEnv, nexpr_eval])

theorem vent_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 5) (callEnv v j) ventStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (ventCommand v j aenv) := by
  rw [parsed_vent, elab_forRange]
  have hcnt : (GExpr.var "D").eval (callEnv v j) aenv
      - (GExpr.lit 0).eval (callEnv v j) aenv = v "D" := by
    simp [callEnv, parentEnv, nexpr_eval]
  rw [hcnt, ventCommand, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine ExE.toBaseCom_unrollAsc_lt aenv (callEnv v j) 0 _ _ (v "D") (fun b _ ↦ ?_)
  have hrec : (GExpr.add mxRecE (.var "b")).eval
      (("b", (GExpr.lit 0).eval (callEnv v j) aenv + b) :: callEnv v j) aenv = mxBase v j + b := by
    have hp : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
    simp only [mxRecE, recE, strideE, callEnv, parentEnv, nexpr_eval, mxBase, recordBase,
      recordStride, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
      String.reduceBEq]
    omega
  rw [elab_cif, hrec, show (GExpr.lit 0).eval (callEnv v j) aenv + b = b by simp [nexpr_eval]]
  exact toBaseCom_cif aenv (v "dim") (callEnv v j) _ _ _ (zrow_lower G v j aenv b)

theorem release_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 10) (callEnv v j) releaseStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (releaseCommand v j) := by
  rw [parsed_release]
  refine release_call_lower G (v "dim") aenv (callEnv v j) _ _ _ _ (v "w1") (v "addrBase")
    (v "ppBase") (relBase v j) (by simp [callEnv, parentEnv, nexpr_eval])
    (by simp [callEnv, parentEnv, nexpr_eval]) (by simp [callEnv, parentEnv, nexpr_eval]) ?_
  have hp : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  simp only [relRecE, recE, strideE, callEnv, parentEnv, nexpr_eval, relBase, recordBase,
    recordStride, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
    String.reduceBEq]
  omega

/-! ## §4 The window and the body -/

/-- the spine spends one fuel per `seq` level: copy `G+24`, power product `G+23`, table
`G+22`, adder `G+21`, readout `G+20`, vent `G+19`, release `G+18`, uncopy `G+18` -/
theorem iteration_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv)
    (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 25) (callEnv v j) iteration).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (iterationCommand v j aenv) := by
  rw [iteration_shape, elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (copy_lower (G + 21) v j aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (pp_lower (G + 16) v j aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (table_lower (G + 18) v j aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (adder_lower G v j aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (mx_lower (G + 14) v j aenv hD) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (vent_lower (G + 14) v j aenv hD) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (release_lower (G + 8) v j aenv hD) ?_
  rw [HoareLoop1CopyContract.parsed_uncopy]
  exact copy_lower (G + 15) v j aenv

theorem iteration_ground_certificate : groundAfter gGadgets 25 iteration = true := by decide

/-- Changing the final lowering environment is justified by the existing groundness certificate. -/
theorem iteration_lower_parent (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv)
    (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 25) (callEnv v j) iteration).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (iterationCommand v j aenv) := by
  have hg : isGround (elabAt gGadgets aenv (G + 25) (callEnv v j) iteration) = true := by
    rw [elab_ge_of_groundAfter gGadgets aenv 25 (callEnv v j) iteration
      iteration_ground_certificate (by omega)]
    exact isGround_of_groundAfter gGadgets aenv 25 iteration iteration_ground_certificate _
  rw [toBaseCom_env_congr _ hg (v "dim") aenv (parentEnv v) (callEnv v j) 0]
  exact iteration_lower G v j aenv hD

/-- The parsed body and its real parent environment yield precisely the standard range fold. -/
theorem body_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (hD : 2 ≤ v "D") :
    (elabAt gGadgets aenv (G + 27) (parentEnv v) body).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (command v aenv) := by
  rw [body_shape, elab_forRange]
  simp only [parentEnv, nexpr_eval, List.find?_cons, String.reduceBEq, beq_self_eq_true,
    Option.map_some, Option.getD_some, Nat.sub_zero]
  rw [command, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  exact ExE.toBaseCom_unrollAsc_lt aenv (parentEnv v) 0 _ _ (v "W1")
    (fun j _ ↦ by simpa only [Nat.zero_add] using! iteration_lower_parent (G + 1) v j aenv hD)

#verify_clean parsed_pp
#verify_clean parsed_table
#verify_clean parsed_vent
#verify_clean parsed_release
#verify_clean iteration_shape
#verify_clean z_cell_lower
#verify_clean vent_lower
#verify_clean iteration_lower
#verify_clean iteration_ground_certificate
#verify_clean body_lower

end FormalRV.Audit.Gidney2025.HoareLoop1Lowering
