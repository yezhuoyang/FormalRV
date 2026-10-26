import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneEnv

/-!
# The lane window core, lowered

`gL1Core(j, dlogBase, addrBase, ppBase, tOff, cb)` is Gidney2025's first-loop window between its
two copies: the power product, the ANF table into the dlog register's rail 0, the placed adder, the
readout, the vent and the release, with the window's record base passed in. Its parsed call lowers
to Gidney2025's core command at the lane's valuation (`l1_call_lower`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_cif)
open FormalRV.Audit.Gidney2025.TableLoop (tblAllCom tblLoopCirc tbl_loop_lower)
open CxGenvCongr (callNames)
open FormalRV.Audit.Gidney2025.LookupPP (ppCom)
open FormalRV.Audit.Gidney2025.PPRelease (ppReleaseCom lamCZ)
open HoareReadoutContracts (mxChain)
open ConstAdders (addNoCarryComAt)

/-- `gL1Core`'s parsed definition -/
def l1Def : GadgetDef := (GadgetEnv.find lGadgets "gL1Core").getD ⟨"", [], .skip, ""⟩

theorem l1_find : GadgetEnv.find lGadgets "gL1Core" = some l1Def := rfl

theorem l1_params : l1Def.params = ["j", "dlogBase", "addrBase", "ppBase", "tOff", "cb"] := rfl

/-- the window's table offset -/
def l1Cube (tO j : Nat) : GExpr := .add (.lit tO) (.mul (.lit j) (.pow (.lit 2) (.var "w1")))

/-- the vent of `gL1Core` at literal arguments -/
def l1Vent (j pp tO cb : Nat) : Circ :=
  .forRange "b" (.lit 0) (.var "D") (.cif (.add (.sub (.add (.lit cb) (.var "D")) (.lit 1)) (.var "b"))
    (.forRange "S" (.lit 0) (.pow (.lit 2) (.var "w1"))
      (.ite (.testBit (.idx "Tanf" (.add (l1Cube tO j) (.var "S"))) (.var "b"))
        (.Rz (.add (.lit pp) (.var "S")) (.lit 0)) .skip)))

/-- `gL1Core`'s body at literal arguments -/
def l1Sub (j dl ad pp tO cb : Nat) : Circ :=
  .seq (.call "powerProduct" [.var "w1", .lit ad, .lit pp] .idM)
  (.seq (tblLoopCirc (.var "w1") (.var "D") (.lit pp) (.lit dl) (.lit 3) (l1Cube tO j))
  (.seq (.embed (.lit dl) (.call "gidneyAddNoCarry" [.var "D", .lit cb] .idM))
  (.seq (.call "mxDescending" [.var "D", .lit dl, .lit 3, .sub (.add (.lit cb) (.var "D")) (.lit 1)]
    .idM)
  (.seq (l1Vent j pp tO cb)
  (.call "powerProductRelease"
    [.var "w1", .lit ad, .lit pp, .sub (.add (.lit cb) (.mul (.lit 2) (.var "D"))) (.lit 1)] .idM)))))

theorem l1_subst (j dl ad pp tO cb : Nat) :
    l1Def.body.substE (l1Def.params.zip [.lit j, .lit dl, .lit ad, .lit pp, .lit tO, .lit cb]) =
      l1Sub j dl ad pp tO cb := rfl

theorem l1Sub_calls (j dl ad pp tO cb : Nat) : ∀ x ∈ callNames (l1Sub j dl ad pp tO cb), x ∈ g25Names := by
  intro x hx
  simp [l1Sub, l1Vent, tblLoopCirc, TableLoop.tblInnerCirc, TableLoop.tblCellCirc, callNames,
    CxGenvCongr.resolved, isRev, dropRev] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

/-- a name bound below another reads through it -/
theorem var_cons (s t : String) (x : Nat) (env : VarEnv) (aenv : ArrEnv) (h : t ≠ s) :
    (GExpr.var s).eval ((t, x) :: env) aenv = (GExpr.var s).eval env aenv := by
  have hb : (t == s) = false := by simpa using h
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?, hb]

theorem var_head (s : String) (x : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var s).eval ((s, x) :: env) aenv = x := by
  simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?]

/-- the vent's `Z` row for readout bit `b` -/
noncomputable def zRowL (dim : Nat) (aenv : ArrEnv) (tO j pp w1 b : Nat) : BaseCom dim :=
  (List.range (2 ^ w1)).foldl (fun acc S ↦ Com.useq acc
    (if (arrAt aenv "Tanf" (tO + j * 2 ^ w1 + S)).testBit b
      then Com.embedU (BaseUCom.Rz (-Real.pi) (pp + S)) else Com.cskip)) Com.cskip

/-- the vent: each readout record guards its `Z` row -/
noncomputable def ventL (dim : Nat) (aenv : ArrEnv) (tO j pp cb w1 D : Nat) : BaseCom dim :=
  (List.range D).foldl (fun acc b ↦ Com.useq acc
    (Com.meas (cb + (D - 1) + b) (zRowL dim aenv tO j pp w1 b) Com.cskip)) Com.cskip

theorem cube_eval (tO j w1 : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hw : (GExpr.var "w1").eval env aenv = w1) :
    (l1Cube tO j).eval env aenv = tO + j * 2 ^ w1 := by
  show tO + j * 2 ^ ((GExpr.var "w1").eval env aenv) = _
  rw [hw]

theorem zcellL_lower (G dim : Nat) (aenv : ArrEnv) (eenv venv : VarEnv) (tO j pp w1 b S : Nat)
    (hS : (GExpr.var "S").eval eenv aenv = S) (hb : (GExpr.var "b").eval eenv aenv = b)
    (hw : (GExpr.var "w1").eval eenv aenv = w1) :
    (elabAt gGadgets aenv (G + 2) eenv
      (.ite (.testBit (.idx "Tanf" (.add (l1Cube tO j) (.var "S"))) (.var "b"))
        (.Rz (.add (.lit pp) (.var "S")) (.lit 0)) .skip)).toBaseCom aenv dim venv 0
      = some (if (arrAt aenv "Tanf" (tO + j * 2 ^ w1 + S)).testBit b
          then Com.embedU (BaseUCom.Rz (-Real.pi) (pp + S)) else Com.cskip) := by
  have hguard : (GPred.testBit (.idx "Tanf" (.add (l1Cube tO j) (.var "S"))) (.var "b")).eval eenv
      aenv = (arrAt aenv "Tanf" (tO + j * 2 ^ w1 + S)).testBit b := by
    show Nat.testBit (arrAt aenv "Tanf" ((l1Cube tO j).eval eenv aenv + (GExpr.var "S").eval eenv aenv))
      ((GExpr.var "b").eval eenv aenv) = _
    rw [cube_eval tO j w1 eenv aenv hw, hS, hb]
  rw [elab_ite, hguard]
  by_cases h : (arrAt aenv "Tanf" (tO + j * 2 ^ w1 + S)).testBit b
  · rw [if_pos h, if_pos h, elab_Rz]
    have h1 : (GExpr.add (.lit pp) (.var "S")).eval eenv aenv = pp + S := by
      show pp + (GExpr.var "S").eval eenv aenv = _
      rw [hS]
    rw [h1]
    show some (Com.embedU (BaseUCom.Rz
      (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit ((GExpr.lit 0).eval eenv aenv)).eval venv aenv)))
      (0 + (GExpr.lit (pp + S)).eval venv aenv))) = _
    simp only [FormalRV.Symbolic.NExpr.eval, pow_zero, div_one, Nat.zero_add]
  · rw [if_neg h, if_neg h]
    rfl

theorem zrowL_lower (G dim : Nat) (aenv : ArrEnv) (env venv : VarEnv) (tO j pp w1 b : Nat)
    (hw : (GExpr.var "w1").eval env aenv = w1) (hb : (GExpr.var "b").eval env aenv = b) :
    (elabAt gGadgets aenv (G + 3) env (.forRange "S" (.lit 0) (.pow (.lit 2) (.var "w1"))
      (.ite (.testBit (.idx "Tanf" (.add (l1Cube tO j) (.var "S"))) (.var "b"))
        (.Rz (.add (.lit pp) (.var "S")) (.lit 0)) .skip))).toBaseCom aenv dim venv 0 =
      some (zRowL dim aenv tO j pp w1 b) := by
  rw [elab_forRange]
  have hcnt : (GExpr.pow (.lit 2) (.var "w1")).eval env aenv - (GExpr.lit 0).eval env aenv =
      2 ^ w1 := by
    show 2 ^ ((GExpr.var "w1").eval env aenv) - 0 = _
    rw [hw, Nat.sub_zero]
  rw [hcnt, zRowL, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  refine ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ (2 ^ w1) (fun S _ ↦ ?_)
  exact zcellL_lower G dim aenv _ venv tO j pp w1 b S
    (by rw [var_head]; show 0 + S = S; exact Nat.zero_add S)
    (by rw [var_cons _ _ _ _ _ (by decide)]; exact hb)
    (by rw [var_cons _ _ _ _ _ (by decide)]; exact hw)

theorem l1Vent_lower (G dim : Nat) (aenv : ArrEnv) (env venv : VarEnv) (j pp tO cb w1 D : Nat)
    (hD1 : 1 ≤ D) (hw : (GExpr.var "w1").eval env aenv = w1)
    (hD : (GExpr.var "D").eval env aenv = D) :
    (elabAt gGadgets aenv (G + 5) env (l1Vent j pp tO cb)).toBaseCom aenv dim venv 0 =
      some (ventL dim aenv tO j pp cb w1 D) := by
  rw [l1Vent, elab_forRange]
  have hcnt : (GExpr.var "D").eval env aenv - (GExpr.lit 0).eval env aenv = D := by
    show (GExpr.var "D").eval env aenv - 0 = _
    rw [hD, Nat.sub_zero]
  rw [hcnt, ventL, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  refine ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ D (fun b _ ↦ ?_)
  have hrec : (GExpr.add (.sub (.add (.lit cb) (.var "D")) (.lit 1)) (.var "b")).eval
      (("b", (GExpr.lit 0).eval env aenv + b) :: env) aenv = cb + (D - 1) + b := by
    show cb + (GExpr.var "D").eval (("b", 0 + b) :: env) aenv - 1 +
      (GExpr.var "b").eval (("b", 0 + b) :: env) aenv = _
    rw [var_cons _ _ _ _ _ (by decide), hD, var_head]
    omega
  rw [elab_cif, hrec, show (GExpr.lit 0).eval env aenv + b = b by
    show 0 + b = b; exact Nat.zero_add b]
  exact toBaseCom_cif aenv dim venv _ _ _ (zrowL_lower G dim aenv _ venv tO j pp w1 b
    (by rw [var_cons _ _ _ _ _ (by decide)]; exact hw) (by rw [var_head]))

/-- the lane window core's command at literal arguments -/
noncomputable def l1Com (dim : Nat) (aenv : ArrEnv) (j dl ad pp tO cb w1 D : Nat) : BaseCom dim :=
  .useq (ppCom dim ad pp w1) (.useq (tblAllCom dim (arrAt aenv "Tanf") (tO + j * 2 ^ w1) pp dl 3 D
    (2 ^ w1)) (.useq (addNoCarryComAt dim dl D cb) (.useq (mxChain dim dl 3 (cb + (D - 1)) D)
      (.useq (ventL dim aenv tO j pp cb w1 D) (ppReleaseCom dim w1 ad pp (cb + (2 * D - 1)) lamCZ)))))

/-- ★ the parsed call `gL1Core(...)` lowers to the window core at its arguments' values -/
theorem l1_call_lower (G dim : Nat) (aenv : ArrEnv) (env : VarEnv) (args : List GExpr)
    (j dl ad pp tO cb w1 D : Nat)
    (hargs : args.map (fun e ↦ e.eval env aenv) = [j, dl, ad, pp, tO, cb])
    (hw : (GExpr.var "w1").eval env aenv = w1) (hD : (GExpr.var "D").eval env aenv = D)
    (hD1 : 1 ≤ D) :
    (elabAt lGadgets aenv (G + 30) env (.call "gL1Core" args .idM)).toBaseCom aenv dim env 0 =
      some (l1Com dim aenv j dl ad pp tO cb w1 D) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit j, .lit dl, .lit ad, .lit pp, .lit tO, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using congrArg (List.map GExpr.lit) hargs
  rw [elab_call_idM lGadgets aenv (G + 29) env l1_find args rfl, hlit, l1_subst,
    lane_g25_elab aenv (G + 29) env _ (l1Sub_calls j dl ad pp tO cb)]
  rw [l1Sub, elab_seq]
  refine toBaseCom_seq_some aenv dim _ 0 _ _ _ _ (HoareLoop1Lowering.pp_call_lower (G + 21) dim aenv
    env (.var "w1") (.lit ad) (.lit pp) w1 ad pp hw rfl rfl) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv dim _ 0 _ _ _ _ (tbl_loop_lower dim w1 (tO + j * 2 ^ w1) pp dl 3 D
    (G + 23) _ _ _ _ _ _ aenv env env hw (fun x ↦ by rw [var_cons _ _ _ _ _ (by decide)]; exact hD)
    (fun x y ↦ cube_eval tO j w1 _ aenv (by
      rw [var_cons _ _ _ _ _ (by decide), var_cons _ _ _ _ _ (by decide)]; exact hw))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv dim _ 0 _ _ _ _ ?_ ?_
  · rw [elab_embed]
    show ((elabAt gGadgets aenv (G + 25) env (.call "gidneyAddNoCarry" [.var "D", .lit cb] .idM)).toBaseCom
      aenv dim env (0 + dl)) = _
    rw [Nat.zero_add]
    exact HoareAddNoCarryPlacement.call_lower dim dl D cb (G + 5) env aenv _ (by
      simp only [List.map_cons, List.map_nil, hD]; rfl)
  rw [elab_seq]
  refine toBaseCom_seq_some aenv dim _ 0 _ _ _ _ (HoareLoop1ReadoutContract.call_lower dim D dl 3
    (cb + (D - 1)) (G + 19) env aenv _ (by
      simp only [List.map_cons, List.map_nil]
      show [(GExpr.var "D").eval env aenv, dl, 3, cb + (GExpr.var "D").eval env aenv - 1] = _
      rw [hD, Nat.add_sub_assoc hD1])) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv dim _ 0 _ _ _ _ (l1Vent_lower (G + 19) dim aenv env env j pp tO cb
    w1 D hD1 hw hD) ?_
  exact HoareLoop1Lowering.release_call_lower (G + 14) dim aenv env (.var "w1") (.lit ad) (.lit pp)
    _ w1 ad pp
    (cb + (2 * D - 1)) hw rfl rfl (by
      show cb + 2 * (GExpr.var "D").eval env aenv - 1 = _
      rw [hD]; omega)

/-- the window core at a valuation's values is Gidney2025's core command -/
theorem l1Com_core (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    l1Com (v "dim") aenv j (v "dlogBase") (v "addrBase") (v "ppBase") (v "tOff")
      (HoareLoop1AdderContract.recordBase v j) (v "w1") (v "D") =
        HoareLoop1Coherent.coreCommand v j aenv := rfl

#verify_clean l1_call_lower

end FormalRV.Audit.Gidney2025Fixed.Lanes
