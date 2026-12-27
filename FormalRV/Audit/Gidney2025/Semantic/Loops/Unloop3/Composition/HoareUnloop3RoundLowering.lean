import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3RoundCalls
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3ParentSyntax
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3HalfCells
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapContracts

/-! # `gUnloop3Round`, lowered

One round of the reverse third loop: `gUnloop3HalfA ⨾ ventCorrectAt ⨾ accYSwapG ⨾ gUnloop3HalfB`.
The four statements lower through the halves' lowering (`HoareUnloop3HalfLowering.call_lower`),
the vent's (`HoareVent.call_lower`) and the swap's (`HoareSwapContracts.gidney_lower`); the body
is pinned to the parsed gadget by `rfl` (§1).  The vent's record base is the paper's provenance
expression evaluated as the source evaluates it (ℕ, monus), transcribed node for node (§2). -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3RoundLowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some)
open ResourceProof (gGadgets)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3HalfLowering (widthG paramsA paramsB)

/-! ## §1 The parsed body -/

def lkG : GExpr :=
  .sub (.sub (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))) (.mul (.lit 2) (.var "w3"))) (.lit 1)

def owG : GExpr := .add (.add (.mul (.var "W3b") HoareLoop3StepUse.stepSizeExpr) (.var "ell")) (.lit 1)
def ventAG : GExpr := .add (.var "cb") (.add (.add lkG (.mul (.sub (.sub (.var "W3a") (.lit 3))
  (.var "u2")) owG)) (.mul (.var "W3b") HoareLoop3StepUse.stepSizeExpr))
def ventBG : GExpr := .mul (.var "u2") (.mul (.mul (.lit 2) (.var "W3b")) widthG)
def ventCG : GExpr := .add (.add (.add lkG (.mul (.sub (.var "W3a") (.lit 2)) owG)) (.var "ell"))
  (.lit 1)
def ventDG : GExpr :=
  .mul (.var "W4") (.sub (.add (.add (.add (.mul (.lit 2) (.sub (.pow (.lit 2) (.var "w4"))
    (.var "w4"))) (.mul (.lit 5) (.var "f"))) (.pow (.lit 2) (.div (.var "w4") (.lit 2))))
    (.pow (.lit 2) (.sub (.var "w4") (.div (.var "w4") (.lit 2))))) (.var "w4"))
/-- the vent's record base: the forward helper readout, by the paper's provenance -/
def ventBaseG : GExpr := .sub (.sub (.sub ventAG ventBG) ventCG) ventDG

def halfAArgs : List GExpr := [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus",
  .var "dlogBase", .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
  .var "tOff", .var "recBase", .var "cb"]
def halfBArgs : List GExpr := [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus",
  .var "dlogBase", .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
  .var "tOff", .var "ventA", .var "recBase", .add (.var "cb") (.mul (.var "W3b") widthG)]
def ventArgs : List GExpr := [ventBaseG, .lit 1, .add (.var "ell") (.lit 1),
  .add (.var "helpBase") (.lit 1), .lit 3]

def halfACall : Circ := .call "gUnloop3HalfA" halfAArgs .idM
def ventCall : Circ := .call "ventCorrectAt" ventArgs .idM
def swapCall : Circ := .call "accYSwapG" HoareLoop3RoundCalls.swapArgs .idM
def halfBCall : Circ := .call "gUnloop3HalfB" halfBArgs .idM
def body : Circ := .seq halfACall (.seq ventCall (.seq swapCall halfBCall))

theorem shape : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Round" = some d ∧
    d.params = HoareUnloop3HalfLowering.paramsB ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

def substitution (v : String → Nat) : List (String × GExpr) :=
  HoareUnloop3HalfLowering.paramsB.zip (HoareUnloop3HalfLowering.paramsB.map (fun s ↦ .lit (v s)))

/-! ## §2 The values and the lowered command -/

/-- the vent's record base, as `GExpr.eval` computes the parsed expression (ℕ, monus) -/
def ventBase (v : String → Nat) : Nat :=
  v "cb" + (2 ^ (2 * v "w3") - 2 * v "w3" - 1 +
    (v "W3a" - 3 - v "u2") *
      (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell") + v "ell" + 1) +
    v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell")) -
  v "u2" * (2 * v "W3b" * bandWidth v) -
  (2 ^ (2 * v "w3") - 2 * v "w3" - 1 +
    (v "W3a" - 2) * (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell") + v "ell" + 1) +
    v "ell" + 1) -
  v "W4" * (2 * (2 ^ v "w4" - v "w4") + 5 * v "f" + 2 ^ (v "w4" / 2) + 2 ^ (v "w4" - v "w4" / 2) -
    v "w4")

/-- the vent's formals -/
def ventValues (v : String → Nat) : String → Nat
  | "mBase" => ventBase v
  | "stride" => 1
  | "width" => v "ell" + 1
  | "tgtBase" => v "helpBase" + 1
  | "tgtStride" => 3
  | s => v s

/-- the swap's formals -/
def swapValues (v : String → Nat) : String → Nat
  | "bits" => v "ell" + 1
  | "aBase" => v "resBase" + 1
  | "aStride" => 3
  | "yBase" => v "helpBase" + 1
  | "yStride" => 3
  | s => v s

/-- HalfB's formals: the record base moved past HalfA's band -/
def withCb (v : String → Nat) (cb0 : Nat) : String → Nat
  | "cb" => cb0
  | s => v s

theorem withCb_cb (v : String → Nat) (cb0 : Nat) : withCb v cb0 "cb" = cb0 := rfl
theorem withCb_ne (v : String → Nat) (cb0 : Nat) (s : String) (h : s ≠ "cb") :
    withCb v cb0 s = v s := by
  simp [withCb, h]

def halfBValues (v : String → Nat) : String → Nat :=
  withCb v (v "cb" + v "W3b" * bandWidth v)

noncomputable def ventCmd (v : String → Nat) : BaseCom (v "dim") :=
  HoareVent.command (ventValues v)
noncomputable def swapCmd (v : String → Nat) : BaseCom (v "dim") :=
  FormalRV.Audit.HoareSwapContracts.command (swapValues v)

/-- the whole lowered round -/
noncomputable def command (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (HoareUnloop3HalfLowering.command v false aenv tb)
    (.useq (ventCmd v) (.useq (swapCmd v)
      (HoareUnloop3HalfLowering.command (halfBValues v) true aenv tb)))

/-! ## §3 The lowering -/

/-- the three global parameters the vent's record base reads from the caller's environment -/
def Globals (env : VarEnv) (aenv : ArrEnv) (v : String → Nat) : Prop :=
  (GExpr.var "W4").eval env aenv = v "W4" ∧ (GExpr.var "w4").eval env aenv = v "w4" ∧
    (GExpr.var "f").eval env aenv = v "f"

theorem halfA_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) (hell : 1 ≤ v "ell")
    (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 38) env (halfACall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (HoareUnloop3HalfLowering.command v false aenv tb) := by
  refine HoareUnloop3HalfLowering.call_lower G v false aenv env tb hT hell _ ?_ hG
  simp [halfAArgs, HoareUnloop3HalfLowering.params, paramsA, substitution, HoareUnloop3HalfLowering.paramsB, FormalRV.Symbolic.NExpr.subst,
    nexpr_eval]

theorem halfB_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) (hell : 1 ≤ v "ell")
    (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 38) env (halfBCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 =
      some (HoareUnloop3HalfLowering.command (halfBValues v) true aenv tb) := by
  refine HoareUnloop3HalfLowering.call_lower G (halfBValues v) true aenv env tb hT hell _ ?_ hG
  simp [halfBArgs, HoareUnloop3HalfLowering.params, paramsB, substitution, HoareUnloop3HalfLowering.paramsB, FormalRV.Symbolic.NExpr.subst,
    nexpr_eval, halfBValues, withCb, widthG, HoareUnloop3HalfLowering.lkG,
    HoareUnloop3HalfLowering.relG, bandWidth]

theorem vent_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hg : Globals env aenv v) :
    (elabAt gGadgets aenv (G + 5) env (ventCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (ventCmd v) := by
  obtain ⟨h1, h2, h3⟩ := hg
  simp only [nexpr_eval] at h1 h2 h3
  apply HoareVent.call_lower G (ventValues v) aenv env
  simp [ventArgs, ventBaseG, ventAG, ventBG, ventCG, ventDG, lkG, HoareLoop3StepUse.stepSizeExpr, owG, widthG,
    HoareUnloop3HalfLowering.lkG, HoareUnloop3HalfLowering.relG, substitution, HoareUnloop3HalfLowering.paramsB,
    FormalRV.Symbolic.NExpr.subst, nexpr_eval, ventValues, ventBase, bandWidth, h1, h2, h3]

theorem swap_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt gGadgets aenv (G + 6) env (swapCall.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (swapCmd v) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "accYSwapG" = some d := ⟨_, rfl⟩
  have hlit : (HoareLoop3RoundCalls.swapArgs.map (fun e ↦ e.subst (substitution v))).map
      (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit (swapValues v "bits"), .lit (swapValues v "aBase"), .lit (swapValues v "aStride"),
        .lit (swapValues v "yBase"), .lit (swapValues v "yStride")] := by
    simp [HoareLoop3RoundCalls.swapArgs, substitution, HoareUnloop3HalfLowering.paramsB, FormalRV.Symbolic.NExpr.subst, nexpr_eval, swapValues]
  have he : elabAt gGadgets aenv (G + 6) env (swapCall.substE (substitution v)) =
      elabAt gGadgets aenv (G + 6) env
        (FormalRV.Audit.HoareSwapContracts.call (swapValues v)) := by
    show elabAt gGadgets aenv ((G + 5) + 1) env (.call "accYSwapG"
      (HoareLoop3RoundCalls.swapArgs.map (fun e ↦ e.subst (substitution v))) .idM) = _
    rw [FormalRV.Audit.HoareSwapContracts.call, elab_call_idM gGadgets aenv (G + 5) env hd _ rfl,
      elab_call_idM gGadgets aenv (G + 5) env hd _ rfl, hlit]
    rfl
  rw [he]
  exact FormalRV.Audit.HoareSwapContracts.gidney_lower G (swapValues v) aenv env

theorem instantiated_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hell : 1 ≤ v "ell") (hg : Globals env aenv v) (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 41) env (body.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  show (elabAt gGadgets aenv ((G + 40) + 1) env (.seq (halfACall.substE (substitution v))
    (.seq (ventCall.substE (substitution v)) (.seq (swapCall.substE (substitution v))
      (halfBCall.substE (substitution v)))))).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (halfA_lower (G + 2) v aenv env tb hT hell (by omega)) ?_
  show (elabAt gGadgets aenv ((G + 39) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (vent_lower (G + 34) v aenv env hg) ?_
  show (elabAt gGadgets aenv ((G + 38) + 1) env _).toBaseCom aenv (v "dim") env 0 = _
  rw [elab_seq]
  exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ (swap_lower (G + 32) v aenv env)
    (halfB_lower G v aenv env tb hT hell hG)

/-- the parsed round call, at any caller arguments evaluating to its formals -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) (hell : 1 ≤ v "ell")
    (hg : Globals env aenv v) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = HoareUnloop3HalfLowering.paramsB.map v) (hG : 1 ≤ G) :
    (elabAt gGadgets aenv (G + 42) env (.call "gUnloop3Round" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := shape
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      HoareUnloop3HalfLowering.paramsB.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using! congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 41) env hd args rfl, hp, hb, hl]
  exact instantiated_lower G v aenv env tb hT hell hg hG

#verify_clean shape
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareUnloop3RoundLowering
