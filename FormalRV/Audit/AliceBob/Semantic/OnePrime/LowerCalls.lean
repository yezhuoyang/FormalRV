import FormalRV.Audit.AliceBob.Semantic.OnePrime.BodyCom
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeLower1
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CallContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3TopLowering

/-!
# The calls of `abOnePrime`, lowered in the program's gadget table

This module lowers five of the calls of `abOnePrime` in the program's gadget table `abGadgets`, each at
any argument expressions that evaluate to the callee's values. `Swap` (`swap_call_lower`) and `Loop4Call`
(`gLoop4_lower`) lower the other two kinds of call.

- `reduce_call_lower`, `unreduce_call_lower`: the calls of `abReduce` and `abUnreduce` lower, at the
  program's array environment, to `Reduce.command` and `Unreduce.command`. `Reduce.abReduce_lower` and
  `Unreduce.abUnreduce_lower` lower the two calls at literal arguments and the empty array environment.
  A call elaborates as the call at its arguments' values (`call_at_values`), and the gadgets the two calls
  reach, `abR2`, read no table (`abR2_closed`), so they lower alike under every array environment
  (`ArrFreeLower.lower_congr`).
- `gLoop1_lower`, `gLoop3_lower`, `gUnloop3_lower`: the calls of the first, the third and the reverse
  third loop lower to Gidney2025's commands. These gadgets are taken from `Gidney2025.prog`, so their
  calls elaborate as in Gidney2025's table (`g25_call_elab`), where that audit lowers them.

It follows Gidney2025's `OnePrimeRow/OnePrimeLower1` (`R2`, `call_lits`, `loop2_lower`, `unloop2_lower`,
`loop3_lower`). `LowerUnit` composes these lowerings into the lowering of the `abOnePrime` call.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM)
open CxGenvCongr (callNames)
open ResourceProof (gGadgets)

/-! ### Elaboration of a call -/

/-- A forward call of a gadget taken from Gidney2025 elaborates, in the program's gadget table, as
in Gidney2025's. -/
theorem g25_call_elab (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (n : String)
    (hn : n ∈ g25Names) (hr : isRev n = false) (args : List GExpr) (m : MapExpr) :
    elabAt abGadgets aenv fuel env (.call n args m) =
      elabAt gGadgets aenv fuel env (.call n args m) := by
  refine ab_g25_elab aenv fuel env _ (fun x hx ↦ ?_)
  simp only [callNames, CxGenvCongr.resolved, hr, Bool.false_eq_true, ite_false,
    List.mem_singleton] at hx
  exact hx ▸ hn

/-- In any gadget table, a call whose arguments evaluate to `vals` elaborates as the call at the
literals of `vals`. -/
theorem call_at_values (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv) (n : String)
    (d : GadgetDef) (hd : GadgetEnv.find genv n = some d) (hr : isRev n = false)
    (args : List GExpr) (vals : List Nat) (he : args.map (fun e ↦ e.eval env aenv) = vals) :
    elabAt genv aenv (f + 1) env (.call n args .idM) =
      elabAt genv aenv (f + 1) env (.call n (vals.map GExpr.lit) .idM) := by
  rw [elab_call_idM genv aenv f env hd args rfl hr, elab_call_idM genv aenv f env hd _ rfl hr]
  congr 3
  rw [← he, List.map_map, List.map_map]
  rfl

/-! ### The reduction of the exponent and its inverse -/

/-- the gadgets the calls of `abReduce` and `abUnreduce` reach -/
def abR2 : List String := ["abReduce", "abUnreduce", "gLoop2Step", "gUnloop2Step", "addConstNoCarry",
  "conditionalAddPNC", "prepConst", "gidneyAddNoCarry", "prepMaskedP", "gidneyForwardProp",
  "finalCxCascade", "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "gidneyInterior",
  "gidneyFirst"]

/-- in the program's gadget table, every gadget of `abR2` reads no table and calls only gadgets of
`abR2` -/
theorem abR2_closed : ArrFreeLower.Closed abGadgets abR2 := by decide

/-- The call of `abReduce` at arguments with the values `D, cl, md, db, cb` lowers, at the program's
array environment, to the reduction's command. -/
theorem reduce_call_lower (F : Nat) (aenv : ArrEnv) (env : VarEnv) (dim D cl md db cb : Nat)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [D, cl, md, db, cb]) :
    (elabAt abGadgets aenv (F + 28) env (.call "abReduce" args .idM)).toBaseCom aenv dim env 0 =
      some (Reduce.command dim D cl md db cb) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find abGadgets "abReduce" = some d := ⟨_, rfl⟩
  have hn : ∀ n ∈ ArrFreeLower.callsOf (Circ.call "abReduce" ([D, cl, md, db, cb].map GExpr.lit)
      MapExpr.idM), n ∈ abR2 := fun n hn ↦ by
    simp only [ArrFreeLower.callsOf, List.mem_singleton] at hn; subst hn; decide
  rw [call_at_values abGadgets aenv (F + 27) env "abReduce" d hd rfl args _ he,
    FormalRV.QParam.elabAt_eq_instantiate,
    ArrFreeLower.lower_congr abGadgets abR2 abR2_closed aenv [] _ env _ ⟨rfl, hn⟩ dim env 0]
  exact Reduce.abReduce_lower dim D cl md db cb F env env

/-- The call of `abUnreduce` at arguments with the values `D, cl, md, db, cb`, `2 ≤ cl`, lowers, at
the program's array environment, to the inverse reduction's command. -/
theorem unreduce_call_lower (F : Nat) (aenv : ArrEnv) (env : VarEnv) (dim D cl md db cb : Nat)
    (hcl : 2 ≤ cl) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = [D, cl, md, db, cb]) :
    (elabAt abGadgets aenv (F + 28) env (.call "abUnreduce" args .idM)).toBaseCom aenv dim env 0 =
      some (Unreduce.command dim D cl md db cb) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find abGadgets "abUnreduce" = some d := ⟨_, rfl⟩
  have hn : ∀ n ∈ ArrFreeLower.callsOf (Circ.call "abUnreduce" ([D, cl, md, db, cb].map GExpr.lit)
      MapExpr.idM), n ∈ abR2 := fun n hn ↦ by
    simp only [ArrFreeLower.callsOf, List.mem_singleton] at hn; subst hn; decide
  rw [call_at_values abGadgets aenv (F + 27) env "abUnreduce" d hd rfl args _ he,
    FormalRV.QParam.elabAt_eq_instantiate,
    ArrFreeLower.lower_congr abGadgets abR2 abR2_closed aenv [] _ env _ ⟨rfl, hn⟩ dim env 0]
  exact Unreduce.abUnreduce_lower dim D cl md db cb F hcl env env

/-! ### The loops taken from Gidney2025 -/

/-- The call of `gLoop1`, elaborated in the program's gadget table at arguments that evaluate to
its formals' values, lowers to the first loop's command. -/
theorem gLoop1_lower (G : Nat) (w : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hD : 2 ≤ w "D") (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = HoareTailRow.loopParams.map w) :
    (elabAt abGadgets aenv (G + 28) env (.call "gLoop1" args .idM)).toBaseCom
      aenv (w "dim") env 0 = some (HoareLoop1Lowering.command w aenv) := by
  rw [g25_call_elab aenv (G + 28) env "gLoop1" (by decide) rfl]
  exact HoareLoop1CallContract.call_lower G w aenv env hD args he

/-- The call of `gLoop3`, elaborated in the program's gadget table at arguments that evaluate to
its formals' values, lowers to the third loop's parent command. -/
theorem gLoop3_lower (G : Nat) (w : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = HoareLoop3CallerLayout.parameters.map w) :
    (elabAt abGadgets aenv (G + 53) env (.call "gLoop3" args .idM)).toBaseCom
      aenv (w "dim") env 0 = some (HoareLoop3A2ParentContract.command w aenv) := by
  rw [g25_call_elab aenv (G + 53) env "gLoop3" (by decide) rfl]
  exact loop3_lower G w aenv env args he

/-- The call of `gUnloop3`, elaborated in the program's gadget table at arguments that evaluate to
its formals' values, lowers to the reverse third loop's command. -/
theorem gUnloop3_lower (G : Nat) (w : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hell : 1 ≤ w "ell") (hg : HoareUnloop3RoundLowering.Globals env aenv w) (hG : 1 ≤ G)
    (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = HoareUnloop3TopLowering.params.map w) :
    (elabAt abGadgets aenv (G + 46) env (.call "gUnloop3" args .idM)).toBaseCom
      aenv (w "dim") env 0 = some (HoareUnloop3TopLowering.command w aenv tb) := by
  rw [g25_call_elab aenv (G + 46) env "gUnloop3" (by decide) rfl]
  exact HoareUnloop3TopLowering.call_lower G w aenv env tb hT hell hg hG args he

#verify_clean g25_call_elab
#verify_clean call_at_values
#verify_clean abR2_closed
#verify_clean reduce_call_lower
#verify_clean unreduce_call_lower
#verify_clean gLoop1_lower
#verify_clean gLoop3_lower
#verify_clean gUnloop3_lower

end FormalRV.Audit.AliceBob.Semantic.OnePrime
