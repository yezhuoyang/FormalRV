import FormalRV.Examples.Grover.ActualProgram
import FormalRV.Examples.Grover.ProbabilityValue
import FormalRV.QParamSpec.QParamBridge

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Examples.Grover.ActualParsedOutcomes
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.QParamSpec.Bridge
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Examples.Grover.Spec (groverEnv)
open Matrix

/-- The context derives its record origin from the current20 program declaration. -/
noncomputable def context (dim n k s anc rec : Nat) : Ctx :=
  ctxOf grProgramReq dim [("n",n),("k",k),("s",s),("anc",anc),("rec",rec)]

theorem lookup_n (dim n k s anc rec : Nat) :
    (context dim n k s anc rec).lookupVar "n" = (n:ℂ) := rfl
theorem lookup_k (dim n k s anc rec : Nat) :
    (context dim n k s anc rec).lookupVar "k" = (k:ℂ) := rfl
theorem lookup_s (dim n k s anc rec : Nat) :
    (context dim n k s anc rec).lookupVar "s" = (s:ℂ) := rfl
theorem lookup_rec (dim n k s anc rec : Nat) :
    (context dim n k s anc rec).lookupVar "rec" = (rec:ℂ) := rfl

theorem width_pin : grProgramReq.qWidth = some (.add (.var "rec") (.var "n")) := rfl

theorem record_origin (dim n k s anc rec : Nat) :
    (context dim n k s anc rec).rbase = rec+n := by
  simp only [context,ctxOf,width_pin]
  simp [natEnv,SExpr.evalF,Ctx.lookupVar,toN,toI]
  omega

theorem outcome_pin : grProgramReq.outcomes =
    .prCmp (.range .c (.lit 0) (.var "n")) (.var "s") .eq
      (.app "groverProb" [.var "n",.var "k"]) := rfl

theorem band_pin (fuel dim n k s anc rec : Nat) :
    Band.wires grDefs fuel (context dim n k s anc rec) (.range .c (.lit 0) (.var "n")) =
      recWires (rec+n) n := by
  have hn := lookup_n dim n k s anc rec
  simp only [Band.wires,show (Space.c == Space.c)=true from rfl,if_true,
    evalF_var_any,hn,evalF_lit_any,toN_natCast,Nat.sub_zero,Ctx.recBase,record_origin,Nat.add_zero]
  rfl

/-- The current20 parsed outcome, including its recursive expression and record mapping. -/
theorem outcomes (fuel dim n k s anc rec : Nat)
    (hf : 2*k+4≤fuel) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec)
    (hd : rec+n+n≤dim) (hs : s<2^n) (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = some C) :
    specOutcomes grProgramReq grDefs fuel (context dim n k s anc rec) dim
      (c_eval C (pureOf dim (fun _ => false))) := by
  unfold specOutcomes
  rw [outcome_pin]
  change (bandReadsProb dim _ _ _).re = _
  rw [band_pin,evalF_var_any,lookup_s,toN_natCast,
    ProbabilityFormula.probability_eq fuel _ n k hf (lookup_n _ _ _ _ _ _) (lookup_k _ _ _ _ _ _),
    ← grover_readsProb_eq,
    ActualProgram.reads_probability dim n k s anc rec hn ha har hd hs C hC]

/-- The channel form consumes the actual parsed assumes, not an externally selected state. -/
theorem outcomes_of (fuel dim n k s anc rec : Nat)
    (hf : 2*k+4≤fuel) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec)
    (hd : rec+n+n≤dim) (hs : s<2^n) (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = some C) :
    specOutcomesOf grProgramReq grDefs fuel (context dim n k s anc rec) dim C := by
  change _ → specOutcomes grProgramReq grDefs fuel (context dim n k s anc rec) dim
    (c_eval C (Ket.toVec grDefs fuel (context dim n k s anc rec) dim
      (.w (.ketConst false (.range .q (.lit 0) (.add (.var "rec") (.var "n"))))) *
      (Ket.toVec grDefs fuel (context dim n k s anc rec) dim
      (.w (.ketConst false (.range .q (.lit 0) (.add (.var "rec") (.var "n"))))))ᴴ))
  intro _
  rw [toVec_ketConst_false]
  exact outcomes fuel dim n k s anc rec hf hn ha har hd hs C hC

/-- Both semantic columns of the actual current20 source are discharged together. -/
theorem source_specs (fuel dim n k s anc rec : Nat)
    (hf : 2*k+4≤fuel) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec)
    (hd : rec+n+n≤dim) (hs : s<2^n) (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = some C) :
    specTriple grProgramReq grDefs fuel (context dim n k s anc rec) dim C ∧
    specOutcomesOf grProgramReq grDefs fuel (context dim n k s anc rec) dim C := by
  refine ⟨?_,outcomes_of fuel dim n k s anc rec hf hn ha har hd hs C hC⟩
  rw [← gp_is_grProgramReq]
  apply groverProgram_row_closed grDefs fuel (context dim n k s anc rec) dim n k s anc rec
    hn ha har hd _ C hC
  rw [evalF_add_any,evalF_var_any,evalF_var_any,lookup_rec,lookup_n,Nat.cast_add]

#verify_clean record_origin
#verify_clean outcomes_of
#verify_clean source_specs

end FormalRV.Examples.Grover.ActualParsedOutcomes
