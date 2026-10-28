import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftAdmission

/-!
# Arithmetic record extent from the top-level record equation

This module connects the arithmetic record extent to the actual top-level record equation; it is a
derived caller admission, not a supplied layout hypothesis. `topRecordRhs` reads the right-hand side of
the `cb` equation in `gTopReq.requires`, and `record_clause_of_top` extracts that clause.
`width_eq_record_prefix` shows that both nested width definitions evaluate to exactly the source's record
prefix, and `arithmetic_record_fits_of_top` shows that the actual arithmetic call starts at physical `top`
and fits before the declared scratch-record region, using no assumption about its final state.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareRecordAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)

private def eqRhs (name : String) : SProp' → Option SExpr
  | .cmp .eq (.var s) rhs => if s = name then some rhs else none
  | .and a b => (eqRhs name a).orElse (fun _ ↦ eqRhs name b)
  | _ => none

def topRecordRhs : SExpr := (eqRhs "cb" gTopReq.requires).getD (.lit 0)

theorem record_clause_of_top (de : DefEnv) (F : Nat) (c : Ctx)
    (htop : SProp'.holds de F c gTopReq.requires) :
    SProp'.holds de F c (.cmp .eq (.var "cb") topRecordRhs) := by
  unfold gTopReq at htop
  simp only [topRecordRhs, eqRhs, gTopReq, Option.orElse, Option.getD,
    String.reduceEq, ↓reduceIte, SProp'.holds] at htop ⊢
  tauto

/-- Both nested width definitions evaluate to exactly the source's record prefix. -/
theorem width_eq_record_prefix (F : Nat) (c : Ctx) :
    SExpr.evalF gDefs (F + 2) c topRecordRhs =
      SExpr.evalF gDefs (F + 2) c (.app "cWidthApprox" [.var "P"]) +
        c.lookupVar "f" + 1 := by
  simp [topRecordRhs, eqRhs, gTopReq, SExpr.evalF, gDefs, Ctx.lookupVar]

/-- The actual arithmetic call starts at physical `top`, and fits before the
declared scratch-record region. No assumption about its final state is used. -/
theorem arithmetic_record_fits_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs (F + 2) c gTopReq.requires) :
    v "top" + toN (SExpr.evalF gDefs (F + 2) c (.app "cWidthApprox" [.var "P"])) ≤
      v "recBase" := by
  have hrecord := record_clause_of_top gDefs (F + 2) c htop
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, hv, toI_natCast,
    width_eq_record_prefix] at hrecord
  simp [toI, Complex.add_re] at hrecord
  have hwidth : toN (SExpr.evalF gDefs (F + 2) c (.app "cWidthApprox" [.var "P"])) ≤
      v "cb" := by
    unfold toN toI
    omega
  have hbudget : SProp'.holds gDefs (F + 2) c
      (.cmp .le (.add (.add (.add (.add (.add (.var "top") (.var "cb")) (.var "mx"))
        (.mul (.sub (.var "mx") (.lit 1)) (.sub (.var "gradBits") (.lit 1)))) (.var "my"))
        (.mul (.sub (.var "my") (.lit 1)) (.sub (.var "gradBits") (.lit 1)))) (.var "recBase")) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have hbounds := HoareQftAdmission.bounds_of_top (F + 2) c v hv htop
  have hx : 1 ≤ v "mx" := hbounds.1
  have hy : 1 ≤ v "my" := hbounds.2.1
  have hg : 1 ≤ v "gradBits" := by have := hbounds.2.2.1; omega
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any,
    evalF_var_any, evalF_lit_any, hv, ← Nat.cast_sub hx, ← Nat.cast_sub hy,
    ← Nat.cast_sub hg, ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hbudget
  norm_cast at hbudget
  omega

#verify_clean record_clause_of_top
#verify_clean width_eq_record_prefix
#verify_clean arithmetic_record_fits_of_top
end FormalRV.Audit.Gidney2025.HoareRecordAdmission
