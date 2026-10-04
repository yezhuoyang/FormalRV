import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedSequences

/-! Association of printed sequences changes neither the threaded SSA allocation nor
its interpreted command. This adapter keeps every non-sequence node intact. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.QuarterRotEncapsulation

def appPieces : QParamPPMAST → List QParamPPMAST
  | .app a b => appPieces a ++ appPieces b
  | p => [p]

theorem appPieces_nonempty (p : QParamPPMAST) : appPieces p ≠ [] := by
  induction p <;> simp_all [appPieces]

theorem AllocatedAs.seqAll_append_inv {cfg : Placement} {s0 s2 : Cursor} {ae : ArrEnv}
    {dim : Nat} {env : VarEnv} (as bs : List QParamPPMAST)
    (ha : as ≠ []) (hb : bs ≠ []) {C : BaseCom dim}
    (h : AllocatedAs cfg s0 s2 ae dim env (.seqAll (as ++ bs)) C) :
    ∃ (s1 : Cursor) (A B : BaseCom dim),
      AllocatedAs cfg s0 s1 ae dim env (.seqAll as) A ∧
      AllocatedAs cfg s1 s2 ae dim env (.seqAll bs) B ∧
      ∀ ρ, c_eval C ρ = c_eval (Com.useq A B) ρ := by
  induction as generalizing s0 C with
  | nil => exact False.elim (ha rfl)
  | cons a tail ih =>
    cases bs with
    | nil => exact False.elim (hb rfl)
    | cons b rest =>
      cases tail with
      | nil => exact h.app_inv
      | cons t ts =>
        obtain ⟨sm,H,T,hh,ht,he⟩ := h.app_inv
        obtain ⟨s1,A,B,hA,hB,hAB⟩ := ih (by simp) ht
        refine ⟨s1,Com.useq H A,B,hh.app hA,hB,?_⟩
        intro ρ
        rw [he, c_eval_useq_rw, hAB]
        simp only [c_eval_useq_rw]

theorem AllocatedAs.of_appPieces {cfg : Placement} {s0 s1 : Cursor} {ae : ArrEnv}
    {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim}
    (h : AllocatedAs cfg s0 s1 ae dim env (.seqAll (appPieces p)) C) :
    AllocatedAs cfg s0 s1 ae dim env p C := by
  induction p generalizing s0 s1 C <;> try exact h
  case app a b ia ib =>
    obtain ⟨sm,A,B,hA,hB,he⟩ := h.seqAll_append_inv (appPieces a) (appPieces b)
      (appPieces_nonempty a) (appPieces_nonempty b)
    exact ((ia hA).app (ib hB)).congr he

theorem AllocatedAs.to_appPieces {cfg : Placement} {s0 s1 : Cursor} {ae : ArrEnv}
    {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim}
    (h : AllocatedAs cfg s0 s1 ae dim env p C) :
    AllocatedAs cfg s0 s1 ae dim env (.seqAll (appPieces p)) C := by
  induction p generalizing s0 s1 C <;> try exact h
  case app a b ia ib =>
    obtain ⟨sm,A,B,hA,hB,he⟩ := h.app_inv
    exact (AllocatedAs.seqAll_append _ _ (ia hA) (ib hB)).congr he

#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.AllocatedAs.of_appPieces
#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.AllocatedAs.to_appPieces

end FormalRV.QParamSpecPPM.ContextualAllocation
