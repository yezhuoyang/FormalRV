import FormalRV.Descent.Passes.Ground.GroundProgram
import FormalRV.Descent.Passes.SpecTransport

/-!
# The artifact meets the source's specification

`endpoint_spec`: when the pass chain's endpoint holds (`Endpoint`) and the source body meets a
parsed specification (`SemanticAt`), the printed artifact, read by `groundDenote`, meets the
approximate contract (`ApproxSemanticAt`) within the synthesis budget of its instantiation.
`endpointR_spec` is the same for an endpoint against a lowering relation `L`, given that each
command `L` relates to the source has a source execution's channel on the inputs the contract
reads.  The artifact's outcome probabilities are within that budget of values meeting the
source's bounds (`endpoint_outcomes`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- **The printed artifact meets the source's specification, through a lowering relation.**
When the endpoint holds against `L` and every command `L` compares the source body with has the
channel of a source execution on the valid inputs that meet `assumes` and are clean on the
records, the printed artifact meets the approximate contract within the synthesis budget of its
instantiation, at every fuel whose footprint fits the layout. -/
theorem endpointR_spec {policy : Synthesis.Policy}
    {eps : Synthesis.Request → ℝ} {genvC : PPMGadgetEnv} {ae : ArrEnv}
    {dim D Bmax Rmax ab mb ma : Nat} {L : VarEnv → Nat → Circ → BaseCom dim → Prop}
    {env : VarEnv} {c : Circ} {T : QParamPPMAST}
    (hE : EndpointR policy eps genvC ae dim D Bmax Rmax ab mb ma L env c T)
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {ctx : Ctx} (r : Nat)
    (hsrc : ∀ Ci : BaseCom dim, L env 0 c Ci →
      ∃ Cs : BaseCom dim, SemanticAt b de fuel ctx dim Cs ∧
        ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel ctx dim b.assumes ρ →
          FormalRV.QParamSpecPPM.Junk.CleanOn dim (pool ma mb (mb + r)) ρ →
          c_eval Ci ρ = c_eval Cs ρ)
    (f F sites : Nat)
    (hfit : groundFit policy (printedLib genvC) f F ae ab mb ma env (printed T) = some (sites, r))
    (hB : sites ≤ Bmax) (hR : r ≤ Rmax) :
    ∃ (actual : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy (printedLib genvC) f F ae dim ab mb ma env (printed T) = some actual ∧
      inst (printedLib genvC) ae f env (printed T) = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt b de fuel ctx dim D (pool ma mb (mb + r)) ε actual := by
  obtain ⟨actual, Ci, ε, Gp, hden, hinst, hε, hl, hcap⟩ := hE.2 f F sites r hfit hB hR
  obtain ⟨Cs, hs, heq⟩ := hsrc Ci hl
  exact ⟨actual, ε, Gp, hden, hinst, hε, transport_on hs heq hcap⟩

/-- **The printed artifact meets the source's specification**, within the synthesis budget
of its instantiation, at every fuel whose footprint fits the layout. -/
theorem endpoint_spec {gs : GadgetEnv} {policy : Synthesis.Policy}
    {eps : Synthesis.Request → ℝ} {genvC : PPMGadgetEnv} {ae : ArrEnv}
    {dim D Bmax Rmax ab mb ma : Nat} {env : VarEnv} {c : Circ} {T : QParamPPMAST}
    (hE : Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T)
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {ctx : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 c Cs → SemanticAt b de fuel ctx dim Cs)
    (f F sites r : Nat)
    (hfit : groundFit policy (printedLib genvC) f F ae ab mb ma env (printed T) = some (sites, r))
    (hB : sites ≤ Bmax) (hR : r ≤ Rmax) :
    ∃ (actual : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy (printedLib genvC) f F ae dim ab mb ma env (printed T) = some actual ∧
      inst (printedLib genvC) ae f env (printed T) = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt b de fuel ctx dim D (pool ma mb (mb + r)) ε actual :=
  endpointR_spec hE r (fun Cs hs ↦ ⟨Cs, hsrc Cs hs, fun _ _ _ _ ↦ rfl⟩) f F sites hfit hB hR

/-- **The printed artifact's outcomes**: on every valid input meeting `assumes` with clean
records, each probability the source bounds is within the synthesis budget of a value meeting
the bound — the budget itself, with no dimension factor. -/
theorem endpoint_outcomes {gs : GadgetEnv} {policy : Synthesis.Policy}
    {eps : Synthesis.Request → ℝ} {genvC : PPMGadgetEnv} {ae : ArrEnv}
    {dim D Bmax Rmax ab mb ma : Nat} {env : VarEnv} {c : Circ} {T : QParamPPMAST}
    (hE : Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T)
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {ctx : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 c Cs → SemanticAt b de fuel ctx dim Cs)
    (hdata : OutcomesOnData de fuel ctx D b.outcomes) (hD : D ≤ dim)
    (f F sites r : Nat)
    (hfit : groundFit policy (printedLib genvC) f F ae ab mb ma env (printed T) = some (sites, r))
    (hB : sites ≤ Bmax) (hR : r ≤ Rmax) :
    ∃ (actual : BaseCom dim) (Gp : List QParamPPMAST),
      groundDenote policy (printedLib genvC) f F ae dim ab mb ma env (printed T) = some actual ∧
      inst (printedLib genvC) ae f env (printed T) = some Gp ∧
      ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel ctx dim b.assumes ρ →
        FormalRV.QParamSpecPPM.Junk.CleanOn dim (pool ma mb (mb + r)) ρ →
        outcomesWithin de fuel ctx dim (budget eps Gp) (c_eval actual ρ) b.outcomes := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := endpoint_spec hE hsrc f F sites r hfit hB hR
  refine ⟨actual, Gp, hden, hinst, fun ρ hv ha hcl ↦ ?_⟩
  exact outcomesWithin_mono hε _ _ (happ.outcomes hD hdata ρ hv ha hcl)

#verify_clean endpointR_spec
#verify_clean endpoint_spec
#verify_clean endpoint_outcomes

end FormalRV.Descent.Passes
