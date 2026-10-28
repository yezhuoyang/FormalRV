import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVent

/-!
# Deferred-phase cancellation through the vent contract

This module shows that applying the parsed coherent vent contract cancels an incoming deferred phase.
`family_vector_flip` instantiates the source amplitude with its deferred sign, which toggles the phase
column; `cancel` shows that the source postcondition is a valid precondition for removing the same phase,
consuming the source block explicitly with a footprint that preserves arbitrary spectators; and
`parsed_cancel` applies the interface to the parsed gadget with the caller's arrays. The interface is
obtained by amplitude instantiation and Hoare consequence; it does not assume another circuit-correctness
theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareVentCancellation

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open SemanticProof HoareVent

noncomputable def phaseContext (c : Ctx) (v : String → Nat) : Ctx :=
  { c with amps := ("α", fun z ↦ c.lookupAmp "α" z * (-1 : ℂ) ^ cnt v z (v "width")) :: c.amps }

theorem phaseContext_values (c : Ctx) (v : String → Nat) (hv : Values c v) :
    Values (phaseContext c v) v := hv

theorem sign_self (n : Nat) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

/-- Instantiating the source amplitude with its deferred sign toggles the phase column. -/
theorem family_vector_flip (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) (phased : Bool) :
    Ket.toVec gDefs (F + 2) (phaseContext c v) (v "dim") (vcFamily phased) =
      Ket.toVec gDefs (F + 2) c (v "dim") (vcFamily (!phased)) := by
  rw [family_vector F _ v (phaseContext_values c v hv) h phased,
    family_vector F c v hv h (!phased)]
  apply Finset.sum_congr rfl
  intro z _
  cases phased <;> simp [coef, phaseContext, Ctx.lookupAmp, mul_assoc, sign_self]

theorem assertion_flip (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) (phased : Bool) (ρ : DensityMat (v "dim")) :
    AssertionHolds gDefs (F + 2) (phaseContext c v) (v "dim")
        (some { ket := vcFamily phased }) ρ ↔
      AssertionHolds gDefs (F + 2) c (v "dim") (some { ket := vcFamily (!phased) }) ρ := by
  change satisfiesKetStab _ _ _ _ _ _ ↔ satisfiesKetStab _ _ _ _ _ _
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (wires_rest _ _ v (phaseContext_values c v hv) _),
    satisfiesKetStab_eq_full _ _ _ _ _ _ (wires_rest _ _ v hv _), family_vector_flip F c v hv h]

/-- The actual source postcondition is a valid precondition for removing the same phase.
The source Block is consumed explicitly, and its footprint preserves arbitrary spectators. -/
theorem cancel (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hr : SProp'.holds gDefs (F + 2) c gVentReq.requires) :
    Triple (AssertionHolds gDefs (F + 2) c (v "dim") gVentReq.ensures)
      (command v)
      (AssertionHolds gDefs (F + 2) c (v "dim") gVentReq.assumes) := by
  have h := geometry_of_requires _ c v hv hr
  have hb := blockAt F (phaseContext c v) v (phaseContext_values c v hv) h
  refine Triple.conseq ?_ ?_ hb
  · intro ρ hρ
    rw [vc_assumes]
    exact (assertion_flip F c v hv h false ρ).mpr (by simpa only [vc_ensures] using hρ)
  · intro ρ hρ
    rw [vc_assumes]
    exact (assertion_flip F c v hv h true ρ).mp (by simpa only [vc_ensures] using hρ)

/-- The cancellation interface applies to the parsed gadget with the caller's arrays. -/
theorem parsed_cancel (F G : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hr : SProp'.holds gDefs (F + 2) c gVentReq.requires)
    (env venv : VarEnv) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 5) env (.call "ventCorrectAt"
        [.lit (v "mBase"), .lit (v "stride"), .lit (v "width"),
          .lit (v "tgtBase"), .lit (v "tgtStride")] .idM)).toBaseCom aenv (v "dim") venv 0 =
        some C ∧
      gVentReq.unit = "ventCorrectAt" ∧
      Triple (AssertionHolds gDefs (F + 2) c (v "dim") gVentReq.ensures) C
        (AssertionHolds gDefs (F + 2) c (v "dim") gVentReq.assumes) :=
  ⟨command v, ventCorrectAt_lower _ _ _ _ _ _ _ _ _ aenv, rfl, cancel F c v hv hr⟩

#verify_clean family_vector_flip
#verify_clean assertion_flip
#verify_clean cancel
#verify_clean parsed_cancel

end FormalRV.Audit.Gidney2025.HoareVentCancellation
