import FormalRV.Descent.Passes.Admit.AdmitContractTransfer

/-!
# Placed admission contracts carried to a library that shares the gadgets

`AdmitContractTransfer.libKP_transfer` carries the contracts of a library proved with
identity-placed calls (`LibK`) to a library that shares its gadgets. Gidney2025's library is proved
with both placements (`LibKP`): its adder family is placed by shifts. `libKP_transfer_placed` is
the same statement from a placed library to a placed library: when the new library agrees with the
proved one on a set of names closed under calls (`GenvCongr.GenvAgree`) and the two contract
tables agree on those names, every shared gadget meets its contract in the new library by the old
proof, and only the gadgets outside the set need a proof.

The proof is that of `libKP_transfer`: admission reads only the calls a body makes
(`AdmitL.mono_on`), and the calls of the dictionary's output are calls of the source
(`dict_calls`); a call site that meets its callee's contract in the proved library meets it in the
new one, with the same placement.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Admission

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpec.GenvCongr (resolved GenvAgree)

variable {admS : Circ → VarEnv → Nat → Prop} {D : Nat} {ae : ArrEnv}

/-- **Placed contracts carry to a library that shares the gadgets.**  If `gs₂` agrees with `gs₁`
on `names`, a set closed under calls, and the contract tables agree there, every gadget of `names`
meets its contract in `gs₂` by `gs₁`'s proof, with both placements; the gadgets outside `names` are
proved directly. -/
theorem libKP_transfer_placed {gs₁ gs₂ : GadgetEnv} {K₁ K₂ : String → Contract}
    {names : List String} (hlib : LibKP gs₁ admS D ae K₁) (hag : GenvAgree gs₂ gs₁ names)
    (hK : ∀ g ∈ names, K₂ g = K₁ g)
    (hnew : ∀ g, g ∉ names → GadgetKP gs₂ admS D ae K₂ g) :
    LibKP gs₂ admS D ae K₂ := by
  intro g d hd R hR env off hpre
  by_cases hg : g ∈ names
  · have hd₁ : gs₁.find g = some d := (hag.find g hg) ▸ hd
    rw [hK g hg] at hpre ⊢
    refine AdmitL.mono_on (fun g' ↦ resolved g' ∈ names) (fun g' as m env' off' hS hc ↦ ?_)
      env off R (fun g' hg' ↦ hag.closed g hg d hd _ (dict_calls hR g' hg'))
      (hlib g d hd₁ R hR env off hpre)
    obtain ⟨d', hd', hrev, har, hrank, hcase⟩ := hc
    have hg' : g' ∈ names := by simpa [resolved, hrev] using hS
    refine ⟨d', (hag.find g' hg').trans hd', hrev, har, ?_, ?_⟩
    · rw [hK g' hg']; exact hrank
    · rw [hK g' hg']; exact hcase
  · exact hnew g hg d hd R hR env off hpre

#verify_clean libKP_transfer_placed

end FormalRV.Audit.AliceBob.Semantic.Admission
