import FormalRV.QParamSpec.Basis.Coset.CosetBoundary
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.CosetPrep
import FormalRV.Audit.CainXu2026.Semantic.Preparation.CosetPrep

/-!
# The full-padding collision in both parsed coset-preparation gadgets

The source programs prepare offsets one and zero by calling this gadget. This theorem binds
the collision to both existing parsed gadget environments and their proved lowering. It is a
counterexample to distinguishing these offsets at `cm = bits`, not a theorem about the final
program probability.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CosetBoundary

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetPrep
open FormalRV.QParamSpec.BasisCosetBoundary

/-- The literal source call at full padding. Its name and arguments are checked by the
existing lowering theorems below, so no replacement gadget body is introduced. -/
def fullPaddingCall (bits N Ninv offset regBase accBase addBase : Nat) : Circ :=
  .call "cosetPrepFromZero"
    [.lit bits, .lit bits, .lit N, .lit Ninv, .lit offset, .lit regBase,
      .lit accBase, .lit addBase] MapExpr.idM

/-- Both real source gadgets prepare exactly the same density matrix for residues zero
and one at this legal local-spec boundary. The four lowering equations share the same
commands, which are interpreted by the existing density semantics. -/
theorem parsed_coset_calls_collapse
    (dim bits N Ninv regBase accBase addBase F : Nat) (env venv : VarEnv)
    (hbits : 0 < bits) (hN₁ : 1 < N) (hN : N < 2 ^ bits)
    (hinv : N * Ninv % 2 ^ bits = 1) (hNi : Ninv < 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hdim : addBase + bits + 1 ≤ dim) :
    ∃ C₀ C₁ : BaseCom dim,
      (elabAt FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets [] (F + 20) env
        (fullPaddingCall bits N Ninv 0 regBase accBase addBase)).toBaseCom [] dim venv 0 =
          some C₀ ∧
      (elabAt FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets [] (F + 20) env
        (fullPaddingCall bits N Ninv 1 regBase accBase addBase)).toBaseCom [] dim venv 0 =
          some C₁ ∧
      (elabAt FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets [] (F + 20) env
        (fullPaddingCall bits N Ninv 0 regBase accBase addBase)).toBaseCom [] dim venv 0 =
          some C₀ ∧
      (elabAt FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets [] (F + 20) env
        (fullPaddingCall bits N Ninv 1 regBase accBase addBase)).toBaseCom [] dim venv 0 =
          some C₁ ∧
      c_eval C₀ (pureOf dim (fun _ ↦ false)) =
        c_eval C₁ (pureOf dim (fun _ ↦ false)) := by
  refine ⟨cosetCom dim bits bits N Ninv 0 regBase accBase addBase,
    cosetCom dim bits bits N Ninv 1 regBase accBase addBase, ?_, ?_, ?_, ?_, ?_⟩
  · exact FormalRV.Audit.GidneyEkera2021.SemanticProof.cosetPrepFromZero_lower
      dim bits bits N Ninv 0 regBase accBase addBase F env venv
  · exact FormalRV.Audit.GidneyEkera2021.SemanticProof.cosetPrepFromZero_lower
      dim bits bits N Ninv 1 regBase accBase addBase F env venv
  · exact FormalRV.Audit.CainXu2026.SemanticProof.cosetPrepFromZero_lower
      dim bits bits N Ninv 0 regBase accBase addBase F env venv
  · exact FormalRV.Audit.CainXu2026.SemanticProof.cosetPrepFromZero_lower
      dim bits bits N Ninv 1 regBase accBase addBase F env venv
  · exact cosetCom_full_padding_independent dim bits N Ninv 0 1 regBase accBase addBase
      hbits (by omega) hN₁ hN hinv hNi hsrc hv hdim

#verify_clean parsed_coset_calls_collapse

end FormalRV.Audit.CosetBoundary

