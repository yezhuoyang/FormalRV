import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlProgram
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSourceRow

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlColumns
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusShor (shGadgets shDefs shShorReq revN)
open FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode (shorGrounding_at_blockCtx)
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes (evalF_add_at)
open FormalRV.QParam.Ex1 (bandAssign)
open FormalRV.Audit.Vanilla.CtrlDescend
open ShorSourceRow (ctx)
open Matrix

theorem input (Fs dim m bits N a ainv rec : Nat) (hFb : bits + 2 ≤ Fs) (z : ℂ) :
    Ket.toVec shDefs Fs ((ctx Fs dim m bits N a ainv rec).withVar "r" z) dim (.w shAssW) =
      f_to_vec dim (bandAssign m bits (revN bits 1)) := by
  have G := shorGrounding_at_blockCtx shDefs Fs dim m bits N a ainv rec
  exact shAssW_basis shDefs Fs _ dim m bits (revN bits 1) (G.gm z)
    (by rw [evalF_add_at, G.gm, G.gbits]; push_cast; ring) (G.gdim z)
    (ShorSourceRow.rev_reading Fs dim m bits N a ainv rec hFb z)

/-- Transport both existing parsed source columns through actual control elimination.
The extra wire bound is the compiler's borrowed-wire fit obligation, not an algorithm premise. -/
theorem columns (Fs dim m bits N a ainv rec : Nat) (T : BaseCom dim)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hb : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j) (hfit : m + (4 * bits + 6) < dim)
    (ht : PendingCompiler.SourceAt shGadgetsCtl 71 [] dim
      (shorEnv m bits N a ainv rec) 0 shProgCtrlFree T) :
    specTriple ShorClauseTransfer.source shDefs Fs (ctx Fs dim m bits N a ainv rec) dim T ∧
      specOutcomesOf ShorClauseTransfer.source shDefs Fs
        (ctx Fs dim m bits N a ainv rec) dim T := by
  obtain ⟨S, hs, eq⟩ := ShorControlProgram.bridge dim m bits N a ainv rec (revN bits 1) T
    rfl hb hfit ht
  obtain ⟨hsp, hout⟩ := ShorSourceRow.shor_source_columns Fs dim m bits N a ainv rec 39 S
    hFb hFm hb hrec hdim hN h2N hinv hnp hs
  change specTriple shShorReq shDefs Fs (ctx Fs dim m bits N a ainv rec) dim T ∧
    specOutcomesOf shShorReq shDefs Fs (ctx Fs dim m bits N a ainv rec) dim T
  change specTriple shShorReq shDefs Fs (ctx Fs dim m bits N a ainv rec) dim S at hsp
  change specOutcomesOf shShorReq shDefs Fs (ctx Fs dim m bits N a ainv rec) dim S at hout
  constructor
  · rw [sh_obligation] at hsp ⊢
    intro j hj
    have h := hsp j hj
    rw [input Fs dim m bits N a ainv rec hFb] at h ⊢
    rw [eq]
    exact h
  · unfold specOutcomesOf at hout ⊢
    rw [sh_binders] at hout ⊢
    simp only [underBinders] at hout ⊢
    intro j hj hreq
    have h := hout j hj hreq
    rw [sh_assumes] at h ⊢
    simp only [Assertion.toVec, input Fs dim m bits N a ainv rec hFb] at h ⊢
    rw [eq]
    exact h

#verify_clean input
#verify_clean columns
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlColumns
