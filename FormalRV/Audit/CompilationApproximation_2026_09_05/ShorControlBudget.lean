import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlProgram
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSourceRow
import FormalRV.QParamSpecPPM.TruncationBudget

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlBudget
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusShor (shGadgets shDefs shShorReq revN)
open FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode (shorGrounding_at_blockCtx)
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes (evalF_add_at)
open FormalRV.QParam.Ex1 (bandAssign)
open FormalRV.Audit.Vanilla.CtrlDescend
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.Chain (shor_correct_via_chain)
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes
  (vanillaShor_outcomes_via_chain evalF_var_fuel_blind)
open FormalRV.QParamSpec.CorpusShorRow.Modexp (shor_R_is_revN)
open FormalRV.QParamSpec.BasisRail (valN_add valN_mul valN_lit)
open Matrix

noncomputable def ctx (Fs dim m bits N a ainv rec : Nat) : Ctx :=
  (TruncationBudget.supply (ShorSourceRow.ctx Fs dim m bits N a ainv rec)
    TruncationBudget.values).withVar "m" (m : ℂ)

theorem grounding (Fs dim m bits N a ainv rec : Nat) :
    ShorGrounding shDefs Fs (ctx Fs dim m bits N a ainv rec) m bits N a ainv rec dim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [ctx, ShorSourceRow.ctx, TruncationBudget.supply, SExpr.evalF,
      Ctx.lookupVar, Ctx.withVar, blockCtx, shorEnv]

theorem rev_reading (Fs dim m bits N a ainv rec : Nat) (hFb : bits + 2 ≤ Fs) (z : ℂ) :
    toN (SExpr.evalF shDefs Fs ((ctx Fs dim m bits N a ainv rec).withVar "r" z)
      (.app "rev" [.var "bits", .lit 1])) = revN bits 1 := by
  have h := shor_R_is_revN (Fs - (bits + 2))
    ((ctx Fs dim m bits N a ainv rec).withVar "r" z) bits
    (by rw [evalF_var_fuel_blind shDefs _ Fs]
        exact (grounding Fs dim m bits N a ainv rec).gbits z)
  rw [show Fs - (bits + 2) + (bits + 2) = Fs by omega] at h
  exact h

theorem source_columns (Fs dim m bits N a ainv rec : Nat) (S : BaseCom dim)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (hb : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (a * ainv) % N = 1)
    (hnp : ∀ j, N ≠ 2 ^ j)
    (hs : PendingCompiler.SourceAt shGadgets 71 [] dim
      (shorEnv m bits N a ainv rec) 0 shProgC S) :
    specTriple shShorReq shDefs Fs (ctx Fs dim m bits N a ainv rec) dim S ∧
      specOutcomesOf shShorReq shDefs Fs (ctx Fs dim m bits N a ainv rec) dim S := by
  have G := grounding Fs dim m bits N a ainv rec
  constructor
  · exact shor_correct_via_chain shDefs Fs _ dim m bits N a ainv rec (revN bits 1) 39 S
      hb hrec hdim hN h2N hinv hnp rfl G.gm
      (fun z ↦ valN_add shDefs Fs _ _ _ m bits (G.gm z) (G.gbits z)) G.gdim
      (fun z ↦ valN_add shDefs Fs _ _ _ (m + 4 * bits) 3
        (valN_add shDefs Fs _ _ _ m (4 * bits) (G.gm z)
          (valN_mul shDefs Fs _ _ _ 4 bits (valN_lit _ _ _ _) (G.gbits z)))
        (valN_lit _ _ _ _))
      (fun z ↦ valN_add shDefs Fs _ _ _ rec m (G.grec z) (G.gm z))
      (rev_reading Fs dim m bits N a ainv rec hFb) hs
  · exact vanillaShor_outcomes_via_chain Fs dim m bits N a ainv rec _ G
      (shor_blockCtx_recBase shDefs Fs dim m bits N a ainv rec)
      hFb hFm hb hrec hdim hN h2N hinv hnp 39 S hs

theorem input (Fs dim m bits N a ainv rec : Nat) (hFb : bits + 2 ≤ Fs) (z : ℂ) :
    Ket.toVec shDefs Fs ((ctx Fs dim m bits N a ainv rec).withVar "r" z) dim (.w shAssW) =
      f_to_vec dim (bandAssign m bits (revN bits 1)) := by
  have G := grounding Fs dim m bits N a ainv rec
  exact shAssW_basis shDefs Fs _ dim m bits (revN bits 1) (G.gm z)
    (by rw [evalF_add_at, G.gm, G.gbits]; push_cast; ring) (G.gdim z)
    (rev_reading Fs dim m bits N a ainv rec hFb z)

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
  obtain ⟨hsp, hout⟩ := source_columns Fs dim m bits N a ainv rec S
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

#verify_clean grounding
#verify_clean rev_reading
#verify_clean source_columns
#verify_clean input
#verify_clean columns
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlBudget
