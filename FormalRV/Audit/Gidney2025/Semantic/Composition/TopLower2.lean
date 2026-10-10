import FormalRV.Audit.Gidney2025.Semantic.Composition.TopLower

/-!
★★ The parsed top program `gidney2025` lowers to the sequence of its statements' lowerings: the
exponent Hadamards, `gApproxModexp(top)`, the measured accumulator, the gradient preparation and
the two readouts at their record bases.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM elab_seq)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some)
open FormalRV.QParam.Ex1W (hBandComW)
open ResourceProof (gGadgets)

/-- the top's lowered command -/
noncomputable def topCmd (u : String → Nat) (CA : BaseCom (u "dim")) : BaseCom (u "dim") :=
  .useq (hBandComW (u "dim") (fun i ↦ u "expBase" + i) (u "m"))
    (.useq CA
      (.useq (MzOutcomes.mzChain (u "dim") (u "accBase" + 1) 3 (mzB u) (u "f" + 1))
        (.useq (SemanticProof.gpCom (u "dim") (u "gradBase") (u "gradBits"))
          (.useq (HoareQftMeasureLowering.command (u "dim") (u "expBase") (u "mx") (u "gradBase")
              (u "gradBits") (q1B u))
            (HoareQftMeasureLowering.command (u "dim") (u "expBase" + u "mx") (u "my")
              (u "gradBase") (u "gradBits") (q2B u))))))

/-- the measured accumulator's call at the top's arguments -/
theorem mz_top_lower (F : Nat) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s) (hcwa : cwaG.eval env aenv = cWA u) :
    (elabAt gGadgets aenv (F + 7) env (.call "mzDescending" [.add (.var "f") (.lit 1),
      .add (.var "accBase") (.lit 1), .lit 3, .add (.var "top") cwaG] .idM)).toBaseCom aenv
      (u "dim") env 0 =
      some (MzOutcomes.mzChain (u "dim") (u "accBase" + 1) 3 (mzB u) (u "f" + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "mzDescending" = some d := ⟨_, rfl⟩
  have he : ([.add (.var "f") (.lit 1), .add (.var "accBase") (.lit 1), .lit 3,
      .add (.var "top") cwaG] : List GExpr).map (fun e ↦ e.eval env aenv) =
      [u "f" + 1, u "accBase" + 1, 3, mzB u] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq]
    refine ⟨?_, ?_, rfl, ?_, trivial⟩
    · show (GExpr.var "f").eval env aenv + 1 = _; rw [hv]
    · show (GExpr.var "accBase").eval env aenv + 1 = _; rw [hv]
    · show (GExpr.var "top").eval env aenv + cwaG.eval env aenv = _
      rw [hv, hcwa]; rfl
  rw [OnePrimeFramed.call_lits aenv (F + 6) env "mzDescending" d hd rfl _ _ he]
  exact HoareOutcomes.mzDescending_lower (u "dim") (u "f" + 1) (u "accBase" + 1) 3 (mzB u)
    (F + 1) env aenv

/-- ★★ the parsed program lowers to the sequence of its statements' lowerings -/
theorem top_lower (G : Nat) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s) (N : TopNum u) (CA : BaseCom (u "dim"))
    (hA : (elabAt gGadgets aenv (G + 70) env (.call "gApproxModexp" [.var "top"] .idM)).toBaseCom
      aenv (u "dim") env 0 = some CA) :
    (elabAt gGadgets aenv (G + 72) env ResourceProof.gProgC).toBaseCom aenv (u "dim") env 0 =
      some (topCmd u CA) := by
  have hD : 2 ≤ u "D" := by have := N.cl2; have := N.clD; omega
  have hcwa := cwaG_eval env aenv u (fun s _ ↦ hv s) hD N.clD N.W3a2
  have hcb := cb_eq u N
  unfold ResourceProof.gProgC
  rw [show G + 72 = (G + 71) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · exact hloop_lower (G + 69) aenv env (u "dim") (u "expBase") (u "m") (hv _) (hv _)
  rw [show G + 71 = (G + 70) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ hA ?_
  rw [show G + 70 = (G + 69) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · exact mz_top_lower (G + 62) u aenv env hv hcwa
  rw [show G + 69 = (G + 68) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · exact gp_call_lower (G + 64) aenv env (u "dim") (u "gradBits") (u "gradBase") _ (by
      simp only [List.map_cons, List.map_nil, List.cons.injEq]
      exact ⟨hv _, hv _, trivial⟩)
  rw [show G + 68 = (G + 67) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · exact HoareQftMeasureLowering.call_lower (u "dim") (u "expBase") (u "mx") (u "gradBase")
      (u "gradBits") (q1B u) (G + 41) aenv env _ (by
        simp only [List.map_cons, List.map_nil, List.cons.injEq]
        refine ⟨hv _, hv _, hv _, hv _, ?_, trivial⟩
        show (GExpr.var "top").eval env aenv + (cwaG.eval env aenv +
          (GExpr.var "f").eval env aenv + 1) = _
        rw [hv, hv, hcwa, q1B, hcb])
  · exact HoareQftMeasureLowering.call_lower (u "dim") (u "expBase" + u "mx") (u "my")
      (u "gradBase") (u "gradBits") (q2B u) (G + 41) aenv env _ (by
        simp only [List.map_cons, List.map_nil, List.cons.injEq]
        refine ⟨?_, hv _, hv _, hv _, ?_, trivial⟩
        · show (GExpr.var "expBase").eval env aenv + (GExpr.var "mx").eval env aenv = _
          rw [hv, hv]
        · show (GExpr.var "top").eval env aenv + (cwaG.eval env aenv +
            (GExpr.var "f").eval env aenv + 1 + (GExpr.var "mx").eval env aenv +
            ((GExpr.var "mx").eval env aenv - 1) * ((GExpr.var "gradBits").eval env aenv - 1)) = _
          rw [hv, hv, hv, hv, hcwa, q2B, q1B, hcb]
          ring)

#verify_clean top_lower

end FormalRV.Audit.Gidney2025.TopFramed
