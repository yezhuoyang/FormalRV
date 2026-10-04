import FormalRV.Examples.Primer.Proof
import FormalRV.Examples.Primer.NparHPPMSpecSat
import FormalRV.QParamSpecPPM.ApproximateSpec

/-!
The current `nparH` artifact as an exact instance of the approximate quantum specification.
The source and target clauses are both parsed. The source Hadamard proof is reused explicitly;
the compiled row reuses the existing cell, symbolic-loop, and junk-forgetting proof chain.
No source or target program is unrolled here, and no target-state hypothesis is introduced.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Primer.NparHApproximateSpec

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpecPPM.ApproximateSpec
open FormalRV.Examples.Primer.SpecTargets (nparH)
open FormalRV.Examples.Primer.NparHPin
open FormalRV.Examples.Primer.NparHSpecReads
open FormalRV.Examples.Primer.NparHPPMSpecSat

/-- The separately parsed `.prog` and `.qppm` preserve the semantic specification columns.
Resource claims remain separate from this quantum postcondition. -/
theorem nparH_sameClauses : SameClauses FormalRV.QParamSpec.CorpusPrimer.nparHReq nparH :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reuse the existing source proof at the circuit's parameter environment, then transport its
unchanged semantic clauses. This proves the source row without assuming any target state. -/
theorem nparH_source_row_as_target (de : DefEnv) (F dim : Nat) (env : VarEnv)
    (aenv : ArrEnv)
    (hfit : (GExpr.var "base").eval env aenv + (GExpr.var "n").eval env aenv ≤ dim) :
    specTriple nparH de F (ctxOfEnv dim env) dim
      (FormalRV.QParam.Ex1.hBandCom dim ((GExpr.var "base").eval env aenv)
        ((GExpr.var "n").eval env aenv)) :=
  specTriple_of_sameClauses nparH_sameClauses de F (ctxOfEnv dim env) dim _
    (FormalRV.QParamSpec.CorpusPrimer.nparH_correct de F (ctxOfEnv dim env) dim _ _ hfit
      (nparH_hB de F dim env aenv) (nparH_hH de F dim env aenv)
      (nparH_hbnd de F dim env aenv) (nparH_hS de F dim env aenv))

/-- The target does not declare `within`; its approximation budget is therefore exactly zero. -/
theorem nparH_no_error (post : Assertion) (h : nparH.ensures = some post) :
    post.err = none := by
  rw [nparH_ensures_pin] at h
  cases h
  rfl

/-- At every source-admitted parameter environment the independently parsed target lowers
successfully and satisfies the new quantum column. The existing exact `ppmSpecSat` row supplies
the compiled circuit and the cell/loop/junk proof; the zero-error equivalence supplies the new
column. The statement is about the actual parsed gadget, not merely its transcription. -/
theorem nparH_approximate_canonical (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv)
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (hpre : FormalRV.QParamSpec.CorpusPrimer.nparHReq.pre de F (ctxOfEnv dim env)) :
    ∃ C : BaseCom dim,
      ((primerQppm.gadgets.find? (·.name == "nparH")).bind fun g =>
        ppmDenote genv 8 aenv dim
          (GExpr.add (.var "base") (.var "n"))
          (GExpr.add (.var "base") (GExpr.mul (.lit 4) (.var "n")))
          (GExpr.add (.var "base") (GExpr.mul (.lit 13) (.var "n")))
          env g.body) = some C ∧
      approxSpecTriple nparH de F (ctxOfEnv dim env) dim C := by
  have hp := (pre_of_sameClauses nparH_sameClauses de F (ctxOfEnv dim env)).mp hpre
  obtain ⟨C, hC, hspec⟩ := nparH_ppmSpecSat_canonical de F genv aenv dim env hp
  refine ⟨C, ?_, (approxSpecTriple_no_error_iff nparH de F (ctxOfEnv dim env) dim C
    nparH_no_error).mpr hspec⟩
  rw [nparH_body_in_primer]
  exact hC

/-- The source precondition admits an actual parameter environment. -/
theorem nparH_source_pre_nonvacuous (de : DefEnv) (F : Nat) :
    ∃ (dim : Nat) (env : VarEnv),
      FormalRV.QParamSpec.CorpusPrimer.nparHReq.pre de F (ctxOfEnv dim env) := by
  obtain ⟨dim, env, hp⟩ := nparH_ppmSpecSat_canonical_is_nonvacuous de F
  exact ⟨dim, env, (pre_of_sameClauses nparH_sameClauses de F (ctxOfEnv dim env)).mpr hp⟩

#print axioms nparH_sameClauses
#print axioms nparH_source_row_as_target
#print axioms nparH_approximate_canonical
#print axioms nparH_source_pre_nonvacuous

end FormalRV.Examples.Primer.NparHApproximateSpec
