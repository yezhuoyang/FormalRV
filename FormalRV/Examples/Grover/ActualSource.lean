import FormalRV.Examples.Grover.ActualParsedOutcomes

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Examples.Grover.ActualSource
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Examples.Grover.Spec (groverEnv)

/-- Every parameter point with n≥2 has an actual current20 source denotation. -/
theorem lowering_exists (dim n k s anc rec : Nat) (hn : 2≤n) :
    ∃ C : BaseCom dim,
      (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom [] dim
        (groverEnv n k s anc rec) 0 = some C := by
  have hi : ∃ S : BaseCom dim, ∀ i : Nat,
      (elabAt grGadgets [] 29 (("r",0+i)::groverEnv n k s anc rec)
        (Circ.call "groverIterate" [.var "n",.var "s",.var "anc"] MapExpr.idM)).toBaseCom [] dim
        (groverEnv n k s anc rec) 0 = some S := by
    rcases Nat.lt_or_ge n 3 with hsmall | hlarge
    · have hn2 : n=2 := by omega
      subst n
      refine ⟨Com.useq (Com.useq (maskCom dim s 2)
        (Com.useq (czCom dim 0 1) (maskCom dim s 2))) (gdCom dim 2 (czCom dim 0 1)),fun i => ?_⟩
      exact ActualIteration.lower_two dim s anc 15 _ _
    · obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
      refine ⟨Com.useq (Com.useq (maskCom dim s (m+3))
        (Com.useq (mczFullCom dim m anc) (maskCom dim s (m+3))))
        (gdCom dim (m+3) (mczCom dim m anc)),fun i => ?_⟩
      exact ActualIteration.lower_large dim m s anc 15 _ _
  obtain ⟨S,hS⟩ := hi
  have hlo : (elabAt grGadgets [] 30 (groverEnv n k s anc rec)
      (Circ.forRange "r" (.lit 0) (.var "k")
        (Circ.call "groverIterate" [.var "n",.var "s",.var "anc"] MapExpr.idM))).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 =
      some ((List.range k).foldl (fun acc _ => Com.useq acc S) Com.cskip) := by
    rw [FormalRV.QParam.elab_forRange]
    change (FormalRV.QParam.unrollAsc (fun i => elabAt grGadgets [] 29
      (("r",0+i)::groverEnv n k s anc rec)
      (Circ.call "groverIterate" [.var "n",.var "s",.var "anc"] MapExpr.idM)) (k-0)).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = _
    rw [Nat.sub_zero]
    exact FormalRV.QParamSpec.lower_unrollAsc_eq hS k
  have hh : (elabAt grGadgets [] 31 (groverEnv n k s anc rec)
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = some (FormalRV.QParam.Ex1.hBandCom dim 0 n) := by
    rw [ActualProgram.initial_band 29]
    exact Init.hBand_is_hBandCom [] (groverEnv n k s anc rec) 29 0 (.var "n")
  have hr : (elabAt grGadgets [] 30 (groverEnv n k s anc rec)
      (Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = some (Spec.Read.recLoop dim (rec+n) n) := by
    rw [ActualProgram.record_band 25]
    exact Spec.Read.grover_recordBand_is_recLoop dim n k s anc rec 25
  refine ⟨Com.useq (FormalRV.QParam.Ex1.hBandCom dim 0 n)
    (Com.useq ((List.range k).foldl (fun acc _ => Com.useq acc S) Com.cskip)
      (Spec.Read.recLoop dim (rec+n) n)),?_⟩
  rw [grProgC_eq,grProgTerm,FormalRV.QParam.elab_seq,FormalRV.QParam.elab_seq]
  exact toBaseCom_seq [] _ 0 _ _ _ _ hh (toBaseCom_seq [] _ 0 _ _ _ _ hlo hr)

theorem context_eq_blockCtx (fuel dim n k s anc rec : Nat) :
    ActualParsedOutcomes.context dim n k s anc rec =
      blockCtx grProgramReq grDefs fuel dim (groverEnv n k s anc rec) := by
  simp only [ActualParsedOutcomes.context,ctxOf,blockCtx,ActualParsedOutcomes.width_pin,
    natEnv,groverEnv,evalF_add_any,evalF_var_any]

theorem classical (fuel dim n k s anc rec : Nat) (C : BaseCom dim) :
    specCregOf grProgramReq grDefs fuel
      (blockCtx grProgramReq grDefs fuel dim (groverEnv n k s anc rec)) dim C := by
  change ∀ p ∈ ([] : List (Band × SExpr)), _
  simp

/-- Nonvacuous source specification: an actual command exists and all state/record/outcome
columns hold, with no algorithmic or source-channel correctness premise. -/
theorem semantic_source (fuel dim n k s anc rec : Nat)
    (hf : 2*k+4≤fuel) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec)
    (hd : rec+n+n≤dim) (hs : s<2^n) :
    ∃ C : BaseCom dim,
      (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom [] dim
        (groverEnv n k s anc rec) 0 = some C ∧
      specTriple grProgramReq grDefs fuel
        (blockCtx grProgramReq grDefs fuel dim (groverEnv n k s anc rec)) dim C ∧
      specCregOf grProgramReq grDefs fuel
        (blockCtx grProgramReq grDefs fuel dim (groverEnv n k s anc rec)) dim C ∧
      specOutcomesOf grProgramReq grDefs fuel
        (blockCtx grProgramReq grDefs fuel dim (groverEnv n k s anc rec)) dim C := by
  obtain ⟨C,hC⟩ := lowering_exists dim n k s anc rec hn
  have h := ActualParsedOutcomes.source_specs fuel dim n k s anc rec hf hn ha har hd hs C hC
  rw [context_eq_blockCtx fuel] at h
  exact ⟨C,hC,h.1,classical fuel dim n k s anc rec C,h.2⟩

#verify_clean lowering_exists
#verify_clean context_eq_blockCtx
#verify_clean semantic_source

end FormalRV.Examples.Grover.ActualSource
