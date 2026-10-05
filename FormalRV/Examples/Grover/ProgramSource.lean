import FormalRV.Examples.Grover.ActualSource
import FormalRV.Examples.Grover.MCZModel

/-! A concrete command for the actual current Grover source. This is pinned to
source elaboration, preserving the original iteration and readout structure. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FormalRV.Examples.Grover.ProgramSource
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq)
open FormalRV.Examples.Grover.Spec (groverEnv)

noncomputable def iterate (dim n s anc : Nat) : BaseCom dim :=
  Com.useq (Com.useq (maskCom dim s n)
    (Com.useq (MCZModel.source dim n anc) (maskCom dim s n)))
    (gdCom dim n (MCZModel.source dim n anc))
noncomputable def command (dim n k s anc rec : Nat) : BaseCom dim :=
  Com.useq (FormalRV.QParam.Ex1.hBandCom dim 0 n)
    (Com.useq ((List.range k).foldl (fun C _ => Com.useq C (iterate dim n s anc)) Com.cskip)
      (Spec.Read.recLoop dim (rec+n) n))

theorem iteration_lowering (dim n k s anc rec i : Nat) (hn : 2≤n) :
    (elabAt grGadgets [] 29 (("r",0+i)::groverEnv n k s anc rec)
      (Circ.call "groverIterate" [.var "n",.var "s",.var "anc"] MapExpr.idM)).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = some (iterate dim n s anc) := by
  rcases Nat.lt_or_ge n 3 with hsmall|hlarge
  · have hn2 : n=2 := by omega
    subst n
    simpa only [iterate,MCZModel.source,Nat.reduceSub,ne_eq,not_true_eq_false,if_false] using
      ActualIteration.lower_two dim s anc 15 (("r",0+i)::groverEnv 2 k s anc rec)
        (groverEnv 2 k s anc rec)
  · obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
    have hg : m+3-2≠0 := by omega
    simpa only [iterate,MCZModel.source,if_pos hg,show m+3-3=m by omega] using
      ActualIteration.lower_large dim m s anc 15 (("r",0+i)::groverEnv (m+3) k s anc rec)
        (groverEnv (m+3) k s anc rec)

theorem lowering (dim n k s anc rec : Nat) (hn : 2≤n) :
    (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = some (command dim n k s anc rec) := by
  have hlo : (elabAt grGadgets [] 30 (groverEnv n k s anc rec)
      (Circ.forRange "r" (.lit 0) (.var "k")
        (Circ.call "groverIterate" [.var "n",.var "s",.var "anc"] MapExpr.idM))).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 =
      some ((List.range k).foldl (fun C _ => Com.useq C (iterate dim n s anc)) Com.cskip) := by
    rw [FormalRV.QParam.elab_forRange]
    change (FormalRV.QParam.unrollAsc (fun i => elabAt grGadgets [] 29
      (("r",0+i)::groverEnv n k s anc rec)
      (Circ.call "groverIterate" [.var "n",.var "s",.var "anc"] MapExpr.idM)) (k-0)).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = _
    rw [Nat.sub_zero]
    exact FormalRV.QParamSpec.lower_unrollAsc_eq (iteration_lowering dim n k s anc rec · hn) k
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
  rw [grProgC_eq,grProgTerm,FormalRV.QParam.elab_seq,FormalRV.QParam.elab_seq]
  exact toBaseCom_seq [] _ 0 _ _ _ _ hh (toBaseCom_seq [] _ 0 _ _ _ _ hlo hr)

#verify_clean iteration_lowering
#verify_clean lowering
end FormalRV.Examples.Grover.ProgramSource
