import FormalRV.QParamSpecPPM.HCompilerCertificate
import FormalRV.Examples.Primer.NparHPin

/-!
# A parametric nparH compilation certificate from local H rules

The source and target retain their loop. Each body certificate is assembled from the
three quarter rotations; the loop uses the existing clean-resource fold theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FormalRV.Examples.Primer.NparHCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.StructuralApproximation
open FormalRV.QParamPPM.HLoopEncapsulation
open FormalRV.Examples.Primer.NparHPin
open FormalRV.QParamSpecPPM

def countRun : PendingRun :=
  (PendingRun.emptyAt (.lit 0)).push (.H qSrc) (hRotsSym qSrc)

def cellSite : GExpr :=
  .add (PendingRun.emptyAt (.lit 0)).flushAt.2
    (.mul (.var "i") (.lit (countRun.flushAt.2.eval [] [])))

def nextSite : GExpr :=
  .add (PendingRun.emptyAt (.lit 0)).flushAt.2
    (.mul (.sub (.var "n") (.lit 0)) (.lit (countRun.flushAt.2.eval [] [])))

def target : QParamPPMAST :=
  .forRange "i" (.lit 0) (.var "n") (HCompilation.axisBlock cellSite qSrc)

theorem count_value : countRun.flushAt.2.eval [] [] = 3 := by
  simp only [countRun, PendingRun.push, PendingRun.emptyAt, Circ.runDistinct,
    List.nil_append, PendingRun.flushAt, HCompilerCertificate.merge_h]
  rfl

theorem site_eq : cellSite =
    .add (.add (.lit 0) (.lit 0)) (.mul (.var "i") (.lit 3)) := by
  unfold cellSite
  rw [count_value]
  rfl

theorem cell_graph : PendingCertificate.Graph
    (.closed cellSite ⟨hRotsSym qSrc, [], cellSite⟩)
    (.H qSrc) (HCompilation.axisBlock cellSite qSrc) := by
  refine ⟨.nop, ?_, ?_⟩
  · simpa only [PendingRun.push, PendingRun.emptyAt, Circ.runDistinct, List.nil_append] using
      PendingDerivation.h (.emptyAt cellSite) qSrc
  · simp only [PendingRun.flush, PendingRun.flushAt, HCompilerCertificate.merge_h,
      HCompilation.axisBlock, QParamPPMAST.appS]

def placement (AB MB M : Nat) : Placement := ⟨.lit AB, .lit MB, .lit M, .lit 0⟩

def cursor (k : Nat) : Cursor := ⟨.lit (9 * k), []⟩

theorem cell_wires (env : VarEnv) (aenv : ArrEnv) (AB MB M k : Nat) :
    HCompilation.wires (placement AB MB M) (cursor k) (("i", k) :: env) aenv
      cellSite qSrc =
    hCellWires (fun i ↦ (GExpr.var "base").eval env aenv + i) M
      (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j) k := by
  simp only [HCompilation.wires, HCompilation.ancilla, HCompilation.record,
    placement, cursor, site_eq, qSrc, eval_add, eval_mul, lit_eval,
    eval_var_base, eval_var_i, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.mul_comm,
    hCellWires, hCellPriv]

theorem cell_certificate (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (AB MB M : Nat)
    (H : LoopWires dim ((GExpr.var "n").eval env aenv)
      (fun i ↦ (GExpr.var "base").eval env aenv + i) M
      (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j))
    (k : Nat) (hk : k < (GExpr.var "n").eval env aenv) :
    PendingCertificate.Certificate dim aenv
      (.closed cellSite ⟨hRotsSym qSrc, [], cellSite⟩) (("i", k) :: env) 0
      (.H qSrc) (HCompilation.axisBlock cellSite qSrc)
      (hCellClean M (fun i j ↦ MB + 9 * i + j) k)
      (hCellF dim (fun i ↦ (GExpr.var "base").eval env aenv + i) M
        (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j) k)
      (Com.embedU (BaseUCom.H ((GExpr.var "base").eval env aenv + k)))
      (hCellJ dim (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j) k) 0 := by
  have h := HCompilerCertificate.closed (placement AB MB M) (cursor k)
    (("i", k) :: env) aenv dim cellSite qSrc
    (by rw [cell_wires]; exact H.lt k hk) (by rw [cell_wires]; exact H.nd k hk)
  simpa only [HCompilation.command, HCompilation.junk, HCompilation.clean,
    HCompilation.ancilla, HCompilation.record, placement, cursor, site_eq, qSrc,
    eval_add, eval_mul, lit_eval, eval_var_base, eval_var_i, Nat.zero_add, Nat.add_zero,
    Nat.add_assoc, Nat.mul_comm, hCellF, hCellJ, hCellClean, hCellRec] using h

theorem closed (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (AB MB M : Nat)
    (H : LoopWires dim ((GExpr.var "n").eval env aenv)
      (fun i ↦ (GExpr.var "base").eval env aenv + i) M
      (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j)) :
    PendingCertificate.Certificate dim aenv (.closed (.lit 0) (.emptyAt nextSite)) env 0
      (FormalRV.QParam.Ex1.hLayer "base" "n" "i") target
      (hLoopClean M (fun i j ↦ MB + 9 * i + j) ((GExpr.var "n").eval env aenv))
      ((List.range ((GExpr.var "n").eval env aenv)).foldl
        (fun acc k ↦ Com.useq acc (hCellF dim
          (fun i ↦ (GExpr.var "base").eval env aenv + i) M
          (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j) k)) Com.cskip)
      ((List.range ((GExpr.var "n").eval env aenv)).foldl
        (fun acc k ↦ Com.useq acc
          (Com.embedU (BaseUCom.H ((GExpr.var "base").eval env aenv + k)))) Com.cskip)
      (junkFoldL (hCellJ dim (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j))
        (List.range ((GExpr.var "n").eval env aenv)) id) 0 := by
  have conditions : ExactLoopConditions (List.range ((GExpr.var "n").eval env aenv))
      (hCellF dim (fun i ↦ (GExpr.var "base").eval env aenv + i) M
        (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j))
      (fun k ↦ Com.embedU (BaseUCom.H ((GExpr.var "base").eval env aenv + k)))
      (hCellJ dim (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j))
      (hCellClean M (fun i j ↦ MB + 9 * i + j))
      (hLoopClean M (fun i j ↦ MB + 9 * i + j) ((GExpr.var "n").eval env aenv)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk j hj
      exact hCellJ_commutes H (List.mem_range.mp hk) (List.mem_range.mp hj)
    · intro k hk j hj hjk ρ hρk hρj
      exact hCellF_preserves H (List.mem_range.mp hk) (List.mem_range.mp hj) hjk ρ hρk hρj
    · intro j hj w hw
      rcases List.mem_cons.mp hw with h | h
      · rw [h]; simp [hLoopClean]
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, hj, h⟩)
  have loop := PendingCertificate.Certificate.forRange_exact
    (pin := PendingRun.emptyAt (.lit 0)) "i" (.lit 0) (.var "n")
    (hCellF dim (fun i ↦ (GExpr.var "base").eval env aenv + i) M
      (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j))
    (fun k ↦ Com.embedU (BaseUCom.H ((GExpr.var "base").eval env aenv + k)))
    (hCellJ dim (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j))
    (hCellClean M (fun i j ↦ MB + 9 * i + j))
    (hLoopClean M (fun i j ↦ MB + 9 * i + j) ((GExpr.var "n").eval env aenv))
    (PendingDerivation.h (.emptyAt (.lit 0)) qSrc) (by rfl) (by decide) cell_graph
    (by
      intro k hk
      simpa only [lit_eval, Nat.zero_add] using
        cell_certificate dim env aenv AB MB M H k
          (by simpa only [List.mem_range, lit_eval, Nat.sub_zero] using hk))
    (by simpa only [lit_eval, Nat.sub_zero] using conditions)
  have h := PendingCertificate.Certificate.close_empty
    (PendingCertificate.Certificate.enter_empty loop)
  have empty_flush (site : GExpr) : (PendingRun.emptyAt site).flush = .nop := rfl
  simpa only [lit_eval, Nat.sub_zero, empty_flush, QParamPPMAST.appS,
    FormalRV.QParam.Ex1.hLayer, qSrc, target, nextSite, countRun] using h

theorem source_compilation (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (AB MB M : Nat)
    (H : LoopWires dim ((GExpr.var "n").eval env aenv)
      (fun i ↦ (GExpr.var "base").eval env aenv + i) M
      (fun i j ↦ AB + 3 * i + j) (fun i j ↦ MB + 9 * i + j)) :
    Circ.toQParamPPMAST (FormalRV.QParam.Ex1.hLayer "base" "n" "i") = some target := by
  obtain ⟨tp, hp, he⟩ := (closed dim env aenv AB MB M H).graph
  exact (toQParamPPMAST_iff_derivation _ _).mpr ⟨tp, _, hp, he⟩

theorem locally_derived_lowering (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (ab mb ma : GExpr)
    (hab : ∀ k, ab.eval (("i", k) :: env) aenv = ab.eval env aenv)
    (hmb : ∀ k, mb.eval (("i", k) :: env) aenv = mb.eval env aenv)
    (hma : ∀ k, ma.eval (("i", k) :: env) aenv = ma.eval env aenv)
    (H : LoopWires dim ((GExpr.var "n").eval env aenv)
          (fun i => (GExpr.var "base").eval env aenv + i) (ma.eval env aenv)
          (fun i j => ab.eval env aenv + 3 * i + j) (fun i m => mb.eval env aenv + 9 * i + m)) :
    LowersUpToJunkOn
      (hLoopClean (ma.eval env aenv) (fun i m => mb.eval env aenv + 9 * i + m)
        ((GExpr.var "n").eval env aenv))
      ((List.range ((GExpr.var "n").eval env aenv)).foldl
          (fun acc k => Com.useq acc
            (flatCell dim (qE env aenv k) (maE ma env aenv k)
              (aE ab env aenv 0 k) (aE ab env aenv 1 k) (aE ab env aenv 2 k)
              (mE mb env aenv 0 k) (mE mb env aenv 1 k) (mE mb env aenv 2 k)
              (mE mb env aenv 3 k) (mE mb env aenv 4 k) (mE mb env aenv 5 k)
              (mE mb env aenv 6 k) (mE mb env aenv 7 k) (mE mb env aenv 8 k)))
          Com.cskip)
      ((List.range ((GExpr.var "n").eval env aenv)).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.H ((GExpr.var "base").eval env aenv + k))))
          Com.cskip)
      (junkFoldL (hCellJ dim (fun i j => ab.eval env aenv + 3 * i + j)
                    (fun i m => mb.eval env aenv + 9 * i + m))
        (List.range ((GExpr.var "n").eval env aenv)) id) := by
  have hc := closed dim env aenv (ab.eval env aenv) (mb.eval env aenv) (ma.eval env aenv) H
  have he := approxLowersUpToJunkOn_zero_iff.mp hc.sound
  have eqfold := FoldInduction.c_equiv_foldl
    (fun k ↦ flatCell dim (qE env aenv k) (maE ma env aenv k)
      (aE ab env aenv 0 k) (aE ab env aenv 1 k) (aE ab env aenv 2 k)
      (mE mb env aenv 0 k) (mE mb env aenv 1 k) (mE mb env aenv 2 k)
      (mE mb env aenv 3 k) (mE mb env aenv 4 k) (mE mb env aenv 5 k)
      (mE mb env aenv 6 k) (mE mb env aenv 7 k) (mE mb env aenv 8 k))
    (hCellF dim (fun i ↦ (GExpr.var "base").eval env aenv + i) (ma.eval env aenv)
      (fun i j ↦ ab.eval env aenv + 3 * i + j)
      (fun i j ↦ mb.eval env aenv + 9 * i + j))
    (fun k ↦ funext (fun ρ ↦ flatCell_c_eval_eq_hCellF dim env aenv ab mb ma hab hmb hma k ρ))
    (List.range ((GExpr.var "n").eval env aenv)) Com.cskip Com.cskip rfl
  intro ρ hρ
  rw [congrFun eqfold ρ]
  exact he ρ hρ
end FormalRV.Examples.Primer.NparHCompilerCertificate

#verify_clean FormalRV.Examples.Primer.NparHCompilerCertificate.count_value
#verify_clean FormalRV.Examples.Primer.NparHCompilerCertificate.cell_graph
#verify_clean FormalRV.Examples.Primer.NparHCompilerCertificate.cell_certificate

#verify_clean FormalRV.Examples.Primer.NparHCompilerCertificate.closed
#verify_clean FormalRV.Examples.Primer.NparHCompilerCertificate.source_compilation
#verify_clean FormalRV.Examples.Primer.NparHCompilerCertificate.locally_derived_lowering
