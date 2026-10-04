import FormalRV.Examples.DJ.OracleCompilerCertificate
import FormalRV.QParamSpecPPM.Capsules.ResourceCommutation

/-! The parametric oracle loop is assembled from local conditional CX certificates.
The only hypotheses are scalar region bounds; no oracle-channel equation is assumed. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.OracleLoopCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation FormalRV.QParamSpecPPM.StructuralApproximation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.Examples.DJ.OracleCompilerCertificate

abbrev CX := CXCompilerCertificate.Valid

def placement (AB MB M : Nat) : Placement := ⟨.lit AB, .lit MB, .lit M, .lit 0⟩
def cursor (k : Nat) : Cursor := ⟨.lit (9*k), []⟩
def envAt (env : VarEnv) (k : Nat) : VarEnv := ("i", k) :: env
def nval (env : VarEnv) (ae : ArrEnv) : Nat := (GExpr.var "n").eval env ae

theorem eval_i (env : VarEnv) (ae : ArrEnv) (k : Nat) :
    (GExpr.var "i").eval (("i", k) :: env) ae = k := by simp [nexpr_eval]

theorem eval_n (env : VarEnv) (ae : ArrEnv) (k : Nat) :
    (GExpr.var "n").eval (("i", k) :: env) ae = nval env ae := by simp [nexpr_eval, nval]

theorem eval_lit (env : VarEnv) (ae : ArrEnv) (k : Nat) :
    (GExpr.lit k).eval env ae = k := rfl

structure Regions (dim n AB MB M : Nat) : Prop where
  data_before : n < AB
  anc_before : AB + 3*n ≤ MB
  rec_before : MB + 9*n ≤ M
  syndrome_lt : M < dim

def cellClean (env : VarEnv) (ae : ArrEnv) (AB MB M k : Nat) : List Nat :=
  CXCompilerCertificate.clean (placement AB MB M) (cursor k) (envAt env k) ae

def clean (env : VarEnv) (ae : ArrEnv) (AB MB M : Nat) : List Nat :=
  (List.range (nval env ae)).flatMap (cellClean env ae AB MB M)

noncomputable def F (env : VarEnv) (ae : ArrEnv) (dim AB MB M k : Nat) : BaseCom dim :=
  if guard.eval (envAt env k) ae then CXCompilerCertificate.command (placement AB MB M)
    (cursor k) (envAt env k) ae dim (branchSite cellSite) (.var "i") (.var "n") else Com.cskip

noncomputable def S (env : VarEnv) (ae : ArrEnv) (dim k : Nat) : BaseCom dim :=
  if guard.eval (envAt env k) ae then Com.embedU (BaseUCom.CNOT k (nval env ae)) else Com.cskip

noncomputable def J (env : VarEnv) (ae : ArrEnv) (dim AB MB M k : Nat) :
    DensityMat dim → DensityMat dim :=
  if guard.eval (envAt env k) ae then CXCompilerCertificate.junk (placement AB MB M)
    (cursor k) (envAt env k) ae dim (branchSite cellSite) else id

theorem cell_valid (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k : Nat) (hk : k < nval env ae) :
    CX (placement AB MB M) (cursor k) (envAt env k) ae dim
      (branchSite cellSite) (.var "i") (.var "n") := by
  apply CXCompilerCertificate.valid_of_regions
  all_goals simp only [placement, cursor, envAt, site_eval, eval_i, eval_n, eval_lit, Nat.zero_add]
  all_goals have hn := h.data_before; have ha := h.anc_before
  all_goals have hr := h.rec_before; have hm := h.syndrome_lt
  all_goals omega

theorem clean_mem (env : VarEnv) (ae : ArrEnv) (AB MB M k w : Nat) :
    w ∈ cellClean env ae AB MB M k ↔ w = M ∨ MB+9*k ≤ w ∧ w < MB+9*k+9 := by
  simp only [cellClean, CXCompilerCertificate.clean, CXCompilerCertificate.pool,
    CXCompilerCertificate.record_value, placement, cursor, nexpr_eval, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem private_mem (env : VarEnv) (ae : ArrEnv) (AB MB M k p w : Nat) :
    w ∈ CXCompilerCertificate.privateWires (placement AB MB M) (cursor k) (envAt env k) ae
      (branchSite cellSite) p ↔
      w = AB+3*k+p ∨ MB+9*k+3*p ≤ w ∧ w < MB+9*k+3*p+3 := by
  simp only [CXCompilerCertificate.privateWires, CXCompilerCertificate.ancilla,
    CXCompilerCertificate.record_value, placement, cursor, envAt, nexpr_eval,
    site_eval, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem clean_bounds (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k : Nat) (hk : k < nval env ae)
    (w : Nat) (hw : w ∈ cellClean env ae AB MB M k) : w < dim := by
  rw [clean_mem] at hw
  have hr := h.rec_before
  have hm := h.syndrome_lt
  omega

theorem clean_data (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k w : Nat)
    (hw : w ∈ cellClean env ae AB MB M k) : nval env ae < w := by
  rw [clean_mem] at hw
  have hd := h.data_before
  have ha := h.anc_before
  have hr := h.rec_before
  omega

theorem cross_private (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k j p : Nat)
    (hk : k < nval env ae) (hj : j < nval env ae) (hjk : j ≠ k) (hp : p < 3)
    (w : Nat) (hw : w ∈ cellClean env ae AB MB M j) :
    w ∉ CXCompilerCertificate.privateWires (placement AB MB M) (cursor k) (envAt env k) ae
      (branchSite cellSite) p := by
  rw [private_mem]
  rw [clean_mem] at hw
  have ha := h.anc_before
  have hr := h.rec_before
  omega

theorem private_data (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k p w : Nat)
    (hw : w ∈ CXCompilerCertificate.privateWires (placement AB MB M) (cursor k)
      (envAt env k) ae (branchSite cellSite) p) : nval env ae < w := by
  rw [private_mem] at hw
  have hd := h.data_before
  have ha := h.anc_before
  omega

theorem private_bounds (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k p w : Nat)
    (hk : k < nval env ae) (hp : p < 3)
    (hw : w ∈ CXCompilerCertificate.privateWires (placement AB MB M) (cursor k)
      (envAt env k) ae (branchSite cellSite) p) : w < dim := by
  rw [private_mem] at hw
  have ha := h.anc_before
  have hr := h.rec_before
  have hm := h.syndrome_lt
  omega

theorem commutes (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k j : Nat)
    (hk : k < nval env ae) (hj : j < nval env ae) :
    JunkCommutesWith (J env ae dim AB MB M k) (S env ae dim j) := by
  unfold J S
  split
  · split
    · have hi (p : Nat) (hp : p < 3) : JunkCommutesWith
          (CXCompilerCertificate.leafJunk (placement AB MB M) (cursor k) (envAt env k) ae dim
            (branchSite cellSite) p) (Com.embedU (BaseUCom.CNOT j (nval env ae))) := by
        apply ResourceCommutation.quarter_commutes
        · exact fun w hw => private_bounds env ae dim AB MB M h k p w hk hp hw
        · intro w hw
          have hd := private_data env ae dim AB MB M h k p w hw
          simp only [ComFresh, BaseUCom.CNOT, BaseUCom.is_fresh]
          exact ⟨by omega, by omega⟩
      exact junkCommutesWith_comp (junkCommutesWith_comp (hi 0 (by decide))
        (hi 1 (by decide))) (hi 2 (by decide))
    · intro ρ; rfl
  · exact junkCommutesWith_id _

theorem preserves (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k j : Nat)
    (hk : k < nval env ae) (hj : j < nval env ae) (hjk : j ≠ k)
    (ρ : DensityMat dim) (hρ : CleanOn dim (cellClean env ae AB MB M k) ρ)
    (hV : CleanOn dim (cellClean env ae AB MB M j) ρ) :
    CleanOn dim (cellClean env ae AB MB M j) (c_eval (F env ae dim AB MB M k) ρ) := by
  unfold F
  split
  · apply CXCompilerCertificate.command_preserves _ _ _ _ _ _ _ _
      (cell_valid env ae dim AB MB M h k hk) _
      (clean_bounds env ae dim AB MB M h j hj)
      (fun p hp => cross_private env ae dim AB MB M h k j p hk hj hjk hp)
    · intro w hw
      have hd := clean_data env ae dim AB MB M h j w hw
      simp only [placement, envAt, eval_i, eval_lit, Nat.zero_add]
      omega
    · intro w hw
      have hd := clean_data env ae dim AB MB M h j w hw
      simp only [placement, envAt, eval_n, eval_lit, Nat.zero_add]
      omega
    · exact hρ
    · exact hV
  · exact hV

theorem closed (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) :
    PendingCertificate.Certificate dim ae (.closed (.lit 0) (.emptyAt nextSite)) env 0
      source rawTarget (clean env ae AB MB M)
      ((List.range (nval env ae)).foldl (fun acc k => Com.useq acc (F env ae dim AB MB M k)) Com.cskip)
      ((List.range (nval env ae)).foldl (fun acc k => Com.useq acc (S env ae dim k)) Com.cskip)
      (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id) 0 := by
  have conditions : ExactLoopConditions (List.range (nval env ae)) (F env ae dim AB MB M)
      (S env ae dim) (J env ae dim AB MB M) (cellClean env ae AB MB M)
      (clean env ae AB MB M) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk j hj
      exact commutes env ae dim AB MB M h k j (List.mem_range.mp hk) (List.mem_range.mp hj)
    · intro k hk j hj hjk
      exact preserves env ae dim AB MB M h k j (List.mem_range.mp hk) (List.mem_range.mp hj) hjk
    · intro k hk w hw
      exact List.mem_flatMap.mpr ⟨k, hk, hw⟩
  have loop := PendingCertificate.Certificate.forRange_exact
    (pin := PendingRun.emptyAt (.lit 0)) "i" (.lit 0) (.var "n")
    (F env ae dim AB MB M) (S env ae dim) (J env ae dim AB MB M)
    (cellClean env ae AB MB M) (clean env ae AB MB M)
    (cell_derivation (.lit 0)) (by rfl) (by decide) (cell_graph cellSite)
    (by
      intro k hk
      have hc := cell_certificate (placement AB MB M) (cursor k) (envAt env k) ae dim cellSite
        (cell_valid env ae dim AB MB M h k (by simpa [nval, nexpr_eval] using hk))
      simpa only [cellClean, F, S, J, placement, envAt, nval, nexpr_eval, Nat.zero_add] using hc)
    (by simpa only [nval, nexpr_eval, Nat.sub_zero] using conditions)
  have hc := PendingCertificate.Certificate.close_empty
    (PendingCertificate.Certificate.enter_empty loop)
  have empty_flush (site : GExpr) : (PendingRun.emptyAt site).flush = .nop := rfl
  simpa only [nexpr_eval, Nat.sub_zero, empty_flush, QParamPPMAST.appS, source,
    rawTarget, nextSite, countRun, nval] using hc

theorem lowering (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) :
    LowersUpToJunkOn (clean env ae AB MB M)
      ((List.range (nval env ae)).foldl (fun acc k => Com.useq acc (F env ae dim AB MB M k)) Com.cskip)
      ((List.range (nval env ae)).foldl (fun acc k => Com.useq acc (S env ae dim k)) Com.cskip)
      (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id) :=
  approxLowersUpToJunkOn_zero_iff.mp (closed env ae dim AB MB M h).sound

#verify_clean FormalRV.Examples.DJ.OracleLoopCertificate.cell_valid
#verify_clean FormalRV.Examples.DJ.OracleLoopCertificate.commutes
#verify_clean FormalRV.Examples.DJ.OracleLoopCertificate.preserves
#verify_clean FormalRV.Examples.DJ.OracleLoopCertificate.closed
#verify_clean FormalRV.Examples.DJ.OracleLoopCertificate.lowering

end FormalRV.Examples.DJ.OracleLoopCertificate
