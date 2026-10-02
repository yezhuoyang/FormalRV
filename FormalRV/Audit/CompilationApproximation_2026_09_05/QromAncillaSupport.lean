import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthScoping

/-! Ancilla preparation reservations in the actual saved target. The local write lists
are checked exactly, including preparations inside measured conditionals. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAncillaSupport

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ClosedScopeSpine ClosedQromData QromTargetSpine QromTargetParameters QromTargetOutput
open QromAllDepthScoping SSAReservation

theorem dense (base : GExpr) (n : Nat) (env : VarEnv) (ae : ArrEnv) :
    Within (base.eval env ae) n ((List.range n).map (fun k ↦ (advance base k).eval env ae)) := by
  simp only [advance_eval]
  have h := within_iterations (base.eval env ae) 1 n (List.range n) List.nodup_range
    (fun k hk ↦ List.mem_range.mp hk) (fun k ↦ [base.eval env ae+k])
    (by intro k hk; simp [Within])
  simpa only [Nat.mul_one, ← List.map_eq_flatMap] using h

theorem front_written (σ : List (String × GExpr)) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .anc env ae (prefixResult σ base).1 =
      (List.range 21).map (fun k ↦ (advance base k).eval env ae) := by qppm_kernel_rfl

theorem middle_written (σ : List (String × GExpr)) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .anc env ae (middleResult σ base).1 =
      (List.range 3).map (fun k ↦ (advance base k).eval env ae) := by qppm_kernel_rfl

theorem suffix_written (σ : List (String × GExpr)) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .anc env ae (suffixResult σ base).1 =
      (List.range 15).map (fun k ↦ (advance base k).eval env ae) := by qppm_kernel_rfl

theorem leaf_written (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    writes .anc env ae (leafResult p base).1 =
      (List.range 3).map (fun k ↦ (advance base k).eval env ae) := by qppm_kernel_rfl

theorem loop_within (p : Parameters) (base : GExpr) (hb : closedE base = true)
    (env : VarEnv) (ae : ArrEnv) :
    Within (base.eval env ae) (3*p.width.1.eval [] [])
      (writes .anc env ae (leafOutput p base)) := by
  simp only [leafOutput, writes, nexpr_eval, Nat.sub_zero, Nat.zero_add,
    closedE_eval _ p.width.2 env ae]
  have h := within_iterations (base.eval env ae) 3 (p.width.1.eval [] [])
    (List.range (p.width.1.eval [] [])) List.nodup_range (fun k hk ↦ List.mem_range.mp hk)
    (fun k ↦ writes .anc (("j",k)::env) ae (leafResult p (leafInside base)).1) ?_
  · simpa only [Nat.mul_comm] using h
  · intro k hk
    dsimp only
    have he : (leafInside base).eval (("j",k)::env) ae = base.eval env ae+k*3 := by
      simp [leafInside, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval, loopOrdinal,
        nexpr_eval, closedE_eval base hb]
    rw [leaf_written, ← he]
    exact dense (leafInside base) 3 (("j",k)::env) ae

theorem node_within (d W : Nat) (p : Parameters) (base n1 n2 : GExpr)
    (ctx : QromTargetOutput.Context p.sigma base n1) (out1 out2 : QParamPPMAST)
    (env : VarEnv) (ae : ArrEnv)
    (h1 : n1.eval env ae = base.eval env ae+21+sites d W)
    (h2 : n2.eval env ae = n1.eval env ae+3+sites d W)
    (c1 : Within ((advance base 21).eval env ae) (sites d W) (writes .anc env ae out1))
    (c2 : Within ((advance n1 3).eval env ae) (sites d W) (writes .anc env ae out2)) :
    Within (base.eval env ae) (sites (d+1) W) (writes .anc env ae (ctx.fill out1 out2 n2)) := by
  simp only [advance_eval] at c1 c2
  have cf : Within (base.eval env ae) 21 (writes .anc env ae (prefixResult p.sigma base).1) :=
    by rw [front_written]; exact dense base 21 env ae
  have cm : Within (base.eval env ae+(21+sites d W)) 3
      (writes .anc env ae (middleResult p.sigma n1).1) := by
    rw [middle_written, ← Nat.add_assoc, ← h1]
    exact dense n1 3 env ae
  have cs : Within (base.eval env ae+(21+sites d W+3+sites d W)) 15
      (writes .anc env ae (suffixResult p.sigma n2).1) := by
    rw [suffix_written]
    have he : base.eval env ae+(21+sites d W+3+sites d W) = n2.eval env ae := by omega
    rw [he]
    exact dense n2 15 env ae
  have c2' : Within (base.eval env ae+(21+sites d W+3)) (sites d W)
      (writes .anc env ae out2) := by simpa only [h1, Nat.add_assoc] using c2
  have all := within_append (within_append (within_append (within_append cf c1) cm) c2') cs
  rw [fill_writes, sites_succ]
  simpa only [List.append_assoc] using all

#verify_clean dense
#verify_clean front_written
#verify_clean middle_written
#verify_clean suffix_written
#verify_clean leaf_written
#verify_clean loop_within
#verify_clean node_within

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAncillaSupport
