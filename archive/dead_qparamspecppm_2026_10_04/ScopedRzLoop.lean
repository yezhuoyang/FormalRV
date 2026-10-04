import FormalRV.QParamSpecPPM.RzLadderPacket
import FormalRV.QParam.EmbedIsAMap

/-! Produce a parametric Rz loop packet at an arbitrary caller environment and cursor.
The existing local truncation rule supplies the nonzero error. No target quantum theorem
or child packet is a client input. Constant-in-the-loop operands are checked by free names;
the loop count and all caller parameters remain symbolic. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedRzLoop

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.ApproximateRegionComposition
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RzLadderPacket (compiledCommand sourceCommand junk_id amp_one)

def source (v : String) (n q k : GExpr) : Circ := .forRange v (.lit 0) n (.Rz q k)
def target (v : String) (n : GExpr) : QParamPPMAST := .forRange v (.lit 0) n .nop
def inside (st : Cursor) (v : String) (n : GExpr) : Cursor :=
  ⟨.add st.base (.mul (.sub (.var v) (.lit 0)) (recordPitch v n (mWidth .nop))), st.cmap⟩
def finish (st : Cursor) (v : String) (n : GExpr) : Cursor :=
  ⟨.add st.base (.mul (.sub n (.lit 0)) (recordPitch v n (mWidth .nop))), st.cmap⟩

theorem packet (gs : GadgetEnv) (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (dim off D M cursor : Nat) (v : String) (n q k : GExpr)
    (hqfree : v ∉ q.freeVars []) (hkfree : v ∉ k.freeVars [])
    (hoff : ∀ i < n.eval env ae, cfg.dataOff.eval ((v, i) :: env) ae = off)
    (hq : off + q.eval env ae < D) (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    Packet gs 2 cfg st (finish st v n) ae dim env off D M cursor cursor
      (source v n q k) (target v n) (compiledCommand dim (n.eval env ae))
      (sourceCommand dim (off + q.eval env ae) (n.eval env ae) (k.eval env ae)) id
      ((n.eval env ae : ℝ) * RzTruncationPacket.error (k.eval env ae)) 1 1 1 := by
  have h := Packet.forRange (gs := gs) (sf := 1) (cfg := cfg) (s0 := st) (ae := ae)
    (dim := dim) (env := env) (off := off) (D := D) (M := M)
    (body := .Rz q k) (target := .nop) v (.lit 0) n (inside st v n) .skip cursor 0
    (fun _ ↦ Com.cskip)
    (fun _ ↦ RzTruncationPacket.sourceCommand dim (off + q.eval env ae) (k.eval env ae))
    (fun _ ↦ id) (fun _ ↦ RzTruncationPacket.error (k.eval env ae))
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) rfl rfl hD
    (by simpa using hcursor) hM (by
      intro i hi
      have hn : i < n.eval env ae := by simpa only [nexpr_eval, Nat.sub_zero] using hi
      have hqi := EmbedMap.eval_cons_notFree q v i env ae hqfree
      have hki := EmbedMap.eval_cons_notFree k v i env ae hkfree
      have hp := RzTruncationPacket.packet gs 0 cfg (inside st v n) ae dim ((v, i) :: env)
        D M cursor q k (by rw [hoff i hn, hqi]; exact hq) hD hcursor hM
      simpa only [inside, nexpr_eval, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
        hoff i hn, hqi, hki] using hp)
  simpa [source, target, finish, nexpr_eval, Nat.sub_zero, zero_mul, Nat.add_zero,
    junk_id, amp_one, errorFoldL_one, List.length_range, sourceCommand, compiledCommand] using h

theorem scoping (pgs : PPMGadgetEnv) (v : String) (n : GExpr) :
    ScopedCalls.inlineAt pgs 2 (.lit 0) [] (target v n) =
      some (target v n, .lit 0, []) := by
  rfl

#verify_clean packet
#verify_clean scoping

end FormalRV.QParamSpecPPM.ScopedRzLoop
