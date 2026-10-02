import FormalRV.QParamSpecPPM.CertifiedFrontend
import FormalRV.QParamSpecPPM.KernelSyntax

/-! The existing controlled-rotation truncation rule at an arbitrary allocation entry.
The three no-op nodes preserve the actual resolved spelling emitted for an open rotation. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedControlledDrop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedProductionCore

def target : QParamPPMAST := .app .nop (.app .nop .nop)

def shape : AllocatedAssociation.Shape .nop target :=
  (AllocatedAssociation.relate .nop target).get (by qppm_kernel_rfl)

noncomputable def certificate (ctx : ProductionDraft.Context) (sf tf : Nat)
    (s : Scope) (a : Cursor) (off q t k : GExpr) :
    CertifiedPacket.Certificate ctx (sf + 2) (tf + 3) s a off (.ctrl q (.Rz t k)) target where
  packet := CitedPacketDraft.ofDraft (CitedCallDraft.ofLocal s
    (ProductionDraft.targetAssociation
      (ProductionDraft.controlledRz ctx sf a off s.next q t k) target s.next shape)
    (by rfl) (by rfl))
  out := target
  circ := .seq .skip (.seq .skip .skip)
  width := .add (.lit 0) (.add (.lit 0) (.lit 0))
  scope_eq := rfl
  allocated := rfl
  width_eq := rfl

theorem bounds (ctx : ProductionDraft.Context) (sf tf : Nat)
    (s : Scope) (a : Cursor) (off q t k : GExpr) (env : VarEnv) :
    (certificate ctx sf tf s a off q t k).packet.bounds env =
      ⟨RzTruncationPacket.error (k.eval env ctx.ae), 1, 1, 1⟩ := rfl

theorem conditions (ctx : ProductionDraft.Context) (sf tf : Nat)
    (s : Scope) (a : Cursor) (off q t k : GExpr) (env : VarEnv) :
    (certificate ctx sf tf s a off q t k).packet.conditions env ↔
      off.eval env ctx.ae + q.eval env ctx.ae < ctx.D ∧
      off.eval env ctx.ae + t.eval env ctx.ae < ctx.D ∧
      q.eval env ctx.ae ≠ t.eval env ctx.ae ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae + a.base.eval env ctx.ae ∧
      ctx.mb.eval env ctx.ae + a.base.eval env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim := Iff.rfl

#verify_clean shape
#verify_clean certificate
#verify_clean bounds
#verify_clean conditions
end FormalRV.QParamSpecPPM.CertifiedControlledDrop
