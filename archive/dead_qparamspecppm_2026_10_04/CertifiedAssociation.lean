import FormalRV.QParamSpecPPM.CitedShapeScope
import FormalRV.QParamSpecPPM.AssociatedAllocationSummary
import FormalRV.QParamSpecPPM.AllocatedAssociationWidth
import FormalRV.QParamSpecPPM.ApproximateTargetCongruence

/-! Reuse a complete compiler certificate after shallow printed association. Admission,
resource exits, approximation error and all amplification bounds are kept verbatim. -/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ToCirc CitedCallSemantics ContextualAllocation

def CitedPacketDraft.associate {ctx sf tf s0 r0 off src a b}
    (d : CitedPacketDraft.Draft ctx sf tf s0 r0 off src a)
    (s : AllocatedAssociation.Shape a b) :
    CitedPacketDraft.Draft ctx sf (tf + s.cost) s0 r0 off src b where
  after := d.after
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := d.produced env h
    obtain ⟨Q, hQ, he⟩ := s.runs hp.target
    exact ⟨Q, S, J, hp.source, hQ,
      hp.region.target_congr (fun ρ _ ↦ (he ρ).symm)⟩

noncomputable def CertifiedPacket.associate {ctx sf tf s0 r0 off src a b}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src a)
    (s : AllocatedAssociation.Shape a b) :
    CertifiedPacket.Certificate ctx sf (tf + s.cost) s0 r0 off src b := by
  let hs := s.scopes (s0 := s0) (s1 := c.packet.after) c.scope_eq
  let out := Classical.choose hs
  have hout := Classical.choose_spec hs
  let shape := Classical.choice hout.2
  let ha := shape.allocates (cfg := ctx.cfgAt off) (before := r0)
    (after := c.packet.records) c.allocated
  exact {
    packet := CitedPacketDraft.associate c.packet s
    out := out
    circ := Classical.choose ha
    width := mWidth out
    scope_eq := hout.1
    allocated := Classical.choose_spec ha
    width_eq := rfl }

theorem CertifiedPacket.associate_conditions {ctx sf tf s0 r0 off src a b}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src a)
    (s : AllocatedAssociation.Shape a b) :
    (CertifiedPacket.associate c s).packet.conditions = c.packet.conditions := rfl

theorem CertifiedPacket.associate_bounds {ctx sf tf s0 r0 off src a b}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src a)
    (s : AllocatedAssociation.Shape a b) :
    (CertifiedPacket.associate c s).packet.bounds = c.packet.bounds := rfl

theorem CertifiedPacket.associate_exits {ctx sf tf s0 r0 off src a b}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src a)
    (s : AllocatedAssociation.Shape a b) :
    (CertifiedPacket.associate c s).packet.after = c.packet.after ∧
      (CertifiedPacket.associate c s).packet.records = c.packet.records := ⟨rfl, rfl⟩

theorem CertifiedPacket.associate_width_eval {ctx sf tf s0 r0 off src a b}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src a)
    (s : AllocatedAssociation.Shape a b) (env : VarEnv) (ae : ArrEnv) :
    (CertifiedPacket.associate c s).width.eval env ae = c.width.eval env ae := by
  unfold associate
  dsimp
  rw [← c.width_eq]
  exact (Classical.choice (Classical.choose_spec
    (s.scopes (s0 := s0) (s1 := c.packet.after) c.scope_eq)).2).width_eval env ae |>.symm

theorem CertifiedPacket.associate_width_freeVars {ctx sf tf s0 r0 off src a b}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src a)
    (s : AllocatedAssociation.Shape a b) (bound : List String) :
    (CertifiedPacket.associate c s).width.freeVars bound = c.width.freeVars bound := by
  unfold associate
  dsimp
  rw [← c.width_eq]
  exact (Classical.choice (Classical.choose_spec
    (s.scopes (s0 := s0) (s1 := c.packet.after) c.scope_eq)).2).width_freeVars bound |>.symm

#verify_clean CitedPacketDraft.associate
#verify_clean CertifiedPacket.associate
#verify_clean CertifiedPacket.associate_conditions
#verify_clean CertifiedPacket.associate_bounds
#verify_clean CertifiedPacket.associate_exits
#verify_clean CertifiedPacket.associate_width_eval
#verify_clean CertifiedPacket.associate_width_freeVars
end FormalRV.QParamSpecPPM
