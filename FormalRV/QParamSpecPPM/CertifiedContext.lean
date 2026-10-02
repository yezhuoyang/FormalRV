import FormalRV.QParamSpecPPM.CertifiedFrontend

/-! A context's default expansion limit does not change an explicitly indexed certificate.
This adapter lets an existing callee provider serve a compiler configured with a larger limit. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedContext

def withDefaultFuel {ctx sf tf s0 r0 off src target}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src target) (fuel : Nat) :
    CertifiedPacket.Certificate { ctx with tf := fuel } sf tf s0 r0 off src target where
  packet := {
    after := c.packet.after
    records := c.packet.records
    lo := c.packet.lo
    hi := c.packet.hi
    bounds := c.packet.bounds
    conditions := c.packet.conditions
    isExact := c.packet.isExact
    error_zero := c.packet.error_zero
    produced := c.packet.produced }
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := c.scope_eq
  allocated := c.allocated
  width_eq := c.width_eq

def bodies {ctx : ProductionDraft.Context} (fuel : Nat) (old : CertifiedFrontend.Bodies ctx) :
    CertifiedFrontend.Bodies { ctx with tf := fuel } :=
  fun sf tf s0 r0 off g pg args ↦
    (old sf tf s0 r0 off g pg args).map (fun c ↦ withDefaultFuel c fuel)

theorem bodies_isSome {ctx : ProductionDraft.Context} (fuel : Nat)
    (old : CertifiedFrontend.Bodies ctx) (sf tf s0 r0 off g pg args) :
    (bodies fuel old sf tf s0 r0 off g pg args).isSome =
      (old sf tf s0 r0 off g pg args).isSome := by
  simp only [bodies, Option.isSome_map]

theorem conditions_preserved {ctx sf tf s0 r0 off src target}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src target) (fuel : Nat) :
    (withDefaultFuel c fuel).packet.conditions = c.packet.conditions := rfl

theorem bounds_preserved {ctx sf tf s0 r0 off src target}
    (c : CertifiedPacket.Certificate ctx sf tf s0 r0 off src target) (fuel : Nat) :
    (withDefaultFuel c fuel).packet.bounds = c.packet.bounds := rfl

#verify_clean withDefaultFuel
#verify_clean bodies
#verify_clean bodies_isSome
#verify_clean conditions_preserved
#verify_clean bounds_preserved

end FormalRV.QParamSpecPPM.CertifiedContext
