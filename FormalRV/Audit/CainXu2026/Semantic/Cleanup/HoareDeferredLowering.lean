import FormalRV.Audit.CainXu2026.Semantic.Lookup.HoareDeferredUnlookup
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh

/-!
# Cain–Xu deferred unlookup bound to the parsed source

This module binds the deferred-unlookup channel proof to the parsed Cain–Xu source and its transitive
power-product, parity-phase and release calls. It defines the read and correction circuits `readCirc` and
`correctionCirc` and the phase body `phaseBody`; `phase_call_body` checks the source lookup, substitution
and all normalized arguments of the phase call, and `read_lower` lowers the read circuit.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

namespace FormalRV.Audit.CainXu2026.HoareDeferredLowering

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.Audit.GidneyEkera2021.SemanticProof (posOf)
open FormalRV.Audit.Gidney2025.PPRelease (ppReleaseCom lamCZ)
open FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh (command)
open HoareDeferredUnlookup
open SemanticProof (cxGadgets)

def readCirc (pb ps sl ss cb : Nat) : Circ :=
  .seq (.H (GidneyEkera2021.ResourceProof.phPos (.lit pb) (.lit ss) (.lit sl) (.lit ps)))
    (.measure (GidneyEkera2021.ResourceProof.phPos (.lit pb) (.lit ss) (.lit sl) (.lit ps)) (.add (.lit cb) (.var "i")))

def correctionCirc (pb ps sl ss cb : Nat) : Circ :=
  .cif (.add (.lit cb) (.var "i")) (.X (GidneyEkera2021.ResourceProof.phPos (.lit pb) (.lit ss) (.lit sl) (.lit ps)))

def phaseBody (W pb ps sl ss w ab pl ph tv cb : Nat) : Circ :=
  .seq (.forRange "i" (.lit 0) (.lit W) (readCirc pb ps sl ss cb))
    (.seq (.call "powerProduct" [.lit (w / 2), .lit ab, .lit pl] .idM)
      (.seq (.call "powerProduct" [.lit (w - w / 2), .lit (ab + w / 2), .lit ph] .idM)
        (.seq (.call "maskedPhaseParity" [.lit W, .lit (w / 2), .lit (w - w / 2), .lit pl,
            .lit ph, .lit tv, .lit cb] .idM)
          (.forRange "i" (.lit 0) (.lit W) (correctionCirc pb ps sl ss cb)))))

/-- This equation checks the source lookup, substitution, and all normalized arguments. -/
theorem phase_call_body (fuel W pb ps sl ss w ab pl ph tv cb : Nat)
    (aenv : ArrEnv) (env : VarEnv) :
    elabAt cxGadgets aenv (fuel + 16) env
      (.call "cxPhaseFixup" [.lit W, .lit pb, .lit ps, .lit sl, .lit ss,
        .lit w, .lit ab, .lit pl, .lit ph, .lit tv, .lit cb] .idM) =
      elabAt cxGadgets aenv (fuel + 15) env (phaseBody W pb ps sl ss w ab pl ph tv cb) := rfl

theorem read_lower (dim fuel pb ps sl ss cb i : Nat)
    (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt cxGadgets aenv (fuel + 2) (("i", 0 + i) :: env)
      (readCirc pb ps sl ss cb)).toBaseCom aenv dim venv 0 =
      some (readCell dim (posOf pb ps sl ss i) (cb + i)) := by
  have he : elabAt cxGadgets aenv (fuel + 2) (("i", 0 + i) :: env)
      (readCirc pb ps sl ss cb) =
      .seq (.H (.lit (posOf pb ps sl ss i)))
        (.measure (.lit (posOf pb ps sl ss i)) (.lit (cb + i))) := by
    simp only [readCirc, elab_seq, elab_H, elab_measure, GidneyEkera2021.ResourceProof.phPos, nexpr_eval,
      List.find?_cons, beq_self_eq_true, Nat.zero_add, posOf]
    rfl
  rw [he]
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _
    (toBaseCom_H aenv dim venv _) (toBaseCom_measure aenv dim venv _ _)

#verify_clean phase_call_body

end FormalRV.Audit.CainXu2026.HoareDeferredLowering
