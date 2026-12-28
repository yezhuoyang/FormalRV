import FormalRV.Descent.Passes.CczLeaf.Level
import FormalRV.Descent.Passes.Ground.GroundCall

/-!
# Calls under the window rule

The library compiled gadget by gadget with or without `S-CCZ` and `S-CCX` (`LibCompiledW`); the call
rule, discharged by induction on the call depth (`callSound_with`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- The target library is the source library, compiled gadget by gadget, with the option. -/
def LibCompiledW (ccz : Bool) (tof : TofForm) (gs : GadgetEnv) (genvC : PPMGadgetEnv) : Prop :=
  ∀ n d, gs.find n = some d → ∃ pg : PPMGadget,
    genvC.find? (fun g ↦ g.name == n) = some pg ∧ pg.params = d.params ∧
      compileKW ccz tof d.body = some pg.body ∧ rawShiftFree d.body = true

theorem libCompiledW_false (gs : GadgetEnv) (genvC : PPMGadgetEnv) :
    LibCompiledW false .off gs genvC ↔ LibCompiled gs genvC := by
  simp only [LibCompiledW, LibCompiled, compileKW_false]

variable (gs : GadgetEnv) (genvC : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
variable (pol : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
variable {L : VarEnv → Nat → Circ → FormalRV.Framework.BaseCom dim → Prop} [Lowers gs ae dim L]
include gs

/-- **The call rule, discharged**: to every call depth, every admitted call site is sound. -/
theorem callSound_with (ccz : Bool) (tof : TofForm) (admS : Circ → VarEnv → Nat → Prop)
    (hrun : RunSoundR genvC ae dim D Bmax Rmax pol eps L ccz tof
      (fun c env off ↦ RunOK D env ae off c ∨ admS c env off))
    (hgs : GadgetsOK gs) (hlib : LibCompiledW ccz tof gs genvC) :
    ∀ n, CallSoundR genvC ae dim D Bmax Rmax pol eps L (AdmitCall gs admS D ae n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ h ↦ h.elim
  | n + 1 => by
      intro g as m cfg env st bb am hL hst hadm
      obtain ⟨d, hd, hr, har, hcase⟩ := hadm
      obtain ⟨pg, hpg, hpar, hcomp, hshift⟩ := hlib g d hd
      have ih := callSound_with ccz tof admS hrun hgs hlib n
      have hdata : ∀ (c' : Placement), GLayout c' ae dim D Bmax Rmax → ∀ e : VarEnv,
          c'.dataOff.eval e ae = c'.dataOff.eval env ae :=
        fun c' hL' e ↦ by rw [hL'.closed.data e, hL'.closed.data env]
      rcases hcase with ⟨rfl, hR⟩ | ⟨o, ho, hR⟩
      · have hsrc : callSrc g as MapExpr.idM = .call g as .idM := by
          simp [callSrc, shiftOf, MapExpr.idM]
        rw [hsrc]
        refine call_idM_sound gs genvC ae dim D Bmax Rmax pol eps hgs hd hr hpg hpar har cfg
          hL env st bb am ?_
        exact compile_sound_at_with gs genvC ae dim D Bmax Rmax pol eps (AdmitCall gs admS D ae n)
          ccz tof admS ih hrun d.body pg.body
          hcomp hshift cfg _ st bb am hst hL (fun R hR' ↦ by rw [hdata cfg hL]; exact hR R hR')
      · have hsrc : callSrc g as m = .embed o (.call g as .idM) := by simp [callSrc, ho]
        rw [hsrc]
        let cfg' : Placement := { cfg with dataOff := .add cfg.dataOff (.lit (o.eval env ae)) }
        have hL' : GLayout cfg' ae dim D Bmax Rmax := hL.embed _
        have hin := call_idM_sound gs genvC ae dim D Bmax Rmax pol eps hgs hd hr hpg hpar har
          cfg' hL' env
          st bb am (compile_sound_at_with gs genvC ae dim D Bmax Rmax pol eps
          (AdmitCall gs admS D ae n) ccz tof admS ih
            hrun d.body pg.body hcomp hshift cfg' _ st bb am hst hL' (fun R hR' ↦ by
              rw [hdata cfg' hL']
              simpa [cfg', nexpr_eval] using hR R hR'))
        refine Sound.target_congr gs genvC ae dim D Bmax Rmax pol eps (fun G hG ↦ ?_)
          (embed_sound gs genvC ae dim D Bmax Rmax pol eps cfg env st bb am o _ _ hin)
        obtain ⟨f, hf⟩ := hG
        cases f with
        | zero => simp [inst] at hf
        | succ f =>
          cases f with
          | zero => simp [inst] at hf
          | succ f =>
            rw [inst_placed genvC ae f env g as m o ho] at hf
            exact ⟨f + 1, hf⟩

#verify_clean callSound_with

end FormalRV.Descent.Passes
