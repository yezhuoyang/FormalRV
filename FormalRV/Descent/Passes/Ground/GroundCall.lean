import FormalRV.Descent.Passes.Ground.GroundPrint
import FormalRV.Descent.Passes.SourceSubst

/-!
# Calls

A call site compiles to a call of the compiled gadget.  At a parameter point the target inlines
the compiled body with the parameters bound (`inst`), and the source executes the source body
with the parameters bound (`GAt.call_iff`, for a closed, `callOK` library).  So a call is sound
when its callee's body is — which is the pass-chain theorem again, one call level down.
`callSound` is that induction, on the call depth the admission allows.

The compiled library is the source library compiled gadget by gadget (`LibCompiled`), which is
exactly what the paper pins establish for the printed artifact (`compileGadgets`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- The target library is the source library, compiled gadget by gadget. -/
def LibCompiled (gs : GadgetEnv) (genvC : PPMGadgetEnv) : Prop :=
  ∀ n d, gs.find n = some d → ∃ pg : PPMGadget,
    genvC.find? (fun g ↦ g.name == n) = some pg ∧ pg.params = d.params ∧
      compileK d.body = some pg.body ∧ rawShiftFree d.body = true

/-- **Admission of a call site, to call depth `n`**: the callee exists, is called forward at its
arity, identity-placed or shifted, and its IR is admitted at the bound parameter point, one call
level down. -/
def AdmitCall (gs : GadgetEnv) (admS : Circ → VarEnv → Nat → Prop) (D : Nat) (ae : ArrEnv) :
    Nat → String → List GExpr → MapExpr → VarEnv → Nat → Prop
  | 0, _, _, _, _, _ => False
  | n + 1, g, as, m, env, off =>
      ∃ d, gs.find g = some d ∧ isRev g = false ∧ d.params.length = as.length ∧
        ((m = MapExpr.idM ∧ ∀ R, dict d.body = some R →
            AdmitL (AdmitCall gs admS D ae n) admS D ae (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env)
              off R) ∨
         (∃ o, shiftOf m = some o ∧ ∀ R, dict d.body = some R →
            AdmitL (AdmitCall gs admS D ae n) admS D ae (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env)
              (off + o.eval env ae) R))

theorem inst_placed (genv : PPMGadgetEnv) (ae : ArrEnv) (f : Nat) (env : VarEnv) (g : String)
    (as : List GExpr) (m : MapExpr) (o : GExpr) (hm : shiftOf m = some o) :
    inst genv ae (f + 2) env (.embed o (.call g as .idM)) = inst genv ae (f + 1) env (.call g as m) := by
  have hp : groundPlace env ae m = some (some (litE env ae o)) := by
    unfold shiftOf at hm
    split at hm
    · rename_i o' v
      split at hm
      · rename_i hv
        simp only [Option.some.injEq] at hm
        subst hm hv
        simp [groundPlace]
      · simp at hm
    · simp at hm
  have hid : groundPlace env ae MapExpr.idM = some none := by simp [groundPlace, MapExpr.idM]
  simp only [inst, Option.bind_eq_bind, hp, hid]
  cases genv.find? (fun g' ↦ g'.name == g) with
  | none => rfl
  | some pg =>
    by_cases hlen : pg.params.length = as.length
    · simp only [Option.bind_some, hlen, bne_self_eq_false, Bool.false_eq_true, ite_false]
      cases inst genv ae f (pg.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) pg.body <;> rfl
    · simp [hlen]

variable (gs : GadgetEnv) (genvC : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
variable (pol : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
variable {L : VarEnv → Nat → Circ → BaseCom dim → Prop} [Lowers gs ae dim L]
include gs

set_option linter.unusedSectionVars false in
/-- A fragment's claim depends on its target only through the target's instantiation. -/
theorem Sound.target_congr {cfg : Placement} {env : VarEnv} {st : ACursor} {bb : Nat} {am : AMap}
    {src : Circ} {out out' : QParamPPMAST}
    (h : ∀ G, Inst genvC ae env out G → Inst genvC ae env out' G)
    (hs : SoundR genvC ae dim D Bmax Rmax pol eps L cfg env st bb am src out) :
    SoundR genvC ae dim D Bmax Rmax pol eps L cfg env st bb am src out' := by
  obtain ⟨G, hG, rest⟩ := hs
  exact ⟨G, h G hG, rest⟩

/-- The identity-placed call, from its callee's soundness at the bound parameter point. -/
theorem call_idM_sound (hgs : GadgetsOK gs) {g : String} {as : List GExpr} {d : GadgetDef}
    {pg : PPMGadget} (hd : gs.find g = some d) (hr : isRev g = false)
    (hpg : genvC.find? (fun g' ↦ g'.name == g) = some pg) (hpar : pg.params = d.params)
    (har : d.params.length = as.length) (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax)
    (env : VarEnv) (st : ACursor) (bb : Nat) (am : AMap)
    (hbody : SoundR genvC ae dim D Bmax Rmax pol eps L cfg
      (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) st bb am d.body pg.body) :
    SoundR genvC ae dim D Bmax Rmax pol eps L cfg env st bb am (.call g as .idM) (.call g as .idM) := by
  obtain ⟨G, hG, G', hv, outs, b', a', s', hs, hc, hb, hrr, ha, hgp⟩ := hbody
  have hdata : cfg.dataOff.eval (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) ae =
      cfg.dataOff.eval env ae := by rw [hL.closed.data, hL.closed.data env]
  refine ⟨G, ?_, G', hv, outs, b', a', s', hs, hc, hb, hrr, ha, fun hB hR ↦ ?_⟩
  · have hpl : groundPlace env ae MapExpr.idM = some none := by
      simp [groundPlace, MapExpr.idM]
    have hi := Inst.call (s := none) hpg (by rw [hpar]; exact har) hpl (by rw [hpar]; exact hG)
    simpa using! hi
  · obtain ⟨P, S, ε, hε, gp⟩ := hgp hB hR
    rw [hdata] at gp
    exact ⟨P, S, ε, hε,
      ⟨Lowers.call hgs hd hr env _ S gp.source, gp.allocated, gp.region⟩⟩

/-- **The call rule, discharged**: to every call depth, every admitted call site is sound. -/
theorem callSound (admS : Circ → VarEnv → Nat → Prop)
    (hsynth : SynthSoundR genvC ae dim D Bmax Rmax pol eps L admS)
    (hgs : GadgetsOK gs) (hlib : LibCompiled gs genvC) :
    ∀ n, CallSoundR genvC ae dim D Bmax Rmax pol eps L (AdmitCall gs admS D ae n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ h ↦ h.elim
  | n + 1 => by
      intro g as m cfg env st bb am hL hst hadm
      obtain ⟨d, hd, hr, har, hcase⟩ := hadm
      obtain ⟨pg, hpg, hpar, hcomp, hshift⟩ := hlib g d hd
      have ih := callSound admS hsynth hgs hlib n
      have hdata : ∀ (c' : Placement), GLayout c' ae dim D Bmax Rmax → ∀ e : VarEnv,
          c'.dataOff.eval e ae = c'.dataOff.eval env ae :=
        fun c' hL' e ↦ by rw [hL'.closed.data e, hL'.closed.data env]
      rcases hcase with ⟨rfl, hR⟩ | ⟨o, ho, hR⟩
      · have hsrc : callSrc g as MapExpr.idM = .call g as .idM := by
          simp [callSrc, shiftOf, MapExpr.idM]
        rw [hsrc]
        refine call_idM_sound gs genvC ae dim D Bmax Rmax pol eps hgs hd hr hpg hpar har cfg hL env st
          bb am ?_
        exact compile_sound_at gs genvC ae dim D Bmax Rmax pol eps (AdmitCall gs admS D ae n) admS ih hsynth
          d.body pg.body
          hcomp hshift cfg _ st bb am hst hL (fun R hR' ↦ by rw [hdata cfg hL]; exact hR R hR')
      · have hsrc : callSrc g as m = .embed o (.call g as .idM) := by simp [callSrc, ho]
        rw [hsrc]
        let cfg' : Placement := { cfg with dataOff := .add cfg.dataOff (.lit (o.eval env ae)) }
        have hL' : GLayout cfg' ae dim D Bmax Rmax := hL.embed _
        have hin := call_idM_sound gs genvC ae dim D Bmax Rmax pol eps hgs hd hr hpg hpar har cfg' hL' env
          st bb am (compile_sound_at gs genvC ae dim D Bmax Rmax pol eps (AdmitCall gs admS D ae n) admS ih
            hsynth d.body pg.body hcomp hshift cfg' _ st bb am hst hL' (fun R hR' ↦ by
              rw [hdata cfg' hL']
              simpa [cfg', nexpr_eval] using! hR R hR'))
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

#verify_clean callSound

end FormalRV.Descent.Passes
