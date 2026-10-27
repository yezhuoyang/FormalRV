import FormalRV.Compile.Passes.EndToEnd.EndToEndPassesM
import FormalRV.Compile.Passes.Layout.LayoutDeriveM
import FormalRV.Compile.Passes.EndToEnd.EndToEnd

/-!
# Translation validation of one program body, over a family table

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §4 (Stage F).

`EndToEnd.validateBody` and `compile_sound_validate` for a layout `L` (the chooser `sel`, the modes
`μ`), the families `fams`, per-family check counts `ck` and one protocol per target (`π : ProtocolM`):
select (`frontBodyPL`, the optional passes included), lay out with `derive`, convert to the printed
body.  The point check of the layout (`InFamilies`, decided by `Select.famsB`) is a hypothesis of
the soundness theorem; `Certify` decides it.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.QecSemantics (FanOK FCallOK fanOK_conv fcallOK_respects)

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.QecSemantics (Model Env run State)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Layout

section validate

variable (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout) (sel : Chooser)
  (μ : String → Mode)

/-- **Translation validation of one program body**, as a decidable check. -/
def validateBodyM (sums : String → Option GSum) (C : IdxExpr) (p : QParamPPMAST)
    (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  match frontBodyPL L sel μ π.base.eligible p with
  | none => false
  | some v =>
      match derive fams π ck sums C [] ⟨zeroCursors, [], [], 0, π.base.mirror⟩ 0 v with
      | none => false
      | some (q, _, _) => freshPlacements p && reservedFree p && Conv.conv q body

variable {fams π ck L sel μ}

theorem validateBodyM_spec {sums : String → Option GSum} {C : IdxExpr} {p : QParamPPMAST}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (h : validateBodyM fams π ck L sel μ sums C p body = true) :
    ∃ v q Γ' n', frontBodyPL L sel μ π.base.eligible p = some v ∧
      derive fams π ck sums C [] ⟨zeroCursors, [], [], 0, π.base.mirror⟩ 0 v = some (q, Γ', n') ∧
      freshPlacements p = true ∧ reservedFree p = true ∧ Conv.conv q body = true := by
  unfold validateBodyM at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · cases h
    · rename_i q Γ' n' hd
      simp only [Bool.and_eq_true] at h
      exact ⟨v, q, Γ', n', hv, hd, h.1.1, h.1.2, h.2⟩

end validate

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {πm : ProtocolM} {ck : String → Nat} {sums : String → Option GSum}
  {rd : String → List String} {L : FamLayout} {sel : Chooser} {μ : String → Mode}

/-- **A validated body implements its source**: the printed program, run against the code model
on the encoded input, simulates the source program (fusions and readout pass included). -/
theorem compile_sound_validateM (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < πm.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadgetPL L sel μ πm.base.eligible g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fams πm ck sums rd vgs qgs) (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (body : FormalRV.QParamQEC.Syntax.Prog) {C : IdxExpr}
    (hvalid : validateBodyM fams πm ck L sel μ sums C p body = true)
    (env : VarEnv) (aenv : ArrEnv)
    (hsel : ∀ v, frontBodyPL L sel μ πm.base.eligible p = some v →
      (∀ x ∈ vbinders v, x ∉ vbelow rd v) ∧
      LeavesOK N dc lw (CallOKs sums N dc lw env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hinfam : InFamilies L sel N dc μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p))
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  obtain ⟨v, q, Γ', n', hv, hd, hfresh, hfree, hconv⟩ := validateBodyM_spec hvalid
  obtain ⟨hbind, hok⟩ := hsel v hv
  obtain ⟨S, T, hS, hT, hsim⟩ := compile_soundMP hM E hfams hchecks hR hk hg hlaid hclosed hRg fuel
    p v q hv hfresh hfree zeroCursors (derive_sound fams πm ck sums C v [] _ 0 q Γ' n' hd) hbind
    env aenv hinfam hok (qok_conv (qcallOK_respects M qgs fuel) hconv hq)
    (fanOK_conv M _ (fcallOK_respects M _ qgs fuel) hconv hfan) hC R src r y
  exact ⟨Γ', S, T, hS, run_conv M qgs fuel _ hconv _ hT, hsim⟩

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean validateBodyM_spec
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_validateM
