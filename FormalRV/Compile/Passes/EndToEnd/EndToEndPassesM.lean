import FormalRV.Compile.Passes.EndToEnd.EndToEndM
import FormalRV.Compile.Passes.Readout.ReadoutPassL
import FormalRV.Compile.Passes.Fuse.FusePassSoundL
import FormalRV.Compile.Passes.Layout.LayoutCallS

/-!
# `.qppm` → `.qec` over a family table, with the optional front passes

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §4 (Stage D, the front passes).

`EndToEndM` runs L3 then L4 over a layout.  The optional passes of `FrontPasses` follow L4: the
fusions `fusePass` (`fuse-cx`, `fuse-cz`, `fuse-hcxh`, `fuse-h`, `fuse-pair`, `fuse-ccz`,
`fuse-toffoli`) and then the readout pass `readoutPass` (`dead-port-read`), both on the body and on
every gadget.  `front_soundPL`: the passes keep the successful runs at the layout semantics
(`FuseL.veval_fusePass`, `vevalL_readoutPass`); `compile_soundMP`: `compile_soundM` for the
program the passes produce, with the fused leaves laid out by the fused rules.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Compile.Passes.Desugar
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-- A gadget through L3, L4 over a layout, the fusions and the readout pass, in R1's order. -/
def frontGadgetPL (L : FamLayout) (sel : Chooser) (μ : String → Mode) (el : Layout.FrontOpts)
    (g : PPMGadget) : Option VGadget :=
  (frontGadgetL L sel μ g).map fun vg ↦
    Readout.readoutGadget el.readout (Fuse.fuseGadget el.fuse vg)

/-- The program body through L3, L4, the fusions and the readout pass. -/
def frontBodyPL (L : FamLayout) (sel : Chooser) (μ : String → Mode) (el : Layout.FrontOpts)
    (p : QParamPPMAST) : Option VProg :=
  (frontBodyL L sel μ p).map fun v ↦ Readout.readoutPass el.readout (Fuse.fusePass el.fuse v)

variable {L : FamLayout} {sel : Chooser} {μ : String → Mode} {N : PLayout} {dc lw : Nat}

/-- The front gadgets are the unrewritten ones, rewritten. -/
theorem front_splitPL {el : Layout.FrontOpts} :
    ∀ {gs : PPMGadgetEnv} {vgs : List VGadget},
      List.Forall₂ (fun g vg ↦ frontGadgetPL L sel μ el g = some vg ∧
        freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs →
      ∃ vgs₀, List.Forall₂ (fun g vg ↦ frontGadgetL L sel μ g = some vg ∧
        freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs₀ ∧
        vgs = (vgs₀.map (Fuse.fuseGadget el.fuse)).map (Readout.readoutGadget el.readout)
  | [], [], .nil => ⟨[], .nil, rfl⟩
  | _ :: _, _ :: _, .cons ⟨hf, hfr, hrf⟩ h => by
      obtain ⟨vgs₀, h₀, rfl⟩ := front_splitPL h
      obtain ⟨vg₀, hvg₀, rfl⟩ := Option.map_eq_some_iff.mp hf
      exact ⟨vg₀ :: vgs₀, .cons ⟨hvg₀, hfr, hrf⟩ h₀, rfl⟩

/-- **L3, L4 over a layout, the fusions and the readout pass are sound**, on successful runs. -/
theorem front_soundPL {el : Layout.FrontOpts} {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadgetPL L sel μ el g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    (fuel : Nat) (p : QParamPPMAST) (v : VProg) (hv : frontBodyPL L sel μ el p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (env : VarEnv) (aenv : ArrEnv)
    (hfam : InFamilies L sel N dc μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p)) :
    Fuse.SameOk (veval (vLeafL N dc lw) vgs fuel { env := env, aenv := aenv, base := 0 } v)
      (eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p) := by
  obtain ⟨vgs₀, hg₀, rfl⟩ := front_splitPL hg
  obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [LayoutM.vevalL_readoutPass]
  refine (FuseL.veval_fusePass el.fuse vgs₀ fuel _ v₀).trans (Fuse.SameOk.of_eq ?_)
  exact front_soundL (N := N) (dc := dc) (lw := lw) hg₀ fuel p v₀ hv₀ hfresh hfree env aenv hfam

end FormalRV.Compile.Passes.Select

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

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {πm : ProtocolM} {ck : String → Nat} {sums : String → Option GSum}
  {rd : String → List String} {L : FamLayout} {sel : Chooser} {μ : String → Mode}

/-- **The compiled `.qec` program implements the source `.qppm` program, over a family table,
with the optional front passes.**  The operand obligation of calls is on the summarised gadgets
(`CallOKs`). -/
theorem compile_soundMP (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < πm.floor) (hk : 0 < k)
    {el : Layout.FrontOpts}
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadgetPL L sel μ el g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fams πm ck sums rd vgs qgs) (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBodyPL L sel μ el p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (cur : Cursors) {C : IdxExpr} {Γ' : LState} {mir : List CReg}
    (hlays : Lays fams πm ck sums C [] ⟨cur, [], [], 0, mir⟩ v q Γ')
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hinfam : InFamilies L sel N dc μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p))
    (hok : LeavesOK N dc lw (CallOKs sums N dc lw env vgs fuel)
      { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) q)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) q)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  have hfront := front_soundPL (N := N) (dc := dc) (lw := lw) hg fuel p v hv hfresh hfree env aenv
    hinfam
  obtain ⟨S, T, hS, hT, hsim⟩ := run_soundS hM hchecks hR hk E hlaid hclosed hRg hlays
    { env := env, aenv := aenv, base := 0 } (qenv { env := env, aenv := aenv, base := 0 })
    (agrees_qenv _ hfams) (fun _ _ _ ↦ rfl) rfl hbind hok hq hfan hC _
    ⟨encoded E R, r, y, .idle, src⟩ (rel_start E _ rfl cur mir R src r y)
  exact ⟨S, T, (hfront _ S).mp hS, hT, hsim⟩

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.Select in
#verify_clean front_soundPL
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_soundMP
