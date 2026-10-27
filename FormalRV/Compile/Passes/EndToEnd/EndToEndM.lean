import FormalRV.Compile.Passes.FrontPasses
import FormalRV.Compile.Passes.Layout.LayoutCallM
import FormalRV.Compile.Passes.Layout.LayoutDeriveM

/-!
# `.qppm` → `.qec` over a family table, end to end 

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §4 (Stage E).

`compile_soundM` composes

* L3 desugar (`Desugar.eval_sound`);
* L4 select over a layout (`Select.soundL`), composed with L3 in `front_soundL`;
* L5 layout over a family table (`LayoutM.run_sound`, calls included).

The statement is `Passes.compile_sound`'s with the family `fam`, the block size `k` and the check
count `nchecks` replaced by the layout `L` (at the point: `N`), the families `fams` and the
per-family check counts `ck`, and one more obligation at the parameter point, the one L4 over a
layout has: every data operand the run reaches lies in the family the compiler chose for it
(`InFamilies`, decided by `Select.famsB`).

Not covered here: the optional VQEC passes (`frontBodyL` is L3 then L4); `EndToEndPassesM`
adds them (`compile_soundMP`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Symbolic (NExpr)
open FormalRV.Compile.Passes.Desugar
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-- A gadget through L3 and L4 over a layout: its body desugared, then selected in its own
mode at its mode's data base. -/
def frontGadgetL (L : FamLayout) (sel : Chooser) (μ : String → Mode) (g : PPMGadget) :
    Option VGadget :=
  (selectL L sel μ (μ g.name) [] (μ g.name).base (desugar g.body)).map fun b ↦
    ⟨g.name, g.params, b⟩

/-- The program body through L3 and L4 over a layout: selected globally at data base `0`. -/
def frontBodyL (L : FamLayout) (sel : Chooser) (μ : String → Mode) (p : QParamPPMAST) :
    Option VProg :=
  selectL L sel μ .global [] (.lit 0) (desugar p)

/-- The gadget table L4 reads: every body desugared. -/
def desugared (gs : PPMGadgetEnv) : PPMGadgetEnv := gs.map fun g ↦ { g with body := desugar g.body }

variable {L : FamLayout} {sel : Chooser} {μ : String → Mode} {N : PLayout} {dc lw : Nat}

theorem gadgetsSelectL_front : ∀ {gs : PPMGadgetEnv} {vgs : List VGadget},
    List.Forall₂ (fun g vg ↦ frontGadgetL L sel μ g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs →
    GadgetsSelectL L sel μ (desugared gs) vgs
  | [], [], .nil => .nil
  | g :: _, _ :: _, .cons ⟨hf, _, hr⟩ h => by
      simp only [frontGadgetL] at hf
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
      exact .cons ⟨rfl, rfl, reservedFree_desugar _ hr, selectL_iff.mp hb⟩ (gadgetsSelectL_front h)

theorem gadgetsDesugar_front : ∀ {gs : PPMGadgetEnv} {vgs : List VGadget},
    List.Forall₂ (fun g vg ↦ frontGadgetL L sel μ g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs →
    GadgetsDesugar gs (desugared gs)
  | [], [], .nil => .nil
  | g :: _, _ :: _, .cons hr h => .cons ⟨rfl, rfl, desugars_desugar g.body hr.2.1⟩
      (gadgetsDesugar_front h)

/-- **L3 then L4 over a layout is sound**, wherever the per-point obligation of L4 holds. -/
theorem front_soundL {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadgetL L sel μ g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    (fuel : Nat) (p : QParamPPMAST) (v : VProg) (hv : frontBodyL L sel μ p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (env : VarEnv) (aenv : ArrEnv)
    (hfam : InFamilies L sel N dc μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p)) :
    veval (vLeafL N dc lw) vgs fuel { env := env, aenv := aenv, base := 0 } v =
      eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p := by
  have hA : AgreeL .global ({ env := env, aenv := aenv } : Context)
      { env := env, aenv := aenv, base := 0 } (.lit 0) := by
    have h := agree_start env aenv
    exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩
  rw [soundL (N := N) (dc := dc) (lw := lw) (gadgetsSelectL_front hg) fuel (selectL_iff.mp hv)
    (reservedFree_desugar p hfree) _ _ hA hfam]
  exact Desugar.eval_sound _ (preparation_measLaw dc lw) (gadgetsDesugar_front hg) fuel _
    (desugars_desugar p hfresh)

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

/-- **The compiled `.qec` program implements the source `.qppm` program, over a family table**
. -/
theorem compile_soundM (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < πm.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadgetL L sel μ g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fams πm ck sums rd vgs qgs)
    (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBodyL L sel μ p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (cur : Cursors) {C : IdxExpr} {Γ' : LState} {mir : List CReg}
    (hlays : Lays fams πm ck sums C [] ⟨cur, [], [], 0, mir⟩ v q Γ')
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hinfam : InFamilies L sel N dc μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p))
    (hok : LeavesOK N dc lw (CallOK N dc lw env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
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
  have hfront := front_soundL (N := N) (dc := dc) (lw := lw) hg fuel p v hv hfresh hfree env aenv
    hinfam
  obtain ⟨S, T, hS, hT, hsim⟩ := run_sound hM hchecks hR hk E hlaid hclosed hRg hlays
    { env := env, aenv := aenv, base := 0 } (qenv { env := env, aenv := aenv, base := 0 })
    (agrees_qenv _ hfams) (fun _ _ _ ↦ rfl) rfl hbind hok hq hfan hC _
    ⟨encoded E R, r, y, .idle, src⟩ (rel_start E _ rfl cur mir R src r y)
  exact ⟨S, T, by rw [← hfront]; exact hS, hT, hsim⟩

/-- **Certification by computation**: when the layout function succeeds, its output implements
the source. -/
theorem compile_soundM_derive (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < πm.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadgetL L sel μ g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fams πm ck sums rd vgs qgs)
    (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBodyL L sel μ p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    {C : IdxExpr} {Γ' : LState} {n' : Nat} {mir : List CReg}
    (hderive : derive fams πm ck sums C [] ⟨zeroCursors, [], [], 0, mir⟩ 0 v = some (q, Γ', n'))
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hinfam : InFamilies L sel N dc μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p))
    (hok : LeavesOK N dc lw (CallOK N dc lw env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) q)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) q)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_soundM hM E hfams hchecks hR hk hg hlaid hclosed hRg fuel p v q hv hfresh hfree
    zeroCursors (derive_sound fams πm ck sums C v [] _ 0 q Γ' n' hderive) hbind env aenv
    hinfam hok hq hfan hC R src r y

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.Select in
#verify_clean front_soundL
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_soundM
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_soundM_derive
