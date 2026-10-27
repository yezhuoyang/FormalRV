import FormalRV.Compile.Passes.EndToEnd.EndToEndM
import FormalRV.Compile.Passes.Encoding.EncodingInstancePadM

/-!
# `.qppm` → `.qec` over several certified codes: the end-to-end theorem at `multiFamilyPad`

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §4 (Stage E).

`compile_soundM_multiPad` is `compile_soundM` at the encoding `multiFamilyPad` of
`EncodingInstancePadM` (the padded form: unused logical qubits of a family in `|0⟩`): the model is the stabilizer formalism of one certified code per family
(`codeModelM`), its laws and its per-family check counts are discharged, and what is left are
the obligations on the compiled program itself (the layout rules, the point check `InFamilies`,
the operand and call obligations) and on the segments (`hnames`: no data family is called
`LogicalAncilla`; `hk`: the ancilla code has a logical qubit).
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
open FormalRV.QParamQEC.Syntax (CodeBlock)

/-- The check count of a family: the stabilizer count of its code. -/
def multiCkP (data : List SegP) (anc : CodeBlock) : String → Nat := fun F ↦
  ((multiCodeP data anc F).map (·.stabs.length)).getD 0

variable {L : FamLayout} {sel : Chooser} {μ : String → Mode}
  {πm : ProtocolM} {sums : String → Option GSum} {rd : String → List String}

/-- **The compiled `.qec` program implements the source `.qppm` program, for a register of
several certified codes**. -/
theorem compile_soundM_multiPad (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k) (hR : 0 < πm.floor)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadgetL L sel μ g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid (data.map (·.name)) πm (multiCkP data anc) sums rd vgs qgs)
    (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBodyL L sel μ p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (cur : Cursors) {C : IdxExpr} {Γ' : LState} {mir : List CReg}
    (hlays : Lays (data.map (·.name)) πm (multiCkP data anc) sums C []
      ⟨cur, [], [], 0, mir⟩ v q Γ')
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hinfam : InFamilies L sel (segLayoutP data) (segsKP data) μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p))
    (hok : LeavesOK (segLayoutP data) (segsKP data)
      (segsKP data + anc.k * ca) (CallOK (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) env vgs fuel)
      { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
        (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
      (QCallOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
        (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k)) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) q)
    (hfan : FanOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
        (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
      (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
        (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k)) (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) q)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density (segsKP data + anc.k * ca)) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, eval (CanonicalPreparation.sourceLeaf (segsKP data) (segsKP data + anc.k * ca)) gs fuel
          { env := env, aenv := aenv } p ⟨(dataWiring (segsKP data) (segsKP data + anc.k * ca)).view R, src⟩ =
        .ok S ∧
      run (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
          (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) q
          ⟨encoded (multiFamilyPad data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamilyPad data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_soundM (codeModelM_laws _ _ _ _) (multiFamilyPad data ancCert ca)
    (fun F hF ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hF
      exact hnames s hs)
    (fun b ↦ multiFamilyPad_checks_length data ancCert ca b) hR hk hg hlaid hclosed hRg fuel p v
    q hv hfresh hfree cur hlays hbind env aenv hinfam hok hq hfan hC R src r y

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_soundM_multiPad
