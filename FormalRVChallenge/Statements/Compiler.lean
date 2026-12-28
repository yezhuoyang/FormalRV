import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Compile.Passes.EndToEnd.EndToEnd
import FormalRV.Compile.Passes.EndToEnd.EndToEndPassesM
import FormalRV.Compile.Passes.Link.Contract

/-!
# The compiler: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/Compiler.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.Compiler`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.Compiler

section

open FormalRV.Descent.Passes FormalRV.Descent
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- **The printed artifact meets the source's specification**, within the synthesis budget
of its instantiation, at every fuel whose footprint fits the layout. -/
theorem endpoint_spec {gs : GadgetEnv} {policy : Synthesis.Policy}
    {eps : Synthesis.Request → ℝ} {genvC : PPMGadgetEnv} {ae : ArrEnv}
    {dim D Bmax Rmax ab mb ma : Nat} {env : VarEnv} {c : Circ} {T : QParamPPMAST}
    (hE : Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T)
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {ctx : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 c Cs → SemanticAt b de fuel ctx dim Cs)
    (f F sites r : Nat)
    (hfit : groundFit policy (printedLib genvC) f F ae ab mb ma env (printed T) = some (sites, r))
    (hB : sites ≤ Bmax) (hR : r ≤ Rmax) :
    ∃ (actual : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy (printedLib genvC) f F ae dim ab mb ma env (printed T) = some actual ∧
      inst (printedLib genvC) ae f env (printed T) = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt b de fuel ctx dim D (pool ma mb (mb + r)) ε actual := sorry

end

section

open FormalRV.Compile.Passes FormalRV.Compile
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State)
open FormalRV.Compile.AddressedPauliMatrix (Density)
variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat} {sums : String → Option GSum} {rd : String → List String}

/-- **The compiled `.qec` program implements the source `.qppm` program** (fragment): the
family-table theorem at the one-family table. -/
theorem compile_sound (hM : M.Laws) (E : Encoding M fam dc lw k) (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadget fam k π.eligible g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums rd vgs qgs) (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBody fam k π.eligible p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (cur : Cursors) {C : IdxExpr} {Γ' : LState} {mir : List CReg}
    (hlays : Lays fam π nchecks sums C [] ⟨cur, [], [], 0, mir⟩ v q Γ')
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hok : LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) q)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := sorry

end

section

open FormalRV.Compile.Passes.LayoutM FormalRV.Compile.Passes FormalRV.Compile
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
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := sorry

end

section

open FormalRV.Compile.Passes.Link FormalRV.Compile.Passes FormalRV.Compile
open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.QParamPPM.CczTeleport (rv)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Descent.Passes
open FormalRV.Compile
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.Passes.Layout (dataWiring)
variable {L : Layout}
variable {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv} {env : VarEnv}
  {p : QParamPPMAST} {b : SpecBlock} {de : DefEnv} {fl : Nat} {ctx : Ctx} {r : Nat} {ε : ℝ}
open FormalRV.Compile.Passes.Select FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Env run codeModel)
open FormalRV.QParamQEC.Syntax (CodeBlock Gadget Prog)

/-- **The compiled `.qec` program meets the source's contract.**  A printed `.qppm` program that
meets a specification up to `ε`, and a printed `.qec` program that `validateProgram` accepts for it,
run on the encoding of a clean input meeting `assumes`: the physical branches `T` simulate branches
`S` whose sum, on data and records, is within `ε` of a state meeting `ensures` and `outcomes`. -/
theorem compiled_contract {code : CodeBlock} (c : CertifiedCodeBlock.Certificate code)
    (hk : 0 < code.k) (cd ca : Nat) {dim D ab mb ma : Nat} {fam : String}
    (hfam : fam ≠ "LogicalAncilla") {π : Protocol} (hR : 0 < π.rounds) {qgs : List Gadget}
    {body : Prog}
    (hE : Emitted (blockLayout code cd ca dim D ab mb ma) policy genv f F ae env p b de fl ctx r ε)
    (hvalid : validateProgram fam π code.stabs.length code.k genv p qgs body = true)
    {fuel : Nat} (hf : f ≤ fuel)
    (hfuel : programFuel fam π code.stabs.length code.k genv p env ae ≤ fuel)
    (hops : operandsB (code.k * cd) (code.k * (cd + ca)) code.k fam genv p env ae fuel π.eligible =
    true) (hq : qokB (codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd))
      (encDeliverB (code.k * (cd + ca)) (code.k * cd) code.k) qgs fuel
      (qenv { env := env, aenv := ae, base := 0 }) body = true)
    {ρ : DensityMat dim} (hv : ValidState ρ) (ha : StateAssertionHolds de fl ctx dim b.assumes ρ)
    (hρ : CleanStart (blockLayout code cd ca dim D ab mb ma) ρ) (r₀ y : Nat → Bool) :
    ∃ Γ' S T,
      (run (codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
            (encDeliver (BlockRegister.certificate c.block (cd + ca)).matrix (code.k * cd) code.k))
          qgs fuel (qenv { env := env, aenv := ae, base := 0 }) body
          ⟨encoded (multiBlock c cd ca fam)
            (input (blockLayout code cd ca dim D ab mb ma) ρ).quantum,
            r₀, y, .idle, fun _ _ ↦ false⟩ = .ok T ∧
        Layout.Sim (multiBlock c cd ca fam) (qenv { env := env, aenv := ae, base := 0 }) Γ' S T) ∧
      ∃ σ, ValidState σ ∧ SemanticPost b de fl ctx dim σ ∧
        DClose D ε (placed (blockLayout code cd ca dim D ab mb ma) S) σ := sorry

end

end FormalRV.Headline.Compiler
