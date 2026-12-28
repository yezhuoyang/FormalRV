import FormalRV.Compile.Passes.Validate.ValidateRenamed
import FormalRV.Compile.Passes.Validate.ValidateM

/-!
# Validation against a renamed program given as data, over a family table

The multi-family form of `FormalRV/Compile/Passes/Validate/ValidateRenamed.lean`: the same lemmas
over a family table.

`validateRenamedWith` and `compile_sound_renamedWith` over the layout `L`, `sel`, `μ`, the families
`fams` and one protocol per target (`π : ProtocolM`); the library form; the program body in parts
(`validateBodyCore`, `bodyLaid`, `validateBody_of_core`).  The renaming checks (`hygieneOKWith`,
`gadgetsHygienicWith`) do not mention the layout and are those of the single-family chain.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL
  PLayout PFam FusedGate Trio phiF phiO phiL toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.Passes.QecSemantics (FanOK FCallOK)
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.QParamQEC.Syntax (Formal Prog)
open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.QParamPPM.Instrument (LeafAlgebra Context)

/-- Translation validation of the source `gs`, `p` through the renamed program `gs'`, `p'`
(the renaming checked under the read map `Rd`), against the summaries `entries`. -/
def validateRenamedWith (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (Rd : Hygiene.SReads)
    (gs : PPMGadgetEnv) (p : QParamPPMAST) (gs' : PPMGadgetEnv) (p' : QParamPPMAST)
    (entries : List (String × GSum)) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  hygieneOKWith Rd gs gs' p p' && validateProgramWith fams π ck L sel μ gs' entries p' qgs body

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
    {dc lw k : Nat}
  {π : ProtocolM} {ck : String → Nat} {L : FamLayout} {sel : Chooser} {μ : String → Mode}

/-- **The whole program through a given renaming**, as `compile_sound_hygienic`: the printed
body, run on the encoded input, simulates the source as written. -/
theorem compile_sound_renamedWith (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {Rd : Hygiene.SReads} {gs : PPMGadgetEnv} {p : QParamPPMAST} {gs' : PPMGadgetEnv}
    {p' : QParamPPMAST} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateRenamedWith fams π ck L sel μ Rd gs p gs' p' entries qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling L sel μ π.base.eligible entries p') ≤ fuel)
    (hok : ∀ vgs v, frontGadgets L sel μ π.base.eligible gs' = some vgs →
      frontBodyPL L sel μ π.base.eligible p' = some v →
      LeavesOK N dc lw (CallOKs (sumsOf entries) N dc lw env vgs fuel)
        { env := env, aenv := aenv, base := 0 } v)
    (hinfam : InFamilies L sel N dc μ (desugared gs') fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p'))
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  simp only [validateRenamedWith, Bool.and_eq_true] at hvalid
  rw [← eval_hygieneWith _ (Hygiene.sourceLeaf_respects dc lw) hvalid.1]
  exact compile_sound_programWith hM E hfams hchecks hR hk hvalid.2 fuel env aenv hfuel hok hinfam
    hq hfan R src r y

/-- A library through the renamed gadgets `gs'`, against the summaries `entries`. -/
def validateLibraryRenamedWith (fams : List String) (π : ProtocolM) (ck : String → Nat)
    (L : FamLayout) (sel : Chooser) (μ : String → Mode)
    (Rd : Hygiene.SReads) (gs gs' : PPMGadgetEnv) (entries : List (String × GSum))
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  gadgetsHygienicWith Rd gs gs' && validateLibraryWith fams π ck L sel μ gs' entries qgs

/-- **A library through a given renaming implements its source**, as
`compile_sound_library_hygienic`: every client program the α-check accepts against itself runs
the same against the renamed gadgets, and the printed gadgets implement the renamed ones. -/
theorem compile_sound_library_renamedWith (hM : M.Laws) (E : Encoding M N dc lw k)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {Rd : Hygiene.SReads} {gs gs' : PPMGadgetEnv} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibraryRenamedWith fams π ck L sel μ Rd gs gs' entries qgs = true) :
    (∀ p : QParamPPMAST, Hygiene.alphaB Rd.get [] p p = true → ∀ fuel ctx,
      eval (CanonicalPreparation.sourceLeaf dc lw) gs' fuel ctx p =
        eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p) ∧
    ∃ c : Certificate, c.entries = entries ∧ frontGadgets L sel μ π.base.eligible gs' = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (N := N) (dc := dc) (lw := lw) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOKs (sumsOf c.entries) N dc lw P c.vgs n)
        (QCallOK M qgs n)
        (FCallOK M (wireOf N dc lw k) qgs n) (sums := sumsOf c.entries) (fams := fams) n := by
  simp only [validateLibraryRenamedWith, Bool.and_eq_true] at hvalid
  refine ⟨fun p hp fuel ctx ↦ eval_hygieneWith (Rd := Rd) _ (Hygiene.sourceLeaf_respects dc lw) ?_
    fuel ctx,
    compile_sound_libraryWith hM E hchecks hR hk hvalid.2⟩
  have e : hygieneOKWith Rd gs gs' p p =
      (gadgetsHygienicWith Rd gs gs' && Hygiene.alphaB Rd.get [] p p) := rfl
  rw [e, hvalid.1, hp]
  rfl

/-! ## The program body in parts

A large program body is checked as its layout (`validateBodyCore`) and its conversion to the
printed body, which a kernel check then splits into chunks. -/

/-- The laid-out program body. -/
def bodyLaid (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (sums : String → Option GSum)
    (C : FormalRV.QEC.Parametric.IdxExpr) (p : QParamPPMAST) :
    Option FormalRV.QParamQEC.Syntax.Prog :=
  (frontBodyPL L sel μ π.base.eligible p).bind fun v ↦
    (derive fams π ck sums C [] ⟨zeroCursors, [], [], 0, π.base.mirror⟩ 0 v).map (·.1)

/-- `validateBody` without the conversion. -/
def validateBodyCore (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode)
    (sums : String → Option GSum) (C : FormalRV.QEC.Parametric.IdxExpr) (p : QParamPPMAST) :
    Bool :=
  match frontBodyPL L sel μ π.base.eligible p with
  | none => false
  | some v =>
      match derive fams π ck sums C [] ⟨zeroCursors, [], [], 0, π.base.mirror⟩ 0 v with
      | none => false
      | some _ => freshPlacements p && reservedFree p

theorem validateBody_of_core {fams : List String} {π : ProtocolM} {ck : String → Nat}
    {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {sums : String → Option GSum} {C : FormalRV.QEC.Parametric.IdxExpr} {p : QParamPPMAST}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (hc : validateBodyCore fams π ck L sel μ sums C p = true)
    (hb : ∀ q, bodyLaid fams π ck L sel μ sums C p = some q → Conv.conv q body = true) :
    validateBodyM fams π ck L sel μ sums C p body = true := by
  unfold validateBodyCore at hc
  unfold validateBodyM
  unfold bodyLaid at hb
  rcases hv : frontBodyPL L sel μ π.base.eligible p with _ | v
  · simp [hv] at hc
  rcases hd : derive fams π ck sums C [] ⟨zeroCursors, [], [], 0, π.base.mirror⟩ 0 v with
    _ | ⟨q, Γ, n⟩
  · simp [hv, hd] at hc
  simp only [hv, hd, Bool.and_eq_true] at hc ⊢
  simp only [hv, hd, Option.bind_some, Option.map_some] at hb
  exact ⟨hc, hb q rfl⟩

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean validateBody_of_core
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_renamedWith
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_library_renamedWith
