import FormalRV.Compile.Passes.Validate.Validate

/-!
# Validation against a renamed program given as data

`validateHygienic` renames the source as R1 does (`Hygiene.normalize`) and checks the renaming
(`Hygiene.hygieneOK`), both inside the check.  The soundness proof uses neither the renaming
function nor the read map `Hygiene.readsOf`: `Hygiene.eval_alpha` holds for any renamed
program the α-check accepts under any read map closed over the source gadgets.  So both can be
given as data, as the summaries are (`validateProgramWith`): a kernel check then reads them as
literals instead of recomputing them, and checks the renaming gadget by gadget.

* `hygieneOKWith Rd gs gs' p p'`: `Hygiene.hygieneOK` with the read map `Rd`;
  `eval_hygieneWith`: an accepted renaming runs exactly as the original.
* `validateRenamedWith`, `compile_sound_renamedWith`: the whole program, renamed to `gs'`,
  `p'` and validated against the summaries `entries`, implements the source as written.
* `validateLibraryRenamedWith`, `compile_sound_library_renamedWith`: the same for a library.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval LeafAlgebra Context)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Desugar (freshPlacements)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State)
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-- `Hygiene.hygieneOK` with the read map `Rd` given. -/
def hygieneOKWith (Rd : Hygiene.SReads) (gs gs' : PPMGadgetEnv) (p p' : QParamPPMAST) : Bool :=
  gs'.length == gs.length && Hygiene.readsClosedB Rd.get gs &&
    (gs.zip gs').all (fun q ↦ Hygiene.gadgetOK Rd.get q.1 q.2) && Hygiene.alphaB Rd.get [] p p'

/-- **A renaming the check accepts runs exactly as the original**, at every call budget and
from every context, whatever the read map. -/
theorem eval_hygieneWith {α : Type*} (leaf : LeafAlgebra α) (hleaf : Hygiene.RespectsRen leaf)
    {Rd : Hygiene.SReads} {gs gs' : PPMGadgetEnv} {p p' : QParamPPMAST}
    (h : hygieneOKWith Rd gs gs' p p' = true) (fuel : Nat) (ctx : Context) :
    eval leaf gs' fuel ctx p' = eval leaf gs fuel ctx p := by
  simp only [hygieneOKWith, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hl, hcl⟩, hok⟩, hp⟩ := h
  exact Hygiene.eval_alpha leaf hleaf _ gs gs' hl hcl hok fuel p p' [] ctx ctx hp rfl
    (fun _ _ ↦ rfl) ⟨rfl, rfl, fun _ _ ↦ rfl⟩

/-- Translation validation of the source `gs`, `p` through the renamed program `gs'`, `p'`
(the renaming checked under the read map `Rd`), against the summaries `entries`. -/
def validateRenamedWith (fam : String) (π : Protocol) (nchecks k : Nat) (Rd : Hygiene.SReads)
    (gs : PPMGadgetEnv) (p : QParamPPMAST) (gs' : PPMGadgetEnv) (p' : QParamPPMAST)
    (entries : List (String × GSum)) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  hygieneOKWith Rd gs gs' p p' && validateProgramWith fam π nchecks k gs' entries p' qgs body

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat}

/-- **The whole program through a given renaming**, as `compile_sound_hygienic`: the printed
body, run on the encoded input, simulates the source as written. -/
theorem compile_sound_renamedWith (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {Rd : Hygiene.SReads} {gs : PPMGadgetEnv} {p : QParamPPMAST} {gs' : PPMGadgetEnv}
    {p' : QParamPPMAST} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateRenamedWith fam π nchecks k Rd gs p gs' p' entries qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling fam k π.eligible entries p') ≤ fuel)
    (hok : ∀ vgs v, frontGadgets fam k π.eligible gs' = some vgs →
      frontBody fam k π.eligible p' = some v →
      LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  simp only [validateRenamedWith, Bool.and_eq_true] at hvalid
  rw [← eval_hygieneWith _ (Hygiene.sourceLeaf_respects dc lw) hvalid.1]
  exact compile_sound_programWith hM E hfam hchecks hR hk hvalid.2 fuel env aenv hfuel hok hq
    R src r y

/-- The gadget half of `hygieneOKWith`: the renamed gadgets are α-variants of the originals. -/
def gadgetsHygienicWith (Rd : Hygiene.SReads) (gs gs' : PPMGadgetEnv) : Bool :=
  gs'.length == gs.length && Hygiene.readsClosedB Rd.get gs &&
    (gs.zip gs').all (fun q ↦ Hygiene.gadgetOK Rd.get q.1 q.2)

/-- A library through the renamed gadgets `gs'`, against the summaries `entries`. -/
def validateLibraryRenamedWith (fam : String) (π : Protocol) (nchecks k : Nat)
    (Rd : Hygiene.SReads) (gs gs' : PPMGadgetEnv) (entries : List (String × GSum))
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  gadgetsHygienicWith Rd gs gs' && validateLibraryWith fam π nchecks k gs' entries qgs

/-- **A library through a given renaming implements its source**, as
`compile_sound_library_hygienic`: every client program the α-check accepts against itself runs
the same against the renamed gadgets, and the printed gadgets implement the renamed ones. -/
theorem compile_sound_library_renamedWith (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {Rd : Hygiene.SReads} {gs gs' : PPMGadgetEnv} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibraryRenamedWith fam π nchecks k Rd gs gs' entries qgs = true) :
    (∀ p : QParamPPMAST, Hygiene.alphaB Rd.get [] p p = true → ∀ fuel ctx,
      eval (CanonicalPreparation.sourceLeaf dc lw) gs' fuel ctx p =
        eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p) ∧
    ∃ c : Certificate, c.entries = entries ∧ frontGadgets fam k π.eligible gs' = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (dc := dc) (lw := lw) (k := k) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOK dc lw k P c.vgs n) (QCallOK M qgs n)
        (sums := sumsOf c.entries) (fam := fam) n := by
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
def bodyLaid (fam : String) (π : Protocol) (nchecks k : Nat) (sums : String → Option GSum)
    (C : FormalRV.QEC.Parametric.IdxExpr) (p : QParamPPMAST) :
    Option FormalRV.QParamQEC.Syntax.Prog :=
  (frontBody fam k π.eligible p).bind fun v ↦
    (derive fam π nchecks sums C [] ⟨zeroCursors, [], [], 0, π.mirror⟩ 0 v).map (·.1)

/-- `validateBody` without the conversion. -/
def validateBodyCore (fam : String) (π : Protocol) (nchecks k : Nat)
    (sums : String → Option GSum) (C : FormalRV.QEC.Parametric.IdxExpr) (p : QParamPPMAST) :
    Bool :=
  match frontBody fam k π.eligible p with
  | none => false
  | some v =>
      match derive fam π nchecks sums C [] ⟨zeroCursors, [], [], 0, π.mirror⟩ 0 v with
      | none => false
      | some _ => freshPlacements p && reservedFree p

theorem validateBody_of_core {fam : String} {π : Protocol} {nchecks k : Nat}
    {sums : String → Option GSum} {C : FormalRV.QEC.Parametric.IdxExpr} {p : QParamPPMAST}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (hc : validateBodyCore fam π nchecks k sums C p = true)
    (hb : ∀ q, bodyLaid fam π nchecks k sums C p = some q → Conv.conv q body = true) :
    validateBody fam π nchecks k sums C p body = true := by
  unfold validateBodyCore at hc
  unfold validateBody
  unfold bodyLaid at hb
  rcases hv : frontBody fam k π.eligible p with _ | v
  · simp [hv] at hc
  rcases hd : derive fam π nchecks sums C [] ⟨zeroCursors, [], [], 0, π.mirror⟩ 0 v with
    _ | ⟨q, Γ, n⟩
  · simp [hv, hd] at hc
  simp only [hv, hd, Bool.and_eq_true] at hc ⊢
  simp only [hv, hd, Option.bind_some, Option.map_some] at hb
  exact ⟨hc, hb q rfl⟩

end FormalRV.Compile.Passes
