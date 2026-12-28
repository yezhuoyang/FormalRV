import FormalRV.Compile.Passes.FrontPasses
import FormalRV.Compile.Passes.Layout.LayoutCall
import FormalRV.Compile.Passes.Layout.LayoutDerive
import FormalRV.Compile.Passes.SingleFamily.SingleFamilyFull

/-!
# `.qppm` → `.qec`, end to end

`compile_sound` is the one-family instance of the family-table theorem
`LayoutM.compile_sound_frontPasses`, which composes the three proved passes:

* L3 desugar (`Desugar.eval_sound`);
* L4 select (`Select.soundL`), composed with L3 and the optional passes in `Select.front_soundPL`;
* L5 layout (`LayoutM.run_sound`, calls included).

The one-family table is `fams = [fam]`, `N = Select.singlePoint fam k dc`, `ProtocolM.single π` and
`ck = fun _ ↦ nchecks`; the transfer lemmas are in `SingleFamily/SingleFamily.lean` and
`SingleFamily/SingleFamilyFull.lean`.

The QEC program `q` runs under the per-statement QEC semantics with the declared code's model
on an encoded state `V R V† ⊗ |0⟩`, where `R` is a state of the extended logical register: the
data wires, then every logical-ancilla block.  The source program `p` runs under the source
semantics (`Instrument.eval`, canonical density algebra) on the view of `R` before any
preparation (`dataWiring`): the data wires, with every source ancilla port `|0⟩`; with no
ports it is `R` itself (`dataWiring_full`).  At a call budget above the program's rank ceiling,
both runs succeed, and the QEC branches have the mixture of branches related
one-to-one to the source branches, in the source's outcome order.  In each related pair:

* the physical state encodes an extended state whose view, through the wiring of source ports to
  logical-ancilla blocks at that point, is the source state;
* the seam is idle;
* every live source record equals the parity of its band.

The fragment is the one L5 covers: sequence, surgery measurement, frame, conditional frame, runtime
guard, parameter branch, ascending and descending loops, calls and preparations, with data and port
operands. Rotations are outside it. The data family must differ from the logical-ancilla family.
Two obligations remain at the parameter point: the source operands and ports fit the register
(`LeavesOK`), and the printed program's operands are represented and its deliveries provided by the
model (`QOK`).  With gadgets: every gadget layout is summarised (`GadgetsLaid`), gadget bodies
mention only their formals, the data base and the globals their cones read (`VClosed R`), and no
formal or loop binder is a name read below it.

`compile_sound_conv` transfers the conclusion to any program that converts from the rules'
output (`Conv.conv`): the compiler's printed program, read back from its `.qec` file.
`compile_sound_derive` needs no derivation: the layout function `Layout.derive` computes one.
`validateBody` is the decidable translation validation of a body, and
`compile_sound_validate` its end-to-end consequence.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes

open FormalRV.QParam.GateLang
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
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  have hg' : List.Forall₂ (fun g vg ↦ frontGadgetPL (singleLayout fam k dc) (fun _ _ ↦ some fam)
      (singleModes fam) π.eligible g = some vg ∧ freshPlacements g.body = true ∧
        reservedFree g.body = true) gs vgs := by
    refine List.Forall₂.imp (fun g vg hh ↦ ?_) hg
    rwa [LayoutM.frontGadgetPL_single]
  have hv' : frontBodyPL (singleLayout fam k dc) (fun _ _ ↦ some fam) (singleModes fam)
      π.eligible p = some v := by rw [LayoutM.frontBodyPL_single]; exact hv
  have hfan : QecSemantics.FanOK M (LayoutM.wireOf (singlePoint fam k dc) dc lw k)
      (QecSemantics.FCallOK M (LayoutM.wireOf (singlePoint fam k dc) dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) q :=
    LayoutM.lays_single_fanOK hlays M _ _ (LayoutM.fcallOK_single hlaid M _ fuel) _
  obtain ⟨S, T, h1, h2, h3⟩ := LayoutM.compile_sound_frontPasses (fams := [fam]) (ck :=
      fun _ ↦ nchecks)
    (πm := LayoutM.ProtocolM.single π) (L := singleLayout fam k dc) (sel := fun _ _ ↦ some fam)
    (μ := singleModes fam) (N := singlePoint fam k dc) hM (LayoutM.Encoding.ofSingle E)
    (fun F hF ↦ by rw [List.mem_singleton.mp hF]; exact hfam) hchecks hR hk hg'
    (LayoutM.gadgetsLaid_single hlaid) hclosed hRg fuel p v q hv' hfresh hfree cur
    (LayoutM.lays_of_single hlays) hbind env aenv
    (inFam_single_global fam k dc _ fuel _ [] _ _)
    (LayoutM.leavesOK_singleF (LayoutM.callOKs_single hlaid fuel) v _ (LayoutM.lays_inFamF hlays)
      hok) hq hfan hC R src r y
  exact ⟨S, T, h1, h2, LayoutM.sim_single E h3⟩

theorem run_conv {d : Type*} [Fintype d] [DecidableEq d] (M : Model d)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) (env : Env)
    {q q' : FormalRV.QParamQEC.Syntax.Prog} (hc : Conv.conv q q' = true) (s : State d)
    {T : List (State d)} (h : run M qgs fuel env q s = .ok T) :
    run M qgs fuel env q' s = .ok T := by
  rw [run_eq] at h ⊢
  exact Conv.conv_sound M _ (qcallAlg_respects M qgs fuel) hc env s T h

/-- **The printed program**: the conclusion holds for every program that converts from the
rules' output. -/
theorem compile_sound_conv (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadget fam k π.eligible g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums rd vgs qgs) (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q q' : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBody fam k π.eligible p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (cur : Cursors) {C : IdxExpr} {Γ' : LState} {mir : List CReg}
    (hlays : Lays fam π nchecks sums C [] ⟨cur, [], [], 0, mir⟩ v q Γ')
    (hconv : Conv.conv q q' = true)
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hok : LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) q')
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q'
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  obtain ⟨S, T, hS, hT, hsim⟩ := compile_sound hM E hfam hchecks hR hk hg hlaid hclosed hRg fuel p
    v q hv hfresh hfree cur hlays hbind env aenv hok
    (qok_conv (qcallOK_respects M qgs fuel) hconv hq) hC R src r y
  exact ⟨S, T, hS, run_conv M qgs fuel _ hconv _ hT, hsim⟩

/-- **Certification by computation**: when the layout function succeeds and its output
converts to the printed program, the printed program implements the source. -/
theorem compile_sound_derive (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadget fam k π.eligible g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums rd vgs qgs) (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q q' : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBody fam k π.eligible p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    {C : IdxExpr} {Γ' : LState} {n' : Nat} {mir : List CReg}
    (hderive : derive fam π nchecks sums C [] ⟨zeroCursors, [], [], 0, mir⟩ 0 v = some (q, Γ', n'))
    (hconv : Conv.conv q q' = true)
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hok : LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) q')
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q'
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_conv hM E hfam hchecks hR hk hg hlaid hclosed hRg fuel p v q q' hv hfresh hfree
    zeroCursors (derive_sound fam π nchecks sums C v [] _ 0 q Γ' n' hderive) hconv hbind env
    aenv hok hq hC R src r y

/-- **Translation validation of one program body**, as a decidable check: select, lay out
with `derive`, and convert to the printed body. -/
def validateBody (fam : String) (π : Protocol) (nchecks k : Nat) (sums : String → Option GSum)
    (C : IdxExpr) (p : QParamPPMAST) (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  match frontBody fam k π.eligible p with
  | none => false
  | some v =>
      match derive fam π nchecks sums C [] ⟨zeroCursors, [], [], 0, π.mirror⟩ 0 v with
      | none => false
      | some (q, _, _) => freshPlacements p && reservedFree p && Conv.conv q body

theorem validateBody_spec {fam : String} {π : Protocol} {nchecks k : Nat}
    {sums : String → Option GSum} {C : IdxExpr} {p : QParamPPMAST}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (h : validateBody fam π nchecks k sums C p body = true) :
    ∃ v q Γ' n', frontBody fam k π.eligible p = some v ∧
      derive fam π nchecks sums C [] ⟨zeroCursors, [], [], 0, π.mirror⟩ 0 v = some (q, Γ', n') ∧
      freshPlacements p = true ∧ reservedFree p = true ∧ Conv.conv q body = true := by
  unfold validateBody at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · cases h
    · rename_i q Γ' n' hd
      simp only [Bool.and_eq_true] at h
      exact ⟨v, q, Γ', n', hv, hd, h.1.1, h.1.2, h.2⟩

/-- **A validated body implements its source**: the printed program, run against the code
model on the encoded input, simulates the source program. -/
theorem compile_sound_validate (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadget fam k π.eligible g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fam π nchecks sums rd vgs qgs) (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (body : FormalRV.QParamQEC.Syntax.Prog) {C : IdxExpr}
    (hvalid : validateBody fam π nchecks k sums C p body = true)
    (env : VarEnv) (aenv : ArrEnv)
    (hsel : ∀ v, frontBody fam k π.eligible p = some v →
      (∀ x ∈ vbinders v, x ∉ vbelow rd v) ∧
      LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  obtain ⟨v, q, Γ', n', hv, hd, hfresh, hfree, hconv⟩ := validateBody_spec hvalid
  obtain ⟨hbind, hok⟩ := hsel v hv
  exact ⟨Γ', compile_sound_derive hM E hfam hchecks hR hk hg hlaid hclosed hRg fuel p v q body hv
    hfresh hfree hd hconv hbind env aenv hok hq hC R src r y⟩

end FormalRV.Compile.Passes
