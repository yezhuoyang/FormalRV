import FormalRV.Compile.Passes.Layout.LayoutSplitValidate
import FormalRV.Compile.Passes.Layout.LayoutSplit
import FormalRV.Compile.Passes.Layout.LayoutSplitM
import FormalRV.Compile.Passes.Validate.ValidateM
import FormalRV.Compile.Passes.Layout.LayoutCallS

/-!
# Translation validation through S6 and S7, over a family table

The multi-family form of `FormalRV/Compile/Passes/Layout/LayoutSplitValidate.lean`: the same lemmas over a family table.

`validateProgramSplit` is `validateProgram` with L5 run as its two stages, over the layout `L`, `sel`, `μ`,
the families `fams` and one protocol per target (`π : ProtocolM`); `compile_sound_program_split` concludes what
`compile_sound_program` concludes.  The program-level theorems take the point check (`InFamilies`) and the
operand obligation of the summarised gadgets (`CallOKs`), as `ValidateM`.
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
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State)
open FormalRV.QParamQEC.Syntax (Formal Prog)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.Compile.Passes.Resolve (Def DEntry RSum RRec RState)
open FormalRV.Compile.Passes.Allocate (Interp ASum AState)
open FormalRV.Compile.Passes.Bridge (toLState combine SumAgree SumsAgree)
open FormalRV.Compile.Passes.Split (Table baseInterp interpOf)
open FormalRV.Compile.Passes.SplitValidate (SEntry toG rsumsOf asumsOf famsOf agreeB sumAgree_of find_toG
  sumsAgree_of)

section conv

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout} {dc lw k : Nat}
  {πm : ProtocolM} {ck : String → Nat} {sums : String → Option GSum} {rd : String → List String}
  {L : FamLayout} {sel : Chooser} {μ : String → Mode}

/-- **A layout followed by the conversion to the printed body**: `compile_soundMP` for a printed body `q'` convertible from
the laid-out `q`. -/
theorem compile_sound_convM (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < πm.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadgetPL L sel μ πm.base.eligible g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : GadgetsLaid fams πm ck sums rd vgs qgs) (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q q' : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBodyPL L sel μ πm.base.eligible p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (cur : Cursors) {C : IdxExpr} {Γ' : LState} {mir : List CReg}
    (hlays : Lays fams πm ck sums C [] ⟨cur, [], [], 0, mir⟩ v q Γ')
    (hconv : Conv.conv q q' = true)
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hinfam : InFamilies L sel N dc μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p))
    (hok : LeavesOK N dc lw (CallOKs sums N dc lw env vgs fuel)
      { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) q')
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) q')
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q'
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  obtain ⟨S, T, hS, hT, hsim⟩ := compile_soundMP hM E hfams hchecks hR hk hg hlaid hclosed hRg fuel p
    v q hv hfresh hfree cur hlays hbind env aenv hinfam hok
    (qok_conv (qcallOK_respects M qgs fuel) hconv hq)
    (fanOK_conv M _ (fcallOK_respects M _ qgs fuel) hconv hfan) hC R src r y
  exact ⟨S, T, hS, run_conv M qgs fuel _ hconv _ hT, hsim⟩

end conv

/-! ## §1. One unit through both stages -/

variable (fams : List String) (π : ProtocolM) (ck : String → Nat)

/-- A unit laid out by S6 then S7, from no bindings and zero cursors: the printed program, the
merged final state, and both stages' final states and the interpretation. -/
def layUnit (rsums : String → Option RSum) (asums : String → Option ASum) (C : IdxExpr)
    (mir : List CReg) (v : VProg) : Option (Prog × LState × RState × AState × Interp) :=
  match resolve fams rsums C π.base.eligible.readout [] ⟨[], [], mir, 0⟩ 0 v with
  | none => none
  | some (r, Δ', _) =>
      match collect π ck asums baseInterp Table.empty ⟨zeroCursors, 0⟩ r with
      | none => none
      | some (_, t) =>
          match alloc fams π ck asums baseInterp t ⟨zeroCursors, 0⟩ r with
          | none => none
          | some (q, Γ') =>
              some (q, toLState (interpOf asums baseInterp t) Γ' Δ', Δ', Γ',
                interpOf asums baseInterp t)

theorem layUnit_sound {sums : String → Option GSum} {rsums : String → Option RSum}
    {asums : String → Option ASum} (hS : SumsAgree sums rsums asums) {C : IdxExpr}
    {mir : List CReg} {v : VProg} {q : Prog} {L : LState} {Δ' : RState} {Γ' : AState}
    {I : Interp} (h : layUnit fams π ck rsums asums C mir v = some (q, L, Δ', Γ', I)) :
    Lays fams π ck sums C [] ⟨zeroCursors, [], [], 0, mir⟩ v q L := by
  unfold layUnit at h
  split at h
  · cases h
  · rename_i r Δr n hr
    split at h
    · cases h
    · rename_i Γc t _
      split at h
      · cases h
      · rename_i q' Γa ha
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        have hR := resolve_sound fams rsums C π.base.eligible.readout v [] _ 0 r _ n hr
        have hA := alloc_sound fams π ck asums baseInterp t r _ _ _ ha
        exact lays_of_resolves (πm := π) (ck := ck) hS (interpOf asums baseInterp t) hR hA

/-! ## §2. Summaries from both stages -/

/-- A self-recursive gadget's two summaries (`recursiveSummary`, split). -/
def recursiveSplit (acc : List SEntry) (vg : VGadget) (sites : List (List IdxExpr × IdxExpr)) :
    Option SEntry :=
  match rankFormal vg.params sites with
  | none => none
  | some r =>
      let rstub (pb : List IdxExpr) : RSum :=
        ⟨vg.params, [], [], π.base.mirror, acc.length + 1, .var r, some ⟨r, sites.length, pb⟩⟩
      let astub (pb : List IdxExpr) (L : Cursors) : ASum :=
        ⟨vg.params, zeroCursors, 0, baseInterp, [], some ⟨r, sites.length, L, pb⟩⟩
      let lay (pb : List IdxExpr) (L : Cursors) :=
        layUnit fams π ck (rsumsOf (acc ++ [(vg.name, rstub pb, astub pb L)]))
          (asumsOf (acc ++ [(vg.name, rstub pb, astub pb L)])) (rstub pb).ceiling π.base.mirror vg.body
      let attempt (pb : List IdxExpr) : Option SEntry :=
        match lay pb zeroCursors with
        | none => none
        | some (_, Lp, _, _, _) =>
            match lay pb (cCursors Lp.cur) with
            | none => none
            | some (_, _, Δf, Γf, If) =>
                some (vg.name,
                  ⟨vg.params, Δf.recs, Δf.ports, Δf.mirror, acc.length + 1, .var r,
                    some ⟨r, sites.length, pb⟩⟩,
                  ⟨vg.params, Γf.cur, Γf.blk, If, famsOf Δf.recs,
                    some ⟨r, sites.length, cCursors Lp.cur, pb⟩⟩)
      match attempt [] with
      | some e => if Resolve.pbarOK [] e.2.1.ports then some e else attempt [.var "*"]
      | none => attempt [.var "*"]

/-- One gadget's two summaries. -/
def summarySplit (acc : List SEntry) (vg : VGadget) : Option SEntry :=
  let sites := selfSites vg.name vg.body
  if sites.isEmpty then
    let depth := ce (depthOf (sumsOf (acc.map toG)) vg.body)
    match layUnit fams π ck (rsumsOf acc) (asumsOf acc) (.add (.lit (acc.length + 1)) depth)
        π.base.mirror vg.body with
    | none => none
    | some (_, _, Δf, Γf, If) =>
        some (vg.name, ⟨vg.params, Δf.recs, Δf.ports, Δf.mirror, acc.length + 1, depth, none⟩,
          ⟨vg.params, Γf.cur, Γf.blk, If, famsOf Δf.recs, none⟩)
  else recursiveSplit fams π ck acc vg sites

/-- Every gadget's summaries, in call order (`summaries`). -/
def summariesSplit (vgs : List VGadget) : Nat → List SEntry → List SEntry
  | 0, acc => acc
  | fuel + 1, acc =>
      match vgs.find? (fun vg ↦ !(acc.any (·.1 == vg.name)) &&
          (vcalls vg.body).all (fun h ↦ h == vg.name || acc.any (·.1 == h))) with
      | none => acc
      | some vg =>
          match summarySplit fams π ck acc vg with
          | none => acc
          | some e => summariesSplit vgs fuel (acc ++ [e])

/-! ## §3. Checking the summaries -/

/-- `checkGadget`, with the gadget laid out by S6 then S7. -/
def checkGadgetSplit (entries : List SEntry) (R : String → List String) (vgs : List VGadget)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (g : String) (sg : GSum) : Bool :=
  match vgs.find? (fun h ↦ h.name == g), qgs.find? (fun h ↦ h.gname == g) with
  | some vg, some qg =>
      decide (vg.params = sg.params) && goodFormalsB fams qg.gformals sg.params &&
      (match layUnit fams π ck (rsumsOf entries) (asumsOf entries) sg.ceiling sg.finish.mirror
          vg.body with
       | some (q, L, _, _, _) => KEq.lstate L sg.finish && Conv.conv q qg.gbody
       | none => false) &&
      sg.params.all (fun x ↦ !baseNames.contains x && !(R g).contains x) &&
      (vbinders vg.body).all (fun x ↦ !(vbelow R vg.body).contains x) &&
      sg.params.all (fun x ↦ !(vbelow R vg.body).contains x) &&
      sg.finish.freeVars.all (fun x ↦ sg.params.contains x || x == rvDatabase || (R g).contains x) &&
      (sg.depth.freeVars []).all (fun x ↦ sg.params.contains x || x == rvDatabase ||
        (R g).contains x) &&
      (match sg.recur with
       | none => true
       | some ri => recOK sg ri (selfSites g vg.body) && ri.solved.freeVars.all (scopedB sg (R g)) &&
           pbarOK ri.pbar sg.finish.ports)
  | _, _ => false

def checkGadgetsSplit (entries : List SEntry) (R : String → List String) (vgs : List VGadget)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  entries.all agreeB &&
    (entries.map toG).all fun e ↦ checkGadgetSplit fams π ck entries R vgs qgs e.1 e.2

theorem checkGadgetsSplit_sound {entries : List SEntry} {R : String → List String}
    {vgs : List VGadget} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (h : checkGadgetsSplit fams π ck entries R vgs qgs = true) :
    GadgetsLaid fams π ck (sumsOf (entries.map toG)) R vgs qgs := by
  simp only [checkGadgetsSplit, Bool.and_eq_true] at h
  obtain ⟨hagree, hall⟩ := h
  have hS := sumsAgree_of hagree
  intro g sg hg
  simp only [sumsOf, Option.map_eq_some_iff] at hg
  obtain ⟨e, he, rfl⟩ := hg
  have hmem := List.mem_of_find?_eq_some he
  have hname : e.1 = g := by simpa using List.find?_some he
  have hc := List.all_eq_true.mp hall e hmem
  rw [hname] at hc
  unfold checkGadgetSplit at hc
  split at hc
  · rename_i vg qg hvf hqf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpar, hform⟩, hder⟩, hparams⟩, hbind⟩, hnb⟩, hfv⟩, hdep⟩, hrec⟩ := hc
    refine ⟨vg, qg, hvf, hqf, hpar, goodFormals_of hform, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · split at hder
      · rename_i q L Δf Γf If hd
        simp only [Bool.and_eq_true, KEq.lstate_iff] at hder
        obtain ⟨hL, hconv⟩ := hder
        have hs := layUnit_sound fams π ck hS hd
        subst hL
        exact ⟨q, hs, hconv⟩
      · cases hder
    · intro x hx
      have := hparams x hx
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
      simp only [List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact this
    · intro x hx
      simpa using hbind x hx
    · intro x hx
      simpa using hnb x hx
    · intro x hx
      have := hfv x hx
      simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at this
      rcases this with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · intro x hx
      have := hdep x hx
      simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at this
      rcases this with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · intro ri hri
      rw [hri] at hrec
      simp only [Bool.and_eq_true, List.all_eq_true] at hrec
      exact ⟨recOK_sound hrec.1.1, fun x hx ↦ scopedB_spec (hrec.1.2 x hx), hrec.2⟩
  · cases hc

/-! ## §4. Whole programs -/

variable (L : FamLayout) (sel : Chooser) (μ : String → Mode)

/-- `validateBody` with the body laid out by S6 then S7. -/
def validateBodySplit (entries : List SEntry) (C : IdxExpr) (p : QParamPPMAST)
    (body : Prog) : Bool :=
  match frontBodyPL L sel μ π.base.eligible p with
  | none => false
  | some v =>
      match layUnit fams π ck (rsumsOf entries) (asumsOf entries) C π.base.mirror v with
      | none => false
      | some (q, _, _, _, _) => freshPlacements p && reservedFree p && Conv.conv q body

/-- The summaries a program is validated against, from both stages. -/
def certifySplit (gs : PPMGadgetEnv) : Option (List VGadget × List SEntry) :=
  (frontGadgets L sel μ π.base.eligible gs).map fun vgs ↦ (vgs, summariesSplit fams π ck vgs vgs.length [])

/-- **Translation validation through S6 and S7.** -/
def validateProgramSplit (gs : PPMGadgetEnv) (p : QParamPPMAST)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : Prog) : Bool :=
  match certifySplit fams π ck L sel μ gs with
  | none => false
  | some (vgs, entries) =>
      checkGadgetsSplit fams π ck entries (readsOf vgs).get vgs qgs && vclosedB (readsOf vgs) vgs &&
        readsB (readsOf vgs) && bindersB L sel μ π.base.eligible (readsOf vgs).get p &&
        validateBodySplit fams π ck L sel μ entries (programCeiling L sel μ π.base.eligible (entries.map toG) p) p body

/-- The call budget a program validated through the split needs at a parameter point. -/
def programFuelSplit (gs : PPMGadgetEnv) (p : QParamPPMAST) (env : VarEnv) (aenv : ArrEnv) : Nat :=
  match certifySplit fams π ck L sel μ gs with
  | some (_, entries) =>
      (qenv { env := env, aenv := aenv, base := 0 }).eval (programCeiling L sel μ π.base.eligible (entries.map toG) p)
  | none => 0

variable {width : Nat} {M : Model (Fin (2 ^ width))} {N : PLayout} {dc lw k : Nat}

/-- **A program validated through S6 and S7 implements its source**, as `compile_sound_program`
states it for `validateProgram`. -/
theorem compile_sound_program_split (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : Prog}
    (hvalid : validateProgramSplit fams π ck L sel μ gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuelSplit fams π ck L sel μ gs p env aenv ≤ fuel)
    (hok : ∀ vgs entries, certifySplit fams π ck L sel μ gs = some (vgs, entries) →
      ∀ v, frontBodyPL L sel μ π.base.eligible p = some v →
      LeavesOK N dc lw (CallOKs (sumsOf (entries.map toG)) N dc lw env vgs fuel)
        { env := env, aenv := aenv, base := 0 } v)
    (hinfam : InFamilies L sel N dc μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p))
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  unfold validateProgramSplit at hvalid
  split at hvalid
  · cases hvalid
  · rename_i vgs entries hc
    simp only [Bool.and_eq_true] at hvalid
    obtain ⟨⟨⟨⟨hlaid, hcl⟩, hglob⟩, hbind⟩, hbody⟩ := hvalid
    have hvgs : frontGadgets L sel μ π.base.eligible gs = some vgs := by
      simp only [certifySplit, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨vgs', hf, rfl, _⟩ := hc
      exact hf
    have hC : (qenv { env := env, aenv := aenv, base := 0 }).eval
        (programCeiling L sel μ π.base.eligible (entries.map toG) p) ≤ fuel := by
      simpa only [programFuelSplit, hc] using hfuel
    unfold validateBodySplit at hbody
    split at hbody
    · cases hbody
    · rename_i v hv
      split at hbody
      · cases hbody
      · rename_i q L Δf Γf If hlay
        simp only [Bool.and_eq_true] at hbody
        obtain ⟨⟨hfresh, hfree⟩, hconv⟩ := hbody
        have hS := sumsAgree_of (by
          simp only [checkGadgetsSplit, Bool.and_eq_true] at hlaid; exact hlaid.1)
        have hlays := layUnit_sound fams π ck hS hlay
        obtain ⟨S, T, hS', hT, hsim⟩ := compile_sound_convM hM E hfams hchecks hR hk
          (frontGadgets_spec hvgs) (checkGadgetsSplit_sound fams π ck hlaid) (vclosed_of hcl)
          (reads_of hglob) fuel p v q body hv hfresh hfree zeroCursors hlays hconv
          (fun x hx ↦ by
            simp only [bindersB, hv, List.all_eq_true] at hbind
            simpa using hbind x hx)
          env aenv hinfam (hok vgs entries hc v hv) hq hfan hC R src r y
        exact ⟨L, S, T, hS', hT, hsim⟩

/-- `validateLibrary` through S6 and S7. -/
def validateLibrarySplit (gs : PPMGadgetEnv) (qgs : List FormalRV.QParamQEC.Syntax.Gadget) :
    Bool :=
  match certifySplit fams π ck L sel μ gs with
  | none => false
  | some (vgs, entries) =>
      vgs.all (fun vg ↦ entries.any (·.1 == vg.name)) &&
        checkGadgetsSplit fams π ck entries (readsOf vgs).get vgs qgs &&
        vclosedB (readsOf vgs) vgs && readsB (readsOf vgs)

/-- **A library validated through S6 and S7 implements its source**, as `compile_sound_library`
states it. -/
theorem compile_sound_library_split (hM : M.Laws) (E : Encoding M N dc lw k)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibrarySplit fams π ck L sel μ gs qgs = true) :
    ∃ vgs entries, certifySplit fams π ck L sel μ gs = some (vgs, entries) ∧
      frontGadgets L sel μ π.base.eligible gs = some vgs ∧
      (∀ vg ∈ vgs, ∃ sg, sumsOf (entries.map toG) vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (N := N) (dc := dc) (lw := lw) vgs n)
        (qcallAlg M qgs n) (readsOf vgs).get P (CallOKs (sumsOf (entries.map toG)) N dc lw P vgs n) (QCallOK M qgs n)
        (FCallOK M (wireOf N dc lw k) qgs n) (sums := sumsOf (entries.map toG)) (fams := fams) n := by
  unfold validateLibrarySplit at hvalid
  split at hvalid
  · cases hvalid
  · rename_i vgs entries hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨hall, hlaid⟩, hcl⟩, hglob⟩ := hvalid
    have hvgs : frontGadgets L sel μ π.base.eligible gs = some vgs := by
      simp only [certifySplit, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨vgs', hf, rfl, _⟩ := hc
      exact hf
    refine ⟨vgs, entries, hc, hvgs, fun vg hvg ↦ ?_, fun P n ↦ callsOKs_fuel hM hchecks hR hk E
      (checkGadgetsSplit_sound fams π ck hlaid) (vclosed_of hcl) (reads_of hglob) n⟩
    obtain ⟨e, he, hname⟩ := hall vg hvg
    rw [find_toG]
    cases hf : entries.find? (fun e ↦ e.1 == vg.name) with
    | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [hname])
    | some e' => exact ⟨_, rfl⟩

/-- `validateLibraryHygienic` through S6 and S7. -/
def validateLibraryHygienicSplit (h : Hygiene.Header) (gs : PPMGadgetEnv)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
    validateLibrarySplit fams π ck L sel μ (Hygiene.normalize h gs none).1 qgs

/-- `validateHygienic` through S6 and S7. -/
def validateHygienicSplit (h : Hygiene.Header) (gs : PPMGadgetEnv) (p : QParamPPMAST)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : Prog) : Bool :=
  Hygiene.hygieneOK gs (hygienic h gs p).1 p (hygienic h gs p).2 &&
    validateProgramSplit fams π ck L sel μ (hygienic h gs p).1 (hygienic h gs p).2 qgs body

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean layUnit_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean checkGadgetsSplit_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_program_split
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_library_split
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_convM
