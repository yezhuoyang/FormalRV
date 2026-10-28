import FormalRV.Compile.Passes.Layout.LayoutSplit
import FormalRV.Compile.Passes.Validate.Validate

/-!
# Translation validation through S6 and S7

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.4.

`validateProgramSplit` is `validateProgram` with L5 run as its two stages: every gadget and the
program body are resolved (`resolve`) and then allocated (`collect`, `alloc`); a gadget's summary
is resolution's and allocation's (`RSum`, `ASum`), and `Lays` sees their combination.  By
`lays_of_resolves`, every layout the split makes is a `Lays` derivation, so an accepted program
satisfies what `compile_sound_conv` asks, and `compile_sound_program_split` concludes what
`compile_sound_program` concludes.

Summaries are computed in call order, as `summaries` computes them: a self-recursive gadget from
a probe layout whose self-calls reserve nothing, then the layout whose self-calls reserve the
solved recurrence.  Nothing computed is trusted: every summary is checked (`checkGadgetsSplit`),
including that its two halves agree (`agreeB`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.SplitValidate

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
open FormalRV.Compile.Passes.Bridge (toLState combine SumAgree SumsAgree lays_of_resolves)
open FormalRV.Compile.Passes.Split (resolve resolve_sound collect alloc alloc_sound Table
  baseInterp interpOf)

/-! ## §1. One unit through both stages -/

variable (fam : String) (π : Protocol) (nchecks : Nat)

/-- A unit laid out by S6 then S7, from no bindings and zero cursors: the printed program, the
merged final state, and both stages' final states and the interpretation. -/
def layUnit (rsums : String → Option RSum) (asums : String → Option ASum) (C : IdxExpr)
    (mir : List CReg) (v : VProg) : Option (Prog × LState × RState × AState × Interp) :=
  match resolve fam rsums C π.eligible.readout [] ⟨[], [], mir, 0⟩ 0 v with
  | none => none
  | some (r, Δ', _) =>
      match collect π nchecks asums baseInterp Table.empty ⟨zeroCursors, 0⟩ r with
      | none => none
      | some (_, t) =>
          match alloc fam π nchecks asums baseInterp t ⟨zeroCursors, 0⟩ r with
          | none => none
          | some (q, Γ') =>
              some (q, toLState (interpOf asums baseInterp t) Γ' Δ', Δ', Γ',
                interpOf asums baseInterp t)

theorem layUnit_sound {sums : String → Option GSum} {rsums : String → Option RSum}
    {asums : String → Option ASum} (hS : SumsAgree sums rsums asums) {C : IdxExpr}
    {mir : List CReg} {v : VProg} {q : Prog} {L : LState} {Δ' : RState} {Γ' : AState}
    {I : Interp} (h : layUnit fam π nchecks rsums asums C mir v = some (q, L, Δ', Γ', I)) :
    Lays fam π nchecks sums C [] ⟨zeroCursors, [], [], 0, mir⟩ v q L := by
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
        have hR := resolve_sound fam rsums C π.eligible.readout v [] _ 0 r _ n hr
        have hA := alloc_sound fam π nchecks asums baseInterp t r _ _ _ ha
        exact lays_of_resolves (π := π) (nchecks := nchecks) hS (interpOf asums baseInterp t) hR hA

/-! ## §2. Summaries from both stages -/

/-- A gadget summarised by both stages. -/
abbrev SEntry := String × RSum × ASum

def toG (e : SEntry) : String × GSum := (e.1, combine e.2.1 e.2.2)

def rsumsOf (entries : List SEntry) (g : String) : Option RSum :=
  (entries.find? (·.1 == g)).map (·.2.1)

def asumsOf (entries : List SEntry) (g : String) : Option ASum :=
  (entries.find? (·.1 == g)).map (·.2.2)

/-- The binders of the families among a gadget's final bindings. -/
def famsOf (recs : List DEntry) : List String :=
  recs.filterMap fun e ↦ match e with
    | .family _ x _ _ _ => some x
    | _ => none

/-- The two halves of an entry agree (`SumAgree`), decided. -/
def agreeB (e : SEntry) : Bool :=
  decide (e.2.2.params = e.2.1.params) && (famsOf e.2.1.recs).all e.2.2.famBinders.contains &&
    decide (e.2.1.recur.map (fun rr ↦ (rr.rank, rr.children, rr.pbar)) =
      e.2.2.recur.map (fun ri ↦ (ri.rank, ri.children, ri.pbar)))

theorem sumAgree_of {e : SEntry} (h : agreeB e = true) : SumAgree e.2.1 e.2.2 := by
  simp only [agreeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨hp, hf⟩, hr⟩ := h
  refine ⟨hp, ?_, hr⟩
  intro d hd s x lo hi dd hdd
  apply hf
  simp only [famsOf, List.mem_filterMap]
  exact ⟨d, hd, by rw [hdd]⟩

theorem find_toG (entries : List SEntry) (g : String) :
    sumsOf (entries.map toG) g = (entries.find? (·.1 == g)).map (fun e ↦ combine e.2.1 e.2.2) := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
      simp only [sumsOf, List.map_cons, List.find?_cons, toG] at ih ⊢
      by_cases he : (e.1 == g) = true
      · simp [he]
      · simp only [he] at ih ⊢
        exact ih

theorem sumsAgree_of {entries : List SEntry} (h : entries.all agreeB = true) :
    SumsAgree (sumsOf (entries.map toG)) (rsumsOf entries) (asumsOf entries) := by
  intro g
  rw [find_toG]
  cases hf : entries.find? (·.1 == g) with
  | none => exact Or.inl ⟨by simp, by simp [rsumsOf, hf], by simp [asumsOf, hf]⟩
  | some e =>
      exact Or.inr ⟨e.2.1, e.2.2, by simp [rsumsOf, hf], by simp [asumsOf, hf],
        sumAgree_of (List.all_eq_true.mp h e (List.mem_of_find?_eq_some hf)), rfl⟩

/-- A self-recursive gadget's two summaries (`recursiveSummary`, split). -/
def recursiveSplit (acc : List SEntry) (vg : VGadget) (sites : List (List IdxExpr × IdxExpr)) :
    Option SEntry :=
  match rankFormal vg.params sites with
  | none => none
  | some r =>
      let rstub (pb : List IdxExpr) : RSum :=
        ⟨vg.params, [], [], π.mirror, acc.length + 1, .var r, some ⟨r, sites.length, pb⟩⟩
      let astub (pb : List IdxExpr) (L : Cursors) : ASum :=
        ⟨vg.params, zeroCursors, 0, baseInterp, [], some ⟨r, sites.length, L, pb⟩⟩
      let lay (pb : List IdxExpr) (L : Cursors) :=
        layUnit fam π nchecks (rsumsOf (acc ++ [(vg.name, rstub pb, astub pb L)]))
          (asumsOf (acc ++ [(vg.name, rstub pb, astub pb L)])) (rstub pb).ceiling π.mirror vg.body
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
    match layUnit fam π nchecks (rsumsOf acc) (asumsOf acc) (.add (.lit (acc.length + 1)) depth)
        π.mirror vg.body with
    | none => none
    | some (_, _, Δf, Γf, If) =>
        some (vg.name, ⟨vg.params, Δf.recs, Δf.ports, Δf.mirror, acc.length + 1, depth, none⟩,
          ⟨vg.params, Γf.cur, Γf.blk, If, famsOf Δf.recs, none⟩)
  else recursiveSplit fam π nchecks acc vg sites

/-- Every gadget's summaries, in call order (`summaries`). -/
def summariesSplit (vgs : List VGadget) : Nat → List SEntry → List SEntry
  | 0, acc => acc
  | fuel + 1, acc =>
      match vgs.find? (fun vg ↦ !(acc.any (·.1 == vg.name)) &&
          (vcalls vg.body).all (fun h ↦ h == vg.name || acc.any (·.1 == h))) with
      | none => acc
      | some vg =>
          match summarySplit fam π nchecks acc vg with
          | none => acc
          | some e => summariesSplit vgs fuel (acc ++ [e])

/-! ## §3. Checking the summaries -/

/-- `checkGadget`, with the gadget laid out by S6 then S7. -/
def checkGadgetSplit (entries : List SEntry) (R : String → List String) (vgs : List VGadget)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (g : String) (sg : GSum) : Bool :=
  match vgs.find? (fun h ↦ h.name == g), qgs.find? (fun h ↦ h.gname == g) with
  | some vg, some qg =>
      decide (vg.params = sg.params) && goodFormalsB qg.gformals sg.params &&
      (match layUnit fam π nchecks (rsumsOf entries) (asumsOf entries) sg.ceiling sg.finish.mirror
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
    (entries.map toG).all fun e ↦ checkGadgetSplit fam π nchecks entries R vgs qgs e.1 e.2

theorem checkGadgetsSplit_sound {entries : List SEntry} {R : String → List String}
    {vgs : List VGadget} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (h : checkGadgetsSplit fam π nchecks entries R vgs qgs = true) :
    GadgetsLaid fam π nchecks (sumsOf (entries.map toG)) R vgs qgs := by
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
        have hs := layUnit_sound fam π nchecks hS hd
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

variable (k : Nat)

/-- `validateBody` with the body laid out by S6 then S7. -/
def validateBodySplit (entries : List SEntry) (C : IdxExpr) (p : QParamPPMAST)
    (body : Prog) : Bool :=
  match frontBody fam k π.eligible p with
  | none => false
  | some v =>
      match layUnit fam π nchecks (rsumsOf entries) (asumsOf entries) C π.mirror v with
      | none => false
      | some (q, _, _, _, _) => freshPlacements p && reservedFree p && Conv.conv q body

/-- The summaries a program is validated against, from both stages. -/
def certifySplit (gs : PPMGadgetEnv) : Option (List VGadget × List SEntry) :=
  (frontGadgets fam k π.eligible gs).map fun vgs ↦ (vgs, summariesSplit fam π nchecks vgs vgs.length [])

/-- **Translation validation through S6 and S7.** -/
def validateProgramSplit (gs : PPMGadgetEnv) (p : QParamPPMAST)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : Prog) : Bool :=
  match certifySplit fam π nchecks k gs with
  | none => false
  | some (vgs, entries) =>
      checkGadgetsSplit fam π nchecks entries (readsOf vgs).get vgs qgs && vclosedB (readsOf vgs) vgs &&
        readsB (readsOf vgs) && bindersB fam k π.eligible (readsOf vgs).get p &&
        validateBodySplit fam π nchecks k entries (programCeiling fam k π.eligible (entries.map toG) p) p body

/-- The call budget a program validated through the split needs at a parameter point. -/
def programFuelSplit (gs : PPMGadgetEnv) (p : QParamPPMAST) (env : VarEnv) (aenv : ArrEnv) : Nat :=
  match certifySplit fam π nchecks k gs with
  | some (_, entries) =>
      (qenv { env := env, aenv := aenv, base := 0 }).eval (programCeiling fam k π.eligible (entries.map toG) p)
  | none => 0

variable {width : Nat} {M : Model (Fin (2 ^ width))} {dc lw : Nat}

/-- **A program validated through S6 and S7 implements its source**, as `compile_sound_program`
states it for `validateProgram`. -/
theorem compile_sound_program_split (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : Prog}
    (hvalid : validateProgramSplit fam π nchecks k gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuelSplit fam π nchecks k gs p env aenv ≤ fuel)
    (hok : ∀ vgs v, frontGadgets fam k π.eligible gs = some vgs → frontBody fam k π.eligible p = some v →
      LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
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
    have hvgs : frontGadgets fam k π.eligible gs = some vgs := by
      simp only [certifySplit, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨vgs', hf, rfl, _⟩ := hc
      exact hf
    have hC : (qenv { env := env, aenv := aenv, base := 0 }).eval
        (programCeiling fam k π.eligible (entries.map toG) p) ≤ fuel := by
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
        have hlays := layUnit_sound fam π nchecks hS hlay
        obtain ⟨S, T, hS', hT, hsim⟩ := compile_sound_conv hM E hfam hchecks hR hk
          (frontGadgets_spec hvgs) (checkGadgetsSplit_sound fam π nchecks hlaid) (vclosed_of hcl)
          (reads_of hglob) fuel p v q body hv hfresh hfree zeroCursors hlays hconv
          (fun x hx ↦ by
            simp only [bindersB, hv, List.all_eq_true] at hbind
            simpa using hbind x hx)
          env aenv (hok vgs v hvgs hv) hq hC R src r y
        exact ⟨L, S, T, hS', hT, hsim⟩

/-- `validateLibrary` through S6 and S7. -/
def validateLibrarySplit (gs : PPMGadgetEnv) (qgs : List FormalRV.QParamQEC.Syntax.Gadget) :
    Bool :=
  match certifySplit fam π nchecks k gs with
  | none => false
  | some (vgs, entries) =>
      vgs.all (fun vg ↦ entries.any (·.1 == vg.name)) &&
        checkGadgetsSplit fam π nchecks entries (readsOf vgs).get vgs qgs &&
        vclosedB (readsOf vgs) vgs && readsB (readsOf vgs)

/-- **A library validated through S6 and S7 implements its source**, as `compile_sound_library`
states it. -/
theorem compile_sound_library_split (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibrarySplit fam π nchecks k gs qgs = true) :
    ∃ vgs entries, certifySplit fam π nchecks k gs = some (vgs, entries) ∧
      frontGadgets fam k π.eligible gs = some vgs ∧
      (∀ vg ∈ vgs, ∃ sg, sumsOf (entries.map toG) vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (dc := dc) (lw := lw) (k := k) vgs n)
        (qcallAlg M qgs n) (readsOf vgs).get P (CallOK dc lw k P vgs n) (QCallOK M qgs n)
        (sums := sumsOf (entries.map toG)) (fam := fam) n := by
  unfold validateLibrarySplit at hvalid
  split at hvalid
  · cases hvalid
  · rename_i vgs entries hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨hall, hlaid⟩, hcl⟩, hglob⟩ := hvalid
    have hvgs : frontGadgets fam k π.eligible gs = some vgs := by
      simp only [certifySplit, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨vgs', hf, rfl, _⟩ := hc
      exact hf
    refine ⟨vgs, entries, hc, hvgs, fun vg hvg ↦ ?_, fun P n ↦ callsOK_fuel hM hchecks hR hk E
      (checkGadgetsSplit_sound fam π nchecks hlaid) (vclosed_of hcl) (reads_of hglob) n⟩
    obtain ⟨e, he, hname⟩ := hall vg hvg
    rw [find_toG]
    cases hf : entries.find? (fun e ↦ e.1 == vg.name) with
    | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [hname])
    | some e' => exact ⟨_, rfl⟩

/-- `validateLibraryHygienic` through S6 and S7. -/
def validateLibraryHygienicSplit (h : Hygiene.Header) (gs : PPMGadgetEnv)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
    validateLibrarySplit fam π nchecks k (Hygiene.normalize h gs none).1 qgs

/-- `validateHygienic` through S6 and S7. -/
def validateHygienicSplit (h : Hygiene.Header) (gs : PPMGadgetEnv) (p : QParamPPMAST)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : Prog) : Bool :=
  Hygiene.hygieneOK gs (hygienic h gs p).1 p (hygienic h gs p).2 &&
    validateProgramSplit fam π nchecks k (hygienic h gs p).1 (hygienic h gs p).2 qgs body

end FormalRV.Compile.Passes.SplitValidate
