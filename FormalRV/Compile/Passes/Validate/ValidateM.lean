import FormalRV.Compile.Passes.Validate.Validate
import FormalRV.Compile.Passes.EndToEnd.EndToEndValidateM
import FormalRV.Compile.Passes.Layout.LayoutCallS

/-!
# Translation validation of whole programs over a family table

The multi-family form of `FormalRV/Compile/Passes/Validate/Validate.lean` (up to its ledger
section): the same lemmas over a family table.

The front end is `L`, `sel`, `μ` (L3, L4 over a layout, then the optional passes), the layout rules
`Lays fams π ck`, one protocol per target (`π : ProtocolM`).  The point check of the layout
(`InFamilies`) is a hypothesis of each soundness theorem, and `Certify` decides it.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.QecSemantics (FanOK FCallOK fanOK_conv fcallOK_respects)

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

/-! ## §1. Checking gadget summaries -/

def goodFormalsB (fams : List String) (fs : List Formal) (params : List String) : Bool :=
  decide (fs.length = params.length + 7 + fams.tail.length) &&
    decide (fs.take (params.length + 5) = params.map Formal.idx ++ baseNames.map Formal.idx) &&
    (fs.drop (params.length + 5)).all isFamFormal

theorem goodFormals_of {fams : List String} {fs : List Formal} {params : List String}
    (h : goodFormalsB fams fs params = true) : GoodFormals fams fs params := by
  simp only [goodFormalsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, ht⟩, hf⟩ := h
  have hd : (fs.drop (params.length + 5)).length = 2 + fams.tail.length := by
    simp only [List.length_drop]; omega
  cases hdd : fs.drop (params.length + 5) with
  | nil => rw [hdd] at hd; simp only [List.length_nil] at hd; omega
  | cons f₁ t =>
    cases t with
    | nil => rw [hdd] at hd; simp only [List.length_nil, List.length_cons] at hd; omega
    | cons f₂ rest =>
      rw [hdd] at hd hf
      refine ⟨f₁, f₂, rest, hf f₁ (by simp), hf f₂ (by simp),
        fun f hf' ↦ hf f (by simp [hf']), ?_, ?_⟩
      · simp only [List.length_cons] at hd; omega
      · rw [← List.take_append_drop (params.length + 5) fs, ht, hdd]
        simp

/-! ### Recursive gadgets -/

/-- One summarised gadget, checked. -/
def checkGadget (fams : List String) (π : ProtocolM) (ck : String → Nat)
    (sums : String → Option GSum)
    (R : String → List String) (vgs : List VGadget) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (g : String) (sg : GSum) : Bool :=
  match vgs.find? (fun h ↦ h.name == g), qgs.find? (fun h ↦ h.gname == g) with
  | some vg, some qg =>
      decide (vg.params = sg.params) && goodFormalsB fams qg.gformals sg.params &&
      (match derive fams π ck sums sg.ceiling [] ⟨zeroCursors, [], [], 0, sg.finish.mirror⟩ 0
          vg.body with
       | some (q, Γf, _) => KEq.lstate Γf sg.finish && Conv.conv q qg.gbody
       | none => false) &&
      sg.params.all (fun x ↦ !baseNames.contains x && !(R g).contains x) &&
      (vbinders vg.body).all (fun x ↦ !(vbelow R vg.body).contains x) &&
      sg.params.all (fun x ↦ !(vbelow R vg.body).contains x) &&
      sg.finish.freeVars.all (fun x ↦ sg.params.contains x || x == rvDatabase ||
        (R g).contains x) &&
      (sg.depth.freeVars []).all (fun x ↦ sg.params.contains x || x == rvDatabase ||
        (R g).contains x) &&
      (match sg.recur with
       | none => true
       | some ri => recOK sg ri (selfSites g vg.body) && ri.solved.freeVars.all
         (scopedB sg (R g)) && pbarOK ri.pbar sg.finish.ports)
  | _, _ => false

def checkGadgets (fams : List String) (π : ProtocolM) (ck : String → Nat) (R : String → List String)
    (vgs : List VGadget) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (entries : List (String × GSum)) : Bool :=
  entries.all fun e ↦ checkGadget fams π ck (sumsOf entries) R vgs qgs e.1 e.2

theorem checkGadgets_sound {fams : List String} {π : ProtocolM} {ck : String → Nat}
    {R : String → List String} {vgs : List VGadget} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {entries : List (String × GSum)} (h : checkGadgets fams π ck R vgs qgs entries = true) :
    GadgetsLaid fams π ck (sumsOf entries) R vgs qgs := by
  intro g sg hg
  simp only [sumsOf, Option.map_eq_some_iff] at hg
  obtain ⟨e, he, rfl⟩ := hg
  have hmem := List.mem_of_find?_eq_some he
  have hname : e.1 = g := by simpa using List.find?_some he
  have hc := List.all_eq_true.mp h e hmem
  rw [hname] at hc
  unfold checkGadget at hc
  split at hc
  · rename_i vg qg hvf hqf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpar, hform⟩, hder⟩, hparams⟩, hbind⟩, hnb⟩, hfv⟩, hdep⟩, hrec⟩ := hc
    refine ⟨vg, qg, hvf, hqf, hpar, goodFormals_of hform, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · split at hder
      · rename_i q Γf n hd
        simp only [Bool.and_eq_true, KEq.lstate_iff] at hder
        obtain ⟨hΓ, hconv⟩ := hder
        have hs := derive_sound fams π ck (sumsOf entries) e.2.ceiling vg.body [] _ 0 q Γf n hd
        subst hΓ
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

/-! ## §2. Computing the certificate (unverified) -/

/-- A recursive gadget's summary (`recursive_stub`, `solve_report`): a probe layout whose
self-calls reserve nothing gives one level's cost; the layout whose self-calls reserve the
solved recurrence gives the finish. -/
def recursiveSummary (fams : List String) (π : ProtocolM) (ck : String → Nat)
    (acc : List (String × GSum))
    (vg : VGadget) (sites : List (List IdxExpr × IdxExpr)) : Option GSum :=
  match rankFormal vg.params sites with
  | none => none
  | some r =>
      let stub (pb : List IdxExpr) (L : Cursors) (Γ : LState) : GSum :=
        ⟨vg.params, Γ, acc.length + 1, .var r, some ⟨r, sites.length, L, pb⟩⟩
      let start : LState := ⟨zeroCursors, [], [], 0, π.base.mirror⟩
      let lay (pb : List IdxExpr) (L : Cursors) :=
        derive fams π ck (sumsOf (acc ++ [(vg.name, stub pb L start)]))
          (stub pb L start).ceiling [] start 0 vg.body
      let attempt (pb : List IdxExpr) : Option GSum :=
        match lay pb zeroCursors with
        | none => none
        | some (_, Γp, _) =>
            match lay pb (cCursors Γp.cur) with
            | none => none
            | some (_, Γf, _) => some (stub pb (cCursors Γp.cur) Γf)
      match attempt [] with
      | some sg => if pbarOK [] sg.finish.ports then some sg else attempt [.var "*"]
      | none => attempt [.var "*"]

/-- Lay out the gadgets in call order: each round, the first gadget whose callees other than
itself are all summarised.  Its rank is its position. -/
def summaries (fams : List String) (π : ProtocolM) (ck : String → Nat) (vgs : List VGadget) :
    Nat → List (String × GSum) → List (String × GSum)
  | 0, acc => acc
  | fuel + 1, acc =>
      match vgs.find? (fun vg ↦ !(acc.any (·.1 == vg.name)) &&
          (vcalls vg.body).all (fun h ↦ h == vg.name || acc.any (·.1 == h))) with
      | none => acc
      | some vg =>
          let sites := selfSites vg.name vg.body
          if sites.isEmpty then
            let depth := ce (depthOf (sumsOf acc) vg.body)
            match derive fams π ck (sumsOf acc) (.add (.lit (acc.length + 1)) depth) []
                ⟨zeroCursors, [], [], 0, π.base.mirror⟩ 0 vg.body with
            | none => acc
            | some (_, Γf, _) =>
                summaries fams π ck vgs fuel
                  (acc ++ [(vg.name, ⟨vg.params, Γf, acc.length + 1, depth, none⟩)])
          else
            match recursiveSummary fams π ck acc vg sites with
            | none => acc
            | some sg => summaries fams π ck vgs fuel (acc ++ [(vg.name, sg)])

/-! ## §3. The front end on gadgets -/

/-- L3 and L4 on every gadget, with the two admission checks of the source program. -/
def frontGadgets (L : FamLayout) (sel : Chooser) (μ : String → Mode) (el : Layout.FrontOpts) :
    PPMGadgetEnv → Option (List VGadget)
  | [] => some []
  | g :: gs =>
      match frontGadgetPL L sel μ el g with
      | some vg =>
          if freshPlacements g.body && reservedFree g.body then
            (frontGadgets L sel μ el gs).map (vg :: ·)
          else none
      | none => none

theorem frontGadgets_spec {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {el : Layout.FrontOpts} :
    ∀ {gs : PPMGadgetEnv} {vgs : List VGadget}, frontGadgets L sel μ el gs = some vgs →
      List.Forall₂ (fun g vg ↦ frontGadgetPL L sel μ el g = some vg ∧
        freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs
  | [], vgs, h => by
      simp only [frontGadgets, Option.some.injEq] at h
      subst h
      exact .nil
  | g :: gs, vgs, h => by
      simp only [frontGadgets] at h
      split at h
      · rename_i vg hvg
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨vgs', hrest, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .cons ⟨hvg, hc.1, hc.2⟩ (frontGadgets_spec hrest)
        · cases h
      · cases h

/-! ## §4. The whole program -/

def certify (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout) (sel : Chooser)
    (μ : String → Mode) (gs : PPMGadgetEnv) : Option Certificate :=
  (frontGadgets L sel μ π.base.eligible gs).map fun vgs ↦
    ⟨vgs, summaries fams π ck vgs vgs.length [], readsOf vgs⟩

/-- The rank ceiling of the program body: above every summarised gadget, and above the nesting
of the recursive gadgets it calls. -/
def programCeiling (L : FamLayout) (sel : Chooser) (μ : String → Mode) (el : Layout.FrontOpts)
    (entries : List (String × GSum)) (p : QParamPPMAST) : IdxExpr :=
  .add (.lit (rankBound entries + 1))
    (match frontBodyPL L sel μ el p with
     | some v => ce (depthOf (sumsOf entries) v)
     | none => .lit 0)

/-- The call budget a validated program needs at a parameter point: its rank ceiling there. -/
def programFuel (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv)
    (p : QParamPPMAST) (env : VarEnv) (aenv : ArrEnv) : Nat :=
  match certify fams π ck L sel μ gs with
  | some c => (qenv { env := env, aenv := aenv, base := 0 }).eval
    (programCeiling L sel μ π.base.eligible c.entries p)
  | none => 0

/-- The program body's loop binders shadow no global its calls read. -/
def bindersB (L : FamLayout) (sel : Chooser) (μ : String → Mode) (el : Layout.FrontOpts)
    (R : String → List String) (p : QParamPPMAST) : Bool :=
  match frontBodyPL L sel μ el p with
  | some v => (vbinders v).all fun x ↦ !(vbelow R v).contains x
  | none => false

/-- **Translation validation of a whole program**: gadgets and body. -/
def validateProgram (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv)
    (p : QParamPPMAST) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  match certify fams π ck L sel μ gs with
  | none => false
  | some c =>
      checkGadgets fams π ck c.reads.get c.vgs qgs c.entries && vclosedB c.reads c.vgs &&
        readsB c.reads && bindersB L sel μ π.base.eligible c.reads.get p &&
        validateBodyM fams π ck L sel μ (sumsOf c.entries)
          (programCeiling L sel μ π.base.eligible c.entries p) p body

theorem validateProgram_spec {fams : List String} {π : ProtocolM} {ck : String → Nat}
    {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (h : validateProgram fams π ck L sel μ gs p qgs body = true) :
    ∃ c, certify fams π ck L sel μ gs = some c ∧ frontGadgets L sel μ π.base.eligible gs =
    some c.vgs ∧ GadgetsLaid fams π ck (sumsOf c.entries) c.reads.get c.vgs qgs ∧
      VClosed c.reads.get c.vgs ∧
      (∀ g, ∀ x ∈ c.reads.get g, reserved x = false ∧ x ≠ rvDatabase) ∧
      bindersB L sel μ π.base.eligible c.reads.get p = true ∧
      validateBodyM fams π ck L sel μ (sumsOf c.entries)
      (programCeiling L sel μ π.base.eligible c.entries p) p body = true := by
  unfold validateProgram at h
  split at h
  · cases h
  · rename_i c hc
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hlaid, hcl⟩, hglob⟩, hbind⟩, hbody⟩ := h
    have hvgs : frontGadgets L sel μ π.base.eligible gs = some c.vgs := by
      simp only [certify, Option.map_eq_some_iff] at hc
      obtain ⟨vgs, hf, rfl⟩ := hc
      exact hf
    exact ⟨c, hc, hvgs, checkGadgets_sound hlaid, vclosed_of hcl, reads_of hglob, hbind, hbody⟩

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
    {dc lw k : Nat}
  {π : ProtocolM} {ck : String → Nat} {L : FamLayout} {sel : Chooser} {μ : String → Mode}

/-- **A validated program implements its source.**  For a source file (gadgets `gs`, body `p`)
and a printed `.qec` file (gadgets `qgs`, body `body`) that `validateProgram` accepts, at every
call budget covering the program's rank ceiling, for every code model satisfying the encoding
interface and every parameter point where the source operands are valid, the printed body,
run against the model on the encoded input, simulates the source program. -/
theorem compile_sound_program (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateProgram fams π ck L sel μ gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fams π ck L sel μ gs p env aenv ≤ fuel)
    (hok : ∀ c v, certify fams π ck L sel μ gs = some c → frontBodyPL L sel μ π.base.eligible p =
    some v →
      LeavesOK N dc lw (CallOKs (sumsOf c.entries) N dc lw env c.vgs fuel)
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
  obtain ⟨c, hc, hvgs, hlaid, hclosed, hG, hbind, hbody⟩ := validateProgram_spec hvalid
  have hC : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling L sel μ π.base.eligible c.entries p) ≤ fuel := by
    simpa only [programFuel, hc] using hfuel
  refine compile_sound_validateM hM E hfams hchecks hR hk (frontGadgets_spec hvgs) hlaid hclosed hG
    fuel p body hbody env aenv (fun v hv ↦ ⟨?_, hok c v hc hv⟩) hinfam hq hfan hC R src r y
  intro x hx
  simp only [bindersB, hv, List.all_eq_true] at hbind
  simpa using hbind x hx

/-! ## §4b. Summaries given as data

`certify` computes the gadget summaries, and nothing in the soundness proof depends on how they
were found: only the checks do.  So the summaries can also be given as data, the literal a
kernel check reads instead of recomputing them for every part; the selected gadgets and their
read map are still computed from the source. -/

/-- The certificate with the summaries `entries`. -/
def certWith (π : ProtocolM) (L : FamLayout) (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv)
    (entries : List (String × GSum)) : Option Certificate :=
  (frontGadgets L sel μ π.base.eligible gs).map fun vgs ↦ ⟨vgs, entries, readsOf vgs⟩

/-- `validateProgram` against the summaries `entries`. -/
def validateProgramWith (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv)
    (entries : List (String × GSum)) (p : QParamPPMAST)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  match certWith π L sel μ gs entries with
  | none => false
  | some c =>
      checkGadgets fams π ck c.reads.get c.vgs qgs c.entries && vclosedB c.reads c.vgs &&
        readsB c.reads && bindersB L sel μ π.base.eligible c.reads.get p &&
        validateBodyM fams π ck L sel μ (sumsOf c.entries)
          (programCeiling L sel μ π.base.eligible c.entries p) p body

theorem validateProgramWith_spec {fams : List String} {π : ProtocolM} {ck : String → Nat}
    {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {gs : PPMGadgetEnv} {entries : List (String × GSum)} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (h : validateProgramWith fams π ck L sel μ gs entries p qgs body = true) :
    ∃ c : Certificate, c.entries = entries ∧ frontGadgets L sel μ π.base.eligible gs = some c.vgs ∧
      GadgetsLaid fams π ck (sumsOf c.entries) c.reads.get c.vgs qgs ∧
      VClosed c.reads.get c.vgs ∧
      (∀ g, ∀ x ∈ c.reads.get g, reserved x = false ∧ x ≠ rvDatabase) ∧
      bindersB L sel μ π.base.eligible c.reads.get p = true ∧
      validateBodyM fams π ck L sel μ (sumsOf c.entries)
      (programCeiling L sel μ π.base.eligible c.entries p) p body = true := by
  unfold validateProgramWith at h
  split at h
  · cases h
  · rename_i c hc
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hlaid, hcl⟩, hglob⟩, hbind⟩, hbody⟩ := h
    simp only [certWith, Option.map_eq_some_iff] at hc
    obtain ⟨vgs, hf, rfl⟩ := hc
    exact ⟨_, rfl, hf, checkGadgets_sound hlaid, vclosed_of hcl, reads_of hglob, hbind, hbody⟩

/-- **A program validated against given summaries implements its source**, as
`compile_sound_program`, at every call budget covering the rank ceiling those summaries give. -/
theorem compile_sound_programWith (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {entries : List (String × GSum)} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateProgramWith fams π ck L sel μ gs entries p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling L sel μ π.base.eligible entries p) ≤ fuel)
    (hok : ∀ vgs v, frontGadgets L sel μ π.base.eligible gs = some vgs →
      frontBodyPL L sel μ π.base.eligible p = some v →
      LeavesOK N dc lw (CallOKs (sumsOf entries) N dc lw env vgs fuel)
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
  obtain ⟨c, rfl, hvgs, hlaid, hclosed, hG, hbind, hbody⟩ := validateProgramWith_spec hvalid
  refine compile_sound_validateM hM E hfams hchecks hR hk (frontGadgets_spec hvgs) hlaid hclosed hG
    fuel p body hbody env aenv (fun v hv ↦ ⟨?_, hok c.vgs v hvgs hv⟩) hinfam hq hfan hfuel R src r y
  intro x hx
  simp only [bindersB, hv, List.all_eq_true] at hbind
  simpa using hbind x hx

/-! ## §5. Gadget libraries -/

/-- **Translation validation of a gadget library**, a source without a program body: every
gadget is summarised, and every summary checks against the printed gadgets. -/
def validateLibrary (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  match certify fams π ck L sel μ gs with
  | none => false
  | some c =>
      c.vgs.all (fun vg ↦ c.entries.any (·.1 == vg.name)) &&
        checkGadgets fams π ck c.reads.get c.vgs qgs c.entries && vclosedB c.reads c.vgs &&
          readsB c.reads

/-- **A validated library implements its source**: every gadget is summarised, and at every
call budget the call algebras of the two semantics implement every call of a summarised gadget
whose rank lies below the budget, from any caller state into the call rule's final state. -/
theorem compile_sound_library (hM : M.Laws) (E : Encoding M N dc lw k)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibrary fams π ck L sel μ gs qgs = true) :
    ∃ c, certify fams π ck L sel μ gs = some c ∧ frontGadgets L sel μ π.base.eligible gs =
    some c.vgs ∧ (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (N := N) (dc := dc) (lw := lw) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOKs (sumsOf c.entries) N dc lw P c.vgs n)
        (QCallOK M qgs n)
        (FCallOK M (wireOf N dc lw k) qgs n) (sums := sumsOf c.entries) (fams := fams) n := by
  unfold validateLibrary at hvalid
  split at hvalid
  · cases hvalid
  · rename_i c hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨hall, hlaid⟩, hcl⟩, hglob⟩ := hvalid
    have hvgs : frontGadgets L sel μ π.base.eligible gs = some c.vgs := by
      simp only [certify, Option.map_eq_some_iff] at hc
      obtain ⟨vgs, hf, rfl⟩ := hc
      exact hf
    refine ⟨c, hc, hvgs, fun vg hvg ↦ ?_, fun P n ↦ callsOKs_fuel hM hchecks hR hk E
      (checkGadgets_sound hlaid) (vclosed_of hcl) (reads_of hglob) n⟩
    obtain ⟨e, he, hname⟩ := hall vg hvg
    simp only [sumsOf]
    cases hf : c.entries.find? (fun e ↦ e.1 == vg.name) with
    | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [hname])
    | some e' => exact ⟨e'.2, rfl⟩

/-! ## §6. Programs R1 renames -/

/-- **Translation validation through R1's hygiene**: rename the source as R1 does
(`Hygiene.normalize`, unverified), check that the renaming is invisible to the source semantics
(`Hygiene.hygieneOK`), and validate the renamed program. -/
def validateHygienic (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (h : Hygiene.Header)
    (gs : PPMGadgetEnv) (p : QParamPPMAST) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  Hygiene.hygieneOK gs (hygienic h gs p).1 p (hygienic h gs p).2 &&
    validateProgram fams π ck L sel μ (hygienic h gs p).1 (hygienic h gs p).2 qgs body

/-- **The whole program through hygiene**: a printed program validated against the renamed
source implements the source as written. -/
theorem compile_sound_hygienic (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateHygienic fams π ck L sel μ h gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fams π ck L sel μ (hygienic h gs p).1 (hygienic h gs p).2 env aenv ≤ fuel)
    (hok : ∀ c v, certify fams π ck L sel μ (hygienic h gs p).1 = some c →
      frontBodyPL L sel μ π.base.eligible (hygienic h gs p).2 = some v →
      LeavesOK N dc lw (CallOKs (sumsOf c.entries) N dc lw env c.vgs fuel)
      { env := env, aenv := aenv, base := 0 } v)
    (hinfam : InFamilies L sel N dc μ (desugared (hygienic h gs p).1) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar (hygienic h gs p).2))
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  simp only [validateHygienic, Bool.and_eq_true] at hvalid
  rw [← Hygiene.eval_hygiene _ (Hygiene.sourceLeaf_respects dc lw) hvalid.1]
  exact compile_sound_program hM E hfams hchecks hR hk hvalid.2 fuel env aenv hfuel hok hinfam hq
    hfan R src r y

/-- **A library through R1's hygiene**: the gadgets renamed as R1 renames them
(`Hygiene.normalize`, unverified), checked α-variants of the originals, validated. -/
def validateLibraryHygienic (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (h : Hygiene.Header)
    (gs : PPMGadgetEnv) (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
    validateLibrary fams π ck L sel μ (Hygiene.normalize h gs none).1 qgs

/-- **A library validated through hygiene implements its source**: every client program that
captures none of the library's globals runs the same against the renamed gadgets as against
the originals, and the printed gadgets implement the renamed ones (`compile_sound_library`). -/
theorem compile_sound_library_hygienic (hM : M.Laws) (E : Encoding M N dc lw k)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibraryHygienic fams π ck L sel μ h gs qgs = true) :
    (∀ p : QParamPPMAST, Hygiene.alphaB (Hygiene.readsOf gs).get [] p p = true → ∀ fuel ctx,
      eval (CanonicalPreparation.sourceLeaf dc lw) (Hygiene.normalize h gs none).1 fuel ctx p =
        eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p) ∧
    ∃ c, certify fams π ck L sel μ (Hygiene.normalize h gs none).1 = some c ∧
      frontGadgets L sel μ π.base.eligible (Hygiene.normalize h gs none).1 = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (N := N) (dc := dc) (lw := lw) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOKs (sumsOf c.entries) N dc lw P c.vgs n)
        (QCallOK M qgs n)
        (FCallOK M (wireOf N dc lw k) qgs n) (sums := sumsOf c.entries) (fams := fams) n := by
  simp only [validateLibraryHygienic, Bool.and_eq_true] at hvalid
  refine ⟨fun p hp fuel ctx ↦ Hygiene.eval_hygiene _ (Hygiene.sourceLeaf_respects dc lw) ?_
    fuel ctx, compile_sound_library hM E hchecks hR hk hvalid.2⟩
  have e : Hygiene.hygieneOK gs (Hygiene.normalize h gs none).1 p p =
      (gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
        Hygiene.alphaB (Hygiene.readsOf gs).get [] p p) := rfl
  rw [e, hvalid.1, hp]
  rfl

/-! ## §6a. Given summaries, through hygiene -/

/-- `validateHygienic` against the summaries `entries` of the renamed gadgets. -/
def validateHygienicWith (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (h : Hygiene.Header)
    (gs : PPMGadgetEnv) (p : QParamPPMAST) (entries : List (String × GSum))
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  Hygiene.hygieneOK gs (hygienic h gs p).1 p (hygienic h gs p).2 &&
    validateProgramWith fams π ck L sel μ (hygienic h gs p).1 entries (hygienic h gs p).2 qgs body

/-- **The whole program through hygiene, against given summaries**, as `compile_sound_hygienic`. -/
theorem compile_sound_hygienicWith (hM : M.Laws) (E : Encoding M N dc lw k)
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {p : QParamPPMAST} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateHygienicWith fams π ck L sel μ h gs p entries qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling L sel μ π.base.eligible entries (hygienic h gs p).2) ≤ fuel)
    (hok : ∀ vgs v, frontGadgets L sel μ π.base.eligible (hygienic h gs p).1 = some vgs →
      frontBodyPL L sel μ π.base.eligible (hygienic h gs p).2 = some v →
      LeavesOK N dc lw (CallOKs (sumsOf entries) N dc lw env vgs fuel)
        { env := env, aenv := aenv, base := 0 } v)
    (hinfam : InFamilies L sel N dc μ (desugared (hygienic h gs p).1) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar (hygienic h gs p).2))
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (hfan : FanOK M (wireOf N dc lw k) (FCallOK M (wireOf N dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  simp only [validateHygienicWith, Bool.and_eq_true] at hvalid
  rw [← Hygiene.eval_hygiene _ (Hygiene.sourceLeaf_respects dc lw) hvalid.1]
  exact compile_sound_programWith hM E hfams hchecks hR hk hvalid.2 fuel env aenv hfuel hok hinfam
    hq hfan R src r y

/-- `validateLibrary` against the summaries `entries`. -/
def validateLibraryWith (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout)
    (sel : Chooser) (μ : String → Mode) (gs : PPMGadgetEnv)
    (entries : List (String × GSum)) (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  match certWith π L sel μ gs entries with
  | none => false
  | some c =>
      c.vgs.all (fun vg ↦ c.entries.any (·.1 == vg.name)) &&
        checkGadgets fams π ck c.reads.get c.vgs qgs c.entries && vclosedB c.reads c.vgs &&
          readsB c.reads

/-- **A library validated against given summaries implements its source**, as
`compile_sound_library`. -/
theorem compile_sound_libraryWith (hM : M.Laws) (E : Encoding M N dc lw k)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {gs : PPMGadgetEnv} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibraryWith fams π ck L sel μ gs entries qgs = true) :
    ∃ c : Certificate, c.entries = entries ∧ frontGadgets L sel μ π.base.eligible gs = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (N := N) (dc := dc) (lw := lw) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOKs (sumsOf c.entries) N dc lw P c.vgs n)
        (QCallOK M qgs n)
        (FCallOK M (wireOf N dc lw k) qgs n) (sums := sumsOf c.entries) (fams := fams) n := by
  unfold validateLibraryWith at hvalid
  split at hvalid
  · cases hvalid
  · rename_i c hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨hall, hlaid⟩, hcl⟩, hglob⟩ := hvalid
    have hc' := hc
    simp only [certWith, Option.map_eq_some_iff] at hc'
    obtain ⟨vgs, hvgs, rfl⟩ := hc'
    refine ⟨_, rfl, hvgs, fun vg hvg ↦ ?_, fun P n ↦ callsOKs_fuel hM hchecks hR hk E
      (checkGadgets_sound hlaid) (vclosed_of hcl) (reads_of hglob) n⟩
    obtain ⟨e, he, hname⟩ := hall vg hvg
    simp only [sumsOf]
    cases hf : entries.find? (fun e ↦ e.1 == vg.name) with
    | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [hname])
    | some e' => exact ⟨e'.2, rfl⟩

/-- `validateLibraryHygienic` against the summaries `entries` of the renamed gadgets. -/
def validateLibraryHygienicWith (fams : List String) (π : ProtocolM) (ck : String → Nat)
    (L : FamLayout) (sel : Chooser) (μ : String → Mode)
    (h : Hygiene.Header) (gs : PPMGadgetEnv) (entries : List (String × GSum))
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
    validateLibraryWith fams π ck L sel μ (Hygiene.normalize h gs none).1 entries qgs

/-- **A library through hygiene, against given summaries**, as
`compile_sound_library_hygienic`. -/
theorem compile_sound_library_hygienicWith (hM : M.Laws) (E : Encoding M N dc lw k)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.floor) (hk : 0 < k)
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibraryHygienicWith fams π ck L sel μ h gs entries qgs = true) :
    (∀ p : QParamPPMAST, Hygiene.alphaB (Hygiene.readsOf gs).get [] p p = true → ∀ fuel ctx,
      eval (CanonicalPreparation.sourceLeaf dc lw) (Hygiene.normalize h gs none).1 fuel ctx p =
        eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p) ∧
    ∃ c : Certificate, c.entries = entries ∧
      frontGadgets L sel μ π.base.eligible (Hygiene.normalize h gs none).1 = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (N := N) (dc := dc) (lw := lw) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOKs (sumsOf c.entries) N dc lw P c.vgs n)
        (QCallOK M qgs n)
        (FCallOK M (wireOf N dc lw k) qgs n) (sums := sumsOf c.entries) (fams := fams) n := by
  simp only [validateLibraryHygienicWith, Bool.and_eq_true] at hvalid
  refine ⟨fun p hp fuel ctx ↦ Hygiene.eval_hygiene _ (Hygiene.sourceLeaf_respects dc lw) ?_
    fuel ctx, compile_sound_libraryWith hM E hchecks hR hk hvalid.2⟩
  have e : Hygiene.hygieneOK gs (Hygiene.normalize h gs none).1 p p =
      (gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
        Hygiene.alphaB (Hygiene.readsOf gs).get [] p p) := rfl
  rw [e, hvalid.1, hp]
  rfl

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean goodFormals_of
open FormalRV.Compile.Passes.LayoutM in
#verify_clean checkGadgets_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean validateProgram_spec
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_program
open FormalRV.Compile.Passes.LayoutM in
#verify_clean validateProgramWith_spec
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_programWith
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_library
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_hygienic
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_library_hygienic
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_hygienicWith
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_libraryWith
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_library_hygienicWith
