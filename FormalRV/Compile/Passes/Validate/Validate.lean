import FormalRV.Compile.Passes.EndToEnd.EndToEnd
import FormalRV.Compile.Passes.SingleFamily.SingleFamilyLibrary
import FormalRV.Compile.Passes.Hygiene
import FormalRV.Compile.Passes.Allocation.AllocationSound

/-!
# Translation validation of whole programs, gadgets included

`validateProgram` decides, for a source file (gadgets `gs`, body `p`) and a printed `.qec`
file (gadgets `qgs`, body), that every printed body is the rules' layout of the source:

* L3 and L4 select every gadget body and the program body (`frontGadget`, `select`);
* gadget summaries are computed (`summaries`, unverified: any certificate will do) and
  checked (`checkGadgets`): each summarised gadget's body is laid out by `derive` into a program
  its printed body converts from, with the calling convention's formals, lower-ranked callees,
  and names that respect the globals `G` no formal or loop binder shadows;
* the program body is validated against the summaries (`validateBody`).

A self-recursive gadget is summarised by its recurrence (`recursiveSummary`): the formal each
self-call passes one less of, one level's cost from a probe layout, and the finish laid out
with every self-call reserving the solved recurrence at its actuals.  `recOK` checks the
certificate (`recOK_sound`: the finish is the solved recurrence at every parameter point).

`compile_sound_program`: an accepted pair implements its source, at every call budget covering
the program's rank ceiling at the parameter point (`programFuel`), for every code model
satisfying the encoding interface and every parameter point where the source operands fit the
register and the printed program meets the model's obligations.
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
open FormalRV.QParamQEC.Syntax (Formal Prog)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.Compile.RecursiveResourceEnvelope (levels)

/-! ## §1. Checking gadget summaries -/

def goodFormalsB (fs : List Formal) (params : List String) : Bool :=
  decide (fs.length = params.length + 7) &&
    decide (fs.take (params.length + 5) = params.map Formal.idx ++ baseNames.map Formal.idx) &&
    (fs.drop (params.length + 5)).all isFamFormal

theorem goodFormals_of {fs : List Formal} {params : List String}
    (h : goodFormalsB fs params = true) : GoodFormals fs params := by
  simp only [goodFormalsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, ht⟩, hf⟩ := h
  have hd : (fs.drop (params.length + 5)).length = 2 := by simp [hl]
  obtain ⟨f₁, f₂, hdrop⟩ := List.length_eq_two.mp hd
  rw [hdrop] at hf
  refine ⟨f₁, f₂, hf f₁ (by simp), hf f₂ (by simp), ?_⟩
  rw [← List.take_append_drop (params.length + 5) fs, ht, hdrop]

/-- The summaries as a lookup. -/
def sumsOf (entries : List (String × GSum)) (g : String) : Option GSum :=
  (entries.find? (fun e ↦ e.1 == g)).map (·.2)

/-! ### Recursive gadgets -/

/-- A loop's trips, repeated: `k` copies when the trip count is the literal `k`. -/
def trips {α : Type} (n : IdxExpr) (l : List α) : List α :=
  match ce n with
  | .lit k => (List.replicate k l).flatten
  | _ => l

/-- The self-calls of gadget `g` in a body, once per run of a level: their actuals and data
bases. -/
def selfSites (g : String) : VProg → List (List IdxExpr × IdxExpr)
  | .seq a b | .ite _ a b => selfSites g a ++ selfSites g b
  | .guard _ b => selfSites g b
  | .forRange _ lo hi b => trips (.sub hi lo) (selfSites g b)
  | .forDown _ hi b => trips hi (selfSites g b)
  | .call h args δ => if h == g then [(args, δ)] else []
  | .skip | .leaf _ => []

/-- The sum of a list of expressions. -/
def sumE : List IdxExpr → IdxExpr
  | [] => .lit 0
  | e :: es => .add e (sumE es)

/-- One cursor of the recurrence certificate: the level's cost is the same at every self-call's
actuals, and the finish is one level plus every self-call's reservation. -/
def recFieldOK (sg : GSum) (ri : RecInfo) (sites : List (List IdxExpr × IdxExpr))
    (f : Cursors → IdxExpr) : Bool :=
  sites.all (fun s ↦
    decide (ce ((f ri.perLevel).subst (callSubst sg.params s.1 s.2)) = ce (f ri.perLevel))) &&
  decide (ce (f sg.finish.cur) = ce (.add (f ri.perLevel)
    (sumE (sites.map fun s ↦ selfReserve ri.rank
    ((f ri.solved).subst (callSubst sg.params s.1 s.2))))))

/-- **The recurrence certificate** (`solve_report`): one or two self-calls, each passing one less
of the rank formal; one level's cost the same at every call; the finish one level plus the
reservations.  Then the finish is the solved recurrence at every parameter point. -/
def recOK (sg : GSum) (ri : RecInfo) (sites : List (List IdxExpr × IdxExpr)) : Bool :=
  decide (ri.children = sites.length) && (ri.children == 1 || ri.children == 2) &&
    sites.all (fun s ↦ decide (ce ((IdxExpr.var ri.rank).subst (callSubst sg.params s.1 s.2)) =
      ce (.sub (.var ri.rank) (.lit 1)))) &&
    recFieldOK sg ri sites (·.syn) && recFieldOK sg ri sites (·.phys) &&
    recFieldOK sg ri sites (·.logical) && recFieldOK sg ri sites (·.records)

/-- The levels of a recursion, as a number. -/
def levelsN (c r : Nat) : Nat := if c = 1 then r + 1 else 2 ^ (r + 1) - 1

theorem eval_levels_subst (env : Env) (c : Nat) (r : String) (σ : List (String × IdxExpr)) :
    env.eval ((levels c r).subst σ) = levelsN c (env.eval ((IdxExpr.var r).subst σ)) := by
  unfold levels levelsN
  split_ifs <;> rfl

theorem eval_levels (env : Env) (c : Nat) (r : String) :
    env.eval (levels c r) = levelsN c (env.eval (.var r)) := by
  unfold levels levelsN
  split_ifs <;> rfl

/-- A level is one more than its children's levels. -/
theorem levelsN_step {c : Nat} (hc : c = 1 ∨ c = 2) (r : Nat) :
    levelsN c r = 1 + c * (if r = 0 then 0 else levelsN c (r - 1)) := by
  rcases hc with rfl | rfl
  · simp only [levelsN, ite_true]
    split_ifs <;> omega
  · have e : ∀ m, levelsN 2 m = 2 ^ (m + 1) - 1 := fun m ↦ by simp [levelsN]
    rw [e, e]
    split_ifs with h
    · subst h; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.pow_succ 2 (m + 1)]
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      omega

theorem eval_selfReserve (env : Env) (r : String) (w : IdxExpr) :
    env.eval (selfReserve r w) = if env.eval (.var r) = 0 then 0 else env.eval w := by
  have e : env.eval (selfReserve r w) = (1 - (1 - (env.eval (.var r) - 0))) * env.eval w := rfl
  rw [e]
  split_ifs with h
  · rw [h]; simp
  · have : 1 - (1 - (env.eval (.var r) - 0)) = 1 := by omega
    rw [this, Nat.one_mul]

theorem eval_sumE_const (env : Env) {α : Type} (f : α → IdxExpr) (t : Nat) :
    ∀ l : List α, (∀ a ∈ l, env.eval (f a) = t) → env.eval (sumE (l.map f)) = l.length * t
  | [], _ => by show 0 = 0 * t; simp
  | a :: l, h => by
      show env.eval (f a) + env.eval (sumE (l.map f)) = (l.length + 1) * t
      rw [h a (List.mem_cons_self ..),
        eval_sumE_const env f t l (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem recFieldOK_sound {sg : GSum} {ri : RecInfo} {sites : List (List IdxExpr × IdxExpr)}
    {f : Cursors → IdxExpr} (hc : ri.children = sites.length)
    (hcc : ri.children = 1 ∨ ri.children = 2)
    (hr : ∀ s ∈ sites, ce ((IdxExpr.var ri.rank).subst (callSubst sg.params s.1 s.2)) =
      ce (.sub (.var ri.rank) (.lit 1)))
    (hs : f ri.solved = .mul (levels ri.children ri.rank) (f ri.perLevel))
    (h : recFieldOK sg ri sites f = true) (env : Env) :
    env.eval (f sg.finish.cur) = env.eval (f ri.solved) := by
  simp only [recFieldOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hinv, hfin⟩ := h
  have h1 := congrArg env.eval hfin
  rw [eval_ce, eval_ce] at h1
  have hterm : ∀ s ∈ sites,
      env.eval (selfReserve ri.rank ((f ri.solved).subst (callSubst sg.params s.1 s.2))) =
        if env.eval (.var ri.rank) = 0 then 0
        else levelsN ri.children (env.eval (.var ri.rank) - 1) * env.eval (f ri.perLevel) := by
    intro s hsm
    rw [eval_selfReserve]
    split_ifs with h0
    · rfl
    · rw [hs]
      show env.eval ((levels ri.children ri.rank).subst _) *
        env.eval ((f ri.perLevel).subst _) = _
      rw [eval_levels_subst]
      have e1 := congrArg env.eval (hr s hsm)
      rw [eval_ce, eval_ce] at e1
      have e2 := congrArg env.eval (hinv s hsm)
      rw [eval_ce, eval_ce] at e2
      rw [e1, e2]
      rfl
  have hsE : env.eval (f ri.solved) =
      env.eval (levels ri.children ri.rank) * env.eval (f ri.perLevel) := by
    rw [hs]; rfl
  rw [h1, hsE]
  show env.eval (f ri.perLevel) + env.eval (sumE _) =
    env.eval (levels ri.children ri.rank) * env.eval (f ri.perLevel)
  rw [eval_sumE_const env _ _ sites hterm, ← hc, eval_levels,
    levelsN_step hcc (env.eval (.var ri.rank))]
  split_ifs
  · simp
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

/-- **The recurrence certificate is sound**: the finish evaluates as the solved recurrence. -/
theorem recOK_sound {sg : GSum} {ri : RecInfo} {sites : List (List IdxExpr × IdxExpr)}
    (h : recOK sg ri sites = true) (env : Env) : Cursors.EvalEq env sg.finish.cur ri.solved := by
  simp only [recOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hcc⟩, hr⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  exact ⟨recFieldOK_sound hc hcc hr rfl h1 env, recFieldOK_sound hc hcc hr rfl h2 env,
    recFieldOK_sound hc hcc hr rfl h3 env, recFieldOK_sound hc hcc hr rfl h4 env⟩

/-- The names a gadget's summary may mention: its formals, the data base and the globals. -/
def scopedB (sg : GSum) (G : List String) (x : String) : Bool :=
  sg.params.contains x || x == rvDatabase || G.contains x

theorem scopedB_spec {sg : GSum} {G : List String} {x : String} (h : scopedB sg G x = true) :
    x ∈ sg.params ∨ x = rvDatabase ∨ x ∈ G := by
  simp only [scopedB, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  rcases h with (h1 | h1) | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- One summarised gadget, checked. -/
def checkGadget (fam : String) (π : Protocol) (nchecks : Nat) (sums : String → Option GSum)
    (R : String → List String) (vgs : List VGadget) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (g : String) (sg : GSum) : Bool :=
  match vgs.find? (fun h ↦ h.name == g), qgs.find? (fun h ↦ h.gname == g) with
  | some vg, some qg =>
      decide (vg.params = sg.params) && goodFormalsB qg.gformals sg.params &&
      (match derive fam π nchecks sums sg.ceiling [] ⟨zeroCursors, [], [], 0, sg.finish.mirror⟩ 0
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

def checkGadgets (fam : String) (π : Protocol) (nchecks : Nat) (R : String → List String)
    (vgs : List VGadget) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (entries : List (String × GSum)) : Bool :=
  entries.all fun e ↦ checkGadget fam π nchecks (sumsOf entries) R vgs qgs e.1 e.2

theorem checkGadgets_sound {fam : String} {π : Protocol} {nchecks : Nat} {R : String → List String}
    {vgs : List VGadget} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {entries : List (String × GSum)} (h : checkGadgets fam π nchecks R vgs qgs entries = true) :
    GadgetsLaid fam π nchecks (sumsOf entries) R vgs qgs := by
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
        have hs := derive_sound fam π nchecks (sumsOf entries) e.2.ceiling vg.body [] _ 0 q Γf n hd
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

/-- A read map: each gadget with the globals its cone reads free. -/
abbrev Reads := List (String × List String)

def Reads.get (m : Reads) (g : String) : List String :=
  ((m.find? (·.1 == g)).map (·.2)).getD []

/-- The read map covers every gadget body and is closed under calls, decided. -/
def vclosedB (m : Reads) (vgs : List VGadget) : Bool :=
  vgs.all fun vg ↦ (vfv vg.body).all (fun x ↦
    vg.params.contains x || x == rvDatabase || (m.get vg.name).contains x) &&
    (vbelow m.get vg.body).all (m.get vg.name).contains

theorem vclosed_of {m : Reads} {vgs : List VGadget} (h : vclosedB m vgs = true) :
    VClosed m.get vgs := by
  intro vg hvg
  have hv := List.all_eq_true.mp h vg hvg
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ by simpa using hv.2 x hx⟩
  have := hv.1 x hx
  simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at this
  rcases this with (h1 | h1) | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- No name the read map lists is reserved or the data base. -/
def readsB (m : Reads) : Bool :=
  m.all fun e ↦ e.2.all fun x ↦ !reserved x && x != rvDatabase

theorem reads_of {m : Reads} (h : readsB m = true) :
    ∀ g, ∀ x ∈ m.get g, reserved x = false ∧ x ≠ rvDatabase := by
  intro g x hx
  simp only [Reads.get] at hx
  cases hf : m.find? (·.1 == g) with
  | none => simp [hf] at hx
  | some e =>
      simp only [hf, Option.map_some, Option.getD_some] at hx
      have := List.all_eq_true.mp (List.all_eq_true.mp h e (List.mem_of_find?_eq_some hf)) x hx
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, bne_iff_ne, ne_eq] at this
      exact this

/-! ## §2. Computing the certificate (unverified) -/

/-- How deep the calls of a body nest: the sum of its callees' depths at their actuals. -/
def depthOf (sums : String → Option GSum) : VProg → IdxExpr
  | .seq a b | .ite _ a b => .add (depthOf sums a) (depthOf sums b)
  | .guard _ b | .forRange _ _ _ b | .forDown _ _ b => depthOf sums b
  | .call g args δ =>
      match sums g with
      | some sg => sg.depth.subst (callSubst sg.params args δ)
      | none => .lit 0
  | .skip | .leaf _ => .lit 0

/-- The formal a recursion descends on: the one every self-call passes one less of
(`Recursive_contract`). -/
def rankFormal (params : List String) (sites : List (List IdxExpr × IdxExpr)) : Option String :=
  params.find? fun r ↦ sites.all fun s ↦
    decide (ce ((IdxExpr.var r).subst (callSubst params s.1 s.2)) = ce (.sub (.var r) (.lit 1)))

/-- A recursive gadget's summary (`recursive_stub`, `solve_report`): a probe layout whose
self-calls reserve nothing gives one level's cost; the layout whose self-calls reserve the
solved recurrence gives the finish. -/
def recursiveSummary (fam : String) (π : Protocol) (nchecks : Nat) (acc : List (String × GSum))
    (vg : VGadget) (sites : List (List IdxExpr × IdxExpr)) : Option GSum :=
  match rankFormal vg.params sites with
  | none => none
  | some r =>
      let stub (pb : List IdxExpr) (L : Cursors) (Γ : LState) : GSum :=
        ⟨vg.params, Γ, acc.length + 1, .var r, some ⟨r, sites.length, L, pb⟩⟩
      let start : LState := ⟨zeroCursors, [], [], 0, π.mirror⟩
      let lay (pb : List IdxExpr) (L : Cursors) :=
        derive fam π nchecks (sumsOf (acc ++ [(vg.name, stub pb L start)]))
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
def summaries (fam : String) (π : Protocol) (nchecks : Nat) (vgs : List VGadget) :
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
            match derive fam π nchecks (sumsOf acc) (.add (.lit (acc.length + 1)) depth) []
                ⟨zeroCursors, [], [], 0, π.mirror⟩ 0 vg.body with
            | none => acc
            | some (_, Γf, _) =>
                summaries fam π nchecks vgs fuel
                  (acc ++ [(vg.name, ⟨vg.params, Γf, acc.length + 1, depth, none⟩)])
          else
            match recursiveSummary fam π nchecks acc vg sites with
            | none => acc
            | some sg => summaries fam π nchecks vgs fuel (acc ++ [(vg.name, sg)])

/-- The read map of the gadgets (unverified; `vclosedB` checks it): each gadget's own free
globals, then what its callees read, iterated once per gadget. -/
def readsIter (own : List (String × List String × List String)) : Nat → Reads → Reads
  | 0, m => m
  | n + 1, m =>
      let m' := own.map fun e ↦ (e.1, (e.2.1 ++ e.2.2.flatMap m.get).eraseDups)
      if m' == m then m else readsIter own n m'

def readsOf (vgs : List VGadget) : Reads :=
  let own := vgs.map fun vg ↦ (vg.name,
    ((vfv vg.body).filter fun x ↦ !vg.params.contains x && x != rvDatabase).eraseDups,
    (vcalls vg.body).eraseDups)
  readsIter own (vgs.length + 1) (own.map fun e ↦ (e.1, e.2.1))

/-- The largest rank a certificate gives. -/
def rankBound (entries : List (String × GSum)) : Nat :=
  (entries.map (·.2.rank)).foldr max 0

/-! ## §3. The front end on gadgets -/

/-- L3 and L4 on every gadget, with the two admission checks of the source program. -/
def frontGadgets (fam : String) (k : Nat) (el : Layout.FrontOpts) :
    PPMGadgetEnv → Option (List VGadget)
  | [] => some []
  | g :: gs =>
      match frontGadget fam k el g with
      | some vg =>
          if freshPlacements g.body && reservedFree g.body then
            (frontGadgets fam k el gs).map (vg :: ·)
          else none
      | none => none

theorem frontGadgets_spec {fam : String} {k : Nat} {el : Layout.FrontOpts} :
    ∀ {gs : PPMGadgetEnv} {vgs : List VGadget}, frontGadgets fam k el gs = some vgs →
      List.Forall₂ (fun g vg ↦ frontGadget fam k el g = some vg ∧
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

/-- The certificate a program is validated against: its selected gadgets, their summaries and
the globals each gadget's cone reads. -/
structure Certificate where
  vgs : List VGadget
  entries : List (String × GSum)
  reads : Reads

def certify (fam : String) (π : Protocol) (nchecks k : Nat) (gs : PPMGadgetEnv) :
    Option Certificate :=
  (frontGadgets fam k π.eligible gs).map fun vgs ↦
    ⟨vgs, summaries fam π nchecks vgs vgs.length [], readsOf vgs⟩

/-- The rank ceiling of the program body: above every summarised gadget, and above the nesting
of the recursive gadgets it calls. -/
def programCeiling (fam : String) (k : Nat) (el : Layout.FrontOpts) (entries : List (String × GSum))
    (p : QParamPPMAST) : IdxExpr :=
  .add (.lit (rankBound entries + 1))
    (match frontBody fam k el p with
     | some v => ce (depthOf (sumsOf entries) v)
     | none => .lit 0)

/-- The call budget a validated program needs at a parameter point: its rank ceiling there. -/
def programFuel (fam : String) (π : Protocol) (nchecks k : Nat) (gs : PPMGadgetEnv)
    (p : QParamPPMAST) (env : VarEnv) (aenv : ArrEnv) : Nat :=
  match certify fam π nchecks k gs with
  | some c => (qenv { env := env, aenv := aenv, base := 0 }).eval
    (programCeiling fam k π.eligible c.entries p)
  | none => 0

/-- The program body's loop binders shadow no global its calls read. -/
def bindersB (fam : String) (k : Nat) (el : Layout.FrontOpts)
    (R : String → List String) (p : QParamPPMAST) : Bool :=
  match frontBody fam k el p with
  | some v => (vbinders v).all fun x ↦ !(vbelow R v).contains x
  | none => false

/-- **Translation validation of a whole program**: gadgets and body. -/
def validateProgram (fam : String) (π : Protocol) (nchecks k : Nat) (gs : PPMGadgetEnv)
    (p : QParamPPMAST) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  match certify fam π nchecks k gs with
  | none => false
  | some c =>
      checkGadgets fam π nchecks c.reads.get c.vgs qgs c.entries && vclosedB c.reads c.vgs &&
        readsB c.reads && bindersB fam k π.eligible c.reads.get p &&
        validateBody fam π nchecks k (sumsOf c.entries)
          (programCeiling fam k π.eligible c.entries p) p body

theorem validateProgram_spec {fam : String} {π : Protocol} {nchecks k : Nat}
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (h : validateProgram fam π nchecks k gs p qgs body = true) :
    ∃ c, certify fam π nchecks k gs = some c ∧ frontGadgets fam k π.eligible gs = some c.vgs ∧
      GadgetsLaid fam π nchecks (sumsOf c.entries) c.reads.get c.vgs qgs ∧
      VClosed c.reads.get c.vgs ∧
      (∀ g, ∀ x ∈ c.reads.get g, reserved x = false ∧ x ≠ rvDatabase) ∧
      bindersB fam k π.eligible c.reads.get p = true ∧
      validateBody fam π nchecks k (sumsOf c.entries) (programCeiling fam k π.eligible c.entries p)
      p body = true := by
  unfold validateProgram at h
  split at h
  · cases h
  · rename_i c hc
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hlaid, hcl⟩, hglob⟩, hbind⟩, hbody⟩ := h
    have hvgs : frontGadgets fam k π.eligible gs = some c.vgs := by
      simp only [certify, Option.map_eq_some_iff] at hc
      obtain ⟨vgs, hf, rfl⟩ := hc
      exact hf
    exact ⟨c, hc, hvgs, checkGadgets_sound hlaid, vclosed_of hcl, reads_of hglob, hbind, hbody⟩

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat}

/-- **A validated program implements its source.**  For a source file (gadgets `gs`, body `p`)
and a printed `.qec` file (gadgets `qgs`, body `body`) that `validateProgram` accepts, at every
call budget covering the program's rank ceiling, for every code model satisfying the encoding
interface and every parameter point where the source operands are valid, the printed body,
run against the model on the encoded input, simulates the source program. -/
theorem compile_sound_program (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateProgram fam π nchecks k gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fam π nchecks k gs p env aenv ≤ fuel)
    (hok : ∀ vgs v, frontGadgets fam k π.eligible gs = some vgs → frontBody fam k π.eligible p =
    some v →
      LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  obtain ⟨c, hc, hvgs, hlaid, hclosed, hG, hbind, hbody⟩ := validateProgram_spec hvalid
  have hC : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling fam k π.eligible c.entries p) ≤ fuel := by
    simpa only [programFuel, hc] using hfuel
  refine compile_sound_validate hM E hfam hchecks hR hk (frontGadgets_spec hvgs) hlaid hclosed hG
    fuel p body hbody env aenv (fun v hv ↦ ⟨?_, hok c.vgs v hvgs hv⟩) hq hC R src r y
  intro x hx
  simp only [bindersB, hv, List.all_eq_true] at hbind
  simpa using hbind x hx


/-! ## §4b. Summaries given as data

`certify` computes the gadget summaries, and nothing in the soundness proof depends on how they
were found: only the checks do.  So the summaries can also be given as data, the literal a
kernel check reads instead of recomputing them for every part; the selected gadgets and their
read map are still computed from the source. -/

/-- The certificate with the summaries `entries`. -/
def certWith (fam : String) (π : Protocol) (k : Nat) (gs : PPMGadgetEnv)
    (entries : List (String × GSum)) : Option Certificate :=
  (frontGadgets fam k π.eligible gs).map fun vgs ↦ ⟨vgs, entries, readsOf vgs⟩

/-- `validateProgram` against the summaries `entries`. -/
def validateProgramWith (fam : String) (π : Protocol) (nchecks k : Nat) (gs : PPMGadgetEnv)
    (entries : List (String × GSum)) (p : QParamPPMAST)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  match certWith fam π k gs entries with
  | none => false
  | some c =>
      checkGadgets fam π nchecks c.reads.get c.vgs qgs c.entries && vclosedB c.reads c.vgs &&
        readsB c.reads && bindersB fam k π.eligible c.reads.get p &&
        validateBody fam π nchecks k (sumsOf c.entries)
          (programCeiling fam k π.eligible c.entries p) p body

theorem validateProgramWith_spec {fam : String} {π : Protocol} {nchecks k : Nat}
    {gs : PPMGadgetEnv} {entries : List (String × GSum)} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (h : validateProgramWith fam π nchecks k gs entries p qgs body = true) :
    ∃ c : Certificate, c.entries = entries ∧ frontGadgets fam k π.eligible gs = some c.vgs ∧
      GadgetsLaid fam π nchecks (sumsOf c.entries) c.reads.get c.vgs qgs ∧
      VClosed c.reads.get c.vgs ∧
      (∀ g, ∀ x ∈ c.reads.get g, reserved x = false ∧ x ≠ rvDatabase) ∧
      bindersB fam k π.eligible c.reads.get p = true ∧
      validateBody fam π nchecks k (sumsOf c.entries) (programCeiling fam k π.eligible c.entries p)
      p body = true := by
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
theorem compile_sound_programWith (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {entries : List (String × GSum)} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateProgramWith fam π nchecks k gs entries p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling fam k π.eligible entries p) ≤ fuel)
    (hok : ∀ vgs v, frontGadgets fam k π.eligible gs = some vgs → frontBody fam k π.eligible p =
      some v →
      LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  obtain ⟨c, rfl, hvgs, hlaid, hclosed, hG, hbind, hbody⟩ := validateProgramWith_spec hvalid
  refine compile_sound_validate hM E hfam hchecks hR hk (frontGadgets_spec hvgs) hlaid hclosed hG
    fuel p body hbody env aenv (fun v hv ↦ ⟨?_, hok c.vgs v hvgs hv⟩) hq hfuel R src r y
  intro x hx
  simp only [bindersB, hv, List.all_eq_true] at hbind
  simpa using hbind x hx

/-! ## §5. Gadget libraries -/

/-- **Translation validation of a gadget library**, a source without a program body: every
gadget is summarised, and every summary checks against the printed gadgets. -/
def validateLibrary (fam : String) (π : Protocol) (nchecks k : Nat) (gs : PPMGadgetEnv)
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  match certify fam π nchecks k gs with
  | none => false
  | some c =>
      c.vgs.all (fun vg ↦ c.entries.any (·.1 == vg.name)) &&
        checkGadgets fam π nchecks c.reads.get c.vgs qgs c.entries && vclosedB c.reads c.vgs &&
          readsB c.reads

/-- **A validated library implements its source**: every gadget is summarised, and at every
call budget the call algebras of the two semantics implement every call of a summarised gadget
whose rank lies below the budget, from any caller state into the call rule's final state. -/
theorem compile_sound_library (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibrary fam π nchecks k gs qgs = true) :
    ∃ c, certify fam π nchecks k gs = some c ∧ frontGadgets fam k π.eligible gs = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (dc := dc) (lw := lw) (k := k) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOK dc lw k P c.vgs n) (QCallOK M qgs n)
        (sums := sumsOf c.entries) (fam := fam) n := by
  unfold validateLibrary at hvalid
  split at hvalid
  · cases hvalid
  · rename_i c hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨hall, hlaid⟩, hcl⟩, hglob⟩ := hvalid
    have hvgs : frontGadgets fam k π.eligible gs = some c.vgs := by
      simp only [certify, Option.map_eq_some_iff] at hc
      obtain ⟨vgs, hf, rfl⟩ := hc
      exact hf
    have hsum : ∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg := by
      intro vg hvg
      obtain ⟨e, he, hname⟩ := hall vg hvg
      simp only [sumsOf]
      cases hf : c.entries.find? (fun e ↦ e.1 == vg.name) with
      | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [hname])
      | some e' => exact ⟨e'.2, rfl⟩
    exact ⟨c, hc, hvgs, hsum, fun P n ↦ LayoutM.callsOK_fuel_single hM hchecks hR hk E
      (checkGadgets_sound hlaid) hsum (vclosed_of hcl) (reads_of hglob) n⟩

/-! ## §6. Programs R1 renames -/

/-- The program `validateHygienic` validates: the source renamed as R1 renames it. -/
def hygienic (h : Hygiene.Header) (gs : PPMGadgetEnv) (p : QParamPPMAST) :
    PPMGadgetEnv × QParamPPMAST :=
  match Hygiene.normalize h gs (some p) with
  | (gs', some p') => (gs', p')
  | (gs', none) => (gs', p)

/-- **Translation validation through R1's hygiene**: rename the source as R1 does
(`Hygiene.normalize`, unverified), check that the renaming is invisible to the source semantics
(`Hygiene.hygieneOK`), and validate the renamed program. -/
def validateHygienic (fam : String) (π : Protocol) (nchecks k : Nat) (h : Hygiene.Header)
    (gs : PPMGadgetEnv) (p : QParamPPMAST) (qgs : List FormalRV.QParamQEC.Syntax.Gadget)
    (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  Hygiene.hygieneOK gs (hygienic h gs p).1 p (hygienic h gs p).2 &&
    validateProgram fam π nchecks k (hygienic h gs p).1 (hygienic h gs p).2 qgs body

/-- **The whole program through hygiene**: a printed program validated against the renamed
source implements the source as written. -/
theorem compile_sound_hygienic (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateHygienic fam π nchecks k h gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fam π nchecks k (hygienic h gs p).1 (hygienic h gs p).2 env aenv ≤ fuel)
    (hok : ∀ vgs v, frontGadgets fam k π.eligible (hygienic h gs p).1 = some vgs →
      frontBody fam k π.eligible (hygienic h gs p).2 = some v →
      LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  simp only [validateHygienic, Bool.and_eq_true] at hvalid
  rw [← Hygiene.eval_hygiene _ (Hygiene.sourceLeaf_respects dc lw) hvalid.1]
  exact compile_sound_program hM E hfam hchecks hR hk hvalid.2 fuel env aenv hfuel hok hq R src r y

/-- The gadget half of `Hygiene.hygieneOK`: the renamed gadgets are α-variants of the
originals. -/
def gadgetsHygienic (gs gs' : PPMGadgetEnv) : Bool :=
  gs'.length == gs.length && Hygiene.readsClosedB (Hygiene.readsOf gs).get gs &&
    (gs.zip gs').all (fun q ↦ Hygiene.gadgetOK (Hygiene.readsOf gs).get q.1 q.2)

/-- **A library through R1's hygiene**: the gadgets renamed as R1 renames them
(`Hygiene.normalize`, unverified), checked α-variants of the originals, validated. -/
def validateLibraryHygienic (fam : String) (π : Protocol) (nchecks k : Nat) (h : Hygiene.Header)
    (gs : PPMGadgetEnv) (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
    validateLibrary fam π nchecks k (Hygiene.normalize h gs none).1 qgs

/-- **A library validated through hygiene implements its source**: every client program that
captures none of the library's globals runs the same against the renamed gadgets as against
the originals, and the printed gadgets implement the renamed ones (`compile_sound_library`). -/
theorem compile_sound_library_hygienic (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibraryHygienic fam π nchecks k h gs qgs = true) :
    (∀ p : QParamPPMAST, Hygiene.alphaB (Hygiene.readsOf gs).get [] p p = true → ∀ fuel ctx,
      eval (CanonicalPreparation.sourceLeaf dc lw) (Hygiene.normalize h gs none).1 fuel ctx p =
        eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p) ∧
    ∃ c, certify fam π nchecks k (Hygiene.normalize h gs none).1 = some c ∧
      frontGadgets fam k π.eligible (Hygiene.normalize h gs none).1 = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (dc := dc) (lw := lw) (k := k) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOK dc lw k P c.vgs n) (QCallOK M qgs n)
        (sums := sumsOf c.entries) (fam := fam) n := by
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
def validateHygienicWith (fam : String) (π : Protocol) (nchecks k : Nat) (h : Hygiene.Header)
    (gs : PPMGadgetEnv) (p : QParamPPMAST) (entries : List (String × GSum))
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : FormalRV.QParamQEC.Syntax.Prog) : Bool :=
  Hygiene.hygieneOK gs (hygienic h gs p).1 p (hygienic h gs p).2 &&
    validateProgramWith fam π nchecks k (hygienic h gs p).1 entries (hygienic h gs p).2 qgs body

/-- **The whole program through hygiene, against given summaries**, as `compile_sound_hygienic`. -/
theorem compile_sound_hygienicWith (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {p : QParamPPMAST} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateHygienicWith fam π nchecks k h gs p entries qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling fam k π.eligible entries (hygienic h gs p).2) ≤ fuel)
    (hok : ∀ vgs v, frontGadgets fam k π.eligible (hygienic h gs p).1 = some vgs →
      frontBody fam k π.eligible (hygienic h gs p).2 = some v →
      LeavesOK dc lw k (CallOK dc lw k env vgs fuel) { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  simp only [validateHygienicWith, Bool.and_eq_true] at hvalid
  rw [← Hygiene.eval_hygiene _ (Hygiene.sourceLeaf_respects dc lw) hvalid.1]
  exact compile_sound_programWith hM E hfam hchecks hR hk hvalid.2 fuel env aenv hfuel hok hq
    R src r y

/-- `validateLibrary` against the summaries `entries`. -/
def validateLibraryWith (fam : String) (π : Protocol) (nchecks k : Nat) (gs : PPMGadgetEnv)
    (entries : List (String × GSum)) (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  match certWith fam π k gs entries with
  | none => false
  | some c =>
      c.vgs.all (fun vg ↦ c.entries.any (·.1 == vg.name)) &&
        checkGadgets fam π nchecks c.reads.get c.vgs qgs c.entries && vclosedB c.reads c.vgs &&
          readsB c.reads

/-- **A library validated against given summaries implements its source**, as
`compile_sound_library`. -/
theorem compile_sound_libraryWith (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibraryWith fam π nchecks k gs entries qgs = true) :
    ∃ c : Certificate, c.entries = entries ∧ frontGadgets fam k π.eligible gs = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (dc := dc) (lw := lw) (k := k) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOK dc lw k P c.vgs n) (QCallOK M qgs n)
        (sums := sumsOf c.entries) (fam := fam) n := by
  unfold validateLibraryWith at hvalid
  split at hvalid
  · cases hvalid
  · rename_i c hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨hall, hlaid⟩, hcl⟩, hglob⟩ := hvalid
    have hc' := hc
    simp only [certWith, Option.map_eq_some_iff] at hc'
    obtain ⟨vgs, hvgs, rfl⟩ := hc'
    have hsum : ∀ vg ∈ vgs, ∃ sg, sumsOf entries vg.name = some sg := by
      intro vg hvg
      obtain ⟨e, he, hname⟩ := hall vg hvg
      simp only [sumsOf]
      cases hf : entries.find? (fun e ↦ e.1 == vg.name) with
      | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [hname])
      | some e' => exact ⟨e'.2, rfl⟩
    exact ⟨_, rfl, hvgs, hsum, fun P n ↦ LayoutM.callsOK_fuel_single hM hchecks hR hk E
      (checkGadgets_sound hlaid) hsum (vclosed_of hcl) (reads_of hglob) n⟩

/-- `validateLibraryHygienic` against the summaries `entries` of the renamed gadgets. -/
def validateLibraryHygienicWith (fam : String) (π : Protocol) (nchecks k : Nat)
    (h : Hygiene.Header) (gs : PPMGadgetEnv) (entries : List (String × GSum))
    (qgs : List FormalRV.QParamQEC.Syntax.Gadget) : Bool :=
  gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
    validateLibraryWith fam π nchecks k (Hygiene.normalize h gs none).1 entries qgs

/-- **A library through hygiene, against given summaries**, as
`compile_sound_library_hygienic`. -/
theorem compile_sound_library_hygienicWith (hM : M.Laws) (E : Encoding M fam dc lw k)
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (hk : 0 < k)
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {entries : List (String × GSum)}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hvalid : validateLibraryHygienicWith fam π nchecks k h gs entries qgs = true) :
    (∀ p : QParamPPMAST, Hygiene.alphaB (Hygiene.readsOf gs).get [] p p = true → ∀ fuel ctx,
      eval (CanonicalPreparation.sourceLeaf dc lw) (Hygiene.normalize h gs none).1 fuel ctx p =
        eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p) ∧
    ∃ c : Certificate, c.entries = entries ∧
      frontGadgets fam k π.eligible (Hygiene.normalize h gs none).1 = some c.vgs ∧
      (∀ vg ∈ c.vgs, ∃ sg, sumsOf c.entries vg.name = some sg) ∧
      ∀ (P : VarEnv) n, CallsOK E (vcallAlg (dc := dc) (lw := lw) (k := k) c.vgs n)
        (qcallAlg M qgs n) c.reads.get P (CallOK dc lw k P c.vgs n) (QCallOK M qgs n)
        (sums := sumsOf c.entries) (fam := fam) n := by
  simp only [validateLibraryHygienicWith, Bool.and_eq_true] at hvalid
  refine ⟨fun p hp fuel ctx ↦ Hygiene.eval_hygiene _ (Hygiene.sourceLeaf_respects dc lw) ?_
    fuel ctx, compile_sound_libraryWith hM E hchecks hR hk hvalid.2⟩
  have e : Hygiene.hygieneOK gs (Hygiene.normalize h gs none).1 p p =
      (gadgetsHygienic gs (Hygiene.normalize h gs none).1 &&
        Hygiene.alphaB (Hygiene.readsOf gs).get [] p p) := rfl
  rw [e, hvalid.1, hp]
  rfl

/-! ## §6b. The kept registers of a printed file -/

def selSrcRegs : FormalRV.QParamQEC.Syntax.CSel → List FormalRV.QParamPPM.CReg
  | .src r _ => [r]
  | .not s => selSrcRegs s
  | _ => []

def stmtSrcRegs : FormalRV.QParamQEC.Syntax.Stmt → List FormalRV.QParamPPM.CReg
  | .storeSrc r _ sel => r :: selSrcRegs sel
  | .condFrame sels _ | .condMerge sels _ _ => sels.flatMap selSrcRegs
  | _ => []

def progSrcRegs : Prog → List FormalRV.QParamPPM.CReg
  | .skip | .call _ _ => []
  | .stmt i => stmtSrcRegs i
  | .seq a b => progSrcRegs a ++ progSrcRegs b
  | .forRange _ _ _ b => progSrcRegs b
  | .guard sels b => sels.flatMap selSrcRegs ++ progSrcRegs b

/-- The source registers a printed file keeps in the source record register: those some unit
stores into or reads a cell of, in the order `c`, `m`.  The validators' `π.mirror`; any other
choice is sound too, and fails to convert. -/
def keptRegs (qgs : List FormalRV.QParamQEC.Syntax.Gadget) (body : Prog) :
    List FormalRV.QParamPPM.CReg :=
  let all := progSrcRegs body ++ qgs.flatMap (fun g ↦ progSrcRegs g.gbody)
  [FormalRV.QParamPPM.CReg.c, .m].filter (all.contains ·)

/-! ## §7. Allocation -/

section allocation

open FormalRV.Compile.Passes.Allocation

/-- The header's declared totals cover the layout's final cursors at every parameter point:
`anc` physical ancillas and `blocks` logical-ancilla blocks, decided on the normal forms of
canonical forms (`ce`). -/
def totalsB (fam : String) (π : Protocol) (nchecks k : Nat) (gs : PPMGadgetEnv)
    (p : QParamPPMAST) (anc blocks : IdxExpr) : Bool :=
  match certify fam π nchecks k gs with
  | none => false
  | some c =>
      match frontBody fam k π.eligible p with
      | none => false
      | some v =>
          match derive fam π nchecks (sumsOf c.entries)
            (programCeiling fam k π.eligible c.entries p) []
              ⟨zeroCursors, [], [], 0, π.mirror⟩ 0 v with
          | none => false
          | some (_, Γ2, _) =>
              FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (ce Γ2.cur.phys))
                  (FormalRV.Core.Symbolic.norm (ce anc)) &&
                FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (ce Γ2.cur.logical))
                  (FormalRV.Core.Symbolic.norm (ce blocks))

theorem withinTotals_of_good {env : Env} {Γ : LState} {L : Ledger} (h : Good env Γ L)
    {anc blocks : Nat} (hp : env.physAt Γ.cur.phys ≤ anc)
    (hl : env.frame.logical + env.eval Γ.cur.logical ≤ blocks) :
    withinTotals anc blocks L = true := by
  simp only [withinTotals, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun i hi ↦ (h.phys i hi).imp id (fun h1 ↦ le_trans h1 hp),
    fun i hi ↦ (h.log i hi).imp id (fun h1 ↦ le_trans h1 hl)⟩

/-- **A validated program allocates soundly, within its header's totals**: at every parameter
point and every call budget covering its rank ceiling, the allocation walk of the printed body
succeeds from the empty ledger (every allocation site fresh, every ancilla and every
logical-ancilla block a statement names allocated before it and in scope, every helper one
qubit, every check and extraction workspace one qubit per measurement), and every band lies
below the header's totals. -/
theorem ledger_sound_program {fam : String} {π : Protocol} {nchecks k : Nat}
    (hfam : fam ≠ "LogicalAncilla") {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : Prog}
    (hvalid : validateProgram fam π nchecks k gs p qgs body = true)
    {anc blocks : IdxExpr} (htot : totalsB fam π nchecks k gs p anc blocks = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fam π nchecks k gs p env aenv ≤ fuel) :
    ∃ L, allocRun qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body {} = .ok L ∧
      withinTotals ((qenv { env := env, aenv := aenv, base := 0 }).eval anc)
        ((qenv { env := env, aenv := aenv, base := 0 }).eval blocks) L = true := by
  obtain ⟨c, hc, _, hlaid, _, hG, hbind, hbody⟩ := validateProgram_spec hvalid
  obtain ⟨v, q, Γ2, n2, hv, hd, _, _, hconv⟩ := validateBody_spec hbody
  have hC : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling fam k π.eligible c.entries p) ≤ fuel := by
    simpa only [programFuel, hc] using hfuel
  have hbind2 : ∀ x ∈ vbinders v, x ∉ vbelow c.reads.get v := by
    intro x hx
    simp only [bindersB, hv, List.all_eq_true] at hbind
    simpa using hbind x hx
  obtain ⟨L, hrun, hgood⟩ := ledger_sound hfam hlaid hG fuel
    (derive_sound fam π nchecks _ _ v [] _ 0 q Γ2 n2 hd) hconv hbind2 env aenv hC
  simp only [totalsB, hc, hv, hd, Bool.and_eq_true] at htot
  set qe := qenv { env := env, aenv := aenv, base := 0 } with hqe
  refine ⟨L, hrun, withinTotals_of_good hgood ?_ ?_⟩
  · have := FormalRV.Core.Symbolic.le_of_norm_le htot.1 (qe.vars ++ qe.globals) qe.arrays
    show 0 + qe.eval Γ2.cur.phys ≤ qe.eval anc
    rw [Nat.zero_add, ← eval_ce qe Γ2.cur.phys, ← eval_ce qe anc]
    exact this
  · have := FormalRV.Core.Symbolic.le_of_norm_le htot.2 (qe.vars ++ qe.globals) qe.arrays
    show 0 + qe.eval Γ2.cur.logical ≤ qe.eval blocks
    rw [Nat.zero_add, ← eval_ce qe Γ2.cur.logical, ← eval_ce qe blocks]
    exact this

end allocation

end FormalRV.Compile.Passes
