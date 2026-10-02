import FormalRV.QParamSpecPPM.SSAReservation

/-! Compositional definite-assignment summaries for VM handles. These are access summaries,
not a second program language. Data wires are reusable and are not VM handles. Repeated reads
are permitted. Conditional writes are unavailable after the conditional unless a later
unconditional instruction creates the handle. Unsupported instructions must be rejected by
`ResourceUsage.supported` at admission. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AccessSummary

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.SSAReservation (Register)

abbrev Handle := Register × Nat

structure Summary where
  required : List Handle := []
  provided : List Handle := []
  deriving DecidableEq

/-- Requirements of the suffix that were supplied by the prefix are discharged locally. -/
def Summary.then (a b : Summary) : Summary :=
  ⟨a.required ++ b.required.filter (fun h ↦ h ∉ a.provided), a.provided ++ b.provided⟩

def Summary.read (h : Handle) : Summary := ⟨[h], []⟩
def Summary.write (h : Handle) : Summary := ⟨[], [h]⟩

def Summary.Refines (abstract concrete : Summary) : Prop :=
  concrete.required ⊆ abstract.required ∧ abstract.provided ⊆ concrete.provided

theorem Summary.Refines.refl (s : Summary) : s.Refines s := ⟨fun _ h ↦ h, fun _ h ↦ h⟩

theorem Summary.Refines.then {a b x y : Summary} (ha : a.Refines x) (hb : b.Refines y) :
    (a.then b).Refines (x.then y) := by
  constructor
  · intro h hh
    simp only [Summary.then, List.mem_append, List.mem_filter, decide_eq_true_eq] at hh ⊢
    rcases hh with hh | ⟨hr, hn⟩
    · exact Or.inl (ha.1 hh)
    · exact Or.inr ⟨hb.1 hr, fun hm ↦ hn (ha.2 hm)⟩
  · intro h hh
    rcases List.mem_append.mp hh with hh | hh
    · exact List.mem_append_left _ (ha.2 hh)
    · exact List.mem_append_right _ (hb.2 hh)

def Summary.fold : List Summary → Summary
  | [] => {}
  | s :: ss => s.then (fold ss)

theorem Summary.Refines.fold {α : Type} (xs : List α) (a b : α → Summary)
    (h : ∀ x ∈ xs, (a x).Refines (b x)) :
    (Summary.fold (xs.map a)).Refines (Summary.fold (xs.map b)) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    exact (h x (by simp)).then (ih (fun x hx ↦ h x (by simp [hx])))

theorem Summary.fold_closed (xs : List Summary) (h : ∀ s ∈ xs, s.required = []) :
    (Summary.fold xs).required = [] := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    simp only [Summary.fold, Summary.then, h s (by simp),
      ih (fun s hs ↦ h s (by simp [hs])), List.filter_nil, List.append_nil]

def classicalHandle (env : VarEnv) (ae : ArrEnv) (c : CSite) : Handle :=
  (match c.reg with | .c => .c | .m => .m, c.idx.eval env ae)

def ancillaReads (env : VarEnv) (ae : ArrEnv) (P : List PFactorS) : List Handle :=
  P.filterMap fun f ↦ if f.reg = .anc then some (.anc, f.qubit.eval env ae) else none

def leaf (env : VarEnv) (ae : ArrEnv) : QParamPPMAST → Summary
  | .meas _ c => .write (.c, c.eval env ae)
  | .measP P c => ⟨ancillaReads env ae P, [classicalHandle env ae c]⟩
  | .frameP P => ⟨ancillaReads env ae P, []⟩
  | .prepMagic _ a => .write (.anc, a.eval env ae)
  | _ => {}

/-- A conservative boundary summary of the actual PPM AST. Parameter branches are selected
at the current valuation; a measured branch contributes requirements but no definite writes.
Loop bodies are summarized at their actual binder values and in actual execution order. -/
def analyze (env : VarEnv) (ae : ArrEnv) : QParamPPMAST → Summary
  | .app a b => (analyze env ae a).then (analyze env ae b)
  | .cond c b => ⟨classicalHandle env ae c :: (analyze env ae b).required, []⟩
  | .embed _ b => analyze env ae b
  | .ite c a b => if c.eval env ae then analyze env ae a else analyze env ae b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      .fold ((List.range (hi.eval env ae - lo.eval env ae)).map fun k ↦
        analyze ((v, lo.eval env ae + k) :: env) ae b)
  | .forRangeDown v hi b => .fold ((List.range (hi.eval env ae)).reverse.map fun k ↦
      analyze ((v, k) :: env) ae b)
  | p => leaf env ae p

/-- A trace contains only handle reads (`inl`) and creations (`inr`). It is extracted from
the real instructions. The occurrence paths are the same as `ResourceUsage.costAt`. -/
def trace (choose : List Nat → Bool) (env : VarEnv) (ae : ArrEnv) :
    QParamPPMAST → List (Handle ⊕ Handle)
  | .app a b => trace (fun p ↦ choose (0 :: p)) env ae a ++
      trace (fun p ↦ choose (1 :: p)) env ae b
  | .cond c b => Sum.inl (classicalHandle env ae c) ::
      (if choose [] then trace (fun p ↦ choose (0 :: p)) env ae b else [])
  | .embed _ b => trace choose env ae b
  | .ite c a b => if c.eval env ae then trace (fun p ↦ choose (0 :: p)) env ae a
      else trace (fun p ↦ choose (1 :: p)) env ae b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env ae - lo.eval env ae)).flatMap fun k ↦
        trace (fun p ↦ choose (k :: p)) ((v, lo.eval env ae + k) :: env) ae b
  | .forRangeDown v hi b => (List.range (hi.eval env ae)).reverse.flatMap fun k ↦
      trace (fun p ↦ choose (k :: p)) ((v, k) :: env) ae b
  | p => (leaf env ae p).required.map Sum.inl ++ (leaf env ae p).provided.map Sum.inr

def summarize : List (Handle ⊕ Handle) → Summary
  | [] => {}
  | .inl h :: t => (Summary.read h).then (summarize t)
  | .inr h :: t => (Summary.write h).then (summarize t)

/-- At each actual read, the handle must already have been created on this execution path. -/
def Safe (available : List Handle) : List (Handle ⊕ Handle) → Prop
  | [] => True
  | .inl h :: t => h ∈ available ∧ Safe available t
  | .inr h :: t => Safe (h :: available) t

theorem safe_iff (available : List Handle) (t : List (Handle ⊕ Handle)) :
    Safe available t ↔ (summarize t).required ⊆ available := by
  induction t generalizing available with
  | nil => simp [Safe, summarize]
  | cons event t ih =>
    cases event with
    | inl h => simpa [Safe, summarize, Summary.then, Summary.read] using
        (and_congr_right (fun _ ↦ ih available))
    | inr h =>
      simp only [Safe, ih, summarize, Summary.then, Summary.write, List.nil_append]
      constructor
      · intro hs x hx
        obtain ⟨hx, hn⟩ := List.mem_filter.mp hx
        have := hs hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at this hn
        exact this.resolve_left hn
      · intro hs x hx
        by_cases he : x = h
        · simp [he]
        · exact List.mem_cons_of_mem _ (hs (List.mem_filter.mpr ⟨hx, by simpa using he⟩))

theorem Summary.then_assoc (a b c : Summary) : (a.then b).then c = a.then (b.then c) := by
  cases a; cases b; cases c
  simp only [Summary.then, List.filter_append, List.filter_filter, List.append_assoc]
  congr 2
  congr 1
  apply List.filter_congr
  intro h hh
  simp [not_or]

@[simp] theorem Summary.then_empty (s : Summary) : s.then {} = s := by
  cases s; simp [Summary.then]

@[simp] theorem Summary.empty_then (s : Summary) : ({} : Summary).then s = s := by
  cases s; simp [Summary.then]

theorem summarize_append (a b : List (Handle ⊕ Handle)) :
    summarize (a ++ b) = (summarize a).then (summarize b) := by
  induction a with
  | nil => simp [summarize]
  | cons event a ih => cases event <;> simp [summarize, ih, Summary.then_assoc]

theorem summarize_flatMap {α : Type} (xs : List α) (f : α → List (Handle ⊕ Handle)) :
    summarize (xs.flatMap f) = Summary.fold (xs.map fun x ↦ summarize (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [summarize_append, Summary.fold, ih]

theorem summarize_leaf (s : Summary) :
    summarize (s.required.map Sum.inl ++ s.provided.map Sum.inr) = s := by
  obtain ⟨r, w⟩ := s
  have hw : summarize (w.map Sum.inr) = ⟨[], w⟩ := by
    induction w with
    | nil => rfl
    | cons h w ih => simp [summarize, ih, Summary.then, Summary.write]
  induction r with
  | nil => simpa using hw
  | cons h r ih => simp [summarize, ih, Summary.then, Summary.read]

/-- Soundness for every choice of measurement outcomes, including all skipped branches.
Clients discharge an access summary, never supply a replacement execution trace. -/
theorem analyze_sound (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (choose : List Nat → Bool) :
    (analyze env ae p).Refines (summarize (trace choose env ae p)) := by
  induction p generalizing env choose with
  | app a b iha ihb =>
    simpa only [analyze, trace, summarize_append] using (iha env _).then (ihb env _)
  | cond c b ih =>
    simp only [analyze, trace]
    split
    · have h := ih env (fun p ↦ choose (0 :: p))
      constructor
      · simpa [summarize, Summary.then, Summary.read] using
          (List.cons_subset_cons (classicalHandle env ae c) h.1)
      · simp
    · constructor <;> simp [summarize, Summary.then, Summary.read]
  | embed off b ih => exact ih env choose
  | ite c a b iha ihb =>
    simp only [analyze, trace]
    split <;> [exact iha env _; exact ihb env _]
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
    simp only [analyze, trace, summarize_flatMap]
    exact Summary.Refines.fold _ _ _ (fun k _ ↦ ih _ _)
  | forRangeDown v hi b ih =>
    simp only [analyze, trace, summarize_flatMap]
    exact Summary.Refines.fold _ _ _ (fun k _ ↦ ih _ _)
  | _ => simpa only [analyze, trace, summarize_leaf] using Summary.Refines.refl (leaf env ae _)

/-- Record-dependent index/branch expressions need a dynamic record supplier and its own
access proof. Reject both `recBand` and direct reads of its reserved array instead of using
the evaluator's default zero as though it were a proved measurement outcome. -/
def parameterOnly : QParamPPMAST → Bool
  | .nop => true
  | .meas q c => !(q.arrSyms ++ c.arrSyms).contains recRegsArr
  | .measP P c => !c.idx.arrSyms.contains recRegsArr &&
      P.all (fun f ↦ !f.qubit.arrSyms.contains recRegsArr)
  | .frameP P => P.all (fun f ↦ !f.qubit.arrSyms.contains recRegsArr)
  | .prepMagic _ a => !a.arrSyms.contains recRegsArr
  | .app a b => parameterOnly a && parameterOnly b
  | .cond c b => !c.idx.arrSyms.contains recRegsArr && parameterOnly b
  | .embed off b => !off.arrSyms.contains recRegsArr && parameterOnly b
  | .ite c a b => !c.arrSyms.contains recRegsArr && parameterOnly a && parameterOnly b
  | .forRange _ lo hi b | .forRangeH _ lo hi b =>
      !(lo.arrSyms ++ hi.arrSyms).contains recRegsArr && parameterOnly b
  | .forRangeDown _ hi b => !hi.arrSyms.contains recRegsArr && parameterOnly b
  | _ => false

/-- Admission rejects unresolved calls/synthesis and requires no undeclared initial handle. -/
def Verified (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv) : Prop :=
  ResourceUsage.supported p = true ∧ parameterOnly p = true ∧
    (analyze env ae p).required = []

theorem Verified.read_before_write {p : QParamPPMAST} {env : VarEnv} {ae : ArrEnv}
    (h : Verified p env ae) (choose : List Nat → Bool) : Safe [] (trace choose env ae p) := by
  apply (safe_iff _ _).mpr
  have hs := (analyze_sound p env ae choose).1
  simpa only [h.2.2] using hs

#verify_clean Summary.Refines.then
#verify_clean Summary.Refines.fold
#verify_clean Summary.fold_closed
#verify_clean safe_iff
#verify_clean summarize_append
#verify_clean summarize_flatMap
#verify_clean summarize_leaf
#verify_clean analyze_sound
#verify_clean Verified.read_before_write

end FormalRV.QParamSpecPPM.AccessSummary
