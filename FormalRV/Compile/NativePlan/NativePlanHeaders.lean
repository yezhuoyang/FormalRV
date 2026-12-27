import FormalRV.Compile.NativePlan.NativePlanCalls

/-!
# Header capacities of native plans

This module checks native header capacities against the same body plans (`rootCheck`, `gadgetCheck`,
`localCheck`, `checkFile`). Classical capacities bound the separate syndrome and record namespaces; they are
not a count of emitted record events (`capacity`, `capacity_bounds`, `classical_bound`). Data capacity rounds
the source width up by `code.k` (`dataBlocks`, `data_capacity`), and encoded ancillas use their own family.
`root_bound` and `gadget_bound` state the bounds an accepted check gives. Operand range validity and
allocation freshness are separate from these declaration bounds.
-/

namespace FormalRV.Compile.NativePlanHeaders

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open NativeLoweringPlan NativePlanReservations TranslationValidation

def rawCapacity (a b : IdxExpr) : IdxExpr :=
  if a = b then a else match a, b with
  | .lit x, .lit y => .lit (max x y)
  | _, _ => .add a b

def capacity (a b : IdxExpr) : IdxExpr :=
  rawCapacity (ArtifactSurface.foldIndex a) (ArtifactSurface.foldIndex b)

theorem raw_capacity_bounds (a b : IdxExpr) (env : Environment) :
    env.eval a ≤ env.eval (rawCapacity a b) ∧ env.eval b ≤ env.eval (rawCapacity a b) := by
  unfold rawCapacity
  split
  · rename_i h
    subst b
    exact ⟨le_rfl, le_rfl⟩
  · split <;> simp [Environment.eval, nexpr_eval]

theorem capacity_bounds (a b : IdxExpr) (env : Environment) :
    env.eval a ≤ env.eval (capacity a b) ∧ env.eval b ≤ env.eval (capacity a b) := by
  have h := raw_capacity_bounds (ArtifactSurface.foldIndex a) (ArtifactSurface.foldIndex b) env
  simpa only [Environment.eval, ArtifactSurface.foldIndex_correct, capacity] using! h

def bandsCheck (r : Resources) (physical classical : IdxExpr) : Bool :=
  equalIndex physical r.physical && equalIndex classical (capacity r.syndrome r.records)

theorem bands_bound (accepted : bandsCheck r physical classical = true) (env : Environment) :
    env.eval physical = env.eval r.physical ∧
    env.eval r.syndrome ≤ env.eval classical ∧ env.eval r.records ≤ env.eval classical := by
  simp only [bandsCheck, Bool.and_eq_true] at accepted
  have same : env.eval classical = env.eval (capacity r.syndrome r.records) :=
    equalIndex_eval accepted.2 _ _
  rw [same]
  exact ⟨equalIndex_eval accepted.1 _ _, capacity_bounds _ _ env⟩

def dataBlocks (width : IdxExpr) (k : Nat) : IdxExpr :=
  .div (.add width (.lit (k - 1))) (.lit k)

theorem data_capacity (width : IdxExpr) (k : Nat) (positive : 0 < k) (env : Environment) :
    env.eval width ≤ env.eval (dataBlocks width k) * k := by
  have decomp := Nat.mod_add_div (env.eval width + (k - 1)) k
  have remainder := Nat.mod_lt (env.eval width + (k - 1)) positive
  change env.eval width ≤ ((env.eval width + (k - 1)) / k) * k
  rw [Nat.mul_comm] at decomp
  omega

def initialCheck (owner : Option String) (s : State) : Bool :=
  sameResources s.resources zero && s.depth == 0 && s.binders.isEmpty &&
    equalIndex s.wireOffset (if owner.isSome then .var "rv_database" else .lit 0)

def rootCheck (source : SourceFile) (target : File) (code : CodeBlock) (p : Plan) : Bool :=
  match source.progQubits.bind SourceIndex.lower,
      source.progBits.bind SourceIndex.lower, target.progQ, target.progC, target.progAnc,
      target.progFormals with
  | some width, some bits, some blocks, some classical, some physical,
      [.fam dc dw df, .fam lc lw lf] =>
    initialCheck none p.step.before && decide (0 < code.k) &&
    dc == code.name && lc == code.name && df != lf &&
    equalIndex blocks (dataBlocks width code.k) && equalIndex dw blocks &&
    equalIndex lw p.step.after.resources.logical &&
    equalIndex target.ftotals.tQubits blocks &&
    bandsCheck p.step.after.resources target.ftotals.tAnc target.ftotals.tBits &&
    equalIndex physical p.step.after.resources.physical &&
    equalIndex classical (capacity bits (capacity p.step.after.resources.syndrome
      p.step.after.resources.records))
  | _, _, _, _, _, _ => false

def gadgetCheck (source : SourceFile) (target : File) (name : String) (p : Plan) : Bool :=
  match source.gadgets.find? (fun g ↦ g.name == name),
      target.gadgets.find? (fun g ↦ g.gname == name), target.progQ with
  | some sg, some tg, some blocks =>
    initialCheck (some name) p.step.before &&
    tg.gformals == (sg.params ++ ValidationTraversal.hiddenScalarFormals).map Formal.idx ++
      target.progFormals &&
    equalIndex tg.gtotals.tQubits blocks &&
    bandsCheck p.step.after.resources tg.gtotals.tAnc tg.gtotals.tBits
  | _, _, _ => false

def localCheck (source : SourceFile) (target : File) (code : CodeBlock)
    (entry : Option String × Plan) : Bool :=
  match entry.1 with
  | none => rootCheck source target code entry.2
  | some name => gadgetCheck source target name entry.2

noncomputable def checkFile (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) : Bool :=
  NativePlanCalls.checkFile source target roots && match target.codes with
  | [code] => roots.all (localCheck source target code)
  | _ => false

theorem classical_bound (accepted : equalIndex actual (capacity source (capacity sy re)) = true)
    (env : Environment) :
    env.eval source ≤ env.eval actual ∧ env.eval sy ≤ env.eval actual ∧
      env.eval re ≤ env.eval actual := by
  have same : env.eval actual = env.eval (capacity source (capacity sy re)) :=
    equalIndex_eval accepted _ _
  rw [same]
  have outer := capacity_bounds source (capacity sy re) env
  have inner := capacity_bounds sy re env
  exact ⟨outer.1, inner.1.trans outer.2, inner.2.trans outer.2⟩

variable {code : CodeBlock}

theorem every_root (accepted : checkFile source target roots = true)
    (codes : target.codes = [code]) (member : entry ∈ roots) :
    localCheck source target code entry = true := by
  simp only [checkFile, codes, Bool.and_eq_true] at accepted
  exact List.all_eq_true.mp accepted.2 entry member

theorem root_bound (accepted : rootCheck source target code p = true)
    (sourceQ : source.progQubits.bind SourceIndex.lower = some width)
    (sourceC : source.progBits.bind SourceIndex.lower = some bits)
    (targetQ : target.progQ = some blocks) (targetC : target.progC = some classical)
    (targetA : target.progAnc = some physical)
    (families : target.progFormals = [.fam dc dw df, .fam lc lw lf]) (env : Environment) :
    env.eval width ≤ env.eval blocks * code.k ∧
    env.eval lw = env.eval p.step.after.resources.logical ∧
    env.eval physical = env.eval p.step.after.resources.physical ∧
    env.eval bits ≤ env.eval classical ∧
    env.eval p.step.after.resources.syndrome ≤ env.eval classical ∧
    env.eval p.step.after.resources.records ≤ env.eval classical := by
  simp only [rootCheck, sourceQ, sourceC, targetQ, targetC, targetA, families,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc] at accepted
  obtain ⟨_, positive, _, _, _, hb, _, hl, _, _, hp, hc⟩ := accepted
  have blockEq : env.eval blocks = env.eval (dataBlocks width code.k) := equalIndex_eval hb _ _
  exact ⟨blockEq ▸ data_capacity width code.k positive env, equalIndex_eval hl _ _,
    equalIndex_eval hp _ _, classical_bound hc env⟩

theorem gadget_bound (accepted : gadgetCheck source target name p = true)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (targetQ : target.progQ = some blocks) (env : Environment) :
    env.eval tg.gtotals.tAnc = env.eval p.step.after.resources.physical ∧
    env.eval p.step.after.resources.syndrome ≤ env.eval tg.gtotals.tBits ∧
    env.eval p.step.after.resources.records ≤ env.eval tg.gtotals.tBits := by
  simp only [gadgetCheck, sourceFound, targetFound, targetQ, Bool.and_eq_true] at accepted
  exact bands_bound accepted.2 env

#verify_clean raw_capacity_bounds
#verify_clean capacity_bounds
#verify_clean bands_bound
#verify_clean data_capacity
#verify_clean classical_bound
#verify_clean every_root
#verify_clean root_bound
#verify_clean gadget_bound
end FormalRV.Compile.NativePlanHeaders
