import FormalRV.Compile.NativePlan.NativePlanPortBounds

/-!
# Parent extraction checked in the emitted syntax

This module checks parent extraction after all native loop relocations, directly in the emitted syntax.
`separate`, `parentsCheck` and `widthCheck` check distinct parent origins and merged widths, with
`separate_sound`, `parent_keys`, `parent_count` and `width_sound`; `difference` cancels native relocation
prefixes before normalization can reassociate their sums. The existing scoped counter is exact for addressed
parents once distinct origins are separated. `checkFile` checks every extraction of a file, and `file_extract`
and `file_site` show that every extraction has explicit parents and workspace. Every claim holds at arbitrary
parameter values, without loop unrolling or a supplied history.
-/

namespace FormalRV.Compile.EmittedExtraction
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def separate (a b : IdxExpr) : Bool :=
  let pair := NativeParentCount.cancel (NativeParentCount.addDepth a +
    NativeParentCount.addDepth b + 1) a b
  NativePlanAllocation.leCheck (.add pair.1 (.lit 1)) pair.2 ||
    NativePlanAllocation.leCheck (.add pair.2 (.lit 1)) pair.1

theorem separate_sound (checked : separate a b = true) (env : Environment) :
    env.eval a ≠ env.eval b := by
  have differences := NativeParentCount.cancel_eval
    (NativeParentCount.addDepth a + NativeParentCount.addDepth b + 1) a b env
  intro same
  rw [same, Nat.sub_self] at differences
  simp only [separate, Bool.or_eq_true] at checked
  rcases checked with h | h <;> have h := NativePlanAllocation.le_sound h env
  all_goals simp only [Environment.eval, nexpr_eval] at h differences; omega

def pairCheck (f g : LFactor) : Bool :=
  if f.lfam == "LogicalAncilla" && g.lfam == "LogicalAncilla" &&
      f.boundDepth != g.boundDepth then separate f.patch g.patch else true

def parentsCheck (xs : LTarget) : Bool := xs.all fun f ↦ xs.all (pairCheck f)

theorem parent_keys (accepted : parentsCheck xs = true) (env : Environment)
    (f : LFactor) (hf : f ∈ xs) (g : LFactor) (hg : g ∈ xs) :
    ScopedParentCount.key env f = ScopedParentCount.key env g ↔
      ParentCount.key env f = ParentCount.key env g := by
  constructor
  · intro same
    have family : f.lfam = g.lfam := congrArg (fun x ↦ x.1.1) same
    have patch : env.eval f.patch = env.eval g.patch := congrArg Prod.snd same
    exact Prod.ext family patch
  · intro same
    have family : f.lfam = g.lfam := congrArg Prod.fst same
    have patch : env.eval f.patch = env.eval g.patch := congrArg Prod.snd same
    refine Prod.ext ?_ patch
    apply (ScopedParentCount.origin_eq f g).mpr
    refine ⟨family, ?_⟩
    intro logical
    by_contra different
    have pair := List.all_eq_true.mp (List.all_eq_true.mp accepted f hf) g hg
    have separated : separate f.patch g.patch = true := by
      simpa [pairCheck, logical, ← family, different] using! pair
    exact separate_sound separated env patch

theorem parent_count (accepted : parentsCheck xs = true) (env : Environment) :
    env.eval (NativeParentCount.count xs) = (TranslationValidation.parents env xs).length := by
  rw [NativeParentCount.count_eval]
  have same := LogicalRelocation.count_transport env id xs
    (parent_keys accepted env) [] xs (by simp) (by simp)
  simpa only [List.map_id, ParentCount.exact_count] using! same

/-- Cancel native relocation prefixes before normalization can reassociate their sums. -/
def difference (a b : IdxExpr) : IdxExpr :=
  let pair := NativeParentCount.cancel (NativeParentCount.addDepth a +
    NativeParentCount.addDepth b + 1) a b
  NativePlanAllocation.residual pair.1 pair.2

theorem difference_eval (a b : IdxExpr) (env : Environment) :
    env.eval (difference a b) = env.eval a - env.eval b := by
  rw [difference, NativePlanAllocation.residual_eval]
  exact (NativeParentCount.cancel_eval _ a b env).1

def widthCheck (band : Band) (width : IdxExpr) : Bool :=
  difference band.lo band.hi == .lit 0 &&
    NativePlanReservations.equalIndex (difference band.hi band.lo) width

theorem width_sound (accepted : widthCheck band width = true) (env : Environment) :
    env.eval band.lo ≤ env.eval band.hi ∧
      env.eval band.hi - env.eval band.lo = env.eval width := by
  simp only [widthCheck, Bool.and_eq_true] at accepted
  have same : env.eval (difference band.hi band.lo) = env.eval width :=
    NativePlanReservations.equalIndex_eval accepted.2 _ _
  rw [difference_eval] at same
  have zero : difference band.lo band.hi = .lit 0 := by simpa using! accepted.1
  have ordered := difference_eval band.lo band.hi env
  rw [zero] at ordered
  change 0 = env.eval band.lo - env.eval band.hi at ordered
  exact ⟨by omega, same⟩

def siteCheck (code : CodeBlock) (rounds : IdxExpr) (site : ExtractSite) : Bool :=
  match site.eparents, site.eanc with
  | some parents, some workspace =>
      NativePlanReservations.equalIndex rounds (.lit code.d) &&
        parentsCheck parents && site.eblocks == parents.length &&
        widthCheck site.edst (NativePlanMeasurements.width code parents) &&
        widthCheck workspace (NativePlanMeasurements.width code parents)
  | _, _ => false

variable {code : CodeBlock}

theorem site_exact (accepted : siteCheck code rounds site = true) (env : Environment) :
    ∃ factors workspace, site.eparents = some factors ∧ site.eanc = some workspace ∧
      env.eval rounds = code.d ∧ site.eblocks = factors.length ∧
      env.eval site.edst.lo ≤ env.eval site.edst.hi ∧
      env.eval workspace.lo ≤ env.eval workspace.hi ∧
      env.eval site.edst.hi - env.eval site.edst.lo =
        (TranslationValidation.parents env factors).length * code.d * code.stabs.length ∧
      env.eval workspace.hi - env.eval workspace.lo =
        (TranslationValidation.parents env factors).length * code.d * code.stabs.length := by
  cases hp : site.eparents with
  | none => simp [siteCheck, hp] at accepted
  | some factors =>
    cases hw : site.eanc with
    | none => simp [siteCheck, hp, hw] at accepted
    | some workspace =>
      simp only [siteCheck, hp, hw, Bool.and_eq_true, beq_iff_eq] at accepted
      have record := width_sound accepted.1.2 env
      have quantum := width_sound accepted.2 env
      have count := parent_count accepted.1.1.1.2 env
      have width : env.eval (NativePlanMeasurements.width code factors) =
          (TranslationValidation.parents env factors).length * code.d * code.stabs.length := by
        change env.eval (NativeParentCount.count factors) * (code.d * code.stabs.length) = _
        rw [count, Nat.mul_assoc]
      exact ⟨factors, workspace, rfl, rfl,
        NativePlanReservations.equalIndex_eval accepted.1.1.1.1
          (fun name ↦ (env.vars.lookup name).getD 0) env.arrays,
        accepted.1.1.2, record.1, quantum.1, record.2.trans width, quantum.2.trans width⟩

def statements : Prog → List Stmt
  | .skip | .call _ _ => []
  | .stmt s => [s]
  | .seq a b => statements a ++ statements b
  | .forRange _ _ _ body | .guard _ body => statements body

def allStatements (target : File) : List Stmt :=
  statements target.body ++ target.gadgets.flatMap (fun g ↦ statements g.gbody)

def statementCheck (code : CodeBlock) : Stmt → Bool
  | .extract rounds (some site) => siteCheck code rounds site
  | .extract _ none => false
  | _ => true

def checkFile (target : File) : Bool := match target.codes with
  | [code] => (allStatements target).all (statementCheck code)
  | _ => false

/-- Every extraction has explicit parents and workspace; implicit sites cannot be accepted. -/
theorem file_extract (accepted : checkFile target = true) (selected : target.codes = [code])
    (member : Stmt.extract rounds metadata ∈ allStatements target) :
    ∃ site, metadata = some site ∧ siteCheck code rounds site = true := by
  simp only [checkFile, selected] at accepted
  have checked := List.all_eq_true.mp accepted _ member
  cases metadata with
  | none => simp [statementCheck] at checked
  | some site => exact ⟨site, rfl, checked⟩

theorem file_site (accepted : checkFile target = true) (selected : target.codes = [code])
    (member : Stmt.extract rounds (some site) ∈ allStatements target) :
    siteCheck code rounds site = true := by
  simp only [checkFile, selected] at accepted
  exact List.all_eq_true.mp accepted _ member

#verify_clean separate_sound
#verify_clean parent_keys
#verify_clean parent_count
#verify_clean difference_eval
#verify_clean width_sound
#verify_clean site_exact
#verify_clean file_extract
#verify_clean file_site
end FormalRV.Compile.EmittedExtraction
