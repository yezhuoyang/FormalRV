import FormalRV.Compile.Lowering.Resources.ScopedParentCount
import FormalRV.Compile.Lowering.Records.SymbolicLoopAffine

/-!
# Native distinct-parent arithmetic

This module models the native distinct-parent arithmetic order, including common-offset cancellation
(`cancel`), the symbolic equality indicator `equal`, and the counters `first`, `countFrom` and `count`. Each
optimization is justified over natural indices (`cancel_eval`, `equal_eval`, `first_eval`, `countFrom_eval`,
`count_eval`); no numerical witness is selected.
-/

namespace FormalRV.Compile.NativeParentCount
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (LFactor LTarget)
open TranslationValidation (Environment)

def cancel : Nat → IdxExpr → IdxExpr → IdxExpr × IdxExpr
  | 0, a, b => (a, b)
  | n + 1, .add a b, .add c d =>
    if a = c then cancel n b d else if a = d then cancel n b c
    else if b = c then cancel n a d else if b = d then cancel n a c
    else (.add a b, .add c d)
  | n + 1, .add a b, c =>
    if a = c then cancel n b (.lit 0) else if b = c then cancel n a (.lit 0)
    else (.add a b, c)
  | n + 1, a, .add b c =>
    if a = b then cancel n (.lit 0) c else if a = c then cancel n (.lit 0) b
    else (a, .add b c)
  | _ + 1, a, b => (a, b)

theorem cancel_eval (fuel : Nat) (a b : IdxExpr) (env : Environment) :
    env.eval (cancel fuel a b).1 - env.eval (cancel fuel a b).2 =
      env.eval a - env.eval b ∧
    env.eval (cancel fuel a b).2 - env.eval (cancel fuel a b).1 =
      env.eval b - env.eval a := by
  induction fuel generalizing a b with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    unfold cancel
    split
    all_goals repeat' split
    all_goals simp_all [Environment.eval, nexpr_eval]
    all_goals grind only

def addDepth : IdxExpr → Nat
  | .add a b => addDepth a + addDepth b + 1
  | _ => 0

def equal (a b : IdxExpr) : IdxExpr :=
  -- Preserve native relocation prefixes before folding can reassociate their sums.
  -- A second cancellation retains the previous simplification of folded operands.
  let raw := cancel (addDepth a + addDepth b + 1) a b
  let pair := cancel (addDepth raw.1 + addDepth raw.2 + 1)
    (ArtifactSurface.foldIndex raw.1) (ArtifactSurface.foldIndex raw.2)
  ArtifactSurface.foldIndex (ParentCount.equalIndex
    (SymbolicLoopAffine.normal pair.1) (SymbolicLoopAffine.normal pair.2))

theorem equal_eval (a b : IdxExpr) (env : Environment) :
    env.eval (equal a b) = env.eval (ParentCount.equalIndex a b) := by
  let raw := cancel (addDepth a + addDepth b + 1) a b
  have rawCorrect := cancel_eval (addDepth a + addDepth b + 1) a b env
  have h := cancel_eval (addDepth raw.1 + addDepth raw.2 + 1)
    (ArtifactSurface.foldIndex raw.1) (ArtifactSurface.foldIndex raw.2) env
  simp only [Environment.eval, ArtifactSurface.foldIndex_correct] at h rawCorrect
  simp only [equal, ParentCount.equalIndex, Environment.eval, nexpr_eval,
    ArtifactSurface.foldIndex_correct, SymbolicLoopAffine.normal_eval, h.1, h.2,
    raw, rawCorrect.1, rawCorrect.2]

def first (f : LFactor) : IdxExpr → List LFactor → IdxExpr
  | acc, [] => acc
  | acc, g :: seen => first f
    (if ScopedParentCount.origin f = ScopedParentCount.origin g then
      ArtifactSurface.foldIndex (.mul acc (.sub (.lit 1) (equal f.patch g.patch))) else acc) seen

theorem first_eval (f : LFactor) (acc : IdxExpr) (seen : List LFactor) (env : Environment) :
    env.eval (first f acc seen) = env.eval acc * env.eval (ScopedParentCount.first f seen) := by
  induction seen generalizing acc with
  | nil => simp [first, ScopedParentCount.first, Environment.eval, nexpr_eval]
  | cons g seen ih =>
    by_cases same : ScopedParentCount.origin f = ScopedParentCount.origin g
    · simp only [first, same, ↓reduceIte, ih, ScopedParentCount.first]
      simp only [Environment.eval, ArtifactSurface.foldIndex_correct, nexpr_eval]
      change env.eval acc * (1 - env.eval (equal f.patch g.patch)) * _ = _
      rw [equal_eval]
      simp [Environment.eval, Nat.mul_assoc, Nat.mul_comm]
    · simp [first, ScopedParentCount.first, same, ih]

def countFrom (seen : List LFactor) : IdxExpr → LTarget → IdxExpr
  | acc, [] => acc
  | acc, f :: rest => countFrom (f :: seen)
    (ArtifactSurface.foldIndex (.add acc (first f (.lit 1) seen))) rest

theorem countFrom_eval (seen factors : LTarget) (acc : IdxExpr) (env : Environment) :
    env.eval (countFrom seen acc factors) = env.eval acc +
      env.eval (ScopedParentCount.count seen factors) := by
  induction factors generalizing seen acc with
  | nil => simp [countFrom, ScopedParentCount.count, Environment.eval, nexpr_eval]
  | cons f rest ih =>
    rw [countFrom, ih]
    simp only [Environment.eval, ArtifactSurface.foldIndex_correct, nexpr_eval]
    change env.eval acc + env.eval (first f (.lit 1) seen) + _ = _
    rw [first_eval]
    simp [ScopedParentCount.count, Environment.eval, nexpr_eval, Nat.add_assoc]

def count (factors : LTarget) : IdxExpr := countFrom [] (.lit 0) factors

theorem count_eval (factors : LTarget) (env : Environment) :
    env.eval (count factors) = env.eval (ScopedParentCount.count [] factors) := by
  simpa [count, Environment.eval, nexpr_eval] using! countFrom_eval [] factors (.lit 0) env

#verify_clean cancel_eval
#verify_clean equal_eval
#verify_clean first_eval
#verify_clean countFrom_eval
#verify_clean count_eval
end FormalRV.Compile.NativeParentCount
