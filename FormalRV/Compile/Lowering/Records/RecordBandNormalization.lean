import FormalRV.Compile.Lowering.Records.SymbolicLoopAffine

/-!
# Canonical record-band endpoints for emitted selectors

This module normalizes record-band endpoints for the emitted selector (`subtract`, `cancel`,
`index`, `band`), with `subtract_correct`, `cancel_correct`, `index_correct` and `band_at` proving
evaluation is unchanged. A trailing literal may absorb subtraction only when it covers the
subtrahend (`sufficient_offset`, `insufficient_offset`); natural subtraction is never distributed
through an insufficient offset or treated as integer subtraction.
-/

namespace FormalRV.Compile.RecordBandNormalization

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Band)
open TranslationValidation (Environment)

def subtract (a b : IdxExpr) : IdxExpr :=
  match a, b with
  | .add x (.lit k), .lit l => if l ≤ k then .add x (.lit (k - l)) else .sub a b
  | _, _ => .sub a b

theorem subtract_correct (a b : IdxExpr) (vars : String → Nat)
    (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    (subtract a b).eval vars arrays = a.eval vars arrays - b.eval vars arrays := by
  unfold subtract
  split
  · split <;> simp_all [nexpr_eval]
    omega
  · rfl

def cancel : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var x => .var x
  | .add a b => .add (cancel a) (cancel b)
  | .sub a b => subtract (cancel a) (cancel b)
  | .mul a b => .mul (cancel a) (cancel b)
  | .pow a b => .pow (cancel a) (cancel b)
  | .div a b => .div (cancel a) (cancel b)
  | .mod a b => .mod (cancel a) (cancel b)
  | .arr x a => .arr x (cancel a)
  | .tableMax x a => .tableMax x (cancel a)
  | .ifLt x y a b => .ifLt (cancel x) (cancel y) (cancel a) (cancel b)
  | .recBand lo hi st => .recBand (cancel lo) (cancel hi) (cancel st)

theorem cancel_correct (e : IdxExpr) (vars : String → Nat) (arrays : Core.Symbolic.ArrEnv) :
    (cancel e).eval vars arrays = e.eval vars arrays := by
  induction e <;> simp_all [cancel, subtract_correct, nexpr_eval]

def index (e : IdxExpr) : IdxExpr :=
  SymbolicLoopAffine.normal (cancel (SymbolicLoopAffine.normal e))

theorem index_correct (e : IdxExpr) (vars : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    (index e).eval vars arrays = e.eval vars arrays := by
  rw [index, SymbolicLoopAffine.normal_eval, cancel_correct, SymbolicLoopAffine.normal_eval]

def band (b : Band) : Band := ⟨index b.lo, index b.hi⟩

theorem band_at (b : Band) (env : Environment) : (band b).at env = b.at env := by
  simp only [band, Band.at, Environment.eval, index_correct]

theorem sufficient_offset :
    index (.sub (.add (.var "x") (.lit 4)) (.lit 2)) = .add (.var "x") (.lit 2) := by
  decide +kernel

theorem insufficient_offset :
    index (.sub (.add (.var "x") (.lit 1)) (.lit 2)) =
      .sub (.add (.var "x") (.lit 1)) (.lit 2) := by decide +kernel

#verify_clean subtract_correct
#verify_clean cancel_correct
#verify_clean index_correct
#verify_clean band_at
#verify_clean sufficient_offset
#verify_clean insufficient_offset

end FormalRV.Compile.RecordBandNormalization
