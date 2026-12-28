import FormalRV.Compile.Lowering.Resources.BoundNormalization
import FormalRV.Compile.Lowering.Resources.ResourcePitch

/-!
# Interval constructors for the symbolic bound walk

This module defines the locally proved interval constructors used by the complete symbolic bound
walk. A `Certificate` gives lower and upper bounds, free of the loop binder, that hold for an index
expression at every binder value in the loop range. The constructors cover each expression form:
`unchanged`, `boundVariable`, `add`, `mul`, `sub`, `upperOnly`, `divLoose`, `divPositive`,
`powBase`, `powExponent`, `modDividend`, `modPositive`, `modSymbolic`, `ltIndex`, `eqIndex`, `array`
and `maximum`.
-/

namespace FormalRV.Compile.BoundInterval

open FormalRV.Core
open FormalRV.QEC.Parametric (IdxExpr)
open IndexScope

structure Certificate (v : String) (lo hi x : IdxExpr) where
  lower : IdxExpr
  upper : IdxExpr
  lower_free : absent v lower = true
  upper_free : absent v upper = true
  bounds : ∀ env arrays i, lo.eval env arrays ≤ i → i < hi.eval env arrays →
    lower.eval env arrays ≤ x.eval (Symbolic.Env.update env v i) arrays ∧
      x.eval (Symbolic.Env.update env v i) arrays ≤ upper.eval env arrays

variable {v : String} {lo hi a b : IdxExpr}

def unchanged (x : IdxExpr) (free : absent v x = true) : Certificate v lo hi x where
  lower := x
  upper := x
  lower_free := free
  upper_free := free
  bounds := by intros; simp [independent v x free]

def boundVariable (hl : absent v lo = true) (hh : absent v hi = true) :
    Certificate v lo hi (.var v) where
  lower := lo
  upper := ArtifactSurface.foldIndex (.sub hi (.lit 1))
  lower_free := hl
  upper_free := BoundNormalization.fold_free v _ (by simpa [absent] using hh)
  bounds := by
    intro env arrays i lower upper
    simp only [ArtifactSurface.foldIndex_correct, nexpr_eval, Symbolic.Env.update, ↓reduceIte]
    omega

def add (c : Certificate v lo hi a) (d : Certificate v lo hi b) :
    Certificate v lo hi (.add a b) where
  lower := .add c.lower d.lower
  upper := .add c.upper d.upper
  lower_free := by simp [absent, c.lower_free, d.lower_free]
  upper_free := by simp [absent, c.upper_free, d.upper_free]
  bounds := by
    intro env arrays i hl hh
    obtain ⟨ca, cb⟩ := c.bounds env arrays i hl hh
    obtain ⟨da, db⟩ := d.bounds env arrays i hl hh
    exact ⟨Nat.add_le_add ca da, Nat.add_le_add cb db⟩

def mul (c : Certificate v lo hi a) (d : Certificate v lo hi b) :
    Certificate v lo hi (.mul a b) where
  lower := .mul c.lower d.lower
  upper := .mul c.upper d.upper
  lower_free := by simp [absent, c.lower_free, d.lower_free]
  upper_free := by simp [absent, c.upper_free, d.upper_free]
  bounds := by
    intro env arrays i hl hh
    obtain ⟨ca, cb⟩ := c.bounds env arrays i hl hh
    obtain ⟨da, db⟩ := d.bounds env arrays i hl hh
    exact ⟨Nat.mul_le_mul ca da, Nat.mul_le_mul cb db⟩

def sub (c : Certificate v lo hi a) (d : Certificate v lo hi b) :
    Certificate v lo hi (.sub a b) where
  lower := .sub c.lower d.upper
  upper := .sub c.upper d.lower
  lower_free := by simp [absent, c.lower_free, d.upper_free]
  upper_free := by simp [absent, c.upper_free, d.lower_free]
  bounds := by
    intro env arrays i hl hh
    obtain ⟨ca, cb⟩ := c.bounds env arrays i hl hh
    obtain ⟨da, db⟩ := d.bounds env arrays i hl hh
    simp only [nexpr_eval]
    omega

def upperOnly (x bound : IdxExpr) (free : absent v bound = true)
    (bound_valid : ∀ env arrays i, lo.eval env arrays ≤ i → i < hi.eval env arrays →
      x.eval (Symbolic.Env.update env v i) arrays ≤ bound.eval env arrays) : Certificate v lo
      hi x where
  lower := .lit 0
  upper := bound
  lower_free := rfl
  upper_free := free
  bounds := fun env arrays i hl hh ↦ ⟨Nat.zero_le _, bound_valid env arrays i hl hh⟩

def divLoose (c : Certificate v lo hi a) (b : IdxExpr) :
    Certificate v lo hi (.div a b) :=
  upperOnly _ c.upper c.upper_free fun env arrays i hl hh ↦
    ResourcePitch.division_bound (c.bounds env arrays i hl hh).2

def divPositive (c : Certificate v lo hi a) (d : Certificate v lo hi b) (k : Nat)
    (literal : ArtifactSurface.foldIndex d.lower = .lit k) (positive : 0 < k) :
    Certificate v lo hi (.div a b) :=
  upperOnly _ (.div c.upper (.lit k)) (by simp [absent, c.upper_free]) (by
    intro env arrays i hl hh
    have he : d.lower.eval env arrays = k := by
      have h := congrArg (fun e ↦ e.eval env arrays) literal
      simpa [ArtifactSurface.foldIndex_correct, nexpr_eval] using h
    exact ResourcePitch.positive_division_bound (c.bounds env arrays i hl hh).2
      (by simpa [he] using! (d.bounds env arrays i hl hh).1) positive)

def powBase (c : Certificate v lo hi a) (b : IdxExpr) (free : absent v b = true) :
    Certificate v lo hi (.pow a b) where
  lower := .pow c.lower b
  upper := .pow c.upper b
  lower_free := by simp [absent, c.lower_free, free]
  upper_free := by simp [absent, c.upper_free, free]
  bounds := by
    intro env arrays i hl hh
    simp only [nexpr_eval, independent v b free]
    exact ⟨Nat.pow_le_pow_left (c.bounds env arrays i hl hh).1 _,
      Nat.pow_le_pow_left (c.bounds env arrays i hl hh).2 _⟩

def powExponent (k : Nat) (positive : 0 < k) (c : Certificate v lo hi b) :
    Certificate v lo hi (.pow (.lit k) b) where
  lower := .pow (.lit k) c.lower
  upper := .pow (.lit k) c.upper
  lower_free := by simp [absent, c.lower_free]
  upper_free := by simp [absent, c.upper_free]
  bounds := by
    intro env arrays i hl hh
    exact ⟨Nat.pow_le_pow_right positive (c.bounds env arrays i hl hh).1,
      Nat.pow_le_pow_right positive (c.bounds env arrays i hl hh).2⟩

def modDividend (c : Certificate v lo hi a) (b : IdxExpr) :
    Certificate v lo hi (.mod a b) :=
  upperOnly _ c.upper c.upper_free fun env arrays i hl hh ↦
    (Nat.mod_le _ _).trans (c.bounds env arrays i hl hh).2

def modPositive (a b : IdxExpr) (free : absent v b = true) (k : Nat)
    (literal : ArtifactSurface.foldIndex b = .lit k) (positive : 0 < k) :
    Certificate v lo hi (.mod a b) :=
  upperOnly _ (.lit (k - 1)) rfl (by
    intro env arrays i _ _
    have he : b.eval (Symbolic.Env.update env v i) arrays = k := by
      have h := congrArg (fun e ↦ e.eval env arrays) literal
      simpa [ArtifactSurface.foldIndex_correct, nexpr_eval, independent v b free] using h
    simp only [nexpr_eval, he]
    have h := Nat.mod_lt (a.eval (Symbolic.Env.update env v i) arrays) positive
    omega)

def ltIndex (a b : IdxExpr) : IdxExpr := .sub (.lit 1) (.sub (.lit 1) (.sub b a))
def eqIndex (a b : IdxExpr) : IdxExpr :=
  .mul (.sub (.lit 1) (ltIndex a b)) (.sub (.lit 1) (ltIndex b a))

theorem lt_value (a b : IdxExpr) (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    (ltIndex a b).eval env arrays = if a.eval env arrays < b.eval env arrays then 1 else 0 := by
  simp only [ltIndex, nexpr_eval]
  split <;> omega

theorem eq_value (a b : IdxExpr) (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    (eqIndex a b).eval env arrays = if a.eval env arrays = b.eval env arrays then 1 else 0 := by
  simp only [eqIndex, nexpr_eval, lt_value]
  split <;> split <;> split <;> simp_all; omega

def modSymbolic (c : Certificate v lo hi a) (b : IdxExpr) (free : absent v b = true) :
    Certificate v lo hi (.mod a b) :=
  upperOnly _ (.add (.mul (eqIndex b (.lit 0)) c.upper)
    (.mul (ltIndex (.lit 0) b) (.sub b (.lit 1))))
    (by simp [absent, eqIndex, ltIndex, free, c.upper_free]) (by
      intro env arrays i hl hh
      simp only [nexpr_eval, eq_value, lt_value, independent v b free]
      by_cases zero : b.eval env arrays = 0
      · simpa [zero] using (c.bounds env arrays i hl hh).2
      · have positive : 0 < b.eval env arrays := by omega
        simp only [zero, positive, ite_false, ite_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
        have h := Nat.mod_lt (a.eval (Symbolic.Env.update env v i) arrays) positive
        omega)

def array (name : String) (c : Certificate v lo hi a) :
    Certificate v lo hi (.arr name a) :=
  upperOnly _ (.tableMax name (ArtifactSurface.foldIndex (.add c.upper (.lit 1))))
    (by
      change absent v (ArtifactSurface.foldIndex (.add c.upper (.lit 1))) = true
      apply BoundNormalization.fold_free
      simp [absent, c.upper_free]) (by
    intro env arrays i hl hh
    simp only [nexpr_eval, ArtifactSurface.foldIndex_correct]
    exact FormalRV.QParamQEC.TableMax.entry_le _ _ _
      (Nat.lt_succ_of_le (c.bounds env arrays i hl hh).2))

def maximum (name : String) (c : Certificate v lo hi a) :
    Certificate v lo hi (.tableMax name a) :=
  upperOnly _ (.tableMax name c.upper) c.upper_free fun env arrays i hl hh ↦
    FormalRV.QParamQEC.TableMax.monotone _ (c.bounds env arrays i hl hh).2

#verify_clean unchanged
#verify_clean boundVariable
#verify_clean add
#verify_clean mul
#verify_clean sub
#verify_clean divLoose
#verify_clean divPositive
#verify_clean powBase
#verify_clean powExponent
#verify_clean modDividend
#verify_clean modPositive
#verify_clean lt_value
#verify_clean eq_value
#verify_clean modSymbolic
#verify_clean array
#verify_clean maximum

end FormalRV.Compile.BoundInterval
