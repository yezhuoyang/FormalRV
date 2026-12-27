import FormalRV.Compile.Code.SignedPauliMatrix

/-!
# Logical commutation from the checked symplectic table

This module shows that the checked X/Z symplectic table implies commutation for every compatible logical
axis, including `Y = i X Z`: `compatible` proves that selected logicals of the same axis, or at distinct
indices, commute, using `representative`, `y_left`, `y_right` and `distinct`. No additional logical
representative commutation check is assumed.
-/

namespace FormalRV.Compile.LogicalCommutation

open FormalRV.Framework.PauliSem FormalRV.Framework.PPMUpdate
open FormalRV.PPM.Prog (PKind)
open FormalRV.QParamQEC.Syntax (CodeBlock)
open CodeInterpretation

theorem selected_exists (code : CodeBlock) (checked : checkCode code = true)
    (kind : PKind) (i : Nat) (hi : i < code.k) :
    ∃ p, selectedLogical code kind i = some p := by
  obtain ⟨c, _, _, valid⟩ := checkCode_sound code checked
  have hv := valid i hi kind
  cases hs : selectedLogical code kind i with
  | none => simp [logicalValid, hs] at hv
  | some p => exact ⟨p, rfl⟩

def representative (x z : PauliString) : PKind → PauliString
  | .x => x
  | .y => logicalY x z
  | .z => z

theorem representative_selected (code : CodeBlock) (i : Nat) (hi : i < code.k)
    (x z : PauliString) (hx : selectedLogical code .x i = some x)
    (hz : selectedLogical code .z i = some z) (kind : PKind) :
    selectedLogical code kind i = some (representative x z kind) := by
  have bx : basisOper code .x i = some x := by simpa [selectedLogical, hi] using! hx
  have bz : basisOper code .z i = some z := by simpa [selectedLogical, hi] using! hz
  cases kind <;> simp [selectedLogical, hi, bx, bz, representative]

theorem y_left (x z p : PauliString) (hxz : x.ops.length = z.ops.length)
    (hxp : x.ops.length = p.ops.length) :
    (logicalY x z).commutes p = (x.commutes p == z.commutes p) :=
  commutes_mul_left x z p hxz hxp

theorem y_right (p x z : PauliString) (hpx : p.ops.length = x.ops.length)
    (hxz : x.ops.length = z.ops.length) :
    p.commutes (logicalY x z) = (p.commutes x == p.commutes z) := by
  have hy : (logicalY x z).ops.length = x.ops.length := by
    simpa [logicalY] using! mul_length_eq x z x.ops.length rfl hxz.symm
  rw [commutes_symm p _ (hpx.trans hy.symm), y_left x z p hxz hpx.symm,
    commutes_symm x p hpx.symm, commutes_symm z p (hxz.symm.trans hpx.symm)]

theorem distinct (code : CodeBlock) (checked : checkCode code = true)
    (i j : Nat) (hi : i < code.k) (hj : j < code.k) (different : i ≠ j)
    (kind other : PKind) (p q : PauliString)
    (hp : selectedLogical code kind i = some p)
    (hq : selectedLogical code other j = some q) : p.commutes q = true := by
  obtain ⟨xi, hxi⟩ := selected_exists code checked .x i hi
  obtain ⟨zi, hzi⟩ := selected_exists code checked .z i hi
  obtain ⟨xj, hxj⟩ := selected_exists code checked .x j hj
  obtain ⟨zj, hzj⟩ := selected_exists code checked .z j hj
  obtain ⟨c, hc, _, _⟩ := checkCode_sound code checked
  have wxi := (checked_logical code checked c hc .x i hi xi hxi).2.1
  have wzi := (checked_logical code checked c hc .z i hi zi hzi).2.1
  have wxj := (checked_logical code checked c hc .x j hj xj hxj).2.1
  have wzj := (checked_logical code checked c hc .z j hj zj hzj).2.1
  obtain ⟨xx, zz, xz, zx⟩ := checked_symplectic code checked i j hi hj xi zi xj zj
    hxi hzi hxj hzj
  have xz' : xi.commutes zj = true := by simpa [different] using! xz
  have zx' : zi.commutes xj = true := by simpa [different] using! zx
  have pp := Option.some.inj
    (hp.symm.trans (representative_selected code i hi xi zi hxi hzi kind))
  have qq := Option.some.inj
    (hq.symm.trans (representative_selected code j hj xj zj hxj hzj other))
  subst p q
  have wyj : (logicalY xj zj).ops.length = code.n := by
    simpa [logicalY] using! mul_length_eq xj zj code.n wxj wzj
  cases kind <;> cases other <;>
    simp [representative, y_left _ _ _ (wxi.trans wzi.symm),
      y_right _ _ _ (wxi.trans wxj.symm) (wxj.trans wzj.symm),
      y_right _ _ _ (wzi.trans wxj.symm) (wxj.trans wzj.symm),
      wxi, wzi, wxj, wzj, wyj, xx, zz, xz', zx']

theorem compatible (code : CodeBlock) (checked : checkCode code = true)
    (i j : Nat) (hi : i < code.k) (hj : j < code.k) (kind other : PKind)
    (allowed : kind = other ∨ i ≠ j) (p q : PauliString)
    (hp : selectedLogical code kind i = some p)
    (hq : selectedLogical code other j = some q) : p.commutes q = true := by
  by_cases equal : i = j
  · subst j
    have same : kind = other := allowed.resolve_right (by simp)
    subst other
    have pq := Option.some.inj (hp.symm.trans hq)
    subst q
    exact commutes_self p
  · exact distinct code checked i j hi hj equal kind other p q hp hq

#verify_clean selected_exists
#verify_clean representative_selected
#verify_clean y_left
#verify_clean y_right
#verify_clean distinct
#verify_clean compatible

end FormalRV.Compile.LogicalCommutation
