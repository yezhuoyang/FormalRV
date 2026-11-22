import FormalRV.QParamPPM.CczTeleport.And.AndInvis
import FormalRV.QParamPPM.CczTeleport.Junk

/-!
# The AND cell keeps outside wires clean

A wire that is none of the cell's data, sites, reset records, measurement records or blocks'
junk wires, and that is `|0⟩` before, is `|0⟩` after the cell's junk (`andJunk_supp`) and after
the cell (`and_command_supp`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Compile.Passes.Fusion

variable {dim : Nat}

section template

variable (W : Fin 9 → Fin dim) (rr : Fin 6 → Nat) (M : Nat) (R : Fin 12 → Nat)
  (Fa Fb Ft Fx B5 B6 : BaseCom dim)

theorem within_andAnc (m1 m3 m4 m7 m8 m11 : Bool) :
    Within (andD W) (andAnc W m1 m3 m4 m7 m8 m11) :=
  (((((Within.pad (mem_andD W 8) _).mul (Within.pad (mem_andD W 5) _)).mul
    (Within.pad (mem_andD W 6) _)).mul (Within.pad (mem_andD W 3) _)).mul
    (Within.pad (mem_andD W 4) _)).mul (Within.pad (mem_andD W 7) _)

/-- **The cell's junk keeps a clean outside wire clean.** -/
theorem andJunk_supp {J5 J6 : DensityMat dim → DensityMat dim} {WJ5 WJ6 : List Nat}
    (h5 : LocalJ WJ5 J5) (h6 : LocalJ WJ6 J6) {w : Nat} (hwlt : w < dim)
    (hwW : ∀ k, w ≠ (W k : Nat)) (hwr : ∀ i, w ≠ rr i) (hwR : ∀ j, w ≠ R j)
    (hw5 : w ∉ WJ5) (hw6 : w ∉ WJ6) (s : Bool) {σ : DensityMat dim}
    (hσ : SuppAt dim w false σ) : SuppAt dim w false (andJunk W rr R J5 J6 s σ) := by
  unfold andJunk
  refine suppAt_sum' _ _ fun o _ ↦ ?_
  split
  · unfold andJunkAt
    refine (localJ_andGo h5 h6 _ _).supp (fun h ↦ ?_) false (suppAt_smul' _
      (suppAt_conjBy _ ((within_andAnc W _ _ _ _ _ _ w (not_mem_andD W hwW)).proj false)
        (writes_other _ o (fun hr ↦ ?_)
          (suppAt_c_eval_of_fresh hwlt _ (andReset_fresh W rr hwW hwr)
            (suppAt_c_eval_of_fresh hwlt _ (cleanAll_fresh _ (fun hr ↦ ?_)) hσ)))))
    · rcases List.mem_append.mp h with h | h
      · exact hw5 h
      · exact hw6 h
    · obtain ⟨j, e⟩ := exists_of_mem_recs W R hr
      exact hwR j e
    · obtain ⟨i, e⟩ := List.mem_ofFn.mp hr
      exact hwr i e.symm
  · show _ * (0 : DensityMat dim) * _ = 0
    simp

/-- **The cell keeps a clean outside wire clean.** -/
theorem and_command_supp {J5 J6 : DensityMat dim → DensityMat dim} {WB5 WB6 WJ5 WJ6 : List Nat}
    (hw : AndWires dim W rr M R) (hb : AndBlocks W rr M R B5 B6 J5 J6 WB5 WB6 WJ5 WJ6)
    (hf : AndFrames W Fa Fb Ft Fx) (ρ : DensityMat dim)
    (hρ : CleanOn dim (andPool rr M R ++ (WB5 ++ WB6)) ρ) {w : Nat} (hwlt : w < dim)
    (hwW : ∀ k, w ≠ (W k : Nat)) (hwr : ∀ i, w ≠ rr i) (hwR : ∀ j, w ≠ R j)
    (hw5 : w ∉ WJ5) (hw6 : w ∉ WJ6) (hσ : SuppAt dim w false ρ) :
    SuppAt dim w false (c_eval (andCom W rr M R Fa Fb Ft Fx B5 B6) ρ) := by
  rw [and_channel W rr M R Fa Fb Ft Fx B5 B6 hw hb hf ρ hρ]
  refine suppAt_sum' _ _ fun s _ ↦ andJunk_supp W rr R hb.hJ5 hb.hJ6 hwlt hwW hwr hwR hw5 hw6 s
    (suppAt_conjBy _ ?_ hσ)
  have W3 : Within (andD W) (ccxP (W 0) (W 1) (W 2) * pad_u dim (W 2) (rowm s)) :=
    Within.mul (fun v hv ↦ ccxP_within (W 0) (W 1) (W 2) v (fun h ↦ hv (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> rw [h] <;> exact mem_andD W _)))
      (Within.pad (mem_andD W 2) _)
  exact (W3 w (not_mem_andD W hwW)).proj false

end template

end FormalRV.QParamPPM.CczTeleport
