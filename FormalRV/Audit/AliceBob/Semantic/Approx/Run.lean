import FormalRV.Audit.AliceBob.Semantic.Approx.ReqCall
import FormalRV.Audit.AliceBob.Semantic.Approx.ApproxCom
import FormalRV.Audit.AliceBob.Semantic.Primes.Stage
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxRun3

/-!
# Run of `abApproxModexp` on its input family

This module proves `ab_approx_run`: the mask, the prime loop `abLoopC` and the tail carry the input
family of `abApproxModexp` to its output family once the primes' and the tail's records are forgotten.
The mask and the tail are Gidney2025's gadgets and go through that audit's framed rows (`scatter_step`,
`TailFramed.t_stage`); the labels along the run are Gidney2025's master label `labA` and its lemmas.

The prime loop enters as a stage of the branch invariant on the loop's region, with Gidney2025's loop
labels `glab` (`Primes.ab_p_stage`, under the `requires` of `abPrimes`). `ab_hrp` and `ab_hrt` supply the
prime loop's and the tail's `requires` at the row's fuel, and `ab_a_lay` the layout the labels read, from
the row's `requires`.

It follows Gidney2025's `Composition/ApproxModexp/ApproxRun3` (`hrp`, `hrt`, `a_lay`, `approx_run`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Approx

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025
open ApproxFramed (ALay labA A0 aoutAmp aFuel aFuel_two aFuel_p aFuel_t tv ct ct_values
  scatter_step wordsQ_labA p_in_labA p_out_labA wordsT_labA t_in_labA t_out_labA pR_notT)
open ResourceProof (gDefs)
open OnePrimeFramed (pW dAf)
open PrimesFramed (vk pre PT mem_PT pR pFuel wordsQ glab)
open TailFramed (tR t_stage tamp)
open ScatterBandFramed (wire)
open FormalRV.QParam.Ex1W (hBandComW)
open HoareDlogTables (Tables)
open FormalRV.Audit.AliceBob.Semantic.Primes (abLoopC abprow ab_p_stage)

section run
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
  (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (aFuel F u) c abarow.requires)
include hu hr

/-- the prime loop's `requires` at its row's fuel, from the row's -/
theorem ab_hrp :
    SProp'.holds gDefs (pFuel (F + TailFramed.rowFuel 0 u) u) c abprow.requires := by
  rw [aFuel_p]; exact ab_a_prow _ (aFuel_two F u) c u hu hr

include hT in
/-- the tail's `requires` at its call context and its row's fuel, from the row's -/
theorem ab_hrt : SProp'.holds gDefs (TailFramed.rowFuel (F + pFuel 0 u) (tv u)) (ct c u)
    TailFramed.trow.requires := by
  rw [aFuel_t]
  exact ab_a_trow _ (aFuel_two F u) c u hu hr TB hT (by unfold aFuel pFuel; omega)

/-- the layout the labels read, from the row's `requires` -/
theorem ab_a_lay : ALay u := (ab_approx_num _ (aFuel_two F u) c u hu hr).lay

include ht hb hT in
/-- The run on the input family: the mask, the prime loop and the tail carry the clean input family
to the family with the accumulated residue, the primes' and the tail's records forgotten. -/
theorem ab_approx_run :
    forgetRest (u "dim") (tR (tv u) ++ (pR u ++ []))
        (c_eval (HoareTailRow.command (tv u) aenv tb) (c_eval (abLoopC TB u aenv tb (u "P"))
          (c_eval (hBandComW (u "dim") (wire (u "accBase")) (u "maskBits"))
            (superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labA u x.1 x.2 0 0))))) =
      forgetRest (u "dim") (tR (tv u) ++ (pR u ++ []))
        (superOf (u "dim") (PT u) (aoutAmp c u)
          (fun t ↦ labA u t.1 t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc"))) := by
  have L := ab_a_lay F c u hu hr
  have hp := ab_hrp F c u hu hr
  have htr := ab_hrt F c TB u hu hT hr
  have hvt := ct_values c u hu
  have hlay := TailFramed.layout_of_row _ (ct c u) (tv u) hvt htr
  have htab : TailFramed.TableLaw TB (tv u) (arrAt aenv "Tanf") := fun j addr hj ha ↦
    HoareTailRow.tail_table _ (ct c u) (tv u) hvt (TailFramed.req_old _ _ htr) _ ht TB hT j addr hj ha
  rw [scatter_step c u hu L]
  have I0 := HoareLoop3Coherent.brInv_input (dim := u "dim") (PT u) (aoutAmp c u)
    (fun t ↦ labA u t.1 t.2.1 0 t.2.2)
  have I1 := ab_p_stage (F + TailFramed.rowFuel 0 u) c TB u aenv tb hu ht hb hT hp [] []
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (PT u) _ _ _ I0 (fun _ _ x hx ↦ by
      obtain ⟨-, hy, hs⟩ := (mem_PT u x).mp hx
      refine ⟨?_, fun q hq ↦ ?_⟩
      · rw [wordsQ_labA u L x.1 x.2.1 x.2.2 hy hs]
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hy, Finset.mem_range.mpr hs⟩
      · rw [wordsQ_labA u L x.1 x.2.1 x.2.2 hy hs]
        exact p_in_labA TB u L x.1 x.2.1 x.2.2 q hs hq)
  have I1' := HoareLoop3Coherent.brInv_congr I1 (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ _ _ _ ↦ rfl)
    (lab' := fun _ t ↦ labA u t.1 t.2.1 (dAf TB (vk u (u "P")) t.2.1)
      ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc"))
    (fun _ _ x hx q hq ↦ by
      obtain ⟨-, hy, hs⟩ := (mem_PT u x).mp hx
      show glab TB u (u "P") (bitWord (labA u x.1 x.2.1 0 x.2.2) (u "dim"),
        wordsQ u (labA u x.1 x.2.1 0 x.2.2)) q = _
      rw [wordsQ_labA u L x.1 x.2.1 x.2.2 hy hs]
      exact p_out_labA TB u L x.1 x.2.1 x.2.2 q hq)
  have I2 := t_stage (F + pFuel 0 u) (ct c u) (tv u) TB aenv tb hvt ht hT htr [] (pR u ++ [])
    (fun _ h ↦ absurd h List.not_mem_nil)
    (fun q hq ↦ by
      rw [List.append_nil] at hq
      unfold pR at hq; exact List.mem_range.mp (List.mem_filter.mp hq).1)
    (fun _ _ _ h ↦ absurd h List.not_mem_nil)
    (fun q hq ↦ pR_notT u L q (by simpa using! hq)) (fun _ h ↦ absurd h List.not_mem_nil)
    (PT u) _ _ _ I1' (fun _ _ x hx ↦ by
      obtain ⟨-, hy, -⟩ := (mem_PT u x).mp hx
      refine ⟨?_, fun q hq ↦ ?_⟩
      · rw [wordsT_labA u _ _ _ _ hy]
        exact Finset.mem_range.mpr hy
      · rw [wordsT_labA u _ _ _ _ hy]
        exact t_in_labA TB u L _ x.1 x.2.1 _ q hq)
  have I2' := HoareLoop3Coherent.brInv_congr I2 (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ _ _ _ ↦ rfl)
    (lab' := fun _ t ↦ labA u t.1 t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc"))
    (fun _ _ x hx q hq ↦ by
      obtain ⟨-, hy, -⟩ := (mem_PT u x).mp hx
      show TailFramed.tl TB (tv u) (arrAt aenv "Tanf") (tv u "W1")
        (bitWord (labA u x.1 x.2.1 (dAf TB (vk u (u "P")) x.2.1)
          ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc"))
          (u "dim"), TailFramed.wordsT (tv u) (labA u x.1 x.2.1 (dAf TB (vk u (u "P")) x.2.1)
            ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc"))) q = _
      rw [wordsT_labA u _ _ _ _ hy]
      exact t_out_labA TB u L _ x.1 x.2.1 _ q hq
        (TailFramed.dl_zero (ct c u) (tv u) TB aenv hlay hvt ht hT htab 0 x.2.1 hy))
  have hbr := I2'.br 0 (by simp)
  rw [HoareLoop1Coherent.keyBranch_nil] at hbr
  exact hbr

end run

#verify_clean ab_hrp
#verify_clean ab_hrt
#verify_clean ab_a_lay
#verify_clean ab_approx_run

end FormalRV.Audit.AliceBob.Semantic.Approx
