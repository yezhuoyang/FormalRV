import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Coherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# First-loop copies from the parsed cascade contract

This module shows that both first-loop copy directions consume the parsed cascade contract. `geometry`
gives the cascade geometry of window `j`, `copy_of_row` reads the copy's action on any family from a
supplied cascade row, as the cascade label action `cascActS` on every member, and `copy_from_source`
gives the same from the source row itself.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.Loop1CopyRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisCascade
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop1Coherent (Geo)
open HoareLoop1Lowering (copyCommand)
open HoareLoop1CopyContract (values width)
open SemanticProof (gCxCascReq)
open ResourceProof (gDefs)

theorem geometry (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1") :
    HoareCascadeContract.Geometry (values v j) := by
  have hsep : v "expBase" + v "m" ≤ v "addrBase" := by
    have := G.exp_dlog
    have := G.dlog_addr
    omega
  have hfit : v "addrBase" + v "w1" < v "dim" := by
    have := G.addr_pp
    have := G.pp_cb
    have := G.cb_dim
    have := G.w1_pow
    omega
  obtain ⟨_, hc, ht, hd⟩ := HoareTailWindow.copied_control_bounds _ _ _ _ _ _ j
    G.W1w hj hsep hfit
  refine ⟨by change 0 < 1; decide, by change 0 < 1; decide, ?_, ?_, ?_⟩
  · intro k hk
    have := hc k hk
    change v "expBase" + j * v "w1" + 1 * k < v "dim"
    omega
  · simpa only [values, width, Nat.one_mul] using! ht
  · simpa only [values, width, Nat.one_mul] using! hd

theorem copy_of_row (F : Nat) (c : Ctx) (v : String → Nat) (G : Geo v)
    (j : Nat) (hj : j < v "W1")
    (row : Block gCxCascReq gDefs (F + (width v j + 1))
      (HoareCascadeContract.context c (values v j)) (v "dim") (copyCommand v j))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (f : ι → Nat → Bool) :
    c_eval (copyCommand v j) (superOf (v "dim") S a f) =
      superOf (v "dim") S a
        (fun x ↦ cascActS (v "expBase" + j * v "w1") 1 (v "addrBase") 1
          (width v j) (f x)) :=
  HoareCascadeConsume.row_on_superposition F c (values v j) (geometry v G j hj)
    S a f (copyCommand v j) row

theorem copy_from_source (F : Nat) (c : Ctx) (v : String → Nat) (G : Geo v)
    (j : Nat) (hj : j < v "W1")
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (f : ι → Nat → Bool) :
    c_eval (copyCommand v j) (superOf (v "dim") S a f) =
      superOf (v "dim") S a
        (fun x ↦ cascActS (v "expBase" + j * v "w1") 1 (v "addrBase") 1
          (width v j) (f x)) :=
  copy_of_row F c v G j hj (HoareCascadeContract.block F c (values v j)) S a f

#verify_clean geometry
#verify_clean copy_of_row
#verify_clean copy_from_source

end FormalRV.Audit.Gidney2025.Loop1CopyRows
