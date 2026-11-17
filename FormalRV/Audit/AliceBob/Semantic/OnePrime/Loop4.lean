import FormalRV.Audit.AliceBob.Semantic.OnePrime.Loop4Labels

/-!
# Fourth call of the `abOnePrime` body on its master family

This module runs the fourth call of `abOnePrime`, `gLoop4`, on the unit's master family (`run4`): on
every branch of the third loop's records the accumulator word moves to the loop's accumulator of the
residue, Gidney2025's `A4`, and the loop's records join the forgotten ones. The command is the
command of Gidney2025's fourth call, `HoareLoop4LoopLowering.command (w4v v)`.

The numeric premise is `ell ≤ W4*w4`. The row of `gLoop4` is read at the callee valuation `w4v' v`
(`Loop4Call`), whose `ell` is one smaller: the row's `requires` and its context are premises at that
valuation, and the residue word of every member is below `2^ell`. The dlog word and the residue word
of the family are arbitrary functions of the member.

It follows Gidney2025's `Body/OnePrimeRunB`, whose `run4` has the premise `ell + 1 ≤ W4*w4`, a
residue below `2^(ell+1)` and the family with dlog word `E2` and residue word `py3`. The stage
`l4_stage`, the spectators `B3_spect4` and the relation `L4Rel v (w4v v)` are Gidney2025's; the label
lemmas are those of `Loop4Labels`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL4Req)
open HoareLoop3Coherent (BrInv givenW)
open HoareLoop4StepCells (zr)
open HoareLoop4StepCoherent (lab0)
open HoareLoop4Admission (stepSize)
open HoareLoop4LoopLabels (accumulator)

section run
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (cc4 : Ctx) (hv4 : ∀ s, cc4.lookupVar s = (w4v' v s : ℂ))
  (ht4 : ∀ n, cc4.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb4 : ∀ n, cc4.lookupArr "Tbar" n = (tb n : ℂ)) (hT4 : TB.At cc4)
  (hr4 : ∀ α, SProp'.holds gDefs (HoareLoop4StepCells.fuel F (w4v' v)) (ampC cc4 α)
    gL4Req.requires)
  (R4 : L4Rel v (w4v v) (givenW (w3v TB v)))
  (hl : 1 ≤ v "ell") (hres : v "ell" ≤ v "W4" * v "w4")
  (S : Finset (Nat × Nat × Nat)) (dw rw : Nat × Nat × Nat → Nat)
  (κ3 : Nat → Nat × Nat × Nat → ℂ)
  (hS4 : ∀ x ∈ S, x.2.2 < v "trunc" ∧ v "trunc" ≤ 2 ^ v "f")
  (hrw : ∀ x ∈ S, rw x < 2 ^ v "ell")

include h R4 hv4 ht4 hb4 hT4 hr4 hl hres hS4 hrw in
/-- the fourth loop on the master family, on every branch: under `ell ≤ W4*w4`, for a family whose
residue words are below `2^ell` -/
theorem run4 (hi : v "i" < v "P") (hrd : v "resBase" + 1 + 3 * (v "ell" + 1) ≤ v "dim")
    (had : v "accBase" + 1 + 3 * (v "f" + 1) ≤ v "dim")
    (B3 : List Nat) (hB3 : ∀ x ∈ B3, v "cb" ≤ x ∧ x < cb4 v)
    (hWd : ∀ x ∈ givenW (w3v TB v), x < v "dim") (hWB : ∀ x ∈ B3, ∀ q ∈ givenW (w3v TB v), q ≠ x)
    (rho3 : DensityMat (v "dim"))
    (I3 : BrInv (givenW (w3v TB v)) B3 S κ3
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) x.2.2 (rw x) M) rho3) :
    BrInv (givenW (w3v TB v))
      (HoareAddNoCarryCoherent.recs (cb4 v) (v "W4" * stepSize (w4v v)) ++ B3) S κ3
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x)
        (A4 TB v (rw x) x.2.2) (rw x) M)
      (c_eval (HoareLoop4LoopLowering.command (w4v v) aenv tb) rho3) := by
  have := h.top_dim; have := h.recs_fit; have := h.rb_top; have := h.recTop_dim
  have hb := one_prime_band v h; have hr := rb_ge' v h
  have hc := l4_bands v (w4v v) _ h R4
  have hcbd : w4v' v "cb" + w4v' v "W4" * stepSize (w4v' v) ≤ w4v' v "dim" := by
    show w4v v "cb" + w4v v "W4" * stepSize (w4v v) ≤ w4v v "dim"
    rw [R4.cb, R4.band, R4.dim]; omega
  have hacc (x : Nat × Nat × Nat) (hx : x ∈ S) (M : Nat) :
      words4 (w4v' v) (oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) x.2.2 (rw x) M) =
        (rw x, x.2.2) := by
    have ha := hS4 x hx
    exact words4_lab' v _ h R4 hl x.1 x.2.1 (dw x) x.2.2 (rw x) M (hrw x hx)
      (lt_of_lt_of_le ha.1 (le_trans ha.2 (Nat.pow_le_pow_right (by norm_num) (by omega))))
  have I4 := l4_stage F cc4 (w4v' v) aenv tb hv4 ht4 hb4 TB hT4 hr4 hi
    (show v "ell" - 1 + 1 ≤ v "W4" * v "w4" by omega)
    (show v "resBase" + 1 + 3 * (v "ell" - 1 + 1) ≤ v "dim" by omega) had hcbd
    (givenW (w3v TB v)) B3 hWd (fun x hx ↦ by have := hB3 x hx; show x < v "dim"; omega) hWB
    (fun x hx ↦ B3_spect4 TB v h R4 x (Or.inl (hB3 x hx)))
    (fun x hx ↦ B3_spect4 TB v h R4 x (Or.inr hx)) S κ3 _ rho3 I3 (fun M _ x hx ↦ by
      rw [hacc x hx M]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (show rw x < 2 ^ (v "ell" - 1 + 1) by rw [Nat.sub_add_cancel hl]; exact hrw x hx),
        Finset.mem_range.mpr (hS4 x hx).1⟩, fun q hq ↦ ?_⟩
      have e := l4_lab' v _ h R4 hl x.1 x.2.1 (dw x) x.2.2 (rw x) M x.2.2 (hrw x hx) q hq
      unfold words4 at e
      rw [canon4_res' v _ h R4 hl x.1 x.2.1 _ x.2.2 _ M (hrw x hx)] at e
      exact e)
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I4 hWd (fun _ _ _ _ ↦ rfl)
    (fun M _ x hx q hq ↦ ?_)
  show lab0 (w4v' v) (zr (w4v' v) _)
    (accumulator TB (w4v' v) (_, words4 (w4v' v) _) (v "W4")) (words4 (w4v' v) _).1 q = _
  rw [hacc x hx M, accumulator_z TB (w4v' v) _ 0, A4_w4v' TB v]
  have e := l4_lab' v _ h R4 hl x.1 x.2.1 (dw x) x.2.2 (rw x) M (A4 TB v (rw x) x.2.2)
    (hrw x hx) q hq
  rw [canon4_res' v _ h R4 hl x.1 x.2.1 _ x.2.2 _ M (hrw x hx)] at e
  exact e

end run

#verify_clean run4

end FormalRV.Audit.AliceBob.Semantic.OnePrime
