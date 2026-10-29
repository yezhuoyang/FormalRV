import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage4
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRel2

/-!
# Fourth call of the framed `gOnePrime` body on its master family

This module runs the framed `gOnePrime` body's fourth call on its master family (`run4`): on every branch of
the third loop's records the accumulator word moves to the loop's accumulator of the residue, `A4`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL4Req)
open HoareLoop3Coherent (BrInv givenW)
open HoareLoop4StepCells (zr)
open HoareLoop4StepCoherent (lab0 onRail)
open HoareLoop4Admission (stepSize)
open HoareLoop4LoopLabels (accumulator)
open HoareLoop4LawNumeric (bindValues)

/-- the accumulator word after the fourth loop -/
noncomputable def A4 (TB : Tables) (v : String → Nat) (r a : Nat) : Nat :=
  accumulator TB (w4v v) (0, r, a) (v "W4")

section runB
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv) (tb : Nat → Nat) (md : Nat)
  (cc4 : Ctx) (hv4 : ∀ s, cc4.lookupVar s = (w4v v s : ℂ))
  (ht4 : ∀ n, cc4.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb4 : ∀ n, cc4.lookupArr "Tbar" n = (tb n : ℂ)) (hT4 : TB.At cc4)
  (hr4 : ∀ α, SProp'.holds gDefs (HoareLoop4StepCells.fuel F (w4v v)) (ampC cc4 α)
    gL4Req.requires)
  (R4 : L4Rel v (w4v v) (givenW (w3v TB v)))
  (hres : v "ell" + 1 ≤ v "W4" * v "w4")
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ) (dA : Nat → Nat)
  (κ3 : Nat → Nat × Nat × Nat → ℂ)
  (hS4 : ∀ x ∈ S, x.2.2 < v "trunc" ∧ v "trunc" ≤ 2 ^ v "f")
  (hpy : ∀ y, py3 TB v aenv md dA y < 2 ^ (v "ell" + 1))

include h R4 in
/-- the fourth loop's spectators: records of this prime before it and the third loop's records -/
theorem B3_spect4 (x : Nat) (hx : (v "cb" ≤ x ∧ x < cb4 v) ∨ x ∈ givenW (w3v TB v)) :
    Spect4 (w4v v) x := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb
  have hb := one_prime_band v h; have hr := rb_ge' v h
  have hc := l4_bands v (w4v v) _ h R4
  have := R4.res_pad; have := R4.addr_pp; have := R4.pp_top; have := R4.band
  have p2 := Nat.two_pow_pos (w4v v "w4")
  have hx' : v "top" ≤ x ∧ (x < cb4 v ∨ cb4 v + HoareUnloop3RecordSource.fourthWidth v ≤ x) := by
    rcases hx with hx | hx
    · omega
    · have := l4_wtop v (w4v v) _ h R4 x hx; omega
  unfold Spect4 onRail
  rw [R4.acc, R4.f, R4.res, R4.addr, R4.pp, R4.cb, R4.band]
  have hstep : stepSize (w4v v) ≤ HoareUnloop3RecordSource.fourthWidth v := R4.band ▸ Nat.le_mul_of_pos_left _ R4.W4pos
  omega

include h R4 hv4 ht4 hb4 hT4 hr4 hres hS4 hpy in
/-- the fourth loop on the master family, on every branch -/
theorem run4 (hi : v "i" < v "P") (hrd : v "resBase" + 1 + 3 * (v "ell" + 1) ≤ v "dim")
    (had : v "accBase" + 1 + 3 * (v "f" + 1) ≤ v "dim")
    (B3 : List Nat) (hB3 : ∀ x ∈ B3, v "cb" ≤ x ∧ x < cb4 v)
    (hWd : ∀ x ∈ givenW (w3v TB v), x < v "dim") (hWB : ∀ x ∈ B3, ∀ q ∈ givenW (w3v TB v), q ≠ x)
    (rho3 : DensityMat (v "dim"))
    (I3 : BrInv (givenW (w3v TB v)) B3 S κ3
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2
        (py3 TB v aenv md dA x.2.1) M) rho3) :
    BrInv (givenW (w3v TB v))
      (HoareAddNoCarryCoherent.recs (cb4 v) (v "W4" * stepSize (w4v v)) ++ B3) S κ3
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1)
        (A4 TB v (py3 TB v aenv md dA x.2.1) x.2.2) (py3 TB v aenv md dA x.2.1) M)
      (c_eval (HoareLoop4LoopLowering.command (w4v v) aenv tb) rho3) := by
  have := h.top_dim; have := h.recs_fit; have := h.rb_top; have := h.recTop_dim
  have hb := one_prime_band v h; have hr := rb_ge' v h
  have hc := l4_bands v (w4v v) _ h R4
  have hcbd : w4v v "cb" + w4v v "W4" * stepSize (w4v v) ≤ w4v v "dim" := by
    rw [R4.cb, R4.band, R4.dim]; omega
  have hacc (x : Nat × Nat × Nat) (hx : x ∈ S) (M : Nat) :
      words4 (w4v v) (oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2
        (py3 TB v aenv md dA x.2.1) M) = (py3 TB v aenv md dA x.2.1, x.2.2) := by
    have ha := hS4 x hx
    unfold words4
    exact Prod.ext (canon4_res v (w4v v) _ h R4 x.1 x.2.1 _ x.2.2 _ M (hpy _))
      (canon4_acc v (w4v v) _ h R4 x.1 x.2.1 _ x.2.2 _ M
        (lt_of_lt_of_le ha.1 (le_trans ha.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))))
  have I4 := l4_stage F cc4 (w4v v) aenv tb hv4 ht4 hb4 TB hT4 hr4 hi (by rw [R4.ell]; exact hres)
    (by rw [R4.res, R4.ell, R4.dim]; exact hrd) (by rw [R4.acc, R4.f, R4.dim]; exact had) hcbd
    (givenW (w3v TB v)) B3 hWd (fun x hx ↦ by have := hB3 x hx; rw [R4.dim]; omega) hWB
    (fun x hx ↦ B3_spect4 TB v h R4 x (Or.inl (hB3 x hx)))
    (fun x hx ↦ B3_spect4 TB v h R4 x (Or.inr hx)) S κ3 _ rho3 I3 (fun M _ x hx ↦ by
      rw [hacc x hx M]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by rw [R4.ell]; exact hpy _),
        Finset.mem_range.mpr (hS4 x hx).1⟩, fun q hq ↦ ?_⟩
      have e := l4_lab v (w4v v) _ h R4 x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2
        (py3 TB v aenv md dA x.2.1) M x.2.2 (hpy _) q (by rw [← R4.dim]; exact hq)
      unfold words4 at e
      rw [canon4_res v (w4v v) _ h R4 x.1 x.2.1 _ x.2.2 _ M (hpy _)] at e
      exact e)
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I4 hWd (fun _ _ _ _ ↦ rfl) (fun M _ x hx q hq ↦ ?_)
  show lab0 (w4v v) (zr (w4v v) _) (accumulator TB (w4v v) (_, words4 (w4v v) _) (w4v v "W4"))
    (words4 (w4v v) _).1 q = _
  rw [hacc x hx M, accumulator_z TB (w4v v) _ 0]
  have e := l4_lab v (w4v v) _ h R4 x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2
    (py3 TB v aenv md dA x.2.1) M (A4 TB v (py3 TB v aenv md dA x.2.1) x.2.2) (hpy _) q
    (by rw [← R4.dim]; exact hq)
  rw [canon4_res v (w4v v) _ h R4 x.1 x.2.1 _ x.2.2 _ M (hpy _)] at e
  exact e

end runB

#verify_clean B3_spect4
#verify_clean run4

end FormalRV.Audit.Gidney2025.OnePrimeFramed
