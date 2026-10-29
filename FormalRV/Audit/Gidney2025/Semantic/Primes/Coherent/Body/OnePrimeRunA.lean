import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage1
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab1
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage3b
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab4

/-!
# First call of the framed `gOnePrime` body on its master family

This module sets up the framed `gOnePrime` body's first three calls on its master family `L0`: the first
loop moves the dlog word to `D1 y`, the second to `E2 y`, and the third branches on its records, writing the
residue `py3 y` and the reading. It defines the call values `w1v` and `w3v` and proves the first loop's step
on the master family (`run1`); `OnePrimeRunA2` and `OnePrimeRunA3` give the second and third calls.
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
open FormalRV.QParamSpec.BasisForget (restWires_lt mem_restWires)
open ResourceProof (gDefs gL1Req)
open HoareLoop3Coherent (BrInv givenW lab0 outLab endN draft l3Defs rowFuel outWires)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1Coherent (lab dl)
open HoareLoop4LawNumeric (bindValues)

/-- the first loop's call values -/
def w1v (v : String → Nat) : String → Nat :=
  bindValues v "tOff" (v "i" * v "primeStride" + v "offL1")

/-- the third loop's call values -/
def w3v (TB : Tables) (v : String → Nat) : String → Nat
  | "modulus" => TB.pr (v "i")
  | "tOff" => v "i" * v "primeStride" + v "offL3c"
  | "recBase" => rb v
  | "cb" => cb3 v
  | s => v s

section runA
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv)
  (cc1 : Ctx) (hv1 : ∀ s, cc1.lookupVar s = (w1v v s : ℂ))
  (ht1 : ∀ n, cc1.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT1 : TB.At cc1)
  (hr1 : ∀ α, SProp'.holds gDefs (HoareLoop1Contract.fuel F (w1v v))
    (HoareLoop1Contract.ampCtx cc1 (w1v v) α) gL1Req.requires)
  (R1 : L1Rel v (w1v v) (givenW (w3v TB v)))
  (c2 : Ctx) (md : Nat)
  (hv2 : HoareLoop2Coherent.Values c2 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb2 v))
  (hr2 : ∀ α, SProp'.holds gDefs (HoareLoop2Coherent.fuel F (v "D") (v "cl")) (ampC c2 α)
    HoareLoop2Coherent.loopRow.requires)
  (cc3 : Ctx) (hv3 : ∀ s, cc3.lookupVar s = (w3v TB v s : ℂ))
  (ht3 : ∀ n, cc3.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hr3 : ∀ (k : Nat) α, SProp'.holds l3Defs (rowFuel F (bindValues (w3v TB v) "rec" k))
    (ampC (cc3.withVar "rec" (k : ℂ)) α) draft.requires)
  (hrb3 : cc3.recBase = w3v TB v "top") (G3 : L3Geo (w3v TB v)) (hend3 : endN (w3v TB v) ≤ w3v TB v "recBase")
  (R3 : L3Rel v (w3v TB v))
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ) (dA : Nat → Nat)
  (hS : ∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ dA x.2.1 < 2 ^ v "D" ∧
    dl (w1v v) (arrAt aenv "Tanf") (v "W1") (dA x.2.1) x.2.1 < md * 2 ^ (v "D" - v "cl"))
  (hmd : md * 2 ^ (v "D" - v "cl") ≤ 2 ^ v "D")

/-- the dlog word after the first loop -/
noncomputable def D1 (y : Nat) : Nat := dl (w1v v) (arrAt aenv "Tanf") (v "W1") (dA y) y

/-- the dlog word after the second loop -/
noncomputable def E2 (y : Nat) : Nat :=
  HoareLoop2Coherent.valT (v "D") (v "cl") md (D1 v aenv dA y) (v "D" - v "cl")

/-- the residue the third loop writes -/
noncomputable def py3 (y : Nat) : Nat :=
  HoareUnloop3Coherent.oldN TB (v "w3") (v "i") (E2 v aenv md dA y) (v "W3a" - 2)

/-- the master family before the body -/
noncomputable def L0 (x : Nat × Nat × Nat) : Nat → Bool :=
  oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dA x.2.1) x.2.2 0 0

include h R1 hS hmd hv1 ht1 hT1 hr1 in
/-- the first loop on the master family -/
theorem run1 :
    BrInv [] (restWires (v "dim") (Ket.wires gDefs (HoareLoop1Contract.fuel F (w1v v)) cc1
        (HoareLoop1Contract.family HoareLoop1Contract.output)) ++ []) S (fun _ ↦ a)
      (fun _ x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (D1 v aenv dA x.2.1) x.2.2 0 0)
      (c_eval (HoareLoop1Lowering.command (w1v v) aenv)
        (superOf (v "dim") S a (L0 TB v dA))) := by
  have I0 : BrInv (dim := w1v v "dim") [] [] S (fun _ ↦ a) (fun _ ↦ L0 TB v dA)
      (superOf (v "dim") S a (L0 TB v dA)) := HoareLoop3Coherent.brInv_input S a (L0 TB v dA)
  have I1 := l1_stage F cc1 (w1v v) aenv hv1 ht1 hr1 TB hT1 [] [] (by simp) (by simp) (by simp)
    (by simp) (by simp) S (fun _ ↦ a) (fun _ ↦ L0 TB v dA) _ I0 (fun m _ x hx ↦ by
      obtain ⟨hy, hd, -⟩ := hS x hx
      have ey := canon1_y v (w1v v) _ h R1 x.1 x.2.1 (dA x.2.1) x.2.2 0 0 hy
      have ex := canon1_x v (w1v v) _ h R1 x.1 x.2.1 (dA x.2.1) x.2.2 0 0 hd
      refine ⟨?_, fun q hq ↦ ?_⟩
      · show ((canon1 (w1v v) (L0 TB v dA x)).2.1, (canon1 (w1v v) (L0 TB v dA x)).2.2) ∈ _
        rw [show (canon1 (w1v v) (L0 TB v dA x)).2.1 = x.2.1 from ey,
          show (canon1 (w1v v) (L0 TB v dA x)).2.2 = dA x.2.1 from ex]
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hy, Finset.mem_range.mpr hd⟩
      · exact l1_lab v (w1v v) _ h R1 x.1 x.2.1 (dA x.2.1) (arrAt aenv "Tanf") x.2.2 0 0 0 hd hy
          hd q (by rw [← R1.dim]; exact hq))
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 (by simp) (fun _ _ _ _ ↦ rfl)
    (fun m _ x hx q hq ↦ ?_)
  obtain ⟨hy, hd, hD⟩ := hS x hx
  exact l1_lab v (w1v v) _ h R1 x.1 x.2.1 (dA x.2.1) (arrAt aenv "Tanf") x.2.2 0 0 (v "W1") hd hy
    (lt_of_lt_of_le hD hmd) q (by rw [← R1.dim]; exact hq)

end runA

#verify_clean run1

end FormalRV.Audit.Gidney2025.OnePrimeFramed
