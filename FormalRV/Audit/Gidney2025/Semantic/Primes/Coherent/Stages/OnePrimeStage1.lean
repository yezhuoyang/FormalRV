import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStages
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohPair

/-!
# The first loop as a branch-invariant stage

This module makes the first loop a stage of the branch invariant: its window labels are spectator-local on
its exponent, dlog, address, product and record bands (its region `Reg1`; `lab_spect1`, `lab_reg1`), so its
parsed row's member pairs move every admitted label (`l1_stage`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open ResourceProof (gDefs gL1Req)
open HoareLoop3Coherent (BrInv)
open HoareLoop1LookupContract (recordStride loop_layout_of_requires)
open HoareLoop1Coherent (lab geo_of)
open HoareLoop1Contract (fuel indices mem_indices output ampCtx ampCtx_values rest_is_record)

/-- the first loop's region -/
def Reg1 (w : String → Nat) (q : Nat) : Prop :=
  (w "expBase" ≤ q ∧ q < w "expBase" + w "m") ∨
    (w "dlogBase" ≤ q ∧ q < w "dlogBase" + 3 * w "D") ∨
    (w "addrBase" ≤ q ∧ q < w "addrBase" + w "w1") ∨
    (w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ w "w1") ∨
    (w "cb" ≤ q ∧ q < w "cb" + w "W1" * recordStride w)

/-- the first loop's region words: the exponent word and the rail-1 dlog word -/
noncomputable def words1 (w : String → Nat) (f : Nat → Bool) : Nat × Nat :=
  (bitWord (fun k ↦ f (w "expBase" + k)) (w "m"),
    bitWord (fun k ↦ f (w "dlogBase" + 1 + 3 * k)) (w "D"))

theorem lab_spect1 (w : String → Nat) (tanf : Nat → Nat) (z y x0 j q : Nat)
    (hq : ¬ Reg1 w q) : lab w tanf (fun r ↦ z.testBit r) x0 y j q = z.testBit q := by
  unfold Reg1 at hq
  unfold lab
  rw [ite_eq_right (fun h ↦ hq (Or.inl h)), ite_eq_right (fun h ↦ hq (Or.inr (Or.inl h))),
    ite_eq_right (fun h ↦ hq (Or.inr (Or.inr (Or.inl h)))),
    ite_eq_right (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    ite_eq_right (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inr h)))))]

theorem lab_reg1 (w : String → Nat) (tanf : Nat → Nat) (z z' y x0 j q : Nat)
    (hq : Reg1 w q) :
    lab w tanf (fun r ↦ z.testBit r) x0 y j q = lab w tanf (fun r ↦ z'.testBit r) x0 y j q := by
  unfold lab
  split_ifs <;> first | rfl | (exfalso; unfold Reg1 at hq; tauto)

theorem words1_reg (w : String → Nat) (hexp : w "expBase" + w "m" ≤ w "dim")
    (hdl : w "dlogBase" + 3 * w "D" ≤ w "dim") (f f' : Nat → Bool)
    (h : ∀ q, q < w "dim" → Reg1 w q → f q = f' q) : words1 w f = words1 w f' := by
  unfold words1
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
      h _ (by omega) (Or.inl ⟨by omega, by omega⟩)),
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
      h _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)))]

/-- the first loop as a stage of the branch invariant, from its parsed row -/
theorem l1_stage (F : Nat) (cc0 : Ctx) (w : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, cc0.lookupVar s = (w s : ℂ))
    (ht : ∀ n, cc0.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hr : ∀ α, SProp'.holds gDefs (fuel F w) (ampCtx cc0 w α) gL1Req.requires)
    (TB : HoareDlogTables.Tables) (hT : TB.At cc0)
    (W B : List Nat) (hW : ∀ x ∈ W, x < w "dim") (hB : ∀ x ∈ B, x < w "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBreg : ∀ x ∈ B, ¬ Reg1 w x)
    (hWreg : ∀ x ∈ W, ¬ Reg1 w x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (w "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T,
      words1 w (lb m x) ∈ (Finset.range (2 ^ w "m")) ×ˢ (Finset.range (2 ^ w "D")) ∧
      ∀ q, q < w "dim" → lab w (arrAt aenv "Tanf") (fun r ↦ (bitWord (lb m x) (w "dim")).testBit r)
        (words1 w (lb m x)).2 (words1 w (lb m x)).1 0 q = lb m x q) :
    BrInv W (restWires (w "dim")
        (Ket.wires gDefs (fuel F w) cc0 (HoareLoop1Contract.family output)) ++ B) T amp
      (fun m x ↦ lab w (arrAt aenv "Tanf") (fun r ↦ (bitWord (lb m x) (w "dim")).testBit r)
        (words1 w (lb m x)).2 (words1 w (lb m x)).1 (w "W1"))
      (c_eval (HoareLoop1Lowering.command w aenv) rho) := by
  have hva (α : Nat → ℂ) := ampCtx_values cc0 w hv α
  have G := geo_of w (loop_layout_of_requires _ (ampCtx cc0 w 0) w (hva 0) (hr 0))
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := G.cb_dim; have := G.w1_pow
  have hRreg (x : Nat)
      (hx : x ∈ restWires (w "dim")
        (Ket.wires gDefs (fuel F w) cc0 (HoareLoop1Contract.family output))) : Reg1 w x :=
    Or.inr (Or.inr (Or.inr (Or.inr (rest_is_record (fuel F w) cc0 w hv G x hx))))
  have I1 := stage_local W B _ hW hB (fun x hx ↦ restWires_lt _ _ x hx) hWB
    (fun x hx q hq he ↦ hWreg q hq (he ▸ hRreg x hx)) (Reg1 w) hBreg hWreg
    ((Finset.range (2 ^ w "m")) ×ˢ (Finset.range (2 ^ w "D"))) (words1 w)
    (words1_reg w (by omega) (by omega))
    (fun z x ↦ lab w (arrAt aenv "Tanf") (fun r ↦ z.testBit r) x.2 x.1 0)
    (fun z x ↦ lab w (arrAt aenv "Tanf") (fun r ↦ z.testBit r) x.2 x.1 (w "W1"))
    (fun z x q hq ↦ lab_spect1 w _ z _ _ _ q hq)
    (fun z z' x q hq ↦ lab_reg1 w _ z z' _ _ _ q hq)
    (fun z x q hq ↦ lab_spect1 w _ z _ _ _ q hq)
    (fun z z' x q hq ↦ lab_reg1 w _ z z' _ _ _ q hq)
    (fun _ ↦ 1) (HoareLoop1Lowering.command w aenv)
    (fun z hz x hx z' hz' x' hx' ↦ by
      rw [star_one, mul_one, one_smul]
      have hx1 := Finset.mem_product.mp hx
      have hx2 := Finset.mem_product.mp hx'
      exact HoareLoop1Coherent.l1_pair F cc0 w aenv hv ht hr TB hT (z, x.1, x.2) (z', x'.1, x'.2)
        ((mem_indices w _).mpr ⟨hz, Finset.mem_range.mp hx1.1, Finset.mem_range.mp hx1.2⟩)
        ((mem_indices w _).mpr ⟨hz', Finset.mem_range.mp hx2.1, Finset.mem_range.mp hx2.2⟩))
    T amp lb rho I hlab
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _)
    (fun _ _ _ _ _ _ ↦ rfl)

#verify_clean l1_stage

end FormalRV.Audit.Gidney2025.OnePrimeFramed
