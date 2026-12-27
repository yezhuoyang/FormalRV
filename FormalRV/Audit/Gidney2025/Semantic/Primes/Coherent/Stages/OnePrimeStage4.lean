import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStages
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeLoop4Pair
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab5

/-!
# The fourth loop as a branch-invariant stage

This module makes the fourth loop a stage of the branch invariant: its member labels are spectator-local off
its accumulator rails, residue rail, address and product bands and record band (`Spect4`; `lab0_spect4`), so
its parsed row's member pairs move every admitted label (`l4_stage`).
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
open FormalRV.QParamSpec.BasisForget (restWires_lt mem_restWires)
open ResourceProof (gDefs gL4Req)
open HoareLoop3Coherent (BrInv)
open HoareLoop4StepCells (rowIdx mem_rowIdx pLab zr)
open HoareLoop4StepCoherent (lab0 onRail railIdx)
open HoareLoop4Admission (stepSize)
open HoareLoop4LoopLabels (accumulator)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareDlogTables (Tables)

/-- the fourth loop's spectator wires -/
def Spect4 (w : String → Nat) (q : Nat) : Prop :=
  ¬ onRail (w "accBase") 0 (w "f" + 1) q ∧ ¬ onRail (w "accBase") 1 (w "f" + 1) q ∧
    ¬ onRail (w "accBase") 2 (w "f" + 2) q ∧ ¬ onRail (w "resBase") 1 (w "W4" * w "w4") q ∧
    ¬ (w "addrBase" ≤ q ∧ q < w "addrBase" + w "w4") ∧
    ¬ (w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ w "w4") ∧
    ¬ (w "cb" ≤ q ∧ q < w "cb" + stepSize w) ∧
    ¬ (w "cb" ≤ q ∧ q < w "cb" + w "W4" * stepSize w)

/-- the fourth loop's region words: the rail-1 residue and accumulator words -/
noncomputable def words4 (w : String → Nat) (f : Nat → Bool) : Nat × Nat := (canon4 w f).2

theorem accumulator_z (TB : Tables) (w : String → Nat) (z z' r a : Nat) :
    ∀ j, accumulator TB w (z, r, a) j = accumulator TB w (z', r, a) j
  | 0 => rfl
  | j + 1 => by
    show (accumulator TB w (z, r, a) j + _) % _ = (accumulator TB w (z', r, a) j + _) % _
    rw [accumulator_z TB w z z' r a j]

theorem lab0_spect4 (w : String → Nat) (z a r q : Nat) (hq : Spect4 w q) :
    lab0 w (zr w z) a r q = z.testBit q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
  unfold lab0 zr
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8]

theorem lab0_reg4 (w : String → Nat) (z z' a r q : Nat) (hq : ¬ Spect4 w q) :
    lab0 w (zr w z) a r q = lab0 w (zr w z') a r q := by
  unfold lab0 zr
  repeat (refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_))
  exfalso; apply hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

/-- the fourth loop as a stage of the branch invariant, from its parsed row -/
theorem l4_stage (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (w s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (TB : Tables) (hT : TB.At cc)
    (hr : ∀ α, SProp'.holds gDefs (HoareLoop4StepCells.fuel F w) (ampC cc α) gL4Req.requires)
    (hi : w "i" < w "P")
    (hres : w "ell" + 1 ≤ w "W4" * w "w4")
    (hrd : w "resBase" + 1 + 3 * (w "ell" + 1) ≤ w "dim")
    (had : w "accBase" + 1 + 3 * (w "f" + 1) ≤ w "dim")
    (hcbd : w "cb" + w "W4" * stepSize w ≤ w "dim")
    (W B : List Nat) (hW : ∀ x ∈ W, x < w "dim") (hB : ∀ x ∈ B, x < w "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBs : ∀ x ∈ B, Spect4 w x) (hWs : ∀ x ∈ W, Spect4 w x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (w "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T,
      words4 w (lb m x) ∈ (Finset.range (2 ^ (w "ell" + 1))) ×ˢ (Finset.range (w "trunc")) ∧
      ∀ q, q < w "dim" → lab0 w (zr w (bitWord (lb m x) (w "dim"))) (words4 w (lb m x)).2
        (words4 w (lb m x)).1 q = lb m x q) :
    BrInv W (recs (w "cb") (w "W4" * stepSize w) ++ B) T amp
      (fun m x ↦ lab0 w (zr w (bitWord (lb m x) (w "dim")))
        (accumulator TB w (bitWord (lb m x) (w "dim"), words4 w (lb m x)) (w "W4"))
        (words4 w (lb m x)).1)
      (c_eval (HoareLoop4LoopLowering.command w aenv tb) rho) := by
  have hRs (x : Nat) (hx : x ∈ recs (w "cb") (w "W4" * stepSize w)) : ¬ Spect4 w x := by
    rw [mem_recs] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact fun hs ↦ hs.2.2.2.2.2.2.2 ⟨by omega, by omega⟩
  have hRd (x : Nat) (hx : x ∈ recs (w "cb") (w "W4" * stepSize w)) : x < w "dim" := by
    rw [mem_recs] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    omega
  have I1 := stage_local W B (recs (w "cb") (w "W4" * stepSize w)) hW hB hRd hWB
    (fun x hx q hq he ↦ hRs x hx (he ▸ hWs q hq)) (fun q ↦ ¬ Spect4 w q)
    (fun x hx hn ↦ hn (hBs x hx)) (fun x hx hn ↦ hn (hWs x hx))
    ((Finset.range (2 ^ (w "ell" + 1))) ×ˢ (Finset.range (w "trunc"))) (words4 w)
    (fun f f' h ↦ by
      unfold words4 canon4
      simp only
      rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
          h _ (by omega) (fun hs ↦ hs.2.2.2.1 (by unfold onRail; omega))),
        FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
          h _ (by omega) (fun hs ↦ hs.2.1 (by unfold onRail; omega)))])
    (fun z x ↦ lab0 w (zr w z) x.2 x.1)
    (fun z x ↦ lab0 w (zr w z) (accumulator TB w (z, x) (w "W4")) x.1)
    (fun z x q hq ↦ lab0_spect4 w z _ _ q (not_not.mp hq))
    (fun z z' x q hq ↦ lab0_reg4 w z z' _ _ q hq)
    (fun z x q hq ↦ lab0_spect4 w z _ _ q (not_not.mp hq))
    (fun z z' x q hq ↦ by
      show lab0 w (zr w z) (accumulator TB w (z, x) (w "W4")) x.1 q =
        lab0 w (zr w z') (accumulator TB w (z', x) (w "W4")) x.1 q
      rw [accumulator_z TB w z z' x.1 x.2 (w "W4")]
      exact lab0_reg4 w z z' _ _ q hq)
    (fun _ ↦ 1) (HoareLoop4LoopLowering.command w aenv tb)
    (fun z hz x hx z' hz' x' hx' ↦ by
      rw [star_one, mul_one, one_smul]
      exact l4_pair F cc w aenv tb hv ht hb TB hT hr hi (z, x) (z', x')
        ((mem_rowIdx w _).mpr ⟨hz, (Finset.mem_product.mp hx).1 |> Finset.mem_range.mp,
          (Finset.mem_product.mp hx).2 |> Finset.mem_range.mp⟩)
        ((mem_rowIdx w _).mpr ⟨hz', (Finset.mem_product.mp hx').1 |> Finset.mem_range.mp,
          (Finset.mem_product.mp hx').2 |> Finset.mem_range.mp⟩))
    T amp lb rho I hlab
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _)
    (fun _ _ _ _ _ _ ↦ rfl)

#verify_clean l4_stage

end FormalRV.Audit.Gidney2025.OnePrimeFramed
