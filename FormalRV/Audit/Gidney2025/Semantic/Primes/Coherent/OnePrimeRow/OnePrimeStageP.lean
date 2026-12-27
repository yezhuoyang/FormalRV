import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimePair
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStages

/-!
# One prime as a branch-invariant stage

This module makes one prime a stage of the branch invariant (`op_stage`): its member labels are
spectator-local on the prime's region `RegP` (the exponent, dlog, accumulator and workspace bands, and this
and every later prime's records; `oneLab_spect`, `oneLab_reg`), so its framed pair rows move every admitted
label of the caller.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLoop3Coherent (BrInv)

/-- one prime's region -/
def RegP (v : String → Nat) (q : Nat) : Prop :=
  (v "expBase" ≤ q ∧ q < v "expBase" + v "m") ∨
    (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2)) ∨
    (v "accBase" ≤ q ∧ q < v "accBase" + 3 * (v "f" + 2)) ∨
    (v "resBase" ≤ q ∧ q < v "helpBase") ∨
    (v "helpBase" ≤ q ∧ q < v "top") ∨
    (v "cb" ≤ q ∧ q < v "cb" + (v "P" - v "i") * pW v) ∨
    (rb v ≤ q ∧ q < v "recTop")

/-- one prime's region words: the exponent word and the rail-1 accumulator word -/
noncomputable def wordsP (v : String → Nat) (g : Nat → Bool) : Nat × Nat :=
  (bitWord (fun k ↦ g (v "expBase" + k)) (v "m"),
    bitWord (fun k ↦ g (v "accBase" + 1 + 3 * k)) (v "f" + 1))

/-- one prime's region members -/
def SxP (v : String → Nat) : Finset (Nat × Nat) :=
  Finset.range (2 ^ v "m") ×ˢ Finset.range (v "trunc")

theorem oneLab_spect (v : String → Nat) (z y d e : Nat) (q : Nat) (hq : ¬ RegP v q) :
    oneLab v [] z y d e 0 0 q = z.testBit q := by
  unfold RegP at hq
  unfold oneLab
  rw [ite_eq_right (List.not_mem_nil), ite_eq_right (fun h ↦ hq (Or.inl h)),
    ite_eq_right (fun h ↦ hq (Or.inr (Or.inl h))), ite_eq_right (fun h ↦ hq (Or.inr (Or.inr (Or.inl h)))),
    ite_eq_right (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    ite_eq_right (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    ite_eq_right (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
    ite_eq_right (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))]

theorem oneLab_reg (v : String → Nat) (z z' y d e : Nat) (q : Nat) (hq : RegP v q) :
    oneLab v [] z y d e 0 0 q = oneLab v [] z' y d e 0 0 q := by
  unfold oneLab
  split_ifs <;> first | rfl |
    (unfold RegP at hq; rcases hq with h | h | h | h | h | h | h <;> contradiction)

theorem wordsP_reg (v : String → Nat) (N : OPNum v) (g g' : Nat → Bool)
    (h : ∀ q, q < v "dim" → RegP v q → g q = g' q) : wordsP v g = wordsP v g' := by
  have G := N.geo
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_addr; have := G.addr_top; have := G.top_dim
  unfold wordsP
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
      h _ (by omega) (Or.inl ⟨by omega, by omega⟩)),
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
      h _ (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]

/-- one prime as a stage of the branch invariant, from its framed pair rows -/
theorem op_stage (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c oprow.requires)
    (W B : List Nat) (hW : ∀ x ∈ W, x < v "dim") (hB : ∀ x ∈ B, x < v "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBreg : ∀ x ∈ B, ¬ RegP v x)
    (hWreg : ∀ x ∈ W, ¬ RegP v x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (v "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, wordsP v (lb m x) ∈ SxP v ∧
      ∀ q, q < v "dim" →
        L0 TB v (dAf TB v) (bitWord (lb m x) (v "dim"), wordsP v (lb m x)) q = lb m x q) :
    BrInv W (oR v ++ B) T amp
      (fun m x ↦ outLabel TB v (bitWord (lb m x) (v "dim"), wordsP v (lb m x)))
      (c_eval (bodyR TB v aenv tb) rho) := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  have G := N.geo
  have := G.rb_top; have := G.recTop_dim
  have hband := one_prime_band v G
  have hR : ∀ x ∈ oR v, x < v "dim" := fun x hx ↦ by
    unfold oR at hx; exact List.mem_range.mp (List.mem_filter.mp hx).1
  have hRreg : ∀ x ∈ oR v, RegP v x := fun x hx ↦ by
    unfold oR at hx
    have h := of_decide_eq_true (List.mem_filter.mp hx).2
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩)))))
  have I1 := stage_local W B (oR v) hW hB hR hWB
    (fun x hx q hq he ↦ hWreg q hq (he ▸ hRreg x hx)) (RegP v) hBreg hWreg (SxP v) (wordsP v)
    (wordsP_reg v N)
    (fun z x ↦ L0 TB v (dAf TB v) (z, x)) (fun z x ↦ outLabel TB v (z, x))
    (fun z x q hq ↦ by beta_reduce; rw [L0_eq TB v N hp]; exact oneLab_spect v _ _ _ _ q hq)
    (fun z z' x q hq ↦ by
      beta_reduce; rw [L0_eq TB v N hp, L0_eq TB v N hp]; exact oneLab_reg v _ _ _ _ _ q hq)
    (fun z x q hq ↦ oneLab_spect v _ _ _ _ q hq)
    (fun z z' x q hq ↦ oneLab_reg v _ _ _ _ _ q hq)
    (fun _ ↦ 1) (bodyR TB v aenv tb)
    (fun z hz x hx z' hz' x' hx' ↦ by
      rw [star_one, mul_one, one_smul]
      have hx1 := Finset.mem_product.mp hx
      have hx2 := Finset.mem_product.mp hx'
      exact op_pair F c TB v aenv tb hv ht hb hT hr (z, x) (z', x')
        ((mem_OS v _).mpr ⟨hz, Finset.mem_range.mp hx1.1, Finset.mem_range.mp hx1.2⟩)
        ((mem_OS v _).mpr ⟨hz', Finset.mem_range.mp hx2.1, Finset.mem_range.mp hx2.2⟩))
    T amp lb rho I hlab
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _)
    (fun _ _ _ _ _ _ ↦ rfl)

end FormalRV.Audit.Gidney2025.OnePrimeFramed
