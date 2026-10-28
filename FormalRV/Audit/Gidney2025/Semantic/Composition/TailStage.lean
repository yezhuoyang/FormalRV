import FormalRV.Audit.Gidney2025.Semantic.Composition.TailPair

/-!
# The tail as a stage of the branch invariant

This module proves `t_stage`: the tail is a stage of the branch invariant. Its member labels are
spectator-local on the tail's region `RegT` (the exponent, dlog, address and product bands, and its
records; `tl_spect`, `tl_reg`), so its framed pair rows move every admitted label of the caller.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TailFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareTailRow (Layout tailWidth calleeValues mzBase)
open HoareLoop1LookupContract (recordStride)
open HoareLoop3Coherent (BrInv)

/-- the tail's region -/
def RegT (v : String → Nat) (q : Nat) : Prop :=
  (v "expBase" ≤ q ∧ q < v "expBase" + v "m") ∨
    (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D") ∨
    (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1") ∨
    (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1") ∨
    (v "cb" ≤ q ∧ q < v "cb" + tailWidth v)

/-- the tail's region word: the exponent word -/
noncomputable def wordsT (v : String → Nat) (g : Nat → Bool) : Nat :=
  bitWord (fun k ↦ g (v "expBase" + k)) (v "m")

theorem cv_ne (v : String → Nat) (s : String) (h : s ∉ ["tOff", "i"]) : calleeValues v s = v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [calleeValues, h.1, h.2]

theorem tw_ge (v : String → Nat) : v "W1" * recordStride v ≤ tailWidth v := by
  unfold tailWidth; omega

theorem tl_spect (TT : Tables) (v : String → Nat) (tanf : Nat → Nat) (n z y q : Nat) (hq : ¬ RegT v q) :
    tl TT v tanf n (z, y) q = z.testBit q := by
  have := tw_ge v
  unfold RegT at hq
  unfold tl HoareLoop1Coherent.lab spT mzBase
  simp (disch := decide) only [cv_ne, rs_cv]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem tl_reg (TT : Tables) (v : String → Nat) (tanf : Nat → Nat) (n z z' y q : Nat) (hq : RegT v q) :
    tl TT v tanf n (z, y) q = tl TT v tanf n (z', y) q := by
  have := tw_ge v
  unfold RegT at hq
  unfold tl HoareLoop1Coherent.lab spT mzBase
  simp (disch := decide) only [cv_ne, rs_cv]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem wordsT_reg (v : String → Nat) (h : Layout v) (g g' : Nat → Bool)
    (hg : ∀ q, q < v "dim" → RegT v q → g q = g' q) : wordsT v g = wordsT v g' := by
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp
  have : v "ppBase" ≤ v "dim" := le_trans (Nat.le_add_right _ _) h.pp_dim
  unfold wordsT
  rw [FormalRV.QParamSpec.BasisReadoutEvent.bitWord_congr _ _ _ (fun k hk ↦
    hg _ (by omega) (Or.inl ⟨by omega, by omega⟩))]

/-- the tail as a stage of the branch invariant, from its framed pair rows -/
theorem t_stage (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT : TT.At c)
    (hr : SProp'.holds gDefs (rowFuel F v) c trow.requires)
    (W B : List Nat) (hW : ∀ x ∈ W, x < v "dim") (hB : ∀ x ∈ B, x < v "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBreg : ∀ x ∈ B, ¬ RegT v x)
    (hWreg : ∀ x ∈ W, ¬ RegT v x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (v "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, wordsT v (lb m x) ∈ Finset.range (2 ^ v "m") ∧
      ∀ q, q < v "dim" →
        tl TT v (arrAt aenv "Tanf") 0 (bitWord (lb m x) (v "dim"), wordsT v (lb m x)) q =
          lb m x q) :
    BrInv W (tR v ++ B) T amp
      (fun m x ↦ tl TT v (arrAt aenv "Tanf") (v "W1") (bitWord (lb m x) (v "dim"),
        wordsT v (lb m x)))
      (c_eval (HoareTailRow.command v aenv tb) rho) := by
  have h := layout_of_row F c v hv hr
  have := h.records_fit; have := h.rec_dim
  have hR : ∀ x ∈ tR v, x < v "dim" := fun x hx ↦ by
    unfold tR at hx; exact List.mem_range.mp (List.mem_filter.mp hx).1
  have hRreg : ∀ x ∈ tR v, RegT v x := fun x hx ↦ by
    unfold tR at hx
    exact Or.inr (Or.inr (Or.inr (Or.inr (of_decide_eq_true (List.mem_filter.mp hx).2))))
  have I1 := OnePrimeFramed.stage_local W B (tR v) hW hB hR hWB
    (fun x hx q hq he ↦ hWreg q hq (he ▸ hRreg x hx)) (RegT v) hBreg hWreg
    (Finset.range (2 ^ v "m")) (wordsT v) (wordsT_reg v h)
    (fun z y ↦ tl TT v (arrAt aenv "Tanf") 0 (z, y))
    (fun z y ↦ tl TT v (arrAt aenv "Tanf") (v "W1") (z, y))
    (fun z y q hq ↦ tl_spect TT v _ _ z y q hq)
    (fun z z' y q hq ↦ tl_reg TT v _ _ z z' y q hq)
    (fun z y q hq ↦ tl_spect TT v _ _ z y q hq)
    (fun z z' y q hq ↦ tl_reg TT v _ _ z z' y q hq)
    (fun _ ↦ 1) (HoareTailRow.command v aenv tb)
    (fun z hz y hy z' hz' y' hy' ↦ by
      rw [star_one, mul_one, one_smul]
      exact t_pair F c v TT aenv tb hv ht hT hr (z, y) (z', y')
        ((mem_TS v _).mpr ⟨hz, Finset.mem_range.mp hy⟩)
        ((mem_TS v _).mpr ⟨hz', Finset.mem_range.mp hy'⟩))
    T amp lb rho I hlab
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _)
    (fun _ _ _ _ _ _ ↦ rfl)

end FormalRV.Audit.Gidney2025.TailFramed
