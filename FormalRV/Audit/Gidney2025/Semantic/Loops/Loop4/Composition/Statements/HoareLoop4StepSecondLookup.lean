import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepFirstMarginal

/-!
# Fourth-loop step: second lookup output and readout admission

This module shows that the fourth-loop step's second lookup output of an admitted label meets the comparator
cells and the second readout's admission (`lookup2_output_meets`, with `out2` the output label), and that
admission of the actual mixed state follows from its marginal (`supported_readout`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gCmpReq)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareUnloop3StepCells (fit_of_zeroBand branch_outerOf)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets Supported)
open scoped BigOperators ComplexOrder

/-- The second lookup's output label. -/
noncomputable def out2 (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat → Bool :=
  HoareLookupConsume.familyLabel false (HoareLoop4ComparisonLookup.values v) (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical (HoareLoop4ComparisonLookup.values v) f)

/-- The actual second lookup keeps an admitted label off its product band and target rail. -/
theorem out2_off (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (f : Nat → Bool)
    (hf : Meets (postCells v) f) (q : Nat) (hq : q < v "dim")
    (hlo : v "ppBase" + 2 ^ (v "w4") ≤ q ∨ q < v "ppBase")
    (hpos : ∀ j < v "f" + 1, q ≠ v "accBase" + 3 * j) : out2 v aenv f q = f q := by
  let lv := HoareLoop4ComparisonLookup.values v
  let cb2 := tailBase v
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hbd := h.band_dim
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hfit2 : cb2 + lk v ≤ v "dim" := by
    dsimp only [cb2]
    omega
  have hcb2 : v "ppBase" + 2 ^ (v "w4") ≤ cb2 := by dsimp only [cb2]; omega
  have hl := HoareLoop4ComparisonLookup.lookup_layout v h.guard
  have mem (L : List (Nat × Bool)) (hsub : ∀ p ∈ L, p ∈ postCells v) (p : Nat × Bool)
      (hp' : p ∈ L) : f p.1 = p.2 := hf p (hsub p hp')
  have hpp : ∀ j < 2 ^ lv "a", f (lv "ppBase" + j) = false := fun j hj ↦
    mem (ppZ v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
      ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩)
  have hrec : ∀ j < HoareLookupWriters.records lv, f (lv "cb" + j) = false := fun j hj ↦
    mem (recL2 v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
      ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩)
  exact HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec q hq
    (by change q < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ q; omega) hpos

/-- The actual second lookup's output of an admitted post-statement-14 label meets the strict
comparison cells, the second readout's admission, and keeps the product band and release
records clean. -/
theorem lookup2_output_meets (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (f : Nat → Bool) (hf : Meets (postCells v) f) :
    let out := HoareLookupConsume.familyLabel false (HoareLoop4ComparisonLookup.values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (HoareLoop4ComparisonLookup.values v) f)
    Meets (carryZ v ++ flagC v ++ recCmp v) out ∧ ReadoutAdm v (table2 v aenv) out ∧
      Meets (ppZ v ++ recRelL v ++ recRelH v) out := by
  intro out
  let lv := HoareLoop4ComparisonLookup.values v
  let cb2 := tailBase v
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hbd := h.band_dim
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hfit2 : cb2 + lk v ≤ v "dim" := by
    dsimp only [cb2]
    omega
  have hcb2 : v "ppBase" + 2 ^ (v "w4") ≤ cb2 := by dsimp only [cb2]; omega
  have hl := HoareLoop4ComparisonLookup.lookup_layout v h.guard
  have mem (L : List (Nat × Bool)) (hsub : ∀ p ∈ L, p ∈ postCells v) (p : Nat × Bool)
      (hp' : p ∈ L) : f p.1 = p.2 := hf p (hsub p hp')
  have keep (q : Nat) (hq : q < v "dim") (hlo : v "ppBase" + 2 ^ (v "w4") ≤ q ∨
      q < v "ppBase") (hpos : ∀ j < v "f" + 1, q ≠ v "accBase" + 3 * j) : out q = f q :=
    out2_off v h aenv f hf q hq hlo hpos
  have haddr : bitWord (fun t ↦ out (v "addrBase" + t)) (v "w4") =
      bitWord (fun t ↦ f (v "addrBase" + t)) (v "w4") :=
    bitWord_congr _ _ _ (fun t ht ↦ keep _ (by have := h.pp_dim; omega) (Or.inr (by omega))
      (fun j hj ↦ by omega))
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro p hp'
    have hin : p ∈ postCells v := by
      simp only [postCells, List.mem_append] at hp' ⊢
      tauto
    have hq : p.1 < v "dim" :=
      fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recCmp_fit v h) p hp'
    have hpos : (v "ppBase" + 2 ^ (v "w4") ≤ p.1 ∨ p.1 < v "ppBase") ∧
        ∀ j < v "f" + 1, p.1 ≠ v "accBase" + 3 * j := by
      simp only [carryZ, flagC, flag, ModAddBackRow.flagW, recCmp, List.mem_append,
        FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
        mem_zeroBandCells, List.mem_singleton] at hp'
      rcases hp' with (⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩ <;> dsimp only <;>
        exact ⟨by omega, fun j hj ↦ by omega⟩
    rw [keep p.1 hq hpos.1 hpos.2]
    exact hf _ hin
  · intro k hk
    have hq : mx2Base v + k < v "dim" :=
      recMx2_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    change out (mx2Base v + k) = false
    rw [keep _ hq (Or.inl (by omega)) (fun j hj ↦ by omega)]
    exact mem (recMx2 v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
      ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
  · intro k hk
    rw [haddr]
    have e : out (v "accBase" + 3 * k) =
        (xorNN (v "f" + 1) (HoareLookupConsume.canonical lv f).2.2
          (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
            (v "tOff" + 2 ^ (v "w4")) (HoareLookupConsume.canonical lv f).2.1
            (2 ^ (v "w4")))).testBit k :=
      HoareLookupWriters.label_position lv hl _ _ _ k hk
    rw [e, testBit_xorNN _ _ _ k hk]
    have hz : (HoareLookupConsume.canonical lv f).2.2.testBit k = false := by
      change (bitWord (fun j ↦ f (v "accBase" + 3 * j)) (v "f" + 1)).testBit k = false
      rw [testBit_bitWord _ _ _ hk]
      have := mem (rail0 v 0) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto)
        _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩)
      simpa [Nat.zero_testBit] using! this
    rw [hz, Bool.false_xor]
    rfl
  · intro p hp'
    simp only [List.mem_append] at hp'
    rcases hp' with (hpz | hrl) | hrh
    · obtain ⟨j, hj, rfl⟩ := (mem_zeroBandCells _ _ _).mp hpz
      exact HoareLookupWriters.label_pp lv _ _ _ j hj
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrl
      have hq := recRelL_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
      dsimp only at hq ⊢
      rw [keep _ hq (Or.inl (by omega)) (fun j hj ↦ by omega)]
      exact mem (recRelL v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hrh
      have hq := recRelH_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
      dsimp only at hq ⊢
      rw [keep _ hq (Or.inl (by omega)) (fun j hj ↦ by omega)]
      exact mem (recRelH v) (fun p hp' ↦ by simp only [postCells, List.mem_append]; tauto) _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)

#verify_clean out2_off
#verify_clean lookup2_output_meets



/-- Address-dependent admission to the second readout follows from a positive state's pair-sum
marginal, reusing the address-branch correlation argument. -/
theorem supported_readout (v : String → Nat) (h : Layout v) (tbl : Nat → Nat) (K : List Nat)
    (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < rec2 v) (sigma : DensityMat (v "dim"))
    (hpos : sigma.PosSemidef) {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x)))
    (hmeet : ∀ x ∈ T, w x ≠ 0 → ReadoutAdm v tbl (Fl x) ∧ ReadoutAdm v tbl (Gl x)) :
    Supported (ReadoutAdm v tbl) sigma := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hr2 : v "cb" ≤ rec2 v := rec2_ge v h
  have hfit : rec2 v + (v "f" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  have hab : v "addrBase" + v "w4" ≤ v "dim" := by omega
  let L := fun m : Fin (2 ^ (v "w4")) ↦
    zeroBandCells (rec2 v) (v "f" + 1) ++ rail0 v (tbl m.val)
  have hL (m : Fin (2 ^ (v "w4"))) : ∀ p ∈ L m, p.1 < v "dim" :=
    fit_app (fit_of_zeroBand v _ _ hfit) (rail0_fit v h _)
  intro i j hij
  have hc := ReadoutGraphSupport.correlation_of_marginal (v "dim") (v "addrBase")
    (v "w4") hab K (fun q hq ↦ by have := hK q hq; omega)
    (by
      intro q hq w' hw'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw'
      have := List.mem_range.mp hk
      have := hK q hq
      omega) sigma _ hpos he L hL
    (by
      intro m p hp' q hq
      have := hK q hq
      simp only [L, List.mem_append, rail0, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp'
      rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> dsimp only <;> omega)
    (by
      intro m
      rw [RecordPartition.branch_sum]
      apply satCells_sum
      intro x hx
      rw [RecordPartition.branch_smul]
      by_cases hz : w x = 0
      · simp only [hz, zero_smul, satCells, Matrix.mul_zero, Matrix.zero_mul]
      obtain ⟨hF, hG⟩ := hmeet x hx hz
      rw [branch_outerOf hab m (Fl x) (Gl x)]
      apply satCells_smul
      by_cases hmF : ewWord (v "addrBase") (v "w4") (Fl x) = m.val
      · by_cases hmG : ewWord (v "addrBase") (v "w4") (Gl x) = m.val
        · rw [ite_eq_left ⟨hmF, hmG⟩, one_smul]
          have cellsOf (u : Nat → Bool) (hu : ReadoutAdm v tbl u)
              (hm : ewWord (v "addrBase") (v "w4") u = m.val) : ∀ p ∈ L m, u p.1 = p.2 := by
            intro p hp'
            simp only [L, List.mem_append, rail0, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp'
            rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
            · exact hu.1 k hk
            · have := hu.2 k hk
              change _ = (tbl (ewWord (v "addrBase") (v "w4") u)).testBit k at this
              rw [hm] at this
              exact this
          exact satCells_outerOf (L m) (hL m) _ _ (cellsOf _ hF hmF) (cellsOf _ hG hmG)
        · rw [ite_eq_right (fun hc ↦ hmG hc.2), zero_smul]
          simp only [satCells, Matrix.mul_zero, Matrix.zero_mul]
      · rw [ite_eq_right (fun hc ↦ hmF hc.1), zero_smul]
        simp only [satCells, Matrix.mul_zero, Matrix.zero_mul])
    i j hij
  have conv (z : Fin (2 ^ v "dim"))
      (hz : ∀ p ∈ L ⟨ewWord (v "addrBase") (v "w4") (labelOf (v "dim") z), bitWord_lt _ _⟩,
        labelOf (v "dim") z p.1 = p.2) : ReadoutAdm v tbl (labelOf (v "dim") z) := by
    refine ⟨fun k hk ↦ hz _ (List.mem_append_left _ ((mem_zeroBandCells _ _ _).mpr
      ⟨k, hk, rfl⟩)), fun k hk ↦ ?_⟩
    exact hz _ (List.mem_append_right _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))
  exact ⟨conv i hc.1, conv j hc.2⟩

#verify_clean supported_readout

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
