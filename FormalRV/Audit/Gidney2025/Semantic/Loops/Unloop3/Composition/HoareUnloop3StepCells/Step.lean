import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3WriterAlgebra
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells.CalleeRows
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareUnlookPhaseupCoh

/-!
# `gUnloop3Step`: one step on a basis branch, the writers and the coherent suffix

The remaining pieces (splits, conjunction, word decoding, the framed blocks); one step, statement
by statement, on a basis branch, with the whole command regrouped into the blocks the rows speak
about; the row's parsed writers (`rowInput`, `rowOutput`); and the coherent suffix: both product
calls, both phaseup grids and both releases composed through their source assertions, with the
release inputs following from the product postconditions (`products_vents_family`,
`releases_products_family`, `products_vents_releases_family`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs gGadgets gU3SReq)
open HoareUnloop3StepLowering
open HoareLoop3CopyContract (copyC)
open HoareTailRow (triple_lists satCells_append_iff triple_of_blockAt)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareLoop1CopyCells (wordCells)
open Matrix
open scoped ComplexOrder BigOperators

open HoareAddNoCarryLabels (addAct final_read final_rest)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphChannel (graphKet signedKet)

/-! ## §4 The remaining pieces: splits, conjunction, word decoding, the framed blocks -/

theorem pp_split (v : String → Nat) (h : Layout v) (p : Nat × Bool) :
    p ∈ ppZ v ↔ p ∈ ppLoZ v ∨ p ∈ ppHiZ v ∨ p ∈ ppRestZ v := by
  have hg := geo v h
  simp only [ppZ, ppLoZ, ppHiZ, ppRestZ, mem_zeroBandCells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < 2 ^ v "w3"
    · exact Or.inl ⟨k, h1, rfl⟩
    by_cases h2 : k < 2 ^ v "w3" + 2 ^ v "w3"
    · exact Or.inr (Or.inl ⟨k - 2 ^ v "w3", by omega,
        by simp only [Prod.mk.injEq, and_true]; omega⟩)
    · exact Or.inr (Or.inr ⟨k - 2 ^ v "w3" - 2 ^ v "w3", by omega,
        by simp only [Prod.mk.injEq, and_true]; omega⟩)
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨2 ^ v "w3" + k, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact ⟨2 ^ v "w3" + 2 ^ v "w3" + k, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩

theorem addr_split (v : String → Nat) (lo hi : Nat) (hlo : lo < 2 ^ v "w3") :
    addrC v (lo + 2 ^ v "w3" * hi) = addrLo v lo ++ addrHi v hi :=
  HoareLoop3Address.word_packed (v "addrBase") (v "w3") lo hi hlo

/-- two cells triples on the same command, conjoined -/
theorem triple_conj {dim : Nat} {C : BaseCom dim} {L1 M1 L2 M2 : List (Nat × Bool)}
    (hL1 : ∀ p ∈ L1, p.1 < dim) (hM1 : ∀ p ∈ M1, p.1 < dim) (hL2 : ∀ p ∈ L2, p.1 < dim)
    (hM2 : ∀ p ∈ M2, p.1 < dim)
    (h1 : Triple (satCells dim L1) C (satCells dim M1))
    (h2 : Triple (satCells dim L2) C (satCells dim M2)) :
    Triple (satCells dim (L1 ++ L2)) C (satCells dim (M1 ++ M2)) := by
  intro ρ hρ
  have hh := (satCells_append_iff L1 L2 hL1 hL2 ρ).mp hρ
  exact (satCells_append_iff M1 M2 hM1 hM2 _).mpr ⟨h1 ρ hh.1, h2 ρ hh.2⟩

/-- every basis state carries a word on every strided band -/
theorem exists_word (f : Nat → Bool) (base stride : Nat) :
    ∀ n, ∃ x, x < 2 ^ n ∧ ∀ i < n, x.testBit i = f (base + stride * i) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp, fun i hi ↦ by omega⟩
  | succ n ih =>
    obtain ⟨x, hx, hb⟩ := ih
    refine ⟨x + (if f (base + stride * n) then 2 ^ n else 0), ?_, ?_⟩
    · rw [pow_succ]; split_ifs <;> omega
    · intro i hi
      rcases Nat.lt_or_ge i n with hlt | hge
      · split_ifs
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]; exact hb i hlt
        · rw [Nat.add_zero]; exact hb i hlt
      · have hin : i = n := by omega
        subst hin
        split_ifs with hf
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hx, hf]
          rfl
        · simp only [Bool.not_eq_true] at hf
          rw [Nat.add_zero, Nat.testBit_eq_false_of_lt hx, hf]

/-- the add-back block with the untouched cells riding (`HoareModAddBackPlacement.frame`) -/
theorem addback_framed (v : String → Nat) (h : Layout v) (c : Ctx) (b : Nat)
    (hb : b < 2 ^ (v "ell" + 1)) (R : List (Nat × Bool)) (hR : ∀ p ∈ R, p.1 < v "dim")
    (hdata : ∀ p ∈ R, p.1 < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ p.1)
    (hrec : ∀ p ∈ R, ∀ i < v "ell", p.1 ≠ release v + 2 * v "ell" + 1 + i)
    (hslot : ∀ p ∈ R, p.1 ≠ fixup v) :
    Triple (satCells (v "dim") (flagC v ++ helper v 0 b ++ recAB v ++ recFix v ++ R))
      (Com.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
        (fix1Cmd v)))))
      (satCells (v "dim") (flagC v ++ helper v 0 (HoareModAddBackChain.result (v "ell")
        (v "modulus") b) ++ R)) := by
  have h1 := addback_cells v h c b hb
  rw [addback_eq] at h1 ⊢
  have h2 := HoareModAddBackPlacement.frame (v "dim") (v "helpBase") (v "ell") (v "modulus")
    (release v + 2 * v "ell" + 1) (v "ell") R (addback_layout v h) hR hdata hrec hslot
  have hAB : ∀ p ∈ zeroBandCells (release v + 2 * v "ell" + 1) (v "ell"), p.1 < v "dim" :=
    recAB_fit v h
  have hfit1 := fit_app (fit_app (fit_app (flagC_fit v h) (helper_fit v h 0 b)) (recAB_fit v h))
    (recFix_fit v h)
  have hfit2 := fit_app (flagC_fit v h)
    (helper_fit v h 0 (HoareModAddBackChain.result (v "ell") (v "modulus") b))
  refine Triple.conseq ?_ ?_ (triple_conj hfit1 hfit2 (fit_app hR hAB) hR h1 h2)
  · intro ρ hρ
    refine satCells_of_sub _ _ _ (fit_app hfit1 hR) ?_ ρ hρ
    intro p hp
    simp only [recAB, List.mem_append] at hp ⊢
    tauto
  · intro ρ hρ
    refine satCells_of_sub _ _ _ (fit_app hfit2 hR) ?_ ρ hρ
    intro p hp
    simp only [List.mem_append] at hp ⊢
    tauto


/-! ## §5 One step, statement by statement, on a basis branch -/

/-- the untouched pieces that ride from the copy to the uncopy -/
def restRecs (v : String → Nat) : List (Nat × Bool) :=
  recL1 v ++ recSub v ++ recMx1 v ++ recAB v ++ recFix v ++ recFix2 v ++ recL2 v ++ recCmp v ++
    recMx2 v ++ recRelL v ++ recRelH v

theorem restRecs_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ restRecs v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app
    (recL1_fit v h) (recSub_fit v h)) (recMx1_fit v h)) (recAB_fit v h)) (recFix_fit v h))
    (recFix2_fit v h)) (recL2_fit v h)) (recCmp_fit v h)) (recMx2_fit v h)) (recRelL_fit v h))
    (recRelH_fit v h)

theorem restRecs_mem (v : String → Nat) (h : Layout v) (p : Nat × Bool) :
    p ∈ restRecs v ↔ p ∈ band v := by
  rw [band_split v h p]
  simp only [restRecs, List.mem_append]
  tauto

theorem restRecs_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ restRecs v) : v "cb" ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  rw [restRecs_mem v h] at hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; omega

/-! the values of one branch -/

def loP (v : String → Nat) (a : Nat) : Nat := a % 2 ^ v "w3"
def hiP (v : String → Nat) (a : Nat) : Nat := a / 2 ^ v "w3"
def loX (v : String → Nat) (a y : Nat) : Nat := xorNN (v "w3") (loP v a) y
def hiX (v : String → Nat) (a x : Nat) : Nat := xorNN (v "w3") (hiP v a) x
def aX (v : String → Nat) (a x y : Nat) : Nat := loX v a y + 2 ^ v "w3" * hiX v a x
def t1 (v : String → Nat) (aenv : ArrEnv) (a x y : Nat) : Nat :=
  AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1) (v "tOff") (aX v a x y)
    (2 ^ (2 * v "w3"))
def r0X (v : String → Nat) (aenv : ArrEnv) (a x y r0 : Nat) : Nat :=
  xorNN (v "ell" + 1) r0 (t1 v aenv a x y)
def s1X (v : String → Nat) (aenv : ArrEnv) (a x y r0 r1 : Nat) : Nat :=
  (r0X v aenv a x y r0 + r1) % 2 ^ (v "ell" + 1)
def s2X (v : String → Nat) (aenv : ArrEnv) (a x y r0 r1 : Nat) : Nat :=
  HoareModAddBackChain.result (v "ell") (v "modulus") (s1X v aenv a x y r0 r1)

theorem loP_lt (v : String → Nat) (a : Nat) : loP v a < 2 ^ v "w3" :=
  Nat.mod_lt _ (Nat.two_pow_pos _)
theorem hiP_lt (v : String → Nat) (a : Nat) (ha : a < 2 ^ (2 * v "w3")) : hiP v a < 2 ^ v "w3" :=
  HoareLoop3Address.high_lt (v "w3") a ha
theorem loX_lt (v : String → Nat) (a y : Nat) : loX v a y < 2 ^ v "w3" := xorNN_lt _ _ _
theorem hiX_lt (v : String → Nat) (a x : Nat) : hiX v a x < 2 ^ v "w3" := xorNN_lt _ _ _
theorem aX_lt (v : String → Nat) (a x y : Nat) : aX v a x y < 2 ^ (2 * v "w3") :=
  HoareCascadeFamily.packed_lt (v "w3") _ _ (loX_lt v a y) (hiX_lt v a x)
theorem r0X_lt (v : String → Nat) (aenv : ArrEnv) (a x y r0 : Nat) :
    r0X v aenv a x y r0 < 2 ^ (v "ell" + 1) := xorNN_lt _ _ _
theorem s1X_lt (v : String → Nat) (aenv : ArrEnv) (a x y r0 r1 : Nat) :
    s1X v aenv a x y r0 r1 < 2 ^ (v "ell" + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem s2X_lt (v : String → Nat) (aenv : ArrEnv) (a x y r0 r1 : Nat) :
    s2X v aenv a x y r0 r1 < 2 ^ (v "ell" + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem addr_aX (v : String → Nat) (a x y : Nat) :
    addrC v (aX v a x y) = addrLo v (loX v a y) ++ addrHi v (hiX v a x) :=
  addr_split v _ _ (loX_lt v a y)
theorem addr_orig (v : String → Nat) (a : Nat) :
    addrC v a = addrLo v (loP v a) ++ addrHi v (hiP v a) := by
  rw [← addr_split v _ _ (loP_lt v a)]
  unfold loP hiP
  rw [Nat.mod_add_div]

/-! the twenty-three statements -/


/-- the records above the first lookup's -/
def recsAfterL1 (v : String → Nat) : List (Nat × Bool) :=
  recSub v ++ recMx1 v ++ recAB v ++ recFix v ++ recFix2 v ++ recL2 v ++ recCmp v ++ recMx2 v ++
    recRelL v ++ recRelH v
theorem recsAfterL1_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recsAfterL1 v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app
    (recSub_fit v h) (recMx1_fit v h)) (recAB_fit v h)) (recFix_fit v h)) (recFix2_fit v h))
    (recL2_fit v h)) (recCmp_fit v h)) (recMx2_fit v h)) (recRelL_fit v h)) (recRelH_fit v h)
theorem recsAfterL1_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsAfterL1 v) : v "cb" + lkRecords v ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsAfterL1, List.mem_append, recSub, recMx1, recAB, recFix, recFix2, recL2, recCmp,
    recMx2, recRelL, recRelH, mem_zeroBandCells, List.mem_singleton] at hp
  rcases hp with (((((((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl) | rfl) |
    ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
    (try dsimp only) <;> (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at
        *) <;>
    constructor <;> omega


/-- the records above the readout's -/
def recsAfterMx1 (v : String → Nat) : List (Nat × Bool) :=
  recAB v ++ recFix v ++ recFix2 v ++ recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v
theorem recsAfterMx1_fit (v : String → Nat) (h : Layout v) :
    ∀ p ∈ recsAfterMx1 v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (recAB_fit v h)
    (recFix_fit v h)) (recFix2_fit v h)) (recL2_fit v h)) (recCmp_fit v h)) (recMx2_fit v h))
    (recRelL_fit v h)) (recRelH_fit v h)
theorem recsAfterMx1_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsAfterMx1 v) :
    release v + 2 * v "ell" + 1 ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsAfterMx1, List.mem_append, recAB, recFix, recFix2, recL2, recCmp, recMx2,
    recRelL, recRelH, mem_zeroBandCells, List.mem_singleton] at hp
  rcases hp with (((((((⟨i, hi, rfl⟩ | rfl) | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
    (try dsimp only) <;> (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at
        *) <;>
    constructor <;> omega


/-- the records above the add-back's -/
def recsAfterAB (v : String → Nat) : List (Nat × Bool) :=
  recFix2 v ++ recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v
theorem recsAfterAB_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recsAfterAB v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (recFix2_fit v h) (recL2_fit v h)) (recCmp_fit v h))
    (recMx2_fit v h)) (recRelL_fit v h)) (recRelH_fit v h)
theorem recsAfterAB_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsAfterAB v) : fixup v + 1 ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsAfterAB, List.mem_append, recFix2, recL2, recCmp, recMx2, recRelL, recRelH,
    mem_zeroBandCells, List.mem_singleton] at hp
  rcases hp with ((((rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩ <;> (try dsimp only) <;>
    (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at *) <;>
    constructor <;> omega

theorem step10 (v : String → Nat) (h : Layout v) (c : Ctx) (aenv : ArrEnv) (x y a r0 r1 : Nat) :
    Triple (satCells (v "dim") (winD v x ++ winR v y ++ addrC v (aX v a x y) ++ ppZ v ++
        helper v 0 (s1X v aenv a x y r0 r1) ++ flagC v ++ recsAfterMx1 v))
      (Com.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
        (fix1Cmd v)))))
      (satCells (v "dim") (winD v x ++ winR v y ++ addrC v (aX v a x y) ++ ppZ v ++
        helper v 0 (s2X v aenv a x y r0 r1) ++ flagC v ++ recsAfterAB v)) := by
  have hg := geo v h
  have hw := windows v h
  have := h.help_addr; have := h.addr_pp
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hRfit := fit_app (fit_app (fit_app (fit_app (winD_fit v h x) (winR_fit v h y))
    (addrC_fit v h (aX v a x y))) (ppZ_fit v h)) (recsAfterAB_fit v h)
  have hframe := addback_framed v h c (s1X v aenv a x y r0 r1) (s1X_lt v aenv a x y r0 r1)
    (winD v x ++ winR v y ++ addrC v (aX v a x y) ++ ppZ v ++ recsAfterAB v) hRfit ?_ ?_ ?_
  · refine Triple.conseq ?_ ?_ hframe
    · intro ρ hρ
      refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
      · exact fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (winD_fit v h x)
          (winR_fit v h y)) (addrC_fit v h _)) (ppZ_fit v h)) (helper_fit v h 0 _))
          (flagC_fit v h)) (recsAfterMx1_fit v h)
      · intro p hp; simp only [List.mem_append, recsAfterMx1, recsAfterAB] at hp ⊢; tauto
    · intro ρ hρ
      refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
      · exact fit_app (fit_app (flagC_fit v h) (helper_fit v h 0 _)) hRfit
      · intro p hp; simp only [List.mem_append, s2X] at hp ⊢; tauto
  · intro p hp
    simp only [List.mem_append, winD, winR, addrC, ppZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp
    rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | hp <;>
      (try dsimp only)
    · left; omega
    · left; omega
    · right; omega
    · right; omega
    · right; have := recsAfterAB_positions v h p hp; unfold fixup release at *; omega
  · intro p hp i hi
    simp only [List.mem_append, winD, winR, addrC, ppZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | hp <;>
      (try dsimp only)
    · omega
    · omega
    · omega
    · omega
    · have := recsAfterAB_positions v h p hp; unfold fixup release at *; omega
  · intro p hp
    simp only [List.mem_append, winD, winR, addrC, ppZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | hp <;>
      (try dsimp only)
    · unfold fixup release; omega
    · unfold fixup release; omega
    · unfold fixup release; omega
    · unfold fixup release; omega
    · have := recsAfterAB_positions v h p hp; omega

/-- the records above the flag statements' -/
def recsAfterFix (v : String → Nat) : List (Nat × Bool) :=
  recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v
theorem recsAfterFix_fit (v : String → Nat) (h : Layout v) :
    ∀ p ∈ recsAfterFix v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (recL2_fit v h) (recCmp_fit v h)) (recMx2_fit v h))
    (recRelL_fit v h)) (recRelH_fit v h)
theorem recsAfterFix_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsAfterFix v) : fixup v + 2 ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsAfterFix, List.mem_append, recL2, recCmp, recMx2, recRelL, recRelH,
    mem_zeroBandCells] at hp
  rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, rfl⟩ <;> (try dsimp only) <;>
    (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at *) <;>
    constructor <;> omega

theorem step14 (v : String → Nat) (h : Layout v) (x y a s : Nat) :
    Triple (satCells (v "dim") (winD v x ++ winR v y ++ addrC v a ++ ppZ v ++ helper v 0 s ++
        flagC v ++ recsAfterAB v))
      (Com.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
      (satCells (v "dim") (winD v x ++ winR v y ++ addrC v a ++ ppZ v ++ helper v 0 s ++
        flagC v ++ recsAfterFix v)) := by
  have hg := geo v h
  have hw := windows v h
  have := h.help_addr; have := h.addr_pp
  have hL0 : ∀ p ∈ winD v x ++ winR v y ++ addrC v a ++ ppZ v ++ helper v 0 s ++ recsAfterFix v,
      p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (fit_app (winD_fit v h x) (winR_fit v h y))
      (addrC_fit v h a)) (ppZ_fit v h)) (helper_fit v h 0 s)) (recsAfterFix_fit v h)
  have hwires : ∀ p ∈ winD v x ++ winR v y ++ addrC v a ++ ppZ v ++ helper v 0 s ++ recsAfterFix v,
      p.1 ≠ flag v ∧ p.1 ≠ fixup v + 1 := by
    intro p hp
    simp only [List.mem_append, winD, winR, addrC, ppZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
      helper_split, rail0, rail1, carryZ] at hp
    rcases hp with ((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
      (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)) | hp <;> (try dsimp only)
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · unfold flag fixup release; constructor <;> omega
    · have := recsAfterFix_positions v h p hp; unfold flag fixup release at *; constructor <;> omega
  have core := flag_dance v h _ hL0 (fun p hp ↦ (hwires p hp).1) (fun p hp ↦ (hwires p hp).2)
  refine Triple.conseq ?_ ?_ core
  · intro ρ hρ
    refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
    · exact fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (winD_fit v h x)
        (winR_fit v h y)) (addrC_fit v h a)) (ppZ_fit v h)) (helper_fit v h 0 s))
        (flagC_fit v h)) (recsAfterAB_fit v h)
    · intro p hp
      simp only [List.mem_cons, List.mem_append, flagC, recsAfterAB, recsAfterFix, recFix2,
        List.mem_singleton] at hp ⊢
      tauto
  · intro ρ hρ
    refine satCells_of_sub _ _ _ ?_ ?_ ρ hρ
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact flagC_fit v h _ (by simp [flagC])
      · exact hL0 p hp
    · intro p hp
      simp only [List.mem_cons, List.mem_append, flagC, List.mem_singleton] at hp ⊢
      tauto

/-- the release records -/
def recsRel (v : String → Nat) : List (Nat × Bool) := recRelL v ++ recRelH v
theorem recsRel_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ recsRel v, p.1 < v "dim" :=
  fit_app (recRelL_fit v h) (recRelH_fit v h)
theorem recsRel_positions (v : String → Nat) (h : Layout v) (p : Nat × Bool)
    (hp : p ∈ recsRel v) : records v + 5 * v "ell" + 5 ≤ p.1 ∧ p.1 < v "cb" + bandWidth v := by
  have hg := geo v h
  simp only [recsRel, List.mem_append, recRelL, recRelH, mem_zeroBandCells] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> (try dsimp only) <;>
    (try simp only [release, records, fixup, lkRecords, relW, bandWidth] at *) <;>
    constructor <;> omega


/-- the whole command, regrouped into the blocks the rows speak about -/
theorem regroup (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (ρ : DensityMat (v "dim")) :
    c_eval (command v aenv tb) ρ = c_eval (Com.useq (copyC v true)
      (.useq (copyC v false) (.useq (lookupCmd v aenv (v "tOff") (v "cb"))
      (.useq (.useq (subCmd v) (mx1Cmd v))
      (.useq (.useq (cxCmd v) (.useq (condAddCmd v) (.useq (hCmd v) (.useq (meas1Cmd v)
        (fix1Cmd v)))))
      (.useq (.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
      (.useq (condCmd v aenv) (.useq (ppLCmd v) (.useq (ppHCmd v) (.useq (phaseACmd v tb)
      (.useq (phaseBCmd v tb) (.useq (relLCmd v) (.useq (relHCmd v)
      (.useq (copyC v false) (copyC v true))))))))))))))) ρ := by
  simp only [command, c_eval_useq]


/-! ## §6 The row: every branch, the parsed writers, the block -/


/-! the parsed writers -/

def addrBand : Band :=
  .range .q (.var "addrBase") ((SExpr.var "addrBase").add ((SExpr.lit 2).mul (.var "w3")))

def carryBand : Band :=
  .strided .q ((SExpr.var "helpBase").add (.lit 2)) (((SExpr.var "helpBase").add
    ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))).add (.lit 2)) (.lit 3)
def flagBand : Band :=
  .one .q (((SExpr.var "helpBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))).add
    (.lit 2))
def recBand : Band := .range .q (.var "cb") cbWidthE

/-- the basis-cleanup input writer (the step's assumes before its coherent restatement) -/
def rowInput : Writer :=
  ((((Writer.ketE (.var "addr") addrBand).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor (.ketConst false recBand)
/-- the basis-cleanup output writer, still the halves' and round's `ensures` -/
def rowOutput : Writer :=
  (((Writer.ketE (.var "addr") addrBand).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false flagBand)).tensor (.ketConst false carryBand)


section writers
variable (f : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
include hv

theorem addr_cells : writerCells gDefs f c (.ketE (.var "addr") addrBand) = addrC v (v "addr") := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  unfold addrBand addrC
  rw [HoareLoop1Contract.range_word f c _ _ _ (v "addr") (v "addrBase")
    (v "addrBase" + 2 * v "w3") (vv "addr") (vv "addrBase")
    (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))),
    Nat.add_sub_cancel_left]

theorem pp_cells : writerCells gDefs f c (.ketConst false HoareLoop3StepWriters.productBand) = ppZ v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  unfold HoareLoop3StepWriters.productBand ppZ
  rw [HoareLoop1Contract.range_zero f c _ _ (v "ppBase") (v "ppBase" + 2 ^ (2 * v "w3"))
    (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") (valN_pow _ _ _ _ _ 2 (2 * v "w3") (lit 2)
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3")))), Nat.add_sub_cancel_left]

theorem carry_wires :
    Band.wires gDefs f c carryBand = strideWires (v "helpBase" + 2) 3 (v "ell" + 1) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  have hhi : SExpr.evalF gDefs f c (((SExpr.var "helpBase").add
      ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 1)))).add (.lit 2)) =
      ((v "helpBase" + 2 + 3 * (v "ell" + 1) : Nat) : ℂ) := by
    rw [evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2)]
    push_cast; ring
  rw [carryBand, wires_strided_q _ _ _ _ _ _ (v "helpBase" + 2) (v "helpBase" + 2 +
    3 * (v "ell" + 1)) 3 (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase") (lit 2)) hhi (lit 3) (by decide),
    Nat.add_sub_cancel_left, stride_cells _ _ (by decide)]

theorem carry_cells : writerCells gDefs f c (.ketConst false carryBand) = carryZ v := by
  rw [cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (carry_wires f c v hv)]
  simp only [carryZ, wordCells, Nat.zero_testBit]

theorem flag_cells : writerCells gDefs f c (.ketConst false flagBand) = flagC v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  rw [writerCells, flagBand, wires_one_q gDefs f c _ (flag v)
    (by unfold flag; exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)))) (lit 2))]
  simp [flagC, List.zipIdx]

theorem rec_cells : writerCells gDefs f c (.ketConst false recBand) = band v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  unfold recBand band
  rw [HoareLoop1Contract.range_zero f c _ _ (v "cb") (v "cb" + bandWidth v) (vv "cb")
    (cb_width_value f c v hv), Nat.add_sub_cancel_left]

theorem input_cells : writerCells gDefs f c rowInput =
    addrC v (v "addr") ++ ppZ v ++ carryZ v ++ flagC v ++ band v := by
  simp only [rowInput, writerCells_tensor, addr_cells f c v hv, pp_cells f c v hv,
    carry_cells f c v hv, flag_cells f c v hv, rec_cells f c v hv]

theorem output_cells : writerCells gDefs f c rowOutput =
    addrC v (v "addr") ++ ppZ v ++ flagC v ++ carryZ v := by
  simp only [rowOutput, writerCells_tensor, addr_cells f c v hv, pp_cells f c v hv,
    carry_cells f c v hv, flag_cells f c v hv]

end writers


def withAddr (v : String → Nat) (a : Nat) : String → Nat
  | "addr" => a
  | s => v s

theorem addr_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (a : Nat) :
    ∀ s, (c.withVar "addr" (a : ℂ)).lookupVar s = (withAddr v a s : ℂ) := by
  intro s
  by_cases hs : s = "addr"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withAddr]
  · simpa [Ctx.withVar, Ctx.lookupVar, withAddr, hs, Ne.symm hs] using! hv s


#verify_clean layout_of_requires
#verify_clean copy_cells
#verify_clean addback_cells
#verify_clean flag_dance
#verify_clean cmp_cells
#verify_clean mx_cells
#verify_clean input_cells
#verify_clean output_cells

def powerValues (v : String → Nat) (ab pb cb : Nat) (n : String) : Nat :=
  if n = "dim" then v "dim" else if n = "k" then v "w3" else
  if n = "addrBase" then ab else if n = "ppBase" then pb else if n = "cb" then cb else 0

def powerContext (v : String → Nat) (ab pb cb : Nat) : Ctx :=
  { vars := [("dim", (v "dim" : ℂ)), ("k", (v "w3" : ℂ)),
    ("addrBase", (ab : ℂ)), ("ppBase", (pb : ℂ)), ("cb", (cb : ℂ))] }

theorem powerContext_values (v : String → Nat) (ab pb cb : Nat) :
    ∀ n, (powerContext v ab pb cb).lookupVar n = (powerValues v ab pb cb n : ℂ) := by
  intro n
  by_cases hd : n = "dim"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  by_cases hk : n = "k"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  by_cases hab : n = "addrBase"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  by_cases hpb : n = "ppBase"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  by_cases hcb : n = "cb"
  · subst n; simp [powerContext, powerValues, Ctx.lookupVar]
  simp [powerContext, powerValues, Ctx.lookupVar, hd, hk, hab, hpb, hcb,
    Ne.symm hd, Ne.symm hk, Ne.symm hab, Ne.symm hpb, Ne.symm hcb]

#verify_clean powerContext_values

/-- Both reverse-step product calls consume their parsed source assertions. -/
theorem products_family (v : String → Nat) (h : Layout v)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hz : ∀ i ∈ S, ∀ j < 2 ^ (2 * v "w3"), f i (v "ppBase" + j) = false) :
    c_eval (.useq (ppLCmd v) (ppHCmd v)) (superOf (v "dim") S a f) =
      superOf (v "dim") S a (fun i ↦ LookupPP.ppAct (v "w3")
        (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
          (LookupPP.ppAct (v "w3") (v "addrBase") (v "ppBase") (f i))) := by
  have hg := geo v h
  have ha := h.addr_pp
  have hd := h.pp_dim
  have one (ab pb : Nat) (hs : ab + v "w3" ≤ pb)
      (hf : pb + 2 ^ v "w3" ≤ v "dim") (g : I → Nat → Bool)
      (hp : ∀ i ∈ S, ∀ j < 2 ^ v "w3", g i (pb + j) = false) :
      c_eval (GidneyEkera2021.HoarePowerProductCoh.command (v "dim") ab pb (v "w3"))
        (superOf (v "dim") S a g) =
        superOf (v "dim") S a (fun i ↦ LookupPP.ppAct (v "w3") ab pb (g i)) := by
    let pv := powerValues v ab pb 0
    let pc := powerContext v ab pb 0
    have hv := powerContext_values v ab pb 0
    exact HoareProductActionConsume.compute_on_action 0 pc pv hv h.w_pos hs hf S a g hp
      _ (HoareLeafContracts.powerProduct_block 0 pc pv hv)
  rw [c_eval_useq, show c_eval (ppLCmd v) (superOf (v "dim") S a f) = _ from
    one (v "addrBase") (v "ppBase") (by omega) (by omega) f
      (fun i hi j hj ↦ hz i hi j (by omega))]
  apply one (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (by omega) (by omega)
  intro i hi j hj
  rw [GidneyEkera2021.SemanticProof.ppAct_off _ _ _ h.w_pos (by omega) _ _
    (by rintro ⟨k, hk, he⟩; omega)]
  simpa only [Nat.add_assoc] using! hz i hi (2 ^ v "w3" + j) (by omega)

#verify_clean products_family

noncomputable def ventSign (v : String → Nat) (tb : Nat → Nat) (base b : Nat)
    (f : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ GidneyEkera2021.HoareUnlookPhaseupCoh.phaseExponent
    (fun lo hi ↦ (tb (base + b * 2 ^ v "w3" + lo)).testBit hi)
    (v "ppBase") (v "ppBase" + 2 ^ v "w3") (2 ^ v "w3") (2 ^ v "w3") f

/-- the grid's sign on one label, its records read off the label itself -/
theorem grid_sign_self (v : String → Nat) (tb : Nat → Nat) (rec base : Nat) (a : Nat → Bool) :
    (-1 : ℂ) ^ FormalRV.Shor.ProgramAdapters.ParityGridPair.mppCount (phaseMask v tb base) (v "ppBase") (v "ppBase" + 2 ^ v "w3")
        rec (v "ell" + 1) (2 ^ v "w3") (2 ^ v "w3") a =
      ∏ b ∈ Finset.range (v "ell" + 1), if a (rec + b) then ventSign v tb base b a else 1 := by
  rw [FormalRV.Shor.ProgramAdapters.ParityGridPair.mppCount_sign _ _ _ _ _ _ _ a (fun b ↦ a (rec + b)) (fun _ _ ↦ rfl)]
  rfl

/-- One phaseup grid on a superposition whose records are fixed. -/
theorem vent_family (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (rec base : Nat) (hc : v "cb" ≤ rec) (hr : rec + (v "ell" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (record : Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ b < v "ell" + 1, lab x (rec + b) = record b) :
    c_eval (phaseCom v tb rec base) (superOf (v "dim") S α lab) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range (v "ell" + 1),
        if record b then ventSign v tb base b (lab x) else 1) lab := by
  have hg := geo v h
  exact FormalRV.Shor.ProgramAdapters.ParityGridPair.mpp_super_sign _ _ _ _ _ _ _ _ le_rfl (by omega) hr S α lab record hrec

#verify_clean grid_sign_self
#verify_clean vent_family

/-- The composed labels specified by the two source product calls. -/
noncomputable def productsLabel (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  LookupPP.ppAct (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (LookupPP.ppAct (v "w3") (v "addrBase") (v "ppBase") f)

/-- The product pre/postconditions leave the later record bits available to the vents. -/
theorem productsLabel_record (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (q : Nat) (hq : v "ppBase" + 2 ^ (2 * v "w3") ≤ q) :
    productsLabel v f q = f q := by
  have hg := geo v h
  have ha := h.addr_pp
  unfold productsLabel
  rw [GidneyEkera2021.SemanticProof.ppAct_off _ _ _ h.w_pos (by omega) _ _
    (by rintro ⟨k, hk, he⟩; omega)]
  exact GidneyEkera2021.SemanticProof.ppAct_off _ _ _ h.w_pos (by omega) _ _
    (by rintro ⟨k, hk, he⟩; omega)

/-- Chain both product calls through source assertions, then both phaseup grids. -/
theorem products_vents_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hz : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false)
    (first second : Nat → Bool)
    (hfirst : ∀ x ∈ S, ∀ b < v "ell" + 1,
      lab x (release v + v "ell" + b) = first b)
    (hsecond : ∀ x ∈ S, ∀ b < v "ell" + 1,
      lab x (records v + 4 * v "ell" + 4 + b) = second b) :
    c_eval (.useq (.useq (ppLCmd v) (ppHCmd v))
        (.useq (phaseACmd v tb) (phaseBCmd v tb))) (superOf (v "dim") S α lab) =
      superOf (v "dim") S (fun x ↦
        (α x * ∏ b ∈ Finset.range (v "ell" + 1),
          if first b then ventSign v tb (v "tOff" * 4096) b (productsLabel v (lab x)) else 1) *
        ∏ b ∈ Finset.range (v "ell" + 1), if second b then
          ventSign v tb ((v "tOff" + 2 ^ (2 * v "w3")) * 4096) b
            (productsLabel v (lab x)) else 1) (fun x ↦ productsLabel v (lab x)) := by
  have hg := geo v h
  have hband := hg.2.2.2.1
  unfold bandWidth at hband
  have hA : release v + v "ell" + (v "ell" + 1) ≤ v "dim" := by
    unfold release
    omega
  have hB : records v + 4 * v "ell" + 4 + (v "ell" + 1) ≤ v "dim" := by
    unfold records
    omega
  have hArec (x : ι) (hx : x ∈ S) (b : Nat) (hb : b < v "ell" + 1) :
      productsLabel v (lab x) (release v + v "ell" + b) = first b := by
    rw [productsLabel_record v h _ _ (by unfold release; omega)]
    exact hfirst x hx b hb
  have hBrec (x : ι) (hx : x ∈ S) (b : Nat) (hb : b < v "ell" + 1) :
      productsLabel v (lab x) (records v + 4 * v "ell" + 4 + b) = second b := by
    rw [productsLabel_record v h _ _ (by unfold records; omega)]
    exact hsecond x hx b hb
  rw [c_eval_useq, products_family v h S α lab hz, c_eval_useq]
  change c_eval (phaseCom v tb (records v + 4 * v "ell" + 4) _)
    (c_eval (phaseCom v tb (release v + v "ell") _)
      (superOf (v "dim") S α (fun x ↦ productsLabel v (lab x)))) = _
  rw [vent_family v h tb _ (v "tOff" * 4096) (by unfold release; omega) hA S α _ first hArec]
  exact vent_family v h tb _ _ (by unfold records; omega) hB S _ _ second hBrec

#verify_clean productsLabel_record
#verify_clean products_vents_family

open HoareProductFamilyConsume (above)
open HoareProductSuperpositionConsume (canonical)
open GidneyEkera2021.SemanticProof (ppUpto)

/-- The two actual reverse releases compose using their parsed pre/postconditions. -/
theorem releases_family (v : String → Nat) (h : Layout v)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hlo : ∀ x ∈ S, ∀ j < 2 ^ v "w3", lab x (v "ppBase" + j) =
      ppUpto (bitWord (fun t ↦ lab x (v "addrBase" + t)) (v "w3")) j (v "w3"))
    (hhi : ∀ x ∈ S, ∀ j < 2 ^ v "w3",
      LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x)
        (v "ppBase" + 2 ^ v "w3" + j) =
      ppUpto (bitWord (fun t ↦ LookupPP.relAct (v "w3") (v "addrBase")
        (v "ppBase") (lab x) (v "addrBase" + v "w3" + t)) (v "w3")) j (v "w3"))
    (hz : ∀ x ∈ S, ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → lab x q = false) :
    forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
      (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
      (c_eval (.useq (relLCmd v) (relHCmd v)) (superOf (v "dim") S α lab)) =
      forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
        (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
        (superOf (v "dim") S α (fun x ↦ LookupPP.relAct (v "w3")
          (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
            (LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x)))) := by
  let base := records v + 5 * v "ell" + 5
  let lo := powerValues v (v "addrBase") (v "ppBase") base
  let hi := powerValues v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (base + relW v)
  let lc := powerContext v (v "addrBase") (v "ppBase") base
  let hc := powerContext v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (base + relW v)
  have lv := powerContext_values v (v "addrBase") (v "ppBase") base
  have hv := powerContext_values v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (base + relW v)
  have hg := geo v h
  have ha := h.addr_pp
  have hb := hg.2.2.2.1
  unfold bandWidth at hb
  have lowSep : lo "addrBase" + lo "k" ≤ lo "ppBase" := by
    change v "addrBase" + v "w3" ≤ v "ppBase"; omega
  have lowCb : lo "ppBase" + 2 ^ lo "k" ≤ lo "cb" := by
    change v "ppBase" + 2 ^ v "w3" ≤ records v + 5 * v "ell" + 5
    unfold records; omega
  have lowFit : lo "cb" + (2 ^ lo "k" - lo "k" - 1) ≤ lo "dim" := by
    change records v + 5 * v "ell" + 5 + relW v ≤ v "dim"
    unfold records relW; omega
  have first := HoareProductActionConsume.release_on_action 0 lc lo lv lowSep lowCb lowFit
    S α lab hlo (fun x hx q hq hd ↦ hz x hx q hq (by
      change q < base + relW v at hd
      change q < base + relW v + relW v; omega)) _
    (HoarePowerProductRelease.block 0 lc lo lv)
  have highSep : hi "addrBase" + hi "k" ≤ hi "ppBase" := by
    change v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3"; omega
  have highCut : hi "ppBase" + 2 ^ hi "k" ≤ base := by
    change v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3" ≤ records v + 5 * v "ell" + 5
    unfold records; omega
  have highFit : HoareProductReleaseConsume.endRecord hi ≤ hi "dim" := by
    change records v + 5 * v "ell" + 5 + relW v + relW v ≤ v "dim"
    unfold records relW; omega
  have zeroHigh (x : ι) (hx : x ∈ S) (q : Nat) (hq : base ≤ q)
      (hd : q < HoareProductReleaseConsume.endRecord hi) :
      LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x) q = false := by
    rw [GidneyEkera2021.SemanticProof.relAct_off (v "w3") (v "addrBase") (v "ppBase")
      lowSep (lab x) q (by
      rintro ⟨j, hj, he⟩; change v "ppBase" + 2 ^ v "w3" ≤ base at lowCb; omega)]
    exact hz x hx q hq hd
  rw [c_eval_useq, relH_eq v h]
  exact HoareProductActionConsume.release_on_marginal 0 hc hi hv highSep base highCut
    (Nat.le_add_right _ _) highFit S α
    (fun x ↦ LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x))
    hhi zeroHigh (c_eval (relLCmd v) (superOf (v "dim") S α lab)) first _
    (HoarePowerProductRelease.block 0 hc hi hv)

#verify_clean releases_family

open LookupPP (ppAct ppAct_bands relAct)
open GidneyEkera2021.SemanticProof (ppAct_off relAct_off relAct_clears_pp_at_every_k ppUpto)

/-- The two product postconditions supply both release product-word preconditions. -/
theorem products_release_inputs (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false) :
    (∀ j < 2 ^ v "w3", productsLabel v f (v "ppBase" + j) =
      ppUpto (bitWord (fun t ↦ productsLabel v f (v "addrBase" + t)) (v "w3"))
        j (v "w3")) ∧
    (∀ j < 2 ^ v "w3", relAct (v "w3") (v "addrBase") (v "ppBase") (productsLabel v f)
        (v "ppBase" + 2 ^ v "w3" + j) =
      ppUpto (bitWord (fun t ↦ relAct (v "w3") (v "addrBase") (v "ppBase")
        (productsLabel v f) (v "addrBase" + v "w3" + t)) (v "w3")) j (v "w3")) := by
  have hg := geo v h
  have ha := h.addr_pp
  have hsL : v "addrBase" + v "w3" ≤ v "ppBase" := by omega
  have hsH : v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3" := by omega
  have lo : ∀ j < 2 ^ v "w3", f (v "ppBase" + j) = false :=
    fun j hj ↦ hz j (by omega)
  have addrL (t : Nat) (ht : t < v "w3") :
      f (v "addrBase" + t) =
        (bitWord (fun t ↦ productsLabel v f (v "addrBase" + t)) (v "w3")).testBit t := by
    rw [testBit_bitWord _ _ _ ht]
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ _ (by rintro ⟨j, hj, he⟩; omega),
      ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
        (by rintro ⟨j, hj, he⟩; omega)]
  have hi : ∀ j < 2 ^ v "w3",
      ppAct (v "w3") (v "addrBase") (v "ppBase") f
        (v "ppBase" + 2 ^ v "w3" + j) = false := by
    intro j hj
    rw [ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    simpa only [Nat.add_assoc] using! hz (2 ^ v "w3" + j) (by omega)
  have addrH (t : Nat) (ht : t < v "w3") :
      ppAct (v "w3") (v "addrBase") (v "ppBase") f (v "addrBase" + v "w3" + t) =
        (bitWord (fun t ↦ relAct (v "w3") (v "addrBase") (v "ppBase")
          (productsLabel v f) (v "addrBase" + v "w3" + t)) (v "w3")).testBit t := by
    rw [testBit_bitWord _ _ _ ht,
      relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _
        (by rintro ⟨j, hj, he⟩; omega)]
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ _ (by rintro ⟨j, hj, he⟩; omega)]
  constructor
  · intro j hj
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ (v "ppBase" + j) (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ _ h.w_pos hsL f lo addrL).1 j hj
  · intro j hj
    rw [relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ _ h.w_pos hsH _ hi addrH).1 j hj

/-- The postconditions of both releases restore the original data labels. -/
theorem products_release_cancel (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false) :
    relAct (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      (relAct (v "w3") (v "addrBase") (v "ppBase") (productsLabel v f)) = f := by
  have hg := geo v h
  have ha := h.addr_pp
  have hsL : v "addrBase" + v "w3" ≤ v "ppBase" := by omega
  have hsH : v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3" := by omega
  obtain ⟨low, high⟩ := products_release_inputs v h f hz
  funext q
  by_cases hl : ∃ j < 2 ^ v "w3", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hl
    rw [relAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      hsH _ _ (by rintro ⟨t, ht, he⟩; omega)]
    rw [relAct_clears_pp_at_every_k _ _ _ _ j hsL _ hj low
      (fun t ht ↦ (testBit_bitWord (fun s ↦ productsLabel v f (v "addrBase" + s))
        (v "w3") t ht).symm), hz j (by omega)]
  · by_cases hh : ∃ j < 2 ^ v "w3", q = v "ppBase" + 2 ^ v "w3" + j
    · obtain ⟨j, hj, rfl⟩ := hh
      rw [relAct_clears_pp_at_every_k _ _ _ _ j hsH _ hj high
        (fun t ht ↦ (testBit_bitWord (fun s ↦ relAct (v "w3") (v "addrBase")
          (v "ppBase") (productsLabel v f) (v "addrBase" + v "w3" + s))
          (v "w3") t ht).symm)]
      simpa only [Nat.add_assoc] using! (hz (2 ^ v "w3" + j) (by omega)).symm
    · rw [relAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
        hsH _ _ hh, relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _ hl]
      unfold productsLabel
      rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
        h.w_pos hsH _ _ hh, ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _ hl]

#verify_clean products_release_inputs
#verify_clean products_release_cancel

/-- Both release preconditions follow from the preceding product postconditions. -/
theorem releases_products_family (v : String → Nat) (h : Layout v)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false)
    (hz : ∀ x ∈ S, ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → lab x q = false) :
    forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
      (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
      (c_eval (.useq (relLCmd v) (relHCmd v))
        (superOf (v "dim") S α (fun x ↦ productsLabel v (lab x)))) =
      forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
        (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
        (superOf (v "dim") S α lab) := by
  have hg := geo v h
  have fresh (x : ι) (hx : x ∈ S) (q : Nat) (hq : records v + 5 * v "ell" + 5 ≤ q)
      (hd : q < records v + 5 * v "ell" + 5 + relW v + relW v) :
      productsLabel v (lab x) q = false := by
    rw [productsLabel_record v h _ _ (by unfold records at hq; omega)]
    exact hz x hx q hq hd
  refine (releases_family v h S α (fun x ↦ productsLabel v (lab x))
    (fun x hx ↦ (products_release_inputs v h (lab x) (hpp x hx)).1)
    (fun x hx ↦ (products_release_inputs v h (lab x) (hpp x hx)).2) fresh).trans ?_
  apply congrArg _
  exact HoareCascadeConsume.superOf_congr_on _ _ _ _ _
    (fun x hx q _ ↦ congrFun (products_release_cancel v h (lab x) (hpp x hx)) q)

/-- Compose the two products, two phase loops, and two releases through their source rows. -/
theorem products_vents_releases_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false)
    (hz : ∀ x ∈ S, ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → lab x q = false)
    (first second : Nat → Bool)
    (hfirst : ∀ x ∈ S, ∀ b < v "ell" + 1,
      lab x (release v + v "ell" + b) = first b)
    (hsecond : ∀ x ∈ S, ∀ b < v "ell" + 1,
      lab x (records v + 4 * v "ell" + 4 + b) = second b) :
    forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
      (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
      (c_eval (.useq (.useq (.useq (ppLCmd v) (ppHCmd v))
          (.useq (phaseACmd v tb) (phaseBCmd v tb))) (.useq (relLCmd v) (relHCmd v)))
        (superOf (v "dim") S α lab)) =
      forgetRest (v "dim") ((above (v "dim") (records v + 5 * v "ell" + 5)).filter
        (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v)))
        (superOf (v "dim") S (fun x ↦
          (α x * ∏ b ∈ Finset.range (v "ell" + 1),
            if first b then ventSign v tb (v "tOff" * 4096) b (productsLabel v (lab x)) else 1) *
          ∏ b ∈ Finset.range (v "ell" + 1), if second b then
            ventSign v tb ((v "tOff" + 2 ^ (2 * v "w3")) * 4096) b
              (productsLabel v (lab x)) else 1) lab) := by
  rw [c_eval_useq, products_vents_family F c v h tb ht S α lab hpp first second hfirst hsecond]
  exact releases_products_family v h S _ lab hpp hz

#verify_clean releases_products_family
#verify_clean products_vents_releases_family

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
