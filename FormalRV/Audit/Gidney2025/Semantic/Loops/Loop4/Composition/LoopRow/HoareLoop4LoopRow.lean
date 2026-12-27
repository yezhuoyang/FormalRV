import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4TripLabels
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopFramedSpec
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopWriters

/-!
# Framed gLoop4 row from the framed gLoop4Step row

This module proves the framed `gLoop4` row from the framed `gLoop4Step` row. The parent family's spectator is
the whole register with the parent's record region clear; each trip is the framed step row on the mixed loop
state (`tripsL`), and the row's rest is exactly the parent's record region. `in_vectorL` and `out_vectorL`
read the parent families, and `loop_source_row` is the framed `gLoop4` source row at the lowered loop, from
the framed step row at every trip with no callee premise.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open HoareDlogTables (Tables)

open ResourceProof (gL4StepReq gL4Req)

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (basisOf_eq_foldl foldl_setAt_cells writerCells_map_fst)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gL4Req)
open HoareLoop4Admission (stepSize stepValues stepCtx step_values LoopGuard prefixAccumulator)
open HoareLoop4StepCoherent (lab0 onRail Outside)
open HoareLoop4StepContract (contribution)
open HoareLoop4LoopLabels (accumulator)
open HoareLoop1Contract (ampCtx ampCtx_values)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLoop4LawNumeric (bind_values)
open ReadoutGraphSupport (Meets supported_of_satCells satCells_of_marginal meets_invariant
  marginal_stage evalLin)
open HoareLoop1CopyCells (wordCells)
open scoped BigOperators ComplexOrder

/-- The parent's spectator word with its record region clear. -/
def zr (v : String → Nat) (z q : Nat) : Bool :=
  if v "cb" ≤ q ∧ q < v "cb" + v "W4" * stepSize v then false else z.testBit q

/-- The framed parent's member label at an accumulator. -/
def pLab (v : String → Nat) (p : HoareLoop4Family.Index) (a : Nat) : Nat → Bool :=
  lab0 v (zr v p.1) a p.2.1

theorem zr_high (v : String → Nat) (z : Nat) (hz : z < 2 ^ v "dim") (q : Nat)
    (hq : v "dim" ≤ q) : zr v z q = false := by
  unfold zr
  split_ifs
  · rfl
  · exact Nat.testBit_eq_false_of_lt (hz.trans_le (Nat.pow_le_pow_right (by decide) hq))

/-- A trip's step label is the parent label when the spectator's record region is clear. -/
theorem lab0_step_zr (v : String → Nat) (z a r k : Nat) (hk : k < v "W4") :
    lab0 (stepValues v k 0) (zr v z) a r = lab0 v (zr v z) a r := by
  funext q
  have hs : stepSize (stepValues v k 0) = stepSize v := rfl
  have hk' := Nat.mul_le_mul_right (stepSize v) (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at hk'
  simp only [lab0, hs,
    show stepValues v k 0 "accBase" = v "accBase" from rfl,
    show stepValues v k 0 "f" = v "f" from rfl,
    show stepValues v k 0 "resBase" = v "resBase" from rfl,
    show stepValues v k 0 "W4" = v "W4" from rfl,
    show stepValues v k 0 "w4" = v "w4" from rfl,
    show stepValues v k 0 "addrBase" = v "addrBase" from rfl,
    show stepValues v k 0 "ppBase" = v "ppBase" from rfl,
    show stepValues v k 0 "cb" = v "cb" + k * stepSize v from rfl]
  by_cases hq : v "cb" ≤ q ∧ q < v "cb" + v "W4" * stepSize v
  · have hz : zr v z q = false := by simp [zr, hq]
    simp only [hz, ite_self]
  · have h0 : ¬ (v "cb" ≤ q ∧ q < v "cb" + stepSize v) := by omega
    have h1 : ¬ (v "cb" + k * stepSize v ≤ q ∧ q < v "cb" + k * stepSize v + stepSize v) := by
      omega
    simp only [h0, h1, ite_false]

theorem outLab_canon_sp (T : Tables) (w : String → Nat) (h : Layout w) (sp : Nat → Bool) (a r : Nat)
    (hsp : ∀ q, w "dim" ≤ q → sp q = false) (ha : a < 2 ^ (w "f" + 1))
    (hr : r < 2 ^ (w "ell" + 1)) :
    outLab T w (canonOf w (lab0 w sp a r)) = lab0 w sp ((a + contribution T w r) % w "trunc") r := by
  rw [canonOf_lab0 w h sp a r ha hr]
  unfold outLab
  funext q
  apply lab0_sp_eq
  intro hq
  dsimp only
  by_cases hd : q < w "dim"
  · rw [testBit_bitWord _ _ _ hd, HoareLoop4StepCoherent.lab0_out w _ a r q hq]
  · rw [testBit_bitWord_high _ _ _ (by omega), hsp q (by omega)]

theorem accumulator_lt' (T : Tables) (v : String → Nat) (p : HoareLoop4Family.Index)
    (ha : p.2.2 < v "trunc") (ht : 0 < v "trunc") : ∀ j, accumulator T v p j < v "trunc"
  | 0 => ha
  | _ + 1 => Nat.mod_lt _ ht

section tripsL
variable (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At c)
  (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires) (hi : v "i" < v "P")
  {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → HoareLoop4Family.Index)
  (hcan : ∀ x ∈ S, canon x ∈ rowIdx v)
include hv ht hb hT hr hi hcan

/-- After `k` trips, forgetting the record bands of those trips, the state is the parent family
at the `k`-th accumulator. Each trip is the framed step row on the mixed state. -/
theorem tripsL : ∀ k, k ≤ v "W4" →
    forgetRest (v "dim") (recs (v "cb") (k * stepSize v))
      (c_eval (tripsCmd v aenv tb k)
        (superOf (v "dim") S α (fun x ↦ pLab v (canon x) (accumulator T v (canon x) 0)))) =
    forgetRest (v "dim") (recs (v "cb") (k * stepSize v))
      (superOf (v "dim") S α (fun x ↦ pLab v (canon x) (accumulator T v (canon x) k)))
  | 0, _ => by
    show forgetRest (v "dim") (recs (v "cb") (0 * stepSize v)) (c_eval Com.cskip _) = _
    simp only [Nat.zero_mul, recs, List.range_zero, List.map_nil, forgetRest_nil]
    rfl
  | k + 1, hk => by
    have ih := tripsL k (by omega)
    have hg : LoopGuard v := HoareLoop4LoopAdmission.guard_of_requires F c v hv hr
    have htp : 0 < v "trunc" :=
      HoareLoop4LoopAdmission.trunc_pos_of_requires F c v hv hr (arrAt aenv "Tanf") ht T hT
    set vk := stepValues v k 0 with hvk
    have hgk := HoareLoop4Admission.step_guard_of_loop v k 0 hg (by omega) htp
    have hLk : Layout vk := layout vk hgk
    obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := HoareLoop4StepCoherent.seps vk hLk
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hrec', -, htc', hrd', -⟩ := hg
    have hsz : stepSize vk = stepSize v := rfl
    have hcbk : vk "cb" = v "cb" + k * stepSize v := rfl
    have etop : vk "top" = v "top" := rfl
    have edim : vk "dim" = v "dim" := rfl
    have hks : (k + 1) * stepSize v = k * stepSize v + stepSize v := Nat.succ_mul k _
    have hcb0 : v "cb" ≤ vk "cb" := by omega
    have hbd' : v "cb" + (k + 1) * stepSize v ≤ v "dim" := by
      have := Nat.mul_le_mul_right (stepSize v) hk
      omega
    let cRow := stepCtx c v k 0
    have hvR : ∀ s, cRow.lookupVar s = (vk s : ℂ) := step_values c v k 0 hv
    have htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ) := fun n ↦ by
      simpa [cRow, stepCtx, Ctx.withVar, Ctx.lookupArr] using! ht n
    have hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ) := fun n ↦ by
      simpa [cRow, stepCtx, Ctx.withVar, Ctx.lookupArr] using! hb n
    have hB := row_block F F cRow vk aenv tb hvR htR hbR T hT (calleeCtx cRow vk)
      (fun i ↦ callees_at F cRow vk aenv tb hvR htR hbR i)
    have hpre : ∀ g : Nat → ℂ,
        SProp'.holds gDefs (fuel F vk) (ampCtx cRow vk g) gL4StepReq.requires := by
      intro g
      exact HoareLoop4LoopAdmission.step_requires_at F c v hv hr (arrAt aenv "Tanf") tb ht hb T hT
        k (by omega) 0 htp (ampCtx cRow vk g) (ampCtx_values cRow vk hvR g)
        (fun n ↦ by simpa [ampCtx, Ctx.withVar, Ctx.lookupArr] using! htR n)
        (fun n ↦ by simpa [ampCtx, Ctx.withVar, Ctx.lookupArr] using! hbR n) hT
    set Bk := recs (v "cb") (k * stepSize v) with hBk
    set Bk1 := recs (v "cb") ((k + 1) * stepSize v) with hBk1
    let Rk := stepBand vk
    have memBk (w : Nat) : w ∈ Bk ↔ v "cb" ≤ w ∧ w < v "cb" + k * stepSize v := by
      rw [hBk, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - v "cb", by omega, by omega⟩
    have memBk1 (w : Nat) : w ∈ Bk1 ↔ v "cb" ≤ w ∧ w < v "cb" + (k + 1) * stepSize v := by
      rw [hBk1, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - v "cb", by omega, by omega⟩
    have memRk (w : Nat) : w ∈ Rk ↔ vk "cb" ≤ w ∧ w < vk "cb" + stepSize vk :=
      mem_stepBand vk w
    have hBkdim : ∀ w ∈ Bk, w < v "dim" := fun w hw ↦ by
      have := (memBk w).mp hw; omega
    have hRkdim : ∀ w ∈ Rk, w < v "dim" := fun w hw ↦ by
      have := (memRk w).mp hw; omega
    let M : ι → Nat → Bool := fun x ↦ pLab v (canon x) (accumulator T v (canon x) k)
    let sigma := c_eval (tripsCmd v aenv tb k)
      (superOf (v "dim") S α (fun x ↦ pLab v (canon x) (accumulator T v (canon x) 0)))
    let wt : ι × ι → ℂ := fun p ↦ α p.1 * star (α p.2)
    have he : forgetRest (v "dim") Bk sigma = forgetRest (v "dim") Bk
        (∑ p ∈ S ×ˢ S, wt p • outerOf (v "dim") (M p.1) (M p.2)) := by
      rw [← Shor.ProgramAdapters.CircPairRail.superOf_pairs]
      exact ih
    let L := stepCellsL vk
    have hLdim : ∀ p ∈ L, p.1 < v "dim" := by
      intro p hp
      simp only [L, stepCellsL, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
        List.mem_map, List.mem_range] at hp
      have hell := hLk.ell_lt
      rcases hp with (((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
        ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;> dsimp only <;> omega
    have hdis : ∀ p ∈ L, ∀ w ∈ Bk, p.1 ≠ w := by
      intro p hp w hw
      have := (memBk w).mp hw
      simp only [L, stepCellsL, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
        List.mem_map, List.mem_range] at hp
      have hell := hLk.ell_lt
      rcases hp with (((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
        ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;> dsimp only <;> omega
    have haccBand : ∀ q ∈ accBand vk, q < v "cb" := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have := List.mem_range.mp hj
      omega
    have hdisA : ∀ w ∈ Bk, ∀ q ∈ accBand vk, q ≠ w := fun w hw q hq ↦ by
      have := (memBk w).mp hw; have := haccBand q hq; omega
    let Adm : (Nat → Bool) → Prop := fun u ↦
      Meets L u ∧ HoareUnloop3Coherent.AvoidsBand (accBand vk) (accBad vk) u
    have hAdm : ∀ f f', (∀ w, w < v "dim" → w ∉ Bk → f w = f' w) → Adm f → Adm f' := by
      intro f f' hoff ⟨hm, ha⟩
      refine ⟨meets_invariant Bk L hLdim hdis f f' hoff hm, ?_⟩
      intro m hm' hpat
      apply ha m hm'
      intro p hp
      have hq := haccBand p.1 (List.fst_mem_of_mem_zipIdx hp)
      rw [hoff p.1 (by omega) (fun hw ↦ by have := (memBk _).mp hw; omega)]
      exact hpat p hp
    have hmem : ∀ x ∈ S, Adm (M x) := by
      intro x hx
      obtain ⟨hz, hres, ha0⟩ := (mem_rowIdx v _).mp (hcan x hx)
      have hacc := accumulator_lt' T v (canon x) ha0 htp k
      have e := (lab0_step_zr v (canon x).1 (accumulator T v (canon x) k) (canon x).2.1 k
        (by omega)).symm
      show Adm (lab0 v (zr v (canon x).1) (accumulator T v (canon x) k) (canon x).2.1)
      rw [e]
      have hf := hLk.trunc_le
      have hlt : accumulator T v (canon x) k < 2 ^ (vk "f" + 1) := by
        have : 2 ^ (vk "f" + 1) = 2 * 2 ^ vk "f" := by rw [pow_succ]; omega
        change v "trunc" ≤ 2 ^ vk "f" at hf; omega
      exact ⟨lab0_meets_cells vk hLk _ _ _ hres,
        (acc_avoids_iff vk _).mpr (by rw [accW_lab0 vk _ _ _ hlt]; exact hacc)⟩
    have hmeet : ∀ p ∈ S ×ˢ S, wt p ≠ 0 → Adm (M p.1) ∧ Adm (M p.2) :=
      fun p hp _ ↦ ⟨hmem p.1 (Finset.mem_product.mp hp).1, hmem p.2 (Finset.mem_product.mp hp).2⟩
    have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)
    have hsigma : ReadoutGraphSupport.Supported Adm sigma :=
      HoareUnloop3Coherent.supported_and _ _ sigma
        (supported_of_satCells L hLdim sigma
          (satCells_of_marginal Bk hBkdim L hLdim hdis sigma hpos (S ×ˢ S) wt
            (fun p ↦ M p.1) (fun p ↦ M p.2) he (fun p hp hw ↦ ⟨(hmeet p hp hw).1.1,
              (hmeet p hp hw).2.1⟩)))
        (HoareUnloop3Coherent.supported_avoids_of_marginal Bk (accBand vk) hBkdim
          (fun q hq ↦ by have := haccBand q hq; omega) hdisA (accBad vk) sigma hpos (S ×ˢ S)
          wt (fun p ↦ M p.1) (fun p ↦ M p.2) he (fun p hp hw ↦ (hmeet p hp hw).1.2))
    let pi : (Nat → Bool) → Nat → Bool := fun u ↦ outLab T vk (canonOf vk u)
    have hkeep : ∀ u, Adm u → ∀ w ∈ Bk, pi u w = u w := by
      intro u _ w hw
      have := (memBk w).mp hw
      show lab0 vk _ _ _ w = u w
      rw [HoareLoop4StepCoherent.lab0_out vk _ _ _ w (by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold onRail) <;> omega)]
      exact testBit_bitWord u _ w (by omega)
    have hpi : ∀ u u', Adm u → Adm u' → (∀ w, w < v "dim" → w ∉ Bk → u w = u' w) →
        ∀ w, w < v "dim" → w ∉ Bk → pi u w = pi u' w := by
      intro u u' _ _ hag w hw hwr
      have hoff (q : Nat) (hq : q < v "cb") : u q = u' q :=
        hag q (by omega) (fun hm ↦ by have := (memBk q).mp hm; omega)
      have hres : bitWord (fun k ↦ u (vk "resBase" + 1 + 3 * k)) (vk "ell" + 1) =
          bitWord (fun k ↦ u' (vk "resBase" + 1 + 3 * k)) (vk "ell" + 1) :=
        bitWord_congr _ _ _ (fun j hj ↦ hoff _ (by have := hLk.ell_lt; omega))
      have hacc : accW vk u = accW vk u' :=
        bitWord_congr _ _ _ (fun j hj ↦ hoff _ (by omega))
      show lab0 vk (fun q ↦ (bitWord u (v "dim")).testBit q)
          ((accW vk u + contribution T vk (bitWord (fun k ↦ u (vk "resBase" + 1 + 3 * k))
            (vk "ell" + 1))) % vk "trunc") (bitWord (fun k ↦ u (vk "resBase" + 1 + 3 * k))
              (vk "ell" + 1)) w =
        lab0 vk (fun q ↦ (bitWord u' (v "dim")).testBit q)
          ((accW vk u' + contribution T vk (bitWord (fun k ↦ u' (vk "resBase" + 1 + 3 * k))
            (vk "ell" + 1))) % vk "trunc") (bitWord (fun k ↦ u' (vk "resBase" + 1 + 3 * k))
              (vk "ell" + 1)) w
      rw [hres, hacc]
      apply lab0_sp_eq
      intro _
      dsimp only
      rw [testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw]
      exact hag w hw hwr
    have rows : ∀ u u', Adm u → Adm u' →
        forgetRest (v "dim") (Rk ++ Bk)
          (evalLin (HoareLoop4LoopLowering.stepCmd v aenv tb k 0) (outerOf (v "dim") u u')) =
          forgetRest (v "dim") (Rk ++ Bk) ((fun _ _ ↦ (1 : ℂ)) u u' • outerOf (v "dim") (pi u)
            (pi u')) := by
      intro u u' hu hu'
      rw [one_smul]
      exact framed_on_clean F cRow vk hvR T hT hLk hi hpre (Rk ++ Bk)
        (fun w hw ↦ List.mem_append_left _ hw)
        (fun w hw ↦ by
          rcases List.mem_append.mp hw with hw | hw
          · exact hRkdim w hw
          · exact hBkdim w hw) _ hB u u' hu.1 hu'.1 ((acc_avoids_iff vk u).mp hu.2)
        ((acc_avoids_iff vk u').mp hu'.2)
    have hstage := marginal_stage Bk Rk hBkdim hRkdim Adm hAdm
      (evalLin (HoareLoop4LoopLowering.stepCmd v aenv tb k 0))
      (fun _ _ ↦ (1 : ℂ)) pi hkeep hpi (fun _ _ _ _ _ _ _ _ _ ↦ rfl) rows sigma hsigma
      (S ×ˢ S) wt (fun p ↦ M p.1) (fun p ↦ M p.2) hmeet he
    have hfin : ∀ x ∈ S, pi (M x) = pLab v (canon x) (accumulator T v (canon x) (k + 1)) := by
      intro x hx
      obtain ⟨hz, hres, ha0⟩ := (mem_rowIdx v _).mp (hcan x hx)
      have hacc := accumulator_lt' T v (canon x) ha0 htp k
      have hf := hLk.trunc_le
      have hlt : accumulator T v (canon x) k < 2 ^ (vk "f" + 1) := by
        have : 2 ^ (vk "f" + 1) = 2 * 2 ^ vk "f" := by rw [pow_succ]; omega
        change v "trunc" ≤ 2 ^ vk "f" at hf; omega
      have e1 : pLab v (canon x) (accumulator T v (canon x) k) =
          lab0 vk (zr v (canon x).1) (accumulator T v (canon x) k) (canon x).2.1 :=
        (lab0_step_zr v (canon x).1 _ (canon x).2.1 k (by omega)).symm
      show outLab T vk (canonOf vk (pLab v (canon x) (accumulator T v (canon x) k))) = _
      rw [e1, outLab_canon_sp T vk hLk _ _ _ (fun q hq ↦ zr_high v _ hz q hq) hlt hres]
      exact lab0_step_zr v (canon x).1 _ (canon x).2.1 k (by omega)
    have hsub : ∀ w ∈ Rk ++ Bk, w ∈ Bk1 := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · have := (memRk w).mp hw
        exact (memBk1 w).mpr ⟨by omega, by omega⟩
      · have := (memBk w).mp hw
        exact (memBk1 w).mpr ⟨by omega, by omega⟩
    have hfit : ∀ w ∈ Rk ++ Bk, w < v "dim" := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hRkdim w hw
      · exact hBkdim w hw
    rw [tripsCmd_succ, FormalRV.Framework.BaseCom.c_eval_useq]
    show forgetRest (v "dim") Bk1
      (c_eval (HoareLoop4LoopLowering.stepCmd v aenv tb k 0) sigma) = _
    rw [← forgetRest_absorb_subset (v "dim") _ Bk1 hsub hfit
      (c_eval (HoareLoop4LoopLowering.stepCmd v aenv tb k 0) sigma)]
    change forgetRest (v "dim") Bk1 (forgetRest (v "dim") (Rk ++ Bk)
      (evalLin (HoareLoop4LoopLowering.stepCmd v aenv tb k 0) sigma)) = _
    rw [hstage, forgetRest_absorb_subset (v "dim") _ Bk1 hsub hfit, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
    refine congrArg _ (Finset.sum_congr rfl (fun p hp ↦ ?_))
    obtain ⟨h1p, h2p⟩ := Finset.mem_product.mp hp
    rw [mul_one, hfin p.1 h1p, hfin p.2 h2p]

end tripsL
/-! ### The framed parent family -/

theorem familyL_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c (v "dim") (familyL w) =
      ∑ p ∈ rowIdx v, rowAmp c v p •
        f_to_vec (v "dim")
          (basisOf gDefs F (HoareLoop4LoopFamily.context c p) w (fun _ ↦ false)) := by
  rw [familyL, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [rowIdx, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hel : (c.withVar "z" (z : ℂ)).lookupVar "ell" = (v "ell" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "ell"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hel) (evalF_lit_any _ _ _ _)))]
  apply Finset.sum_congr rfl
  intro r _
  have ht : ((c.withVar "z" (z : ℂ)).withVar "res" (r : ℂ)).lookupVar "trunc" =
      (v "trunc" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "trunc"
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ht)]
  apply Finset.sum_congr rfl
  intro a _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hc := HoareLoop4LoopFamily.context_values c v (z, r, a) hv
  have hindex : SExpr.evalF gDefs F (HoareLoop4LoopFamily.context c (z, r, a)) ampL =
      (rowEnc v (z, r, a) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (hc "z")
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (hc "dim"))
      · apply evalF_add_nat
        · exact valN_var _ _ _ _ _ (hc "res")
        · apply evalF_mul_nat
          · exact valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
              (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc "ell")) (evalF_lit_any _ _ _ _))
          · exact valN_var _ _ _ _ _ (hc "acc0")
  change SExpr.evalF gDefs F (HoareLoop4LoopFamily.context c (z, r, a)) (.amp "α" ampL) = _
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem familyL_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (q : Nat) :
    q ∈ Ket.wires gDefs F c (familyL w) ↔
      ∃ p ∈ rowIdx v, q ∈ Writer.wires gDefs F (HoareLoop4LoopFamily.context c p) w := by
  have h0 := valN_pow gDefs F c (.lit 2) (.var "dim") 2 (v "dim")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim"))
  have h1 (z : Nat) : SExpr.evalF gDefs F (c.withVar "z" (z : ℂ))
      (.pow (.lit 2) (.add (.var "ell") (.lit 1))) = ((2 ^ (v "ell" + 1) : Nat) : ℂ) := by
    apply valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
    apply evalF_add_nat _ _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
    exact valN_var _ _ _ _ _ (by simpa [Ctx.lookupVar, Ctx.withVar] using! hv "ell")
  have h2 (z r : Nat) : SExpr.evalF gDefs F
      ((c.withVar "z" (z : ℂ)).withVar "res" (r : ℂ)) (.var "trunc") = (v "trunc" : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [Ctx.lookupVar, Ctx.withVar] using! hv "trunc")
  have hcast (n : Nat) : (do let j ← List.range n; pure (j : ℂ) : List ℂ) =
      (List.range n).map (fun j : Nat ↦ (j : ℂ)) := List.flatMap_pure_eq_map _ _
  simp only [familyL, Ket.wires, hcast, List.flatMap_map,
    h0, h1, h2, toN_natCast, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, r, hr, a, ha, hq⟩
    exact ⟨(z, r, a), (mem_rowIdx v _).mpr ⟨hz, hr, ha⟩, hq⟩
  · rintro ⟨⟨z, r, a⟩, hp, hq⟩
    obtain ⟨hz, hr, ha⟩ := (mem_rowIdx v _).mp hp
    exact ⟨z, hz, r, hr, a, ha, hq⟩

section parentLabels
variable (v : String → Nat) (h : LoopGuard v) (htp : 0 < v "trunc")
include h htp

/-- Inside the parent's record region the framed parent label is clear. -/
theorem lab0_region (z a r q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + v "W4" * stepSize v) :
    lab0 v (zr v z) a r q = false := by
  have hW := HoareLoop4LoopWriters.windows_pos v h
  have hL0 := HoareLoop4LoopCoherent.step_layout v h htp 0 hW
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := HoareLoop4StepCoherent.seps _ hL0
  have hcb0 : stepValues v 0 0 "cb" = v "cb" + 0 * stepSize v := rfl
  have hs : stepSize (stepValues v 0 0) = stepSize v := rfl
  rw [← lab0_step_zr v z a r 0 hW]
  by_cases hb : q < v "cb" + stepSize v
  · exact HoareLoop4StepCoherent.lab0_rec _ _ _ _ hL0 q ⟨by omega, by omega⟩
  · rw [HoareLoop4StepCoherent.lab0_out _ _ _ _ q (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold onRail) <;> omega)]
    simp [zr, hq]

/-- The framed parent label meets the parent's register cells. -/
theorem lab0_meets_outputCells (z a r : Nat) :
    ∀ p ∈ HoareLoop4Family.outputCells v a r, lab0 v (zr v z) a r p.1 = p.2 := by
  have hW := HoareLoop4LoopWriters.windows_pos v h
  have hL0 := HoareLoop4LoopCoherent.step_layout v h htp 0 hW
  intro p hp
  rw [← lab0_step_zr v z a r 0 hW]
  exact HoareLoop4Family.lab0_meets_state _ hL0 _ a r p
    ((HoareLoop4Family.state_output_split _ a r p).mpr (Or.inl hp))

/-- Off the parent's register cells the framed parent label is its spectator word. -/
theorem lab0_off_outputCells (z a r q : Nat)
    (hq : q ∉ (HoareLoop4Family.outputCells v a r).map Prod.fst) :
    lab0 v (zr v z) a r q = zr v z q := by
  have hW := HoareLoop4LoopWriters.windows_pos v h
  have hL0 := HoareLoop4LoopCoherent.step_layout v h htp 0 hW
  rw [← lab0_step_zr v z a r 0 hW]
  by_cases hs : q ∈ (HoareLoop4Window.state (stepValues v 0 0) r a 0).map Prod.fst
  · obtain ⟨p, hp, he⟩ := List.mem_map.mp hs
    have hr := ((HoareLoop4Family.state_output_split _ a r p).mp hp).resolve_left
      (fun hh ↦ hq (List.mem_map.mpr ⟨p, hh, he⟩))
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have hk := List.mem_range.mp hk
    dsimp only at he
    subst q
    have hcb0 : stepValues v 0 0 "cb" = v "cb" + 0 * stepSize v := rfl
    have hs' : stepSize (stepValues v 0 0) = stepSize v := rfl
    have hWS : stepSize v ≤ v "W4" * stepSize v := Nat.le_mul_of_pos_left _ hW
    rw [HoareLoop4StepCoherent.lab0_rec _ _ _ _ hL0 _ ⟨by omega, by omega⟩]
    simp only [zr]
    rw [ite_eq_left ⟨by omega, by omega⟩]
  · exact HoareLoop4StepCoherent.lab0_out _ _ _ _ q
      (HoareLoop4Family.outside_of_not_state _ a r q hs)

end parentLabels

theorem in_basisL (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : LoopGuard v) (htp : 0 < v "trunc") (z : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (hzb : z < 2 ^ v "dim") :
    basisOf gDefs F c (withLead spectAll HoareLoop4LoopCells.input) (fun _ ↦ false) =
      lab0 v (zr v z) (v "acc0") (v "res") := by
  have hmeet : ∀ p ∈ writerCells gDefs F c HoareLoop4LoopCells.input,
      lab0 v (zr v z) (v "acc0") (v "res") p.1 = p.2 := by
    intro p hp
    rcases (HoareLoop4LoopWriters.input_cells_split F c v hv p).mp hp with ho | hr
    · exact lab0_meets_outputCells v h htp z _ _ p ho
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hr
      exact lab0_region v h htp z _ _ _ ⟨by omega, by omega⟩
  rw [withLead_basis, spectAll_basis F c v hv z hz hzb, basisOf_eq_foldl _ _ _ _ rfl]
  funext q
  rw [foldl_setAt_cells _ _ _ hmeet]
  split_ifs with hq
  · rfl
  · symm
    by_cases hR : v "cb" ≤ q ∧ q < v "cb" + v "W4" * stepSize v
    · exfalso
      apply hq
      refine List.mem_map.mpr ⟨(q, false), ?_, rfl⟩
      exact (HoareLoop4LoopWriters.input_cells_split F c v hv _).mpr
        (Or.inr ((mem_zeroBandCells _ _ _).mpr ⟨q - v "cb", by omega, by
          rw [show v "cb" + (q - v "cb") = q by omega]⟩))
    · rw [lab0_off_outputCells v h htp z _ _ q (fun hm ↦ by
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
        exact hq (List.mem_map.mpr ⟨p, (HoareLoop4LoopWriters.input_cells_split F c v hv p).mpr
          (Or.inl hp), he⟩))]
      simp [zr, hR]

theorem loopEnd_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs F c loopEnd = ((v "cb" + v "W4" * stepSize v : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb"))
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "W4"))
      (HoareLoop4Admission.size_value F c v hv))

theorem spectLHL_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hbd : v "cb" + v "W4" * stepSize v ≤ v "dim")
    (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "dim") :
    basisOf gDefs F c (spectLow.tensor spectHighL) (fun _ ↦ false) = zr v z := by
  have hE := loopEnd_value F c v hv
  have hzv := valN_var gDefs F c "z" z hz
  have hsh := valN_shr gDefs F c (.var "z") loopEnd z (v "cb" + v "W4" * stepSize v) hzv hE
  funext q
  simp only [spectLow, spectHighL, basisOf,
    wires_range_q _ _ _ _ _ 0 (v "cb") (evalF_lit_any _ _ _ 0) (valN_var _ _ _ _ _ (hv "cb")),
    wires_range_q _ _ _ _ _ _ (v "dim") hE (valN_var _ _ _ _ _ (hv "dim")),
    valN_toN hsh, valN_toN hzv, HoareConstAddCoherent.writeBits_ite1]
  have hzq (hq : v "dim" ≤ q) : z.testBit q = false :=
    Nat.testBit_eq_false_of_lt (hzb.trans_le (Nat.pow_le_pow_right (by decide) hq))
  unfold zr
  split_ifs <;>
    first
    | (exfalso; omega)
    | rfl
    | (rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]; congr 1; omega)
    | (simp only [Nat.sub_zero])
    | exact (hzq (by omega)).symm

theorem out_basisL (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : LoopGuard v) (htp : 0 < v "trunc") (z : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (hzb : z < 2 ^ v "dim") :
    basisOf gDefs F c (withLead (spectLow.tensor spectHighL) HoareLoop4LoopCells.output)
        (fun _ ↦ false) =
      lab0 v (zr v z) (prefixAccumulator F c v (v "W4")) (v "res") := by
  have ht := HoareLoop4LoopCoherent.trunc_pos v h htp
  have hbd : v "cb" + v "W4" * stepSize v ≤ v "dim" := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hrec', -, -, hrd', -⟩ := h
    omega
  have hmeet : ∀ p ∈ writerCells gDefs F c HoareLoop4LoopCells.output,
      lab0 v (zr v z) (prefixAccumulator F c v (v "W4")) (v "res") p.1 = p.2 :=
    fun p hp ↦ lab0_meets_outputCells v h htp z _ _ p
      ((HoareLoop4LoopWriters.output_cells_mem F c v hv ht p).mp hp)
  rw [withLead_basis, spectLHL_basis F c v hv hbd z hz hzb, basisOf_eq_foldl _ _ _ _ rfl]
  funext q
  rw [foldl_setAt_cells _ _ _ hmeet]
  split_ifs with hq
  · rfl
  · rw [lab0_off_outputCells v h htp z _ _ q (fun hm ↦ by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
      exact hq (List.mem_map.mpr ⟨p, (HoareLoop4LoopWriters.output_cells_mem F c v hv ht p).mpr
        hp, he⟩))]

theorem out_wires_memL (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : LoopGuard v) (htp : 0 < v "trunc") (q : Nat) :
    q ∈ Writer.wires gDefs F c
        (withLead (spectLow.tensor spectHighL) HoareLoop4LoopCells.output) ↔
      q < v "cb" ∨ (v "cb" + v "W4" * stepSize v ≤ q ∧ q < v "dim") := by
  have ht := HoareLoop4LoopCoherent.trunc_pos v h htp
  have hbd : v "cb" + v "W4" * stepSize v ≤ v "dim" := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hrec', -, -, hrd', -⟩ := h
    omega
  rw [withLead_wires]
  simp only [spectLow, spectHighL, Writer.wires, List.mem_append]
  rw [wires_range_zero _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb")),
    wires_range_q _ _ _ _ _ _ (v "dim") (loopEnd_value F c v hv) (valN_var _ _ _ _ _ (hv "dim")),
    FormalRV.QParamSpec.BasisRail.mem_stride1, List.mem_range, ← writerCells_map_fst _ _ _ _ rfl]
  constructor
  · rintro ((hq | hq) | hq)
    · exact Or.inl hq
    · exact Or.inr ⟨hq.1, by omega⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact Or.inl (HoareLoop4LoopWriters.output_below v h htp _ _ p
        ((HoareLoop4LoopWriters.output_cells_mem F c v hv ht p).mp hp))
  · rintro (hq | hq)
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr ⟨hq.1, by omega⟩)

theorem in_restL (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : LoopGuard v) (htp : 0 < v "trunc") : restWires (v "dim") (Ket.wires gDefs F c loopInKet) = [] := by
  have ht := HoareLoop4LoopCoherent.trunc_pos v h htp
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [loopInKet, familyL_mem F c v hv]
  refine ⟨(0, 0, 0), (mem_rowIdx v _).mpr ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, ht⟩, ?_⟩
  have hc := HoareLoop4LoopFamily.context_values c v (0, 0, 0) hv
  rw [withLead_wires, List.mem_append]
  left
  simp only [spectAll, Writer.wires]
  rw [wires_range_zero _ _ _ _ _ (valN_var _ _ _ _ _ (hc "dim")), List.mem_range]
  exact hq

theorem out_restL (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : LoopGuard v) (htp : 0 < v "trunc") : restWires (v "dim") (Ket.wires gDefs F c loopOutKet) =
      recs (v "cb") (v "W4" * stepSize v) := by
  have ht := HoareLoop4LoopCoherent.trunc_pos v h htp
  have hbd : v "cb" + v "W4" * stepSize v ≤ v "dim" := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hrec', -, -, hrd', -⟩ := h
    omega
  apply HoareUnloop3StepCells.restWires_eq_recs _ _ _ _ hbd
  intro q hq
  rw [loopOutKet, familyL_mem F c v hv]
  constructor
  · intro hn
    by_contra hc
    apply hn
    refine ⟨(0, 0, 0), (mem_rowIdx v _).mpr ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, ht⟩, ?_⟩
    exact (out_wires_memL F _ (HoareLoop4LoopFamily.values v _)
      (HoareLoop4LoopFamily.context_values c v _ hv) h htp q).mpr
      (by change q < v "cb" ∨ (v "cb" + v "W4" * stepSize v ≤ q ∧ q < v "dim"); omega)
  · rintro ⟨hlo, hhi⟩ ⟨p, _, hmem⟩
    have hm := (out_wires_memL F _ (HoareLoop4LoopFamily.values v p)
      (HoareLoop4LoopFamily.context_values c v p hv) h htp q).mp hmem
    change q < v "cb" ∨ (v "cb" + v "W4" * stepSize v ≤ q ∧ q < v "dim") at hm
    omega

theorem accumulator_eq_prefix' (F : Nat) (c : Ctx) (T : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : T.At c) (p : HoareLoop4Family.Index)
    (hp : p ∈ rowIdx v) :
    ∀ j, accumulator T v p j =
      prefixAccumulator (fuel F v) (HoareLoop4LoopFamily.context c p)
        (HoareLoop4LoopFamily.values v p) j
  | 0 => by
    exact (HoareLoop4Admission.prefix_accumulator_zero (fuel F v)
      (HoareLoop4LoopFamily.context c p) (HoareLoop4LoopFamily.values v p)
      ((mem_rowIdx v p).mp hp).2.2).symm
  | j + 1 => by
    have hc := HoareLoop4StepContract.contribution_value F
      (HoareLoop4Admission.stepCtx (HoareLoop4LoopFamily.context c p)
        (HoareLoop4LoopFamily.values v p) j 0)
      (stepValues (HoareLoop4LoopFamily.values v p) j 0)
      (HoareLoop4Admission.step_values _ _ j 0
        (HoareLoop4LoopFamily.context_values c v p hv)) T hT
    change SExpr.evalF gDefs (fuel F v)
        (HoareLoop4Admission.stepCtx (HoareLoop4LoopFamily.context c p)
          (HoareLoop4LoopFamily.values v p) j 0)
        HoareLoop4Admission.lookupBody = (HoareLoop4StepContract.contribution T
          (stepValues v j 0) p.2.1 : ℂ) at hc
    rw [HoareLoop4Admission.lookup_step_context] at hc
    have hs := HoareLoop4Admission.prefix_accumulator_succ
      (fuel F v) (HoareLoop4LoopFamily.context c p) (HoareLoop4LoopFamily.values v p) j
    rw [hc, toN_natCast] at hs
    simpa only [accumulator, accumulator_eq_prefix' F c T v hv hT p hp j] using! hs

theorem in_vectorL (F : Nat) (c : Ctx) (T : Tables) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : LoopGuard v) (htp : 0 < v "trunc") :
    Ket.toVec gDefs F c (v "dim") loopInKet = ∑ p ∈ rowIdx v, rowAmp c v p •
      f_to_vec (v "dim") (pLab v p (accumulator T v p 0)) := by
  rw [loopInKet, familyL_vector F c v hv _ rfl]
  refine Finset.sum_congr rfl (fun p hp ↦ ?_)
  obtain ⟨hz, _, _⟩ := (mem_rowIdx v p).mp hp
  have hc := HoareLoop4LoopFamily.context_values c v p hv
  rw [in_basisL F _ (HoareLoop4LoopFamily.values v p) hc h htp p.1 (hc "z") hz]
  rfl

theorem out_vectorL (F : Nat) (c : Ctx) (T : Tables) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : LoopGuard v) (htp : 0 < v "trunc") (hT : T.At c) :
    Ket.toVec gDefs (fuel F v) c (v "dim") loopOutKet = ∑ p ∈ rowIdx v, rowAmp c v p •
      f_to_vec (v "dim") (pLab v p (accumulator T v p (v "W4"))) := by
  rw [loopOutKet, familyL_vector (fuel F v) c v hv _ rfl]
  refine Finset.sum_congr rfl (fun p hp ↦ ?_)
  obtain ⟨hz, _, _⟩ := (mem_rowIdx v p).mp hp
  have hc := HoareLoop4LoopFamily.context_values c v p hv
  rw [out_basisL (fuel F v) _ (HoareLoop4LoopFamily.values v p) hc h htp p.1 (hc "z") hz,
    ← accumulator_eq_prefix' F c T v hv hT p hp]
  rfl

/-! ### The framed parent row -/

theorem loop_blockAt (F : Nat) (cc : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (v s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cc)
    (hr : SProp'.holds gDefs (fuel F v) cc gL4Req.requires) (hi : v "i" < v "P") :
    BlockAt gL4Req gDefs (fuel F v) cc (v "dim") (HoareLoop4LoopLowering.command v aenv tb) := by
  have hg := HoareLoop4LoopAdmission.guard_of_requires F cc v hv hr
  have htp := HoareLoop4LoopAdmission.trunc_pos_of_requires F cc v hv hr (arrAt aenv "Tanf") ht T hT
  intro ρ hρ
  rw [loop_framed_assumes] at hρ
  rw [loop_framed_ensures]
  change satisfiesKetStab gDefs _ cc _ loopInKet ρ at hρ
  change satisfiesKetStab gDefs _ cc _ loopOutKet
    (c_eval (HoareLoop4LoopLowering.command v aenv tb) ρ)
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (in_restL _ cc v hv hg htp),
    in_vectorL _ cc T v hv hg htp,
    ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [out_restL _ cc v hv hg htp, out_vectorL F cc T v hv hg htp hT, ← superOf_eq_ket, hρ,
    command_trips]
  exact tripsL F cc v aenv tb hv ht hb T hT hr hi (rowIdx v) (rowAmp cc v) id (fun p hp ↦ hp)
    (v "W4") le_rfl

theorem loop_block (F : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (ht : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cRow) :
    Block gL4Req gDefs (fuel F v) cRow (v "dim") (HoareLoop4LoopLowering.command v aenv tb) := by
  unfold Block
  rw [HoareLoop4LoopCells.binders_shape]
  intro i hi α hr
  have hv' := bind_values cRow v hv "i" i
  have hP : i < v "P" := by
    rwa [valN_toN (valN_var _ _ _ _ _ (hv "P"))] at hi
  exact loop_blockAt F _ (Symbolic.Env.update v "i" i) aenv tb (fun s ↦ hv' s) ht hb T hT hr
    (by simpa [Symbolic.Env.update] using! hP)

/-- The framed `gLoop4` source row at the lowered loop, from the framed step row at
every trip; no callee premise. -/
theorem loop_source_row (F : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (ht : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cRow) :
    SourceRow gL4Req gDefs (fuel F v) cRow (v "dim")
      (HoareLoop4LoopLowering.command v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr (loop_block F cRow v aenv tb hv ht hb T hT)

#verify_clean zr_high
#verify_clean lab0_step_zr
#verify_clean outLab_canon_sp
#verify_clean tripsL
#verify_clean familyL_vector
#verify_clean in_basisL
#verify_clean out_basisL
#verify_clean in_restL
#verify_clean out_restL
#verify_clean accumulator_eq_prefix'
#verify_clean loop_blockAt
#verify_clean loop_block
#verify_clean loop_source_row

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
