import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3TopTail
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3TopParse
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3SwapUse

/-!
# Coherent gUnloop3 row from its callees' parsed rows

This module proves the coherent `gUnloop3` row at the lowered unit, from its callees' parsed rows: the rounds'
row (read by `rsR_members`, its `requires` rebuilt from the top's) on the top's family (`tp_stage1`), then the
tail (its callee rows and inline readout gates, `tail_pair`) as one retained-marginal stage whose admission is
blind to the rounds' record region (`tp_family`). `tp_block` and `tp_source_row` give the row over its parsed
binders and at the lowered unit, and `tp_source_row_closed` from its callees' parsed rows alone.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphSupport (Supported)
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth relW)
open HoareLoop4LawNumeric (bindValues bind_values)
open HoareAddNoCarryCoherent (recs mem_recs)

/-- The top row's evaluation fuel. -/
def tpFuel (F : Nat) (v : String → Nat) : Nat := rsFuel F v

theorem tp_superOf_pairs {ι : Type} (dim : Nat) (S : Finset ι) (a : ι → ℂ)
    (lab : ι → Nat → Bool) :
    superOf dim S a lab =
      ∑ p ∈ S ×ˢ S, (a p.1 * star (a p.2)) • outerOf dim (lab p.1) (lab p.2) := by
  unfold superOf
  rw [Finset.sum_product]

section fam
variable (F : Nat) (c : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (w s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
  (hS : ∀ w', RdGeo w' → SwapRow w')
  (N : TopNum T w (arrAt aenv "Tanf") tb)
include F hv ht hb hTa hS N

/-- Stage 1: the rounds' row on the top's family, its record region forgotten. -/
theorem tp_stage1 (a : Nat × Nat → ℂ) :
    forgetRest (w "dim") (recs (w "cb") (allW w))
      (c_eval (HoareUnloop3RoundsLowering.command w aenv tb)
        (superOf (w "dim") (S0R w) a (fun p ↦ tpIn T w p.1 p.2))) =
    forgetRest (w "dim") (recs (w "cb") (allW w))
      (superOf (w "dim") (S0R w) (fun p ↦ a p * sgnS T w p.2)
        (fun p ↦ rsOut T w (zT w p.1) p.2)) := by
  have mem (p : Nat × Nat) (hp : p ∈ S0R w) : (zT w p.1, p.2) ∈ S0R w := by
    simp only [S0R, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨zT_lt w p.1, hp.2⟩
  have key : ∀ x ∈ S0R w ×ˢ S0R w,
      c_eval (resetChain (w "dim") (recs (w "cb") (allW w)))
        (c_eval (HoareUnloop3RoundsLowering.command w aenv tb) ((a x.1 * star (a x.2)) •
          outerOf (w "dim") (tpIn T w x.1.1 x.1.2) (tpIn T w x.2.1 x.2.2))) =
      c_eval (resetChain (w "dim") (recs (w "cb") (allW w)))
        ((a x.1 * sgnS T w x.1.2 * star (a x.2 * sgnS T w x.2.2)) •
          outerOf (w "dim") (rsOut T w (zT w x.1.1) x.1.2) (rsOut T w (zT w x.2.1) x.2.2)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have e2 : outerOf (w "dim") (tpIn T w x.1.1 x.1.2) (tpIn T w x.2.1 x.2.2) =
        outerOf (w "dim") (rsIn T w (zT w x.1.1) x.1.2) (rsIn T w (zT w x.2.1) x.2.2) :=
      outerOf_congr _ _ _ _ (tpIn_eq w _ tb N x.1.1 x.1.2) (tpIn_eq w _ tb N x.2.1 x.2.2)
    have e1 : forgetRest (w "dim") (recs (w "cb") (allW w))
        (c_eval (HoareUnloop3RoundsLowering.command w aenv tb)
          (outerOf (w "dim") (rsIn T w (zT w x.1.1) x.1.2) (rsIn T w (zT w x.2.1) x.2.2))) =
        forgetRest (w "dim") (recs (w "cb") (allW w)) ((sgnS T w x.1.2 * star (sgnS T w x.2.2)) •
          outerOf (w "dim") (rsOut T w (zT w x.1.1) x.1.2) (rsOut T w (zT w x.2.1) x.2.2)) :=
      rsR_members F c w aenv tb hv ht hb T hTa hS N.rs (zT w x.1.1, x.1.2)
        (zT w x.2.1, x.2.2) (mem x.1 hx1) (mem x.2 hx2)
    rw [c_eval_smul, c_eval_smul, e2]
    change (a x.1 * star (a x.2)) • forgetRest (w "dim") (recs (w "cb") (allW w))
      (c_eval (HoareUnloop3RoundsLowering.command w aenv tb) _) = _
    rw [e1]
    change _ • c_eval (resetChain (w "dim") _) _ = c_eval (resetChain (w "dim") _) _
    rw [c_eval_smul, c_eval_smul, smul_smul, star_mul']
    congr 1
    ring
  rw [tp_superOf_pairs, tp_superOf_pairs]
  change c_eval (resetChain (w "dim") _) (c_eval _ _) = c_eval (resetChain (w "dim") _) _
  rw [c_eval_finset_sum, c_eval_finset_sum, c_eval_finset_sum]
  exact Finset.sum_congr rfl key

/-- The whole top on its family: the rounds' stage, then the tail as one stage whose admission
is blind to the rounds' record region. -/
theorem tp_family (a : Nat × Nat → ℂ) :
    forgetRest (w "dim") (tailRecs w ++ recs (w "cb") (allW w))
      (c_eval (HoareUnloop3TopLowering.command w aenv tb)
        (superOf (w "dim") (S0R w) a (fun p ↦ tpIn T w p.1 p.2))) =
    forgetRest (w "dim") (tailRecs w ++ recs (w "cb") (allW w))
      (superOf (w "dim") (S0R w) (fun p ↦ a p * sgnS T w p.2) (fun p ↦ tpOut T w p.1 p.2)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    top_all w _ tb N
  have hAT : allW w + (2 * w "ell" + 2 + 2 * relW w) = topW w := rfl
  have hdim : w "recBase" ≤ w "dim" := by omega
  set K := recs (w "cb") (allW w) with hK
  have inK (q : Nat) : q ∈ K ↔ w "cb" ≤ q ∧ q < w "cb" + allW w := by
    rw [hK, mem_recs]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro h; exact ⟨q - w "cb", by omega, by omega⟩
  have inT (q : Nat) : q ∈ tailRecs w ↔ w "cb" + allW w ≤ q ∧
      q < w "cb" + allW w + (2 * w "ell" + 2 + 2 * relW w) := by
    rw [tailRecs, mem_recs, a17]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro h; exact ⟨q - (w "cb" + allW w), by omega, by omega⟩
  have hKd : ∀ q ∈ K, q < w "dim" := fun q hq ↦ by have := (inK q).mp hq; omega
  have hTd : ∀ q ∈ tailRecs w, q < w "dim" := fun q hq ↦ by have := (inT q).mp hq; omega
  -- the tail's admission, blind to the rounds' region
  let Adm : (Nat → Bool) → Prop := fun f ↦ ∃ d, TailIn T w f d
  have offK (q : Nat) (h : q < w "cb" ∨ w "cb" + allW w ≤ q) : q ∉ K := fun hm ↦ by
    have := (inK q).mp hm; omega
  have hAdm : ∀ f f', (∀ q, q < w "dim" → q ∉ K → f q = f' q) → Adm f → Adm f' := by
    rintro f f' hag ⟨d, hd⟩
    refine ⟨d, ⟨fun k hk ↦ ?_, fun q hq1 hq2 ↦ ?_, fun t ht ↦ ?_, fun j hj ↦ ?_, fun t ht ↦ ?_,
      fun k hk ↦ ?_⟩⟩
    · rw [← hag _ (by omega) (offK _ (Or.inl (by omega)))]; exact hd.rail k hk
    · rw [a17] at hq1 hq2
      rw [← hag _ (by omega) (offK _ (Or.inr (by omega)))]
      exact hd.recs q (by rw [a17]; omega) (by rw [a17]; omega)
    · rw [← hag _ (by omega) (offK _ (Or.inl (by omega)))]; exact hd.addr t ht
    · rw [← hag _ (by omega) (offK _ (Or.inl (by omega)))]; exact hd.pp j hj
    · rw [← hag _ (by omega) (offK _ (Or.inl (by omega)))]; exact hd.dlog t ht
    · rw [← hag _ (by omega) (offK _ (Or.inl (by omega)))]; exact hd.res k hk
  have hsep : ∀ x y, x < w "ell" + 1 → y < w "ell" + 1 →
      w "resBase" + 1 + 3 * x ≠ HoareUnloop3TopLowering.base w + w "ell" + 1 + y := by
    intro x y hx hy; omega
  have brAt (f : Nat → Bool) (q : Nat) :
      brX w 0 f q = if ∃ k < w "ell" + 1, q = w "resBase" + 1 + 3 * k then false
        else if ∃ k < w "ell" + 1, q = HoareUnloop3TopLowering.base w + w "ell" + 1 + k then false
        else f q := by
    by_cases hd : ∃ k < w "ell" + 1, q = w "resBase" + 1 + 3 * k
    · obtain ⟨k, hk, rfl⟩ := hd
      rw [if_pos ⟨k, hk, rfl⟩, brX, HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by decide)
        hsep k hk]
    rw [if_neg hd]
    by_cases hr : ∃ k < w "ell" + 1, q = HoareUnloop3TopLowering.base w + w "ell" + 1 + k
    · obtain ⟨k, hk, rfl⟩ := hr
      rw [if_pos ⟨k, hk, rfl⟩, brX, HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk,
        Nat.zero_testBit]
    rw [if_neg hr]
    push Not at hd hr
    rw [brX, HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd hr]
  have hkeep : ∀ f, Adm f → ∀ q ∈ K, brX w 0 f q = f q := by
    intro f _ q hq
    have := (inK q).mp hq
    rw [brAt, if_neg (by rintro ⟨k, hk, rfl⟩; omega), if_neg (by rintro ⟨k, hk, rfl⟩; omega)]
  have hpi : ∀ f f', Adm f → Adm f' → (∀ q, q < w "dim" → q ∉ K → f q = f' q) →
      ∀ q, q < w "dim" → q ∉ K → brX w 0 f q = brX w 0 f' q := by
    intro f f' _ _ hag q hq hn
    rw [brAt, brAt, hag q hq hn]
  have rows : ∀ f g, Adm f → Adm g →
      forgetRest (w "dim") (tailRecs w ++ K) (c_eval (tailCmd w tb) (outerOf (w "dim") f g)) =
        forgetRest (w "dim") (tailRecs w ++ K)
          (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
            outerOf (w "dim") (brX w 0 f) (brX w 0 g)) := by
    rintro f g ⟨d, hf⟩ ⟨d', hg⟩
    rw [forgetRest_append, forgetRest_append, tail_pair F c w _ tb hb N f g d d' hf hg]
    simp only [star_one, mul_one, one_smul]
  -- stage 1, and the support it leaves
  have st1 := tp_stage1 F c w aenv tb hv ht hb T hTa hS N a
  set sigma := c_eval (HoareUnloop3RoundsLowering.command w aenv tb)
    (superOf (w "dim") (S0R w) a (fun p ↦ tpIn T w p.1 p.2)) with hsig
  have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (superOf_psd _ _ _)
  have hlab : ∀ x ∈ S0R w, Adm (rsOut T w (zT w x.1) x.2) :=
    fun x _ ↦ ⟨x.2, tail_in w _ tb N x.1 x.2⟩
  have hsup : Supported Adm sigma := supported_of_family_off K hKd Adm hAdm sigma hpos (S0R w)
    _ _ st1 hlab
  have st2 := fam_stage1 K (tailRecs w) hKd hTd Adm hAdm (tailCmd w tb) (fun _ ↦ 1) (brX w 0)
    hkeep hpi (fun _ _ _ _ _ ↦ rfl) rows sigma hsup (S0R w) _ _ hlab st1
  have hcmd : HoareUnloop3TopLowering.command w aenv tb =
      .useq (HoareUnloop3TopLowering.roundsCmd w aenv tb) (tailCmd w tb) := rfl
  rw [hcmd, c_eval_useq]
  change forgetRest _ _ (c_eval (tailCmd w tb) sigma) = _
  rw [st2]
  congr 1
  apply superOf_congr2
  · intro x _; simp only [mul_one]
  · intro x _ q hq; exact tpOut_eq w _ tb N x.1 x.2 q hq

end fam

#verify_clean tp_stage1
#verify_clean tp_family

/-- The coherent `gUnloop3` row at one binder context. -/
theorem tp_blockAt (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (w s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At cc)
    (hS : ∀ w', RdGeo w' → SwapRow w')
    (hr : SProp'.holds l3Defs (tpFuel F w) cc draftTop.requires) :
    BlockAt draftTop l3Defs (tpFuel F w) cc (w "dim")
      (HoareUnloop3TopLowering.command w aenv tb) := by
  have N := top_num (F + 2 * w "W3a" + 2 * w "W3b" + 31) cc w (arrAt aenv "Tanf") tb hv ht hb
    T hTa hr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    top_all w _ tb N
  have htop0 : CWFN w + L4WN w ≤ w "cb" := by have := N.rs.top; omega
  have hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3") :=
    le_trans N.rs.p_le (Nat.pow_le_pow_right (by norm_num) N.rs.ell_le)
  have hp1 : 1 < T.pr (w "i") := by have := N.rs.p_two; omega
  set G := tpFuel F w - 1 with hGdef
  have hG : tpFuel F w = G + 1 := by
    rw [hGdef]; unfold tpFuel rsFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  have hGF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ G := by
    rw [hGdef]; unfold tpFuel rsFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  intro ρ hρ
  rw [tp_assumes] at hρ
  rw [tp_ensures]
  change satisfiesKetStab l3Defs _ cc _ tpInKet ρ at hρ
  change satisfiesKetStab l3Defs _ cc _ tpOutKet
    (c_eval (HoareUnloop3TopLowering.command w aenv tb) ρ)
  rw [hG] at hρ ⊢
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (tp_in_rest G cc w hv a3 htop0 T hTa hp1 hcap hGF),
    tp_in_vector G cc w hv a3 htop0 T hTa hp1 hcap hGF, ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [tp_out_vector G cc w hv a3 htop0 T hTa hp1 hcap hGF, ← superOf_eq_ket, hρ]
  dsimp only
  have hsub : ∀ q ∈ tailRecs w ++ recs (w "cb") (allW w),
      q ∈ restWires (w "dim") (Ket.wires l3Defs (G + 1) cc tpOutKet) := by
    intro q hq
    have hr' : w "cb" ≤ q ∧ q < w "cb" + topW w := by
      rcases List.mem_append.mp hq with h | h
      · rw [tailRecs, mem_recs, a17] at h
        obtain ⟨k, hk, rfl⟩ := h
        unfold topW; omega
      · rw [mem_recs] at h
        obtain ⟨k, hk, rfl⟩ := h
        unfold topW; omega
    exact tp_out_region G cc w hv a3 htop0 T hTa hp1 hcap hGF _ tb N q hr'.1 hr'.2
  have hfit : ∀ q ∈ tailRecs w ++ recs (w "cb") (allW w), q < w "dim" := by
    intro q hq
    have := hsub q hq
    unfold restWires at this
    exact List.mem_range.mp (List.mem_filter.mp this).1
  rw [← forgetRest_absorb_subset _ _ _ hsub hfit,
    tp_family F cc w aenv tb hv ht hb T hTa hS N, forgetRest_absorb_subset _ _ _ hsub hfit]

/-- The coherent `gUnloop3` row over its parsed binders `∀ i ∀ rec ∀α`. -/
theorem tp_block (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
    (hS : ∀ w : String → Nat, RdGeo w → SwapRow w) :
    Block draftTop l3Defs (tpFuel F v) c (v "dim")
      (HoareUnloop3TopLowering.command v aenv tb) := by
  unfold Block
  rw [tp_binders]
  intro i _ rec _ g hr
  exact tp_blockAt F _ (bindValues (bindValues v "i" i) "rec" rec) aenv tb
    (fun s ↦ bind_values _ _ (bind_values c v hv "i" i) "rec" rec s) ht hb T (by exact hTa) hS hr

/-- The coherent `gUnloop3` source row at the lowered unit, from its callees' parsed
rows (the swap's through `hS`). -/
theorem tp_source_row (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
    (hS : ∀ w : String → Nat, RdGeo w → SwapRow w) :
    SourceRow draftTop l3Defs (tpFuel F v) c (v "dim")
      (HoareUnloop3TopLowering.command v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ tp_given).mpr (tp_block F c v aenv tb hv ht hb T hTa hS)

/-- The coherent `gUnloop3` source row from its callees' parsed rows alone. -/
theorem tp_source_row_closed (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c) :
    SourceRow draftTop l3Defs (tpFuel F v) c (v "dim")
      (HoareUnloop3TopLowering.command v aenv tb) :=
  tp_source_row F c v aenv tb hv ht hb T hTa (fun w g ↦ swapRow_of c w g)

#verify_clean tp_blockAt
#verify_clean tp_block
#verify_clean tp_source_row
#verify_clean tp_source_row_closed

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
