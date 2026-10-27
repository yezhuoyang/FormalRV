import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProductRelease
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.Examples.Lookup.SegCohGeneric
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra

/-!
# Coherent action of the parsed power-product release

This module proves the coherent action of the parsed power-product release with explicit fresh records,
reusing the release pair rule and the source body's lowering. Each release cell preserves every pair
whose ancilla holds the AND its `CZ` corrects (`release_cell_pair`); the measured sweep keeps all
address coherences while clearing the product wires and writing independent fair bits to the record
band (`measured_sweep_pair`); and the full recorded release, copy-back and reset included, acts on
arbitrary coherent pairs and finite amplitude families (`release_pair`, `release_superposition`).
`parsed_call_lower` binds this to the parsed GE2021 call (`parsed_call_superposition`), and
`release_pair_mix` and `release_superposition_mix` let earlier record mixtures pass through.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.Gidney2025.PPRelease
open FormalRV.Audit.Gidney2025.LookupPP (relAct FixesOn_relAct)
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.ResourceProof
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.ListDriver FormalRV.QParamSpec.Basis
open FormalRV.QParamSpec.BasisForget
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.QParamSpec.Hoare
open Matrix

private theorem phase_pair (dim a b : Nat) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (f g : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.controlled_Rz a b lamCZ) : BaseCom dim)
      (outerOf dim f g) =
      ((if f a && f b then (-1 : ℂ) else 1) *
        star (if g a && g b then (-1 : ℂ) else 1)) • outerOf dim f g := by
  exact conj_outerOf_of_scaledBasisAction dim
    (uc_eval (FormalRV.QParamSpec.BasisCZ.czUCom dim a b))
    (fun h => if h a && h b then (-1 : ℂ) else 1)
    (FormalRV.QParamSpec.BasisCZ.f_to_vec_cz dim a b ha hb hab) f g

/-- The current explicit-record release cell preserves every pair whose ancilla
contains the AND corrected by its CZ. The fresh record is an independent fair bit. -/
theorem release_cell_pair (dim a b q r : Nat)
    (ha : a < dim) (hb : b < dim) (hq : q < dim) (hr : r < dim)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (har : a ≠ r) (hbr : b ≠ r) (hqr : q ≠ r)
    (f g : Nat → Bool) (hfr : f r = false) (hgr : g r = false)
    (hfv : f q = (f a && f b)) (hgv : g q = (g a && g b)) :
    c_eval (relCell dim a b q r lamCZ) (outerOf dim f g) =
      (1 / 2 : ℂ) • outerOf dim (update (update f q false) r false)
        (update (update g q false) r false) +
      (1 / 2 : ℂ) • outerOf dim (update (update f q false) r true)
        (update (update g q false) r true) := by
  apply phaseRelease_pair_cancel dim q r hq hr hqr
    (Com.embedU (BaseUCom.controlled_Rz a b lamCZ))
    (fun h => if h a && h b then (-1 : ℂ) else 1)
    (phase_pair dim a b ha hb hab) f g hfr hgr
  simp only [update_neq _ _ _ _ har, update_neq _ _ _ _ hbr,
    update_neq _ _ _ _ haq, update_neq _ _ _ _ hbq, hfv, hgv]
  cases f a <;> cases f b <;> cases g a <;> cases g b <;> norm_num

private theorem clearOn_update (ws : List Nat) (r : Nat) (hr : r ∉ ws)
    (v : Bool) (f : Nat → Bool) :
    clearOn ws (update f r v) = update (clearOn ws f) r v := by
  funext w
  by_cases he : w = r
  · subst w; simp [clearOn, update, hr]
  · simp [clearOn, update, he]

private theorem release_sweep_pair {ι : Type*} (dim : Nat)
    (a b q r : ι → Nat) (L : List ι)
    (hb : ∀ c ∈ L, a c < dim ∧ b c < dim ∧ q c < dim ∧ r c < dim ∧
      a c ≠ b c ∧ a c ≠ q c ∧ b c ≠ q c)
    (hr : ∀ c ∈ L, ∀ d ∈ L, r c ≠ a d ∧ r c ≠ b d ∧ r c ≠ q d)
    (hd : L.Pairwise (fun c d => q c ≠ q d ∧ r c ≠ r d))
    (ho : L.Pairwise (fun c d => a d ≠ q c ∧ b d ≠ q c))
    (f g : Nat → Bool)
    (hf : ∀ c ∈ L, f (q c) = (f (a c) && f (b c)))
    (hg : ∀ c ∈ L, g (q c) = (g (a c) && g (b c)))
    (hfr : ∀ c ∈ L, f (r c) = false) (hgr : ∀ c ∈ L, g (r c) = false) :
    c_eval (blockProd (fun c => relCell dim (a c) (b c) (q c) (r c) lamCZ) L)
      (outerOf dim f g) =
      (1 / 2 : ℂ) ^ L.length • mix dim (L.map r)
        (outerOf dim (clearOn (L.map q) f) (clearOn (L.map q) g)) := by
  induction L generalizing f g with
  | nil => simp only [blockProd, List.foldl_nil, c_eval, List.length_nil, pow_zero,
      List.map_nil, clearOn_nil, mix_nil, one_smul]
  | cons c L ih =>
      have hc : c ∈ c :: L := List.mem_cons_self ..
      have hm : ∀ d ∈ L, d ∈ c :: L := fun d h => List.mem_cons_of_mem c h
      obtain ⟨ha, hb', hq, hr', hab, haq, hbq⟩ := hb c hc
      obtain ⟨hdh, hdt⟩ := List.pairwise_cons.mp hd
      obtain ⟨hoh, hot⟩ := List.pairwise_cons.mp ho
      have hrself := hr c hc c hc
      have hrec : r c ∉ L.map q := by
        intro h
        obtain ⟨d, hdl, he⟩ := List.mem_map.mp h
        exact (hr c hc d (hm d hdl)).2.2 he.symm
      have hrall : r c ∉ (c :: L).map q := by
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨hrself.2.2, hrec⟩
      have ih' (v : Bool) :
          c_eval (blockProd (fun c => relCell dim (a c) (b c) (q c) (r c) lamCZ) L)
            (outerOf dim (update (update f (q c) false) (r c) v)
              (update (update g (q c) false) (r c) v)) =
          (1 / 2 : ℂ) ^ L.length • mix dim (L.map r)
            (outerOf dim
              (update (clearOn ((c :: L).map q) f) (r c) v)
              (update (clearOn ((c :: L).map q) g) (r c) v)) := by
        rw [ih (fun d h => hb d (hm d h))
          (fun d h e he => hr d (hm d h) e (hm e he)) hdt hot]
        · simp only [clearOn_update _ _ hrec, clearOn_cons, List.map_cons]
        · intro d h
          have hdr := hr c hc d (hm d h)
          have hdd := hdh d h
          have hod := hoh d h
          simpa only [update_neq _ _ _ _ (Ne.symm hdr.2.2),
            update_neq _ _ _ _ (Ne.symm hdr.1), update_neq _ _ _ _ (Ne.symm hdr.2.1),
            update_neq _ _ _ _ (Ne.symm hdd.1), update_neq _ _ _ _ hod.1,
            update_neq _ _ _ _ hod.2] using hf d (hm d h)
        · intro d h
          have hdr := hr c hc d (hm d h)
          have hdd := hdh d h
          have hod := hoh d h
          simpa only [update_neq _ _ _ _ (Ne.symm hdr.2.2),
            update_neq _ _ _ _ (Ne.symm hdr.1), update_neq _ _ _ _ (Ne.symm hdr.2.1),
            update_neq _ _ _ _ (Ne.symm hdd.1), update_neq _ _ _ _ hod.1,
            update_neq _ _ _ _ hod.2] using hg d (hm d h)
        · intro d h
          simpa only [update_neq _ _ _ _ (Ne.symm (hdh d h).2),
            update_neq _ _ _ _ (hr d (hm d h) c hc).2.2] using hfr d (hm d h)
        · intro d h
          simpa only [update_neq _ _ _ _ (Ne.symm (hdh d h).2),
            update_neq _ _ _ _ (hr d (hm d h) c hc).2.2] using hgr d (hm d h)
      rw [at_state (blockProd_cons _ c L) (outerOf dim f g)]
      change c_eval (blockProd _ L) (c_eval (relCell dim (a c) (b c) (q c) (r c) lamCZ)
        (outerOf dim f g)) = _
      rw [release_cell_pair dim (a c) (b c) (q c) (r c) ha hb' hq hr' hab haq hbq
        (Ne.symm hrself.1) (Ne.symm hrself.2.1) (Ne.symm hrself.2.2)
        f g (hfr c hc) (hgr c hc) (hf c hc) (hg c hc)]
      rw [c_eval_add, c_eval_smul, c_eval_smul, ih' false, ih' true]
      have hfc : clearOn ((c :: L).map q) f (r c) = false := by
        simp only [clearOn, if_neg hrall, hfr c hc]
      have hgc : clearOn ((c :: L).map q) g (r c) = false := by
        simp only [clearOn, if_neg hrall, hgr c hc]
      have h0f : update (clearOn ((c :: L).map q) f) (r c) false =
          clearOn ((c :: L).map q) f := by
        simpa only [hfc] using update_self (clearOn ((c :: L).map q) f) (r c)
      have h0g : update (clearOn ((c :: L).map q) g) (r c) false =
          clearOn ((c :: L).map q) g := by
        simpa only [hgc] using update_self (clearOn ((c :: L).map q) g) (r c)
      have hx : outerOf dim (update (clearOn ((c :: L).map q) f) (r c) true)
          (update (clearOn ((c :: L).map q) g) (r c) true) =
          xConj dim (r c) (outerOf dim (clearOn ((c :: L).map q) f)
            (clearOn ((c :: L).map q) g)) := by
        rw [xConj_outerOf dim (r c) hr', hfc, hgc, Bool.not_false]
      rw [h0f, h0g, hx, mix_xConj, List.length_cons]
      simp only [List.map_cons, mix_cons, pow_succ]
      simp only [smul_smul, ← smul_add, mul_comm]

private theorem ppUpto_stable (av S n k : Nat) (hS : S < 2 ^ n) (hn : n ≤ k) :
    ppUpto av S k = ppUpto av S n := by
  induction k, hn using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
      rw [ppUpto_lt av S k (hS.trans_le (Nat.pow_le_pow_right (by omega) hnk)), ih]

/-- The parsed power-product value supplies every AND relation used by release,
including products with additional high address bits outside the selected mask. -/
theorem ppUpto_release_bit (av S i k : Nat) (hS : S < 2 ^ i) (hik : i < k) :
    ppUpto av (S + 2 ^ i) k = (ppUpto av S k && av.testBit i) := by
  have hsum : S + 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  rw [ppUpto_stable av (S + 2 ^ i) (i + 1) k hsum (by omega),
    ppUpto_add_two_pow av S i hS, ppUpto_stable av S i k hS (by omega)]

private def cells (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap (fun i => (List.range (relW k i)).map (fun s => (i, s)))

private theorem mem_cells (k : Nat) (p : Nat × Nat) :
    p ∈ cells k ↔ p.1 < k ∧ p.2 < relW k p.1 := by
  rcases p with ⟨i, s⟩
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, t, ht, rfl, rfl⟩; exact ⟨hj, ht⟩
  · rintro ⟨hi, hs⟩; exact ⟨i, hi, s, hs, rfl, rfl⟩

private theorem cells_order (k : Nat) :
    (cells k).Pairwise (fun p p' => p.1 < p'.1 ∨ (p.1 = p'.1 ∧ p.2 < p'.2)) := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · exact List.pairwise_map.mpr
      (List.Pairwise.imp (fun {_ _} h => Or.inr ⟨rfl, h⟩) List.pairwise_lt_range)
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro i j hij p hp p' hp'
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp'
    exact Or.inl hij

private theorem wsum_mono (w : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    wsum w a ≤ wsum w b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => change wsum w a ≤ wsum w b + w b; omega

private theorem cells_record_list (k cb : Nat) :
    (cells k).map (fun p => cb + wsum (relW k) p.1 + p.2) =
      (List.range (wsum (relW k) k)).map (fun j => cb + j) := by
  have h : ∀ m, ((List.range m).flatMap
      (fun i => (List.range (relW k i)).map (fun s => (i, s)))).map
        (fun p => cb + wsum (relW k) p.1 + p.2) =
      (List.range (wsum (relW k) m)).map (fun j => cb + j) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.map_append, List.map_map]
        rw [ih]
        change _ = (List.range (wsum (relW k) m + relW k m)).map (fun j => cb + j)
        rw [List.range_add, List.map_append, List.map_map]
        simp only [Function.comp_def, Nat.add_assoc]
  exact h k

private def cellLo (pp : Nat) (p : Nat × Nat) : Nat := pp + (1 + p.2)
private def cellHi (k ab : Nat) (p : Nat × Nat) : Nat := ab + (k - 1 - p.1)
private def cellQ (k pp : Nat) (p : Nat × Nat) : Nat := pp + (1 + p.2) + 2 ^ (k - 1 - p.1)
private def cellR (k cb : Nat) (p : Nat × Nat) : Nat := cb + wsum (relW k) p.1 + p.2

private theorem cell_ranges (k ab pp : Nat) (hsep : ab + k ≤ pp)
    (p : Nat × Nat) (hp : p ∈ cells k) :
    cellHi k ab p < pp ∧ pp < cellLo pp p ∧
      cellLo pp p < pp + 2 ^ (k - 1 - p.1) ∧
      pp + 2 ^ (k - 1 - p.1) < cellQ k pp p ∧
      cellQ k pp p < pp + 2 ^ (k - 1 - p.1 + 1) ∧
      cellQ k pp p < pp + 2 ^ k := by
  obtain ⟨hi, hs⟩ := (mem_cells k p).mp hp
  have hm : k - 1 - p.1 < k := by omega
  have hpow := Nat.pow_le_pow_right (n := (2 : Nat)) (by omega) (show k - 1 - p.1 + 1 ≤ k by omega)
  have htwo : 2 ^ (k - 1 - p.1 + 1) = 2 ^ (k - 1 - p.1) * 2 := Nat.pow_succ ..
  simp only [relW] at hs
  simp only [cellHi, cellLo, cellQ]
  omega

private theorem cell_record_range (k cb : Nat) (p : Nat × Nat) (hp : p ∈ cells k) :
    cb ≤ cellR k cb p ∧ cellR k cb p < cb + wsum (relW k) k := by
  obtain ⟨hi, hs⟩ := (mem_cells k p).mp hp
  have hw := wsum_mono (relW k) (show p.1 + 1 ≤ k by omega)
  change wsum (relW k) p.1 + relW k p.1 ≤ wsum (relW k) k at hw
  simp only [cellR]
  omega

private theorem cells_layout (dim k ab pp cb : Nat)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim) :
    (∀ c ∈ cells k,
      cellLo pp c < dim ∧ cellHi k ab c < dim ∧ cellQ k pp c < dim ∧ cellR k cb c < dim ∧
      cellLo pp c ≠ cellHi k ab c ∧ cellLo pp c ≠ cellQ k pp c ∧ cellHi k ab c ≠ cellQ k pp c) ∧
    (∀ c ∈ cells k, ∀ d ∈ cells k,
      cellR k cb c ≠ cellLo pp d ∧ cellR k cb c ≠ cellHi k ab d ∧ cellR k cb c ≠ cellQ k pp d) ∧
    (cells k).Pairwise (fun c d => cellQ k pp c ≠ cellQ k pp d ∧ cellR k cb c ≠ cellR k cb d) ∧
    (cells k).Pairwise (fun c d => cellLo pp d ≠ cellQ k pp c ∧ cellHi k ab d ≠ cellQ k pp c) := by
  have hpair : (cells k).Pairwise (fun c d =>
      (cellQ k pp c ≠ cellQ k pp d ∧ cellR k cb c ≠ cellR k cb d) ∧
      (cellLo pp d ≠ cellQ k pp c ∧ cellHi k ab d ≠ cellQ k pp c)) := by
    refine List.Pairwise.imp_of_mem ?_ (cells_order k)
    intro c d hc hd horder
    have hcr := cell_ranges k ab pp hsep c hc
    have hdr := cell_ranges k ab pp hsep d hd
    obtain ⟨hci, hcs⟩ := (mem_cells k c).mp hc
    obtain ⟨hdi, hds⟩ := (mem_cells k d).mp hd
    have hle : c.1 ≤ d.1 := by rcases horder with h | ⟨h, _⟩ <;> omega
    have hheight : k - 1 - d.1 ≤ k - 1 - c.1 := by omega
    have hpow := Nat.pow_le_pow_right (n := (2 : Nat)) (by omega) hheight
    have hoff : cellLo pp d ≠ cellQ k pp c ∧ cellHi k ab d ≠ cellQ k pp c := by omega
    refine ⟨?_, hoff⟩
    rcases horder with hij | ⟨hij, hs⟩
    · have hheight' : k - 1 - d.1 + 1 ≤ k - 1 - c.1 := by omega
      have hpow' := Nat.pow_le_pow_right (n := (2 : Nat)) (by omega) hheight'
      have hw := wsum_mono (relW k) (show c.1 + 1 ≤ d.1 by omega)
      change wsum (relW k) c.1 + relW k c.1 ≤ wsum (relW k) d.1 at hw
      constructor
      · omega
      · simp only [cellR]; omega
    · constructor
      · simp only [cellQ, hij]; omega
      · simp only [cellR, hij]; omega
  refine ⟨?_, ?_, List.Pairwise.imp (fun h => h.1) hpair,
    List.Pairwise.imp (fun h => h.2) hpair⟩
  · intro c hc
    have hq := cell_ranges k ab pp hsep c hc
    have hr := cell_record_range k cb c hc
    have hpow : 0 < (2 : Nat) ^ (k - 1 - c.1) := Nat.two_pow_pos _
    simp only [cellQ, cellLo] at *
    omega
  · intro c hc d hd
    have hq := cell_ranges k ab pp hsep d hd
    have hr := cell_record_range k cb c hc
    have hpow : 0 < (2 : Nat) ^ (k - 1 - d.1) := Nat.two_pow_pos _
    simp only [cellQ, cellLo] at *
    omega

private theorem clearOn_fold {ι : Type*} (q : ι → Nat) (L : List ι) (f : Nat → Bool) :
    clearOn (L.map q) f = L.foldl (fun h c => update h (q c) false) f := by
  induction L generalizing f with
  | nil => exact clearOn_nil f
  | cons c L ih =>
      rw [List.map_cons, ← clearOn_cons, ih, List.foldl_cons]

private theorem clear_cells_action (k pp : Nat) (f : Nat → Bool) :
    clearOn ((cells k).map (cellQ k pp)) f = actFold (relInnerAct pp k) k f := by
  rw [clearOn_fold, cells, List.foldl_flatMap,
    FormalRV.Audit.Gidney2025.TableLoop.actFold_eq_foldl]
  apply List.foldl_ext
  intro h i hi
  simp only [List.foldl_map, relInnerAct, cellQ]
  exact (FormalRV.Audit.Gidney2025.TableLoop.actFold_eq_foldl
    (fun s g => update g (pp + (1 + s) + 2 ^ (k - 1 - i)) false) (relW k i) h).symm

/-- The actual trailing CX copy-back and X reset act without relative phases on
arbitrary pairs. No basis-density lifting assumption is used. -/
theorem undo_pair (dim k ab pp : Nat) (hsep : ab + k ≤ pp)
    (hpp : pp + 2 ^ k ≤ dim) (f g : Nat → Bool) :
    c_eval (relUndo dim k ab pp) (outerOf dim f g) =
      outerOf dim (relUndoAll k ab pp f) (relUndoAll k ab pp g) := by
  have hp : pp < dim := by have := Nat.two_pow_pos k; omega
  have hl : ∀ m, m ≤ k →
      c_eval ((List.range m).foldl
        (fun C i => Com.useq C (Com.embedU (BaseUCom.CNOT (ab + i) (pp + 2 ^ i))))
          Com.cskip) (outerOf dim f g) =
        outerOf dim (actFold (relUndoAct ab pp) m f) (actFold (relUndoAct ab pp) m g) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        have hm' : m < k := by omega
        have hmpos : 0 < (2 : Nat) ^ m := Nat.two_pow_pos m
        have h2 : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by omega) hm'
        rw [List.range_succ, List.foldl_append]
        change c_eval (Com.embedU (BaseUCom.CNOT (ab + m) (pp + 2 ^ m)))
          (c_eval ((List.range m).foldl
            (fun C i => Com.useq C (Com.embedU (BaseUCom.CNOT (ab + i) (pp + 2 ^ i))))
              Com.cskip) (outerOf dim f g)) = _
        rw [ih (by omega)]
        simpa only [actFold, relUndoAct, one_smul] using
          embedU_CNOT_pair dim (ab + m) (pp + 2 ^ m) (by omega) (by omega) (by omega)
            (actFold (relUndoAct ab pp) m f) (actFold (relUndoAct ab pp) m g)
  change c_eval (Com.embedU (BaseUCom.X pp))
    (c_eval ((List.range k).foldl
      (fun C i => Com.useq C (Com.embedU (BaseUCom.CNOT (ab + i) (pp + 2 ^ i))))
        Com.cskip) (outerOf dim f g)) = _
  rw [hl k le_rfl]
  simpa only [relUndoAll, one_smul] using
    embedU_X_pair dim pp hp (actFold (relUndoAct ab pp) k f) (actFold (relUndoAct ab pp) k g)

private theorem undo_XCov (dim k ab pp w : Nat) (hsep : ab + k ≤ pp)
    (hpw : pp + 2 ^ k ≤ w) (hw : w < dim) : XCov dim w (relUndo dim k ab pp) := by
  have hp : pp < w := by have := Nat.two_pow_pos k; omega
  have hl : ∀ m, m ≤ k → XCov dim w ((List.range m).foldl
      (fun C i => Com.useq C (Com.embedU (BaseUCom.CNOT (ab + i) (pp + 2 ^ i))))
        Com.cskip) := by
    intro m
    induction m with
    | zero => intro _; exact XCov_skip dim w
    | succ m ih =>
        intro hm
        have hm' : m < k := by omega
        have hmpos : 0 < (2 : Nat) ^ m := Nat.two_pow_pos m
        have h2 : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by omega) hm'
        rw [List.range_succ, List.foldl_append]
        exact XCov_useq dim w _ _ (ih (by omega))
          (XCov_CNOT dim w (ab + m) (pp + 2 ^ m) hw
            (by omega) (by omega) (by omega) (by omega) (by omega))
  exact XCov_useq dim w _ _ (hl k le_rfl) (XCov_X dim w pp (by omega))

private theorem release_flat (dim k ab pp cb : Nat) :
    c_equiv (relMeasPhase dim k ab pp cb lamCZ)
      (blockProd (fun p => relCell dim (cellLo pp p) (cellHi k ab p)
        (cellQ k pp p) (cellR k cb p) lamCZ) (cells k)) := by
  exact blockProd_flatMap
    (fun i s => relInnerCell dim k ab pp i (cb + wsum (relW k) i) s lamCZ)
    (List.range k) (fun i => List.range (relW k i))

private theorem cells_value (k ab pp av : Nat) (f : Nat → Bool)
    (ha : ∀ j, j < k → f (ab + j) = av.testBit j)
    (hv : ∀ S, S < 2 ^ k → f (pp + S) = ppUpto av S k) :
    ∀ p ∈ cells k, f (cellQ k pp p) = (f (cellLo pp p) && f (cellHi k ab p)) := by
  intro p hp
  obtain ⟨hi, hs⟩ := (mem_cells k p).mp hp
  have hh : k - 1 - p.1 < k := by omega
  have hS : 1 + p.2 < 2 ^ (k - 1 - p.1) := by simp only [relW] at hs; omega
  have hpow := Nat.pow_le_pow_right (n := (2 : Nat)) (by omega)
    (show k - 1 - p.1 + 1 ≤ k by omega)
  have hS' : 1 + p.2 + 2 ^ (k - 1 - p.1) < 2 ^ k := by
    rw [Nat.pow_succ] at hpow; omega
  simp only [cellQ, cellLo, cellHi]
  rw [Nat.add_assoc pp (1 + p.2) (2 ^ (k - 1 - p.1))]
  rw [hv _ hS', hv _ (by omega), ha _ hh, ppUpto_release_bit av _ _ _ hS hh]

/-- The measured release sweep preserves all address coherences while clearing
its product wires and writing independent fair bits to the explicit record band. -/
theorem measured_sweep_pair (dim k ab pp cb : Nat)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim) (f g : Nat → Bool) (af ag : Nat)
    (hfa : ∀ j, j < k → f (ab + j) = af.testBit j)
    (hga : ∀ j, j < k → g (ab + j) = ag.testBit j)
    (hfv : ∀ S, S < 2 ^ k → f (pp + S) = ppUpto af S k)
    (hgv : ∀ S, S < 2 ^ k → g (pp + S) = ppUpto ag S k)
    (hfr : ∀ j, j < wsum (relW k) k → f (cb + j) = false)
    (hgr : ∀ j, j < wsum (relW k) k → g (cb + j) = false) :
    c_eval (relMeasPhase dim k ab pp cb lamCZ) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ wsum (relW k) k •
        mix dim ((List.range (wsum (relW k) k)).map (fun j => cb + j))
          (outerOf dim (actFold (relInnerAct pp k) k f) (actFold (relInnerAct pp k) k g)) := by
  obtain ⟨hb, hr, hd, ho⟩ := cells_layout dim k ab pp cb hsep hcb hcbd
  rw [at_state (release_flat dim k ab pp cb) (outerOf dim f g)]
  rw [release_sweep_pair dim (cellLo pp) (cellHi k ab) (cellQ k pp) (cellR k cb)
    (cells k) hb hr hd ho f g (cells_value k ab pp af f hfa hfv)
      (cells_value k ab pp ag g hga hgv)]
  · have hlen : (cells k).length = wsum (relW k) k := by
      have h := congrArg List.length (cells_record_list k cb)
      simpa only [List.length_map, List.length_range] using h
    have hrecords : (cells k).map (cellR k cb) =
        (List.range (wsum (relW k) k)).map (fun j => cb + j) := cells_record_list k cb
    rw [hlen, hrecords, clear_cells_action, clear_cells_action]
  · intro p hp
    have hrp := cell_record_range k cb p hp
    have hj : wsum (relW k) p.1 + p.2 < wsum (relW k) k := by
      simp only [cellR] at hrp; omega
    simpa only [cellR, Nat.add_assoc] using hfr _ hj
  · intro p hp
    have hrp := cell_record_range k cb p hp
    have hj : wsum (relW k) p.1 + p.2 < wsum (relW k) k := by
      simp only [cellR] at hrp; omega
    simpa only [cellR, Nat.add_assoc] using hgr _ hj

/-- Full recorded release, including copy-back and reset, on arbitrary coherent
pairs. Its data action is the existing `relAct`; no branch-dependent phase remains. -/
theorem release_pair (dim k ab pp cb : Nat)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim) (f g : Nat → Bool) (af ag : Nat)
    (hfa : ∀ j, j < k → f (ab + j) = af.testBit j)
    (hga : ∀ j, j < k → g (ab + j) = ag.testBit j)
    (hfv : ∀ S, S < 2 ^ k → f (pp + S) = ppUpto af S k)
    (hgv : ∀ S, S < 2 ^ k → g (pp + S) = ppUpto ag S k)
    (hfr : ∀ j, j < wsum (relW k) k → f (cb + j) = false)
    (hgr : ∀ j, j < wsum (relW k) k → g (cb + j) = false) :
    c_eval (ppReleaseCom dim k ab pp cb lamCZ) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ wsum (relW k) k •
        mix dim ((List.range (wsum (relW k) k)).map (fun j => cb + j))
          (outerOf dim (relAct k ab pp f) (relAct k ab pp g)) := by
  change c_eval (relUndo dim k ab pp)
    (c_eval (relMeasPhase dim k ab pp cb lamCZ) (outerOf dim f g)) = _
  rw [measured_sweep_pair dim k ab pp cb hsep hcb hcbd f g af ag
    hfa hga hfv hgv hfr hgr, c_eval_smul]
  congr 1
  apply cEval_mix
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj' := List.mem_range.mp hj
    exact undo_XCov dim k ab pp (cb + j) hsep (by omega) (by omega)
  · exact undo_pair dim k ab pp hsep (by omega) _ _

/-- Arbitrary finite complex amplitude families pass through the full recorded
release. The statement assumes neither normalization nor distinct family labels. -/
theorem release_superposition {ι : Type} (dim k ab pp cb : Nat)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) (av : ι → Nat)
    (haddr : ∀ x ∈ S, ∀ j, j < k → F x (ab + j) = (av x).testBit j)
    (hval : ∀ x ∈ S, ∀ t, t < 2 ^ k → F x (pp + t) = ppUpto (av x) t k)
    (hrec : ∀ x ∈ S, ∀ j, j < wsum (relW k) k → F x (cb + j) = false) :
    c_eval (ppReleaseCom dim k ab pp cb lamCZ) (superOf dim S α F) =
      (1 / 2 : ℂ) ^ wsum (relW k) k •
        mix dim ((List.range (wsum (relW k) k)).map (fun j => cb + j))
          (superOf dim S α (fun x => relAct k ab pp (F x))) := by
  classical
  let M : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := mix dim ((List.range (wsum (relW k) k)).map (fun j => cb + j))
      map_add' := mix_add dim _
      map_smul' := fun c ρ => by simpa only [RingHom.id_apply] using mix_smul dim _ c ρ }
  change c_eval _ (superOf dim S α F) =
    (1 / 2 : ℂ) ^ wsum (relW k) k • M (superOf dim S α (fun x => relAct k ab pp (F x)))
  simp only [superOf, c_eval_finset_sum, c_eval_smul, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [release_pair dim k ab pp cb hsep hcb hcbd (F x) (F y) (av x) (av y)
    (haddr x hx) (haddr y hy) (hval x hx) (hval y hy) (hrec x hx) (hrec y hy)]
  simp only [M, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, mul_comm]

/-- The maintained GE2021 gadget lookup and body substitution lower to exactly
the recorded command used above. This binds the theorem to the parsed call. -/
theorem parsed_call_lower (dim k ab pp cb fuel : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt ResourceProof.geGadgets aenv (fuel + 10) env
      (Circ.call "powerProductRelease" [.lit k, .lit ab, .lit pp, .lit cb] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some (ppReleaseCom dim k ab pp cb lamCZ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := powerProductRelease_defines
  have hsub : d.body.substE (d.params.zip
      ([GExpr.lit k, .lit ab, .lit pp, .lit cb].map (fun e => GExpr.lit (e.eval env aenv)))) =
      pprBody (.lit k) (.lit ab) (.lit pp) (.lit cb) := by
    rw [hparams, hbody]; rfl
  rw [show fuel + 10 = fuel + 9 + 1 from rfl,
    elab_call_idM ResourceProof.geGadgets aenv (fuel + 9) env hfind
      [.lit k, .lit ab, .lit pp, .lit cb] rfl, hsub]
  exact ppr_body_lower ResourceProof.geGadgets dim k ab pp cb fuel _ _ _ _ aenv env venv
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The actual parsed call preserves the full coherent family and clears its
power-product workspace. The measurement record band remains explicitly in the result. -/
theorem parsed_call_superposition {ι : Type} (dim k ab pp cb fuel : Nat)
    (aenv : ArrEnv) (env venv : VarEnv)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) (av : ι → Nat)
    (haddr : ∀ x ∈ S, ∀ j, j < k → F x (ab + j) = (av x).testBit j)
    (hval : ∀ x ∈ S, ∀ t, t < 2 ^ k → F x (pp + t) = ppUpto (av x) t k)
    (hrec : ∀ x ∈ S, ∀ j, j < wsum (relW k) k → F x (cb + j) = false)
    (C : BaseCom dim)
    (hC : (elabAt ResourceProof.geGadgets aenv (fuel + 10) env
      (Circ.call "powerProductRelease" [.lit k, .lit ab, .lit pp, .lit cb] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some C) :
    c_eval C (superOf dim S α F) =
      (1 / 2 : ℂ) ^ wsum (relW k) k •
        mix dim ((List.range (wsum (relW k) k)).map (fun j => cb + j))
          (superOf dim S α (fun x => relAct k ab pp (F x))) ∧
    (∀ x ∈ S, ∀ j, j < k → relAct k ab pp (F x) (ab + j) = F x (ab + j)) ∧
    (∀ x ∈ S, ∀ t, t < 2 ^ k → relAct k ab pp (F x) (pp + t) = false) := by
  rw [parsed_call_lower dim k ab pp cb fuel aenv env venv] at hC
  cases Option.some.inj hC
  refine ⟨release_superposition dim k ab pp cb hsep hcb hcbd S α F av haddr hval hrec, ?_, ?_⟩
  · intro x hx j hj
    exact FixesOn_relAct k ab pp (F x) (ab + j) (by omega)
  · intro x hx t ht
    exact relAct_clears_pp_at_every_k k ab pp (av x) t hsep (F x) ht (hval x hx) (haddr x hx)

private theorem relAct_update_above (k ab pp w : Nat) (hsep : ab + k ≤ pp)
    (hw : pp + 2 ^ k ≤ w) (f : Nat → Bool) (v : Bool) :
    relAct k ab pp (update f w v) = update (relAct k ab pp f) w v := by
  have hoff : w ∉ (cells k).map (cellQ k pp) := by
    intro h
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    have hq := (cell_ranges k ab pp hsep p hp).2.2.2.2.2
    omega
  have hinner : actFold (relInnerAct pp k) k (update f w v) =
      update (actFold (relInnerAct pp k) k f) w v := by
    rw [← clear_cells_action, clearOn_update _ _ hoff, clear_cells_action]
  unfold relAct
  rw [hinner]
  exact Frames_relUndoAll k ab pp hsep _ w v hw

private theorem relAct_read_above (k ab pp w : Nat) (hsep : ab + k ≤ pp)
    (hw : pp + 2 ^ k ≤ w) (f : Nat → Bool) : relAct k ab pp f w = f w := by
  have h := congrArg (fun g : Nat → Bool => g w)
    (relAct_update_above k ab pp w hsep hw f (f w))
  simpa only [update_self, update_eq] using h

/-- Earlier measurement records can enter release as their existing mixture.
They lie above the data band and below the fresh release records, and remain explicit. -/
theorem release_pair_mix (dim k ab pp cb : Nat)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim) (ws : List Nat)
    (hws : ∀ w ∈ ws, pp + 2 ^ k ≤ w ∧ w < cb)
    (f g : Nat → Bool) (af ag : Nat)
    (hfa : ∀ j, j < k → f (ab + j) = af.testBit j)
    (hga : ∀ j, j < k → g (ab + j) = ag.testBit j)
    (hfv : ∀ S, S < 2 ^ k → f (pp + S) = ppUpto af S k)
    (hgv : ∀ S, S < 2 ^ k → g (pp + S) = ppUpto ag S k)
    (hfr : ∀ j, j < wsum (relW k) k → f (cb + j) = false)
    (hgr : ∀ j, j < wsum (relW k) k → g (cb + j) = false) :
    c_eval (ppReleaseCom dim k ab pp cb lamCZ) (mix dim ws (outerOf dim f g)) =
      (1 / 2 : ℂ) ^ wsum (relW k) k • mix dim ws
        (mix dim ((List.range (wsum (relW k) k)).map (fun j => cb + j))
          (outerOf dim (relAct k ab pp f) (relAct k ab pp g))) := by
  induction ws generalizing f g with
  | nil =>
      simpa only [mix_nil] using release_pair dim k ab pp cb hsep hcb hcbd f g af ag
        hfa hga hfv hgv hfr hgr
  | cons w ws ih =>
      obtain ⟨hpw, hwc⟩ := hws w (List.mem_cons_self ..)
      have hwt : ∀ v ∈ ws, pp + 2 ^ k ≤ v ∧ v < cb :=
        fun v hv => hws v (List.mem_cons_of_mem w hv)
      have hw : w < dim := by omega
      have hfl : relAct k ab pp f w = f w := relAct_read_above k ab pp w hsep hpw f
      have hgl : relAct k ab pp g w = g w := relAct_read_above k ab pp w hsep hpw g
      have hx : c_eval (ppReleaseCom dim k ab pp cb lamCZ)
          (mix dim ws (outerOf dim (update f w (!f w)) (update g w (!g w)))) =
          (1 / 2 : ℂ) ^ wsum (relW k) k • mix dim ws
            (mix dim ((List.range (wsum (relW k) k)).map (fun j => cb + j))
              (xConj dim w (outerOf dim (relAct k ab pp f) (relAct k ab pp g)))) := by
        rw [xConj_outerOf dim w hw, hfl, hgl]
        rw [ih hwt]
        · rw [relAct_update_above k ab pp w hsep hpw, relAct_update_above k ab pp w hsep hpw]
        · intro j hj
          rw [update_neq _ _ _ _ (by have := Nat.two_pow_pos k; omega)]
          exact hfa j hj
        · intro j hj
          rw [update_neq _ _ _ _ (by have := Nat.two_pow_pos k; omega)]
          exact hga j hj
        · intro S hS
          rw [update_neq _ _ _ _ (by omega)]
          exact hfv S hS
        · intro S hS
          rw [update_neq _ _ _ _ (by omega)]
          exact hgv S hS
        · intro j hj
          rw [update_neq _ _ _ _ (by omega)]
          exact hfr j hj
        · intro j hj
          rw [update_neq _ _ _ _ (by omega)]
          exact hgr j hj
      rw [mix_cons, c_eval_add, ← mix_xConj, xConj_outerOf dim w hw,
        ih hwt f g hfa hga hfv hgv hfr hgr, hx]
      simp only [mix_xConj, mix_cons, smul_add]

/-- Earlier record mixtures and arbitrary coherent data families pass through
release together. The output appends exactly the new record band. -/
theorem release_superposition_mix {ι : Type} (dim k ab pp cb : Nat)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim) (ws : List Nat)
    (hws : ∀ w ∈ ws, pp + 2 ^ k ≤ w ∧ w < cb)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) (av : ι → Nat)
    (haddr : ∀ x ∈ S, ∀ j, j < k → F x (ab + j) = (av x).testBit j)
    (hval : ∀ x ∈ S, ∀ t, t < 2 ^ k → F x (pp + t) = ppUpto (av x) t k)
    (hrec : ∀ x ∈ S, ∀ j, j < wsum (relW k) k → F x (cb + j) = false) :
    c_eval (ppReleaseCom dim k ab pp cb lamCZ) (mix dim ws (superOf dim S α F)) =
      (1 / 2 : ℂ) ^ wsum (relW k) k •
        mix dim (ws ++ (List.range (wsum (relW k) k)).map (fun j => cb + j))
          (superOf dim S α (fun x => relAct k ab pp (F x))) := by
  classical
  let M0 : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := mix dim ws
      map_add' := mix_add dim _
      map_smul' := fun c ρ => by simpa only [RingHom.id_apply] using mix_smul dim _ c ρ }
  let M1 : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := mix dim (ws ++ (List.range (wsum (relW k) k)).map (fun j => cb + j))
      map_add' := mix_add dim _
      map_smul' := fun c ρ => by simpa only [RingHom.id_apply] using mix_smul dim _ c ρ }
  change c_eval _ (M0 (superOf dim S α F)) =
    (1 / 2 : ℂ) ^ wsum (relW k) k • M1 (superOf dim S α (fun x => relAct k ab pp (F x)))
  simp only [superOf, map_sum, map_smul, c_eval_finset_sum, c_eval_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [M0, M1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [release_pair_mix dim k ab pp cb hsep hcb hcbd ws hws (F x) (F y) (av x) (av y)
    (haddr x hx) (haddr y hy) (hval x hx) (hval y hy) (hrec x hx) (hrec y hy)]
  simp only [mix_append, smul_smul, mul_comm]

#verify_clean release_cell_pair
#verify_clean ppUpto_release_bit
#verify_clean undo_pair
#verify_clean measured_sweep_pair
#verify_clean release_pair
#verify_clean release_superposition
#verify_clean parsed_call_superposition
#verify_clean release_pair_mix
#verify_clean release_superposition_mix

end FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh
