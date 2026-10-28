import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2StepCoherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddPairs
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphTransport
import FormalRV.QParamSpec.Hoare.SourceRows

/-!
# gUnloop2Step source row from its two leaves' parsed rows

This module proves the `gUnloop2Step` source row from its two leaves' parsed rows. The first leaf's row acts
on the step's family and forgets its records; the second leaf's row acts on the resulting mixed state through
its pair rows (the placed row polarized on clean labels), carried by the retained marginal. No callee body or
callee-body locality is used. `second` is the second leaf's basis map, `step_channel` the step's channel on
its family, and `block`, `source_row` and `parsed_contract` the `gUnloop2Step` row on the lowered body, bound
to the literal parsed call at `n = m + 2`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop2StepCoherent

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ResourceProof (gDefs gGadgets)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareConstAddCoherent (labIn labOut LayoutAt commandAt context context_values)
open HoareConstAddConsume (row_on_superposition placed_const placed_masked)
open HoareConstAddPairs (cells canonical labIn_cells canonical_labIn row_on_clean)
open ReadoutGraphSupport (Meets supported_of_satCells satCells_of_marginal meets_invariant
  marginal_stage evalLin)
open Loop2Arith (l2thrNat)

/-- The second leaf's basis map on a clean label. -/
noncomputable def second (dim n cl modulus dlogBase cb : Nat) (f : Nat → Bool) : Nat → Bool :=
  let p := canonical false dim dlogBase (n + 1) 0 f
  labOut false dlogBase (n + 1) (cb + (n - 1)) 0 (l2thrNat cl modulus n) p.1 p.2.1 p.2.2

theorem superOf_product {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) :
    superOf dim S α F = ∑ p ∈ S ×ˢ S, (α p.1 * star (α p.2)) • outerOf dim (F p.1) (F p.2) := by
  unfold superOf
  rw [Finset.sum_product]

/-- The step's channel on its family, from the two leaves' parsed rows. -/
theorem step_channel (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (h : Layout dim n cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (z x : ι → Nat) (hz : ∀ i ∈ S, z i < 2 ^ dim)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + 2 * n - 1 → w ∈ rs) :
    forgetRest dim rs (c_eval (command dim n cl modulus dlogBase cb)
        (superOf dim S α (fun i ↦ labS dlogBase n cb (z i) (x i)))) =
      forgetRest dim rs
        (superOf dim S α (fun i ↦ labSOut n cl modulus dlogBase cb (z i) (x i))) := by
  have hw := h.width; have hra := h.records_after; have hrf := h.records_fit
  set d1 := 2 ^ n - l2thrNat cl modulus n with hd1
  set thr := l2thrNat cl modulus n with hthr
  set C1 := commandAt true dim dlogBase n cb d1 (3 * n + 1) with hC1
  set C2 := commandAt false dim dlogBase (n + 1) (cb + (n - 1)) thr 0 with hC2
  have hL1 : LayoutAt true dim dlogBase n cb (3 * n + 1) :=
    ⟨hw, by omega, by omega, fun _ ↦ ⟨by omega, by omega⟩⟩
  have hL2 : LayoutAt false dim dlogBase (n + 1) (cb + (n - 1)) 0 :=
    ⟨by omega, by omega, by omega, fun e ↦ by cases e⟩
  have hv1 := context_values c dim dlogBase n cb d1 (3 * n + 1)
  have hv2 := context_values c dim dlogBase (n + 1) (cb + (n - 1)) thr 0
  let rs1 := recs cb (n - 1)
  let R := recs (cb + (n - 1)) n
  have mem1 (w : Nat) : w ∈ rs1 ↔ cb ≤ w ∧ w < cb + (n - 1) := by
    rw [mem_recs]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨w - cb, by omega, by omega⟩
  have memR (w : Nat) : w ∈ R ↔ cb + (n - 1) ≤ w ∧ w < cb + (n - 1) + n := by
    rw [mem_recs]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨w - (cb + (n - 1)), by omega, by omega⟩
  -- the first leaf on the step's family
  have h1 := row_on_superposition true F _ dim dlogBase n cb d1 (3 * n + 1) hv1 hL1 S α
    (fun i ↦ canon1 dim dlogBase n cb (z i, x i))
    (fun i hi ↦ (HoareConstAddCoherent.mem_indices _ _ _ _).mpr
      ⟨bitWord_lt _ _, s1_lt n (x i), x1_lt n (x i)⟩)
    (fun i ↦ labS dlogBase n cb (z i) (x i))
    (fun i hi ↦ labS_is_leaf1 dim n cl modulus dlogBase cb (z i) (x i) h (hz i hi))
    rs1 (fun w h1 h2 ↦ (mem1 w).mpr ⟨h1, by omega⟩) C1
    (placed_masked F _ dim dlogBase n cb d1 (3 * n + 1) hv1)
  let M : ι → Nat → Bool := fun i ↦ labMid dim n cl modulus dlogBase cb (z i, x i)
  let sigma := c_eval C1 (superOf dim S α (fun i ↦ labS dlogBase n cb (z i) (x i)))
  let wt : ι × ι → ℂ := fun p ↦ α p.1 * star (α p.2)
  have he : forgetRest dim rs1 sigma = forgetRest dim rs1
      (∑ p ∈ S ×ˢ S, wt p • outerOf dim (M p.1) (M p.2)) := by
    rw [← superOf_product]
    exact h1
  -- the second leaf's cells, disjoint from the first leaf's records
  let L2 := cells dlogBase (n + 1) (cb + (n - 1))
  have hL2dim : ∀ p ∈ L2, p.1 < dim := by
    intro p hp
    simp only [L2, cells, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false, List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> dsimp only <;> omega
  have hdis : ∀ p ∈ L2, ∀ w ∈ rs1, p.1 ≠ w := by
    intro p hp w hw
    have := (mem1 w).mp hw
    simp only [L2, cells, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false, List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> dsimp only <;> omega
  have hrs1 : ∀ w ∈ rs1, w < dim := fun w hw ↦ by have := (mem1 w).mp hw; omega
  have hR : ∀ w ∈ R, w < dim := fun w hw ↦ by have := (memR w).mp hw; omega
  have hmem : ∀ i ∈ S, Meets L2 (M i) := by
    intro i hi p hp
    show labMid dim n cl modulus dlogBase cb (z i, x i) p.1 = p.2
    rw [labMid_is_leaf2 dim n cl modulus dlogBase cb (z i) (x i) h (hz i hi)]
    exact labIn_cells false dim dlogBase (n + 1) (cb + (n - 1)) 0 hL2 _ _ _ p hp
  have hmeet : ∀ p ∈ S ×ˢ S, wt p ≠ 0 → Meets L2 (M p.1) ∧ Meets L2 (M p.2) :=
    fun p hp _ ↦ ⟨hmem p.1 (Finset.mem_product.mp hp).1, hmem p.2 (Finset.mem_product.mp hp).2⟩
  have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)
  have hsigma := supported_of_satCells L2 hL2dim sigma
    (satCells_of_marginal rs1 hrs1 L2 hL2dim hdis sigma hpos (S ×ˢ S) wt
      (fun p ↦ M p.1) (fun p ↦ M p.2) he hmeet)
  -- the second leaf's pair rows on clean labels
  let pi := second dim n cl modulus dlogBase cb
  have hkeep : ∀ f, Meets L2 f → ∀ w ∈ rs1, pi f w = f w := by
    intro f _ w hw
    have := (mem1 w).mp hw
    show labIn false dlogBase (n + 1) (cb + (n - 1)) 0 _ _ _ w = f w
    unfold labIn
    rw [if_neg (by omega), if_neg (by simp), if_neg (by omega)]
    exact testBit_bitWord _ _ _ (by omega)
  have hpi : ∀ f f', Meets L2 f → Meets L2 f' → (∀ w, w < dim → w ∉ rs1 → f w = f' w) →
      ∀ w, w < dim → w ∉ rs1 → pi f w = pi f' w := by
    intro f f' _ _ hag w hw hwr
    have hx : bitWord (fun i ↦ f (dlogBase + 3 * i + 1)) (n + 1) =
        bitWord (fun i ↦ f' (dlogBase + 3 * i + 1)) (n + 1) :=
      bitWord_congr _ _ (n + 1) (fun i hi ↦ hag _ (by omega) (fun hm ↦ by
        have := (mem1 _).mp hm; omega))
    show labOut false dlogBase (n + 1) (cb + (n - 1)) 0 thr
      (canonical false dim dlogBase (n + 1) 0 f).1 _ _ w = labOut false dlogBase (n + 1)
      (cb + (n - 1)) 0 thr (canonical false dim dlogBase (n + 1) 0 f').1 _ _ w
    unfold labOut canonical
    simp only [Bool.false_eq_true, if_false, hx]
    unfold labIn
    split_ifs <;> first | rfl |
      (rw [testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw]; exact hag w hw hwr)
  have rows : ∀ f g, Meets L2 f → Meets L2 g →
      forgetRest dim (R ++ rs1) (evalLin C2 (outerOf dim f g)) =
        forgetRest dim (R ++ rs1) ((fun _ _ ↦ (1 : ℂ)) f g • outerOf dim (pi f) (pi g)) := by
    intro f g hf hg
    rw [one_smul]
    exact row_on_clean false F _ dim dlogBase (n + 1) (cb + (n - 1)) thr 0 hv2 hL2 (R ++ rs1)
      (fun w h1 h2 ↦ List.mem_append_left _ ((memR w).mpr ⟨h1, by omega⟩)) C2
      (placed_const F _ dim dlogBase (n + 1) (cb + (n - 1)) thr 0 hv2) f g hf hg
  have hstage := marginal_stage rs1 R hrs1 hR (Meets L2)
    (meets_invariant rs1 L2 hL2dim hdis) (evalLin C2) (fun _ _ ↦ (1 : ℂ)) pi hkeep hpi
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl) rows sigma hsigma (S ×ˢ S) wt (fun p ↦ M p.1)
    (fun p ↦ M p.2) hmeet he
  -- the second leaf's outputs are the step's outputs
  have hfin : ∀ i ∈ S, pi (M i) = labSOut n cl modulus dlogBase cb (z i) (x i) := by
    intro i hi
    rw [← labFin_eq dim n cl modulus dlogBase cb (z i) (x i) h (hz i hi)]
    have hM := labMid_is_leaf2 dim n cl modulus dlogBase cb (z i) (x i) h (hz i hi)
    have hc : canonical false dim dlogBase (n + 1) 0 (M i) =
        canon2 dim n cl modulus dlogBase cb (z i, x i) := by
      show canonical false dim dlogBase (n + 1) 0
        (labMid dim n cl modulus dlogBase cb (z i, x i)) = _
      conv_lhs => rw [hM]
      rw [canonical_labIn false dim dlogBase (n + 1) (cb + (n - 1)) 0 hL2 _ _ _
        (by simp only [Bool.false_eq_true, if_false]) (x2_lt n cl modulus (x i)),
        ← hM]
      rfl
    show labOut false dlogBase (n + 1) (cb + (n - 1)) 0 thr
      (canonical false dim dlogBase (n + 1) 0 (M i)).1
      (canonical false dim dlogBase (n + 1) 0 (M i)).2.1
      (canonical false dim dlogBase (n + 1) 0 (M i)).2.2 = _
    rw [hc]
    rfl
  have hsub : ∀ w ∈ R ++ rs1, w ∈ rs := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · have := (memR w).mp hw; exact hrs w (by omega) (by omega)
    · have := (mem1 w).mp hw; exact hrs w (by omega) (by omega)
  have hfit : ∀ w ∈ R ++ rs1, w < dim := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hR w hw
    · exact hrs1 w hw
  show forgetRest dim rs (c_eval C2 sigma) = _
  rw [← forgetRest_absorb_subset dim _ rs hsub hfit (c_eval C2 sigma)]
  change forgetRest dim rs (forgetRest dim (R ++ rs1) (evalLin C2 sigma)) = _
  rw [hstage, forgetRest_absorb_subset dim _ rs hsub hfit, superOf_product]
  refine congrArg _ (Finset.sum_congr rfl (fun p hp ↦ ?_))
  obtain ⟨h1p, h2p⟩ := Finset.mem_product.mp hp
  rw [mul_one, hfin p.1 h1p, hfin p.2 h2p]

/-! ### The prepared row, the block, the parsed contract -/

theorem prepared (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) (h : Layout dim n cl modulus dlogBase cb) :
    PreparedAt stepRow gDefs (F + 4) c dim (command dim n cl modulus dlogBase cb) := by
  intro ρ hρ
  obtain ⟨a, ha, rfl⟩ := hρ
  rw [source_fields.1] at ha
  cases Option.some.inj ha
  rw [source_fields.1, source_fields.2]
  change satisfiesKetStab gDefs (F + 4) c dim (family output) _
  unfold satisfiesKetStab
  change forgetRest dim _ _ = forgetRest dim _ (PreparedState gDefs (F + 4) c dim
    { ket := family output })
  rw [family_density (F + 4) c dim n cl modulus dlogBase cb hv input rfl,
    family_density (F + 4) c dim n cl modulus dlogBase cb hv output rfl]
  have hin : ∀ p ∈ indices dim n,
      basisOf gDefs (F + 4) (contextI c p) input (fun _ ↦ false) =
        labS dlogBase n cb p.1 p.2 := by
    intro p hp
    rw [mem_indices] at hp
    exact input_basis (F + 4) (contextI c p) dim n cl modulus dlogBase cb
      (contextI_values c dim n cl modulus dlogBase cb hv p) h p.1 p.2 (contextI_z c p)
      (contextI_x c p) hp.1
  have hout : ∀ p ∈ indices dim n,
      basisOf gDefs (F + 4) (contextI c p) output (fun _ ↦ false) =
        labSOut n cl modulus dlogBase cb p.1 p.2 := by
    intro p hp
    rw [mem_indices] at hp
    exact output_basis F (contextI c p) dim n cl modulus dlogBase cb
      (contextI_values c dim n cl modulus dlogBase cb hv p) h p.1 p.2 (contextI_z c p)
      (contextI_x c p) hp.1
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hin,
    FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hout]
  exact step_channel F c dim n cl modulus dlogBase cb h (indices dim n) (amplitude c dim)
    (fun p ↦ p.1) (fun p ↦ p.2) (fun p hp ↦ ((mem_indices dim n p).mp hp).1) _
    (fun w h1 h2 ↦ records_rest (F + 4) c dim n cl modulus dlogBase cb hv h w h1 h2)

/-- The `gUnloop2Step` row: its parsed binder, `requires`, `assumes` and `ensures`, on the
lowered body, from the two leaf rows. -/
theorem block (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) :
    Block stepRow gDefs (F + 4) c dim (command dim n cl modulus dlogBase cb) := by
  unfold Block
  rw [binders_shape]
  intro α hr
  set cc : Ctx := { c with amps := ("α", α) :: c.amps } with hcc
  have hvc : Values cc dim n cl modulus dlogBase cb :=
    values_amps c dim n cl modulus dlogBase cb hv α
  have h := layout_of_requires (F + 4) cc dim n cl modulus dlogBase cb hvc hr
  have hW : 1 ≤ cb + 2 * n := by have := h.width; omega
  refine PreparedAt.block_of_avoids stepRow gDefs (F + 4) cc _ { ket := family input }
    { ket := family output } source_fields.1 source_fields.2 rfl rfl (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) (prepared F cc dim n cl modulus dlogBase cb hvc h)
  · rw [family_mem (F + 4) cc dim n cl modulus dlogBase cb hvc _ _ (fun a e ↦ output_wires (F + 4)
      _ dim n cl modulus dlogBase cb (ctxC_values cc dim n cl modulus dlogBase cb hvc a e)
      hW)] at hq
    rw [family_mem (F + 4) cc dim n cl modulus dlogBase cb hvc _ _ (fun a e ↦ input_wires (F + 4)
      _ dim n cl modulus dlogBase cb (ctxC_values cc dim n cl modulus dlogBase cb hvc a e) hW)]
    simp only [inputList, outputList, List.mem_append] at hq ⊢
    tauto
  · rw [input_names_all (F + 4) cc dim n cl modulus dlogBase cb hvc h] at hq
    exact (List.not_mem_nil hq).elim

/-- The `gUnloop2Step` source row at the lowered parsed body. -/
theorem source_row (F : Nat) (c : Ctx) (dim n cl modulus dlogBase cb : Nat)
    (hv : Values c dim n cl modulus dlogBase cb) :
    SourceRow stepRow gDefs (F + 4) c dim (command dim n cl modulus dlogBase cb) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr (block F c dim n cl modulus dlogBase cb hv)

/-- The discharged row is bound to the literal parsed call (at `n = m + 2`, the shape of
the reverse lowering). -/
theorem parsed_contract (F G : Nat) (c : Ctx) (dim m cl modulus dlogBase cb : Nat)
    (env : VarEnv) (hv : Values c dim (m + 2) cl modulus dlogBase cb) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 26) env
        (Circ.call "gUnloop2Step" [.lit (m + 2), .lit cl, .lit modulus, .lit dlogBase, .lit cb]
          .idM)).toBaseCom [] dim env 0 = some C ∧
      SourceRow stepRow gDefs (F + 4) c dim C ∧ stepRow.outcomes = Outcomes.none :=
  ⟨_, command_is_lowering dim m cl modulus dlogBase cb G env,
    source_row F c dim (m + 2) cl modulus dlogBase cb hv, rfl⟩

#verify_clean superOf_product
#verify_clean step_channel
#verify_clean prepared
#verify_clean block
#verify_clean source_row
#verify_clean parsed_contract

end FormalRV.Audit.Gidney2025.HoareUnloop2StepCoherent
