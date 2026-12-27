import FormalRV.Audit.AliceBob.Semantic.Unreduce.UnreduceCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2Source

/-!
# `abUnreduce` source row from the parsed row of Gidney2025's inverse step

This module proves the source row of `abUnreduce` of `AliceBob.prog` from the parsed row of
`gUnloop2Step`, the step it calls on a window. Each trip acts on the mixed state of the loop through the
step row on pairs of clean step labels (Gidney2025's `HoareUnloop2Coherent.step_on_clean`, at `n = cl`
and the window's placement), carried by the retained marginal after forgetting the records of the
earlier trips (`trips`). No callee body is read: the step enters through its `Block`
(`HoareUnloop2StepCoherent.block`).

The row's fields are those of Gidney2025's `gUnloop2` row, so the row is proved first on that row
itself, at the command of this program: `loopRow_prepared`, `loopRow_block` and `loopRow_source_row`
state `HoareUnloop2Coherent.loopRow` on the lowered chain of trips at the windows. `block` and
`source_row` are the same statements on the row parsed from `AliceBob.prog`, and `parsed_contract`
binds it to the literal parsed call in the gadget table `abGadgets`.

It follows Gidney2025's `HoareUnloop2Source`, the same proof for `gUnloop2`, and uses its family,
labels, writers and wire lemmas. The trips differ in the step's geometry (`n = cl` at
`dlogBase + 3*k` and record base `cb + k*(2*cl-1)`, against `n = cl+k` at `dlogBase`), in the label
lemmas they use (`labU_is_step`, `labSOut_is_next` of `UnreduceCoherent`), and in the records they
write: the first `(D-cl)*(2*cl-1)` of the band, the rest of which stays zero and is forgotten with it.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.AliceBob.Semantic.Unreduce

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.HoareAddNoCarryCoherent (recs mem_recs)
open FormalRV.Audit.Gidney2025.HoareLoop2StepCoherent (labS)
open FormalRV.Audit.Gidney2025.HoareUnloop2StepCoherent (labSOut)
open FormalRV.Audit.Gidney2025.HoareUnloop2Coherent
  (loopRow family input output Layout Values values_amps layout_of_requires valU valU_last labU
   indices mem_indices amplitude contextI contextI_values contextI_z contextI_x0 ctxC_values
   family_density family_mem input_wires output_wires input_names_all records_rest input_basis
   output_basis fuel step_on_clean)
open FormalRV.Audit.Gidney2025.Loop2Arith (unloop2StepNat)
open FormalRV.Audit.Gidney2025.ReadoutGraphSupport (Meets supported_of_satCells satCells_of_marginal
  meets_invariant marginal_stage evalLin)

/-! ### The trips, one at a time, through the step row on the mixed state -/

/-- After `k` trips, forgetting the records the trips before `k` wrote, the state is the family at
the `k`-fold step value. Each trip is the step row, at the window of that trip, on the mixed state. -/
theorem trips (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (z x0 : ι → Nat) (hz : ∀ i ∈ S, z i < 2 ^ dim) :
    ∀ k, k ≤ D - cl →
      forgetRest dim (recs cb (k * (2 * cl - 1)))
        (c_eval (comAsc (cell dim cl modulus dlogBase cb) k)
          (superOf dim S α (fun i ↦ labU D cl modulus dlogBase cb 0 (z i, x0 i)))) =
      forgetRest dim (recs cb (k * (2 * cl - 1)))
        (superOf dim S α (fun i ↦ labU D cl modulus dlogBase cb k (z i, x0 i)))
  | 0, _ => by
    show forgetRest dim (recs cb (0 * (2 * cl - 1))) (c_eval Com.cskip _) = _
    simp only [Nat.zero_mul, recs, List.range_zero, List.map_nil, forgetRest_nil]
    rfl
  | k + 1, hk => by
    have ih := trips c dim D cl modulus dlogBase cb hv h S α z x0 hz k (by omega)
    have hcl := h.cl2; have hclD := h.clD; have hrf := h.records_fit
    have hra := h.records_after
    have hsucc := cbAt_succ cl cb k
    have hband := cbAt_in_band D cl cb (k + 1) hk
    have hcbk : cbAt cl cb k = cb + k * (2 * cl - 1) := rfl
    have hcbk1 : cbAt cl cb (k + 1) = cb + (k + 1) * (2 * cl - 1) := rfl
    have hL := step_layout dim D cl modulus dlogBase cb k h (by omega)
    have hLfit := hL.records_after
    have hv1 := stepCtx_values c dim D cl modulus dlogBase cb k hv
    set Bk := recs cb (k * (2 * cl - 1)) with hBk
    set Bk1 := recs cb ((k + 1) * (2 * cl - 1)) with hBk1
    set cbk := cbAt cl cb k with hcbkdef
    set db := dlogBase + 3 * k with hdb
    let Rk := recs cbk (2 * cl - 1)
    have memBk (w : Nat) : w ∈ Bk ↔ cb ≤ w ∧ w < cbk := by
      rw [hBk, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - cb, by omega, by omega⟩
    have memBk1 (w : Nat) : w ∈ Bk1 ↔ cb ≤ w ∧ w < cbAt cl cb (k + 1) := by
      rw [hBk1, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - cb, by omega, by omega⟩
    have memRk (w : Nat) : w ∈ Rk ↔ cbk ≤ w ∧ w < cbk + (2 * cl - 1) := by
      rw [mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - cbk, by omega, by omega⟩
    have hBkdim : ∀ w ∈ Bk, w < dim := fun w hw ↦ by have := (memBk w).mp hw; omega
    have hRkdim : ∀ w ∈ Rk, w < dim := fun w hw ↦ by have := (memRk w).mp hw; omega
    let M : ι → Nat → Bool := fun i ↦ labU D cl modulus dlogBase cb k (z i, x0 i)
    let sigma := c_eval (comAsc (cell dim cl modulus dlogBase cb) k)
      (superOf dim S α (fun i ↦ labU D cl modulus dlogBase cb 0 (z i, x0 i)))
    let wt : ι × ι → ℂ := fun p ↦ α p.1 * star (α p.2)
    have he : forgetRest dim Bk sigma = forgetRest dim Bk
        (∑ p ∈ S ×ˢ S, wt p • outerOf dim (M p.1) (M p.2)) := by
      rw [← Shor.ProgramAdapters.CircPairRail.superOf_pairs]
      exact ih
    let L := HoareLoop2Coherent.stepCells db cl cbk
    have hLdim : ∀ p ∈ L, p.1 < dim := by
      intro p hp
      simp only [L, HoareLoop2Coherent.stepCells, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
      rcases hp with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> dsimp only <;> omega
    have hdis : ∀ p ∈ L, ∀ w ∈ Bk, p.1 ≠ w := by
      intro p hp w hw
      have := (memBk w).mp hw
      simp only [L, HoareLoop2Coherent.stepCells, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
      rcases hp with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> dsimp only <;> omega
    have hmem : ∀ i ∈ S, Meets L (M i) := by
      intro i hi p hp
      show labU D cl modulus dlogBase cb k (z i, x0 i) p.1 = p.2
      rw [labU_is_step dim D cl modulus dlogBase cb k (z i) (x0 i) h (by omega) (hz i hi)]
      exact HoareLoop2Coherent.labS_cells db cl cbk _ _ hLfit p hp
    have hmeet : ∀ p ∈ S ×ˢ S, wt p ≠ 0 → Meets L (M p.1) ∧ Meets L (M p.2) :=
      fun p hp _ ↦ ⟨hmem p.1 (Finset.mem_product.mp hp).1, hmem p.2 (Finset.mem_product.mp hp).2⟩
    have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)
    have hsigma := supported_of_satCells L hLdim sigma
      (satCells_of_marginal Bk hBkdim L hLdim hdis sigma hpos (S ×ˢ S) wt
        (fun p ↦ M p.1) (fun p ↦ M p.2) he hmeet)
    let pi : (Nat → Bool) → Nat → Bool := fun u ↦
      labSOut cl cl modulus db cbk (HoareLoop2Coherent.stepCanon dim db cl u).1
        (HoareLoop2Coherent.stepCanon dim db cl u).2
    have hkeep : ∀ u, Meets L u → ∀ w ∈ Bk, pi u w = u w := by
      intro u _ w hw
      have := (memBk w).mp hw
      show labS db cl cbk _ _ w = u w
      unfold labS
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact testBit_bitWord _ _ _ (by omega)
    have hpi : ∀ u v, Meets L u → Meets L v → (∀ w, w < dim → w ∉ Bk → u w = v w) →
        ∀ w, w < dim → w ∉ Bk → pi u w = pi v w := by
      intro u v _ _ hag w hw hwr
      have hx : bitWord (fun i ↦ u (db + 3 * i + 1)) (cl + 2) =
          bitWord (fun i ↦ v (db + 3 * i + 1)) (cl + 2) :=
        bitWord_congr _ _ (cl + 2) (fun i hi ↦ hag _ (by omega) (fun hm ↦ by
          have := (memBk _).mp hm; omega))
      show labS db cl cbk (bitWord u dim)
          (unloop2StepNat cl modulus (bitWord (fun i ↦ u (db + 3 * i + 1)) (cl + 2)) cl) w =
        labS db cl cbk (bitWord v dim)
          (unloop2StepNat cl modulus (bitWord (fun i ↦ v (db + 3 * i + 1)) (cl + 2)) cl) w
      rw [hx]
      unfold labS
      split_ifs <;> first | rfl |
        (rw [testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw]; exact hag w hw hwr)
    have rows : ∀ u v, Meets L u → Meets L v →
        forgetRest dim (Rk ++ Bk) (evalLin (cell dim cl modulus dlogBase cb k)
          (outerOf dim u v)) =
          forgetRest dim (Rk ++ Bk) ((fun _ _ ↦ (1 : ℂ)) u v • outerOf dim (pi u) (pi v)) := by
      intro u v hu hv0
      rw [one_smul]
      exact step_on_clean 0 (stepCtx c cl dlogBase cb k) dim cl cl modulus db cbk hv1 hL (Rk ++ Bk)
        (fun w h1 h2 ↦ List.mem_append_left _ ((memRk w).mpr ⟨h1, by omega⟩)) _
        (HoareUnloop2StepCoherent.block 0 (stepCtx c cl dlogBase cb k) dim cl cl modulus db cbk
          hv1)
        u v hu hv0
    have hstage := marginal_stage Bk Rk hBkdim hRkdim (Meets L)
      (meets_invariant Bk L hLdim hdis) (evalLin (cell dim cl modulus dlogBase cb k))
      (fun _ _ ↦ (1 : ℂ)) pi hkeep hpi (fun _ _ _ _ _ _ _ _ _ ↦ rfl) rows sigma hsigma
      (S ×ˢ S) wt (fun p ↦ M p.1) (fun p ↦ M p.2) hmeet he
    have hfin : ∀ i ∈ S, pi (M i) = labU D cl modulus dlogBase cb (k + 1) (z i, x0 i) := by
      intro i hi
      rw [← labSOut_is_next dim D cl modulus dlogBase cb k (z i) (x0 i) h (by omega) (hz i hi)]
      have hM := labU_is_step dim D cl modulus dlogBase cb k (z i) (x0 i) h (by omega) (hz i hi)
      have hc : HoareLoop2Coherent.stepCanon dim db cl (M i) =
          (bitWord (M i) dim, valU D cl modulus (x0 i) k / 2 ^ k % 2 ^ (cl + 2)) := by
        show HoareLoop2Coherent.stepCanon dim db cl
          (labU D cl modulus dlogBase cb k (z i, x0 i)) = _
        conv_lhs => rw [hM]
        rw [HoareLoop2Coherent.stepCanon_labS dim db cl cbk _ _
          (Nat.mod_lt _ (Nat.two_pow_pos _)), ← hM]
      show labSOut cl cl modulus db cbk (HoareLoop2Coherent.stepCanon dim db cl (M i)).1
        (HoareLoop2Coherent.stepCanon dim db cl (M i)).2 = _
      rw [hc]
    have hsub : ∀ w ∈ Rk ++ Bk, w ∈ Bk1 := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · have := (memRk w).mp hw; exact (memBk1 w).mpr ⟨by omega, by omega⟩
      · have := (memBk w).mp hw; exact (memBk1 w).mpr ⟨by omega, by omega⟩
    have hfit : ∀ w ∈ Rk ++ Bk, w < dim := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hRkdim w hw
      · exact hBkdim w hw
    show forgetRest dim Bk1 (c_eval (cell dim cl modulus dlogBase cb k) sigma) = _
    rw [← forgetRest_absorb_subset dim _ Bk1 hsub hfit
      (c_eval (cell dim cl modulus dlogBase cb k) sigma)]
    change forgetRest dim Bk1 (forgetRest dim (Rk ++ Bk)
      (evalLin (cell dim cl modulus dlogBase cb k) sigma)) = _
    rw [hstage, forgetRest_absorb_subset dim _ Bk1 hsub hfit,
      Shor.ProgramAdapters.CircPairRail.superOf_pairs]
    refine congrArg _ (Finset.sum_congr rfl (fun p hp ↦ ?_))
    obtain ⟨h1p, h2p⟩ := Finset.mem_product.mp hp
    rw [mul_one, hfin p.1 h1p, hfin p.2 h2p]

/-! ### Gidney2025's `gUnloop2` row at the chain of trips on the windows -/

/-- the prepared form of Gidney2025's `gUnloop2` row at this program's command: the records the
trips write are part of the band the row's `ensures` forgets -/
theorem loopRow_prepared (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) (h : Layout dim D cl modulus dlogBase cb) :
    PreparedAt HoareUnloop2Coherent.loopRow gDefs (fuel F D cl) c dim
      (command dim D cl modulus dlogBase cb) := by
  have hcl := h.cl2; have hclD := h.clD
  intro ρ hρ
  obtain ⟨a, ha, rfl⟩ := hρ
  rw [HoareUnloop2Coherent.source_fields.1] at ha
  cases Option.some.inj ha
  rw [HoareUnloop2Coherent.source_fields.1, HoareUnloop2Coherent.source_fields.2]
  change satisfiesKetStab gDefs (fuel F D cl) c dim (family output) _
  unfold satisfiesKetStab
  change forgetRest dim _ _ = forgetRest dim _ (PreparedState gDefs (fuel F D cl) c dim
    { ket := family output })
  rw [family_density (fuel F D cl) c dim D cl modulus dlogBase cb hv input rfl,
    family_density (fuel F D cl) c dim D cl modulus dlogBase cb hv output rfl]
  have hin : ∀ p ∈ indices dim D,
      basisOf gDefs (fuel F D cl) (contextI c p) input (fun _ ↦ false) =
        labU D cl modulus dlogBase cb 0 (p.1, p.2) := by
    intro p hp
    rw [mem_indices] at hp
    exact input_basis F (contextI c p) dim D cl modulus dlogBase cb
      (contextI_values c dim D cl modulus dlogBase cb hv p) h p.1 p.2 (contextI_z c p)
      (contextI_x0 c p) hp.1
  have hout : ∀ p ∈ indices dim D,
      basisOf gDefs (fuel F D cl) (contextI c p) output (fun _ ↦ false) =
        labU D cl modulus dlogBase cb (D - cl) (p.1, p.2) := by
    intro p hp
    rw [mem_indices] at hp
    rw [output_basis (fuel F D cl) (contextI c p) dim D cl modulus dlogBase cb
      (contextI_values c dim D cl modulus dlogBase cb hv p) h p.1 p.2 (contextI_z c p)
      (contextI_x0 c p) hp.1]
    unfold labU
    rw [valU_last D cl modulus p.2 hclD]
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hin,
    FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hout]
  set B := recs cb ((D - cl) * (2 * cl - 1)) with hB
  have ht : forgetRest dim B (c_eval (command dim D cl modulus dlogBase cb)
      (superOf dim (indices dim D) (amplitude c dim)
        (fun p ↦ labU D cl modulus dlogBase cb 0 (p.1, p.2)))) =
      forgetRest dim B (superOf dim (indices dim D) (amplitude c dim)
        (fun p ↦ labU D cl modulus dlogBase cb (D - cl) (p.1, p.2))) :=
    trips c dim D cl modulus dlogBase cb hv h (indices dim D) (amplitude c dim)
      (fun p ↦ p.1) (fun p ↦ p.2) (fun p hp ↦ ((mem_indices dim D p).mp hp).1) (D - cl) le_rfl
  set rsOut := restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)) with hrs
  have hwritten : cb + (D - cl) * (2 * cl - 1) ≤ cb + (D - cl) * (D + cl - 2) :=
    cbAt_in_band D cl cb (D - cl) le_rfl
  have hsub : ∀ w ∈ B, w ∈ rsOut := fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := (mem_recs _ _ _).mp hw
    exact records_rest (fuel F D cl) c dim D cl modulus dlogBase cb hv h _ (by omega) (by omega)
  have hfit : ∀ w ∈ B, w < dim := fun w hw ↦ restWires_lt _ _ w (hsub w hw)
  rw [← forgetRest_absorb_subset dim B rsOut hsub hfit, ht,
    forgetRest_absorb_subset dim B rsOut hsub hfit]

/-- Gidney2025's `gUnloop2` row, its parsed binder, `requires`, `assumes` and `ensures`, on the
chain of trips at the windows, from the row of the inverse step. -/
theorem loopRow_block (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    Block HoareUnloop2Coherent.loopRow gDefs (fuel F D cl) c dim
      (command dim D cl modulus dlogBase cb) := by
  unfold Block
  rw [HoareUnloop2Coherent.binders_shape]
  intro α hr
  set cc : Ctx := { c with amps := ("α", α) :: c.amps } with hcc
  have hvc : Values cc dim D cl modulus dlogBase cb :=
    values_amps c dim D cl modulus dlogBase cb hv α
  have h := layout_of_requires (fuel F D cl) cc dim D cl modulus dlogBase cb hvc hr
  have h2 : 2 ≤ D + cl := by have := h.cl2; omega
  refine PreparedAt.block_of_avoids loopRow gDefs (fuel F D cl) cc _ { ket := family input }
    { ket := family output } HoareUnloop2Coherent.source_fields.1
    HoareUnloop2Coherent.source_fields.2 rfl rfl (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) (loopRow_prepared F cc dim D cl modulus dlogBase cb hvc h)
  · rw [family_mem (fuel F D cl) cc dim D cl modulus dlogBase cb hvc _ _
      (fun a e ↦ output_wires (fuel F D cl) _ dim D cl modulus dlogBase cb
        (ctxC_values cc dim D cl modulus dlogBase cb hvc a e) h.clD h2)] at hq
    rw [family_mem (fuel F D cl) cc dim D cl modulus dlogBase cb hvc _ _
      (fun a e ↦ input_wires (fuel F D cl) _ dim D cl modulus dlogBase cb
        (ctxC_values cc dim D cl modulus dlogBase cb hvc a e) h.clD h2)]
    simp only [HoareLoop2Coherent.inputList, HoareLoop2Coherent.outputList,
      List.mem_append] at hq ⊢
    tauto
  · rw [input_names_all (fuel F D cl) cc dim D cl modulus dlogBase cb hvc h] at hq
    exact (List.not_mem_nil hq).elim

/-- Gidney2025's `gUnloop2` source row at the chain of trips on the windows. -/
theorem loopRow_source_row (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    SourceRow HoareUnloop2Coherent.loopRow gDefs (fuel F D cl) c dim
      (command dim D cl modulus dlogBase cb) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr (loopRow_block F c dim D cl modulus dlogBase cb hv)

/-! ### The row parsed from `AliceBob.prog`, and the parsed contract -/

/-- The `abUnreduce` row: its parsed binder, `requires`, `assumes` and `ensures`, on the lowered
chain of trips. Its fields are those of Gidney2025's `gUnloop2` row. -/
theorem block (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    Block unreduceRow gDefs (fuel F D cl) c dim (command dim D cl modulus dlogBase cb) := by
  unfold Block BlockAt
  rw [row_fields.1, row_fields.2.1, row_fields.2.2.1, row_fields.2.2.2.1]
  exact loopRow_block F c dim D cl modulus dlogBase cb hv

/-- The `abUnreduce` source row at the lowered chain of trips. -/
theorem source_row (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb) :
    SourceRow unreduceRow gDefs (fuel F D cl) c dim (command dim D cl modulus dlogBase cb) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr (block F c dim D cl modulus dlogBase cb hv)

/-- The discharged row is bound to the literal parsed call in the program's gadget table (the
lowering of the step is stated at `n = m + 2`, hence `2 ≤ cl`, the first conjunct of the row's
`requires`). -/
theorem parsed_contract (F G : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (env : VarEnv) (hv : Values c dim D cl modulus dlogBase cb) (hcl : 2 ≤ cl) :
    ∃ C : BaseCom dim,
      (elabAt abGadgets [] (G + 28) env
        (Circ.call "abUnreduce" [.lit D, .lit cl, .lit modulus, .lit dlogBase, .lit cb]
          .idM)).toBaseCom [] dim env 0 = some C ∧
      SourceRow unreduceRow gDefs (fuel F D cl) c dim C ∧ unreduceRow.outcomes = Outcomes.none :=
  ⟨_, abUnreduce_lower dim D cl modulus dlogBase cb G hcl env env,
    source_row F c dim D cl modulus dlogBase cb hv, rfl⟩

#verify_clean trips
#verify_clean loopRow_prepared
#verify_clean loopRow_block
#verify_clean loopRow_source_row
#verify_clean block
#verify_clean source_row
#verify_clean parsed_contract

end FormalRV.Audit.AliceBob.Semantic.Unreduce
