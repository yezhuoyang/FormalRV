import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3StepMid

/-!
# Forward third-loop step, statements 9-11: add-back and uncopies

This module covers statements 9-11 of the forward third-loop step on a retained pair-sum marginal: the
saved-sign modular add-back through its parsed conditional row, one record branch at a time
(`back_rows`, `back_pair`, `back_stage`), then the two uncopies through their parsed cascade rows
(`uncopy_pair`, `uncopy_stage`). The add-back's placement is `backVals`/`backCtx`, its clean input cells
`backCells`, and its output label and phase of a reading of the saved sign `backL` and `backPhase`. The
uncopies commute with every branch of the saved record (`uncopy_branch`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepCells

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf expand_outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (backBase backC)
open HoareLoop3CopyContract (copyC)
open HoareAddNoCarryCoherent (recs mem_recs)
open ReadoutGraphSupport (Meets Supported evalLin marginal_stage meets_invariant)
open HoareUnloop3StepCells (selectLin)
open HoareModAddBackChain (wrap result)

/-! ### The add-back's placement -/

/-- The add-back's placement values: the helper, its width, local records, modulus and the
saved record's offset. -/
def backVals (v : String → Nat) : String → Nat
  | "base" => v "helpBase"
  | "bits" => v "ell"
  | "cb" => backBase v
  | "p" => v "modulus"
  | "rOff" => v "rslot" - backBase v
  | n => v n

/-- The add-back's placement context, with its callee record origin. -/
def backCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := (["base", "bits", "cb", "p", "rOff"].map
      (fun n ↦ (n, (backVals v n : ℂ)))) ++ c.vars, rbase := 3 * (v "ell" + 2) }

theorem back_vals (c : Ctx) (v : String → Nat) (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (backCtx c v).lookupVar n = (backVals v n : ℂ) := by
  intro n
  by_cases h0 : n = "base"
  · subst n; simp [backCtx, backVals, Ctx.lookupVar]
  by_cases h1 : n = "bits"
  · subst n; simp [backCtx, backVals, Ctx.lookupVar]
  by_cases h2 : n = "cb"
  · subst n; simp [backCtx, backVals, Ctx.lookupVar]
  by_cases h3 : n = "p"
  · subst n; simp [backCtx, backVals, Ctx.lookupVar]
  by_cases h4 : n = "rOff"
  · subst n; simp [backCtx, backVals, Ctx.lookupVar]
  simpa [backCtx, backVals, Ctx.lookupVar, h0, h1, h2, h3, h4,
    Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] using hv n

/-- The parsed add-back row at its placement. -/
theorem back_rows (B : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    underBinders ResourceProof.gDefs (B + 1) HoareModAddBackSource.row.binders.tail
      (backCtx c v) (fun cc ↦
        SProp'.holds ResourceProof.gDefs (B + 1) cc HoareModAddBackSource.row.requires →
          SourceRowAt HoareModAddBackSource.row ResourceProof.gDefs (B + 1) cc (v "dim")
            (backC v)) :=
  HoareModAddBackSource.placed B (backCtx c v) (backVals v) (back_vals c v hv) rfl

/-! ### Admission and labels -/

/-- The helper's rail 1 word. -/
def rail1W (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun k ↦ f (v "helpBase" + (3 * k + 1))) (v "ell" + 1)

/-- The add-back's clean input cells: flag, rails 0 and 2, local records and the saved record. -/
def backCells (v : String → Nat) : List (Nat × Bool) :=
  (v "helpBase" + ModAddBackRow.flagW (v "ell"), false) ::
    (((List.range (v "ell" + 1)).map (fun k ↦ (v "helpBase" + 3 * k, false)) ++
      (List.range (v "ell" + 1)).map (fun k ↦ (v "helpBase" + (3 * k + 2), false))) ++
      (zeroBandCells (backBase v) (v "ell") ++ [(v "rslot", false)]))

theorem backCells_mem (v : String → Nat) (p : Nat × Bool) (hp : p ∈ backCells v) :
    p.2 = false ∧ (p.1 = v "helpBase" + ModAddBackRow.flagW (v "ell") ∨
      (∃ k < v "ell" + 1, p.1 = v "helpBase" + 3 * k) ∨
      (∃ k < v "ell" + 1, p.1 = v "helpBase" + (3 * k + 2)) ∨
      (backBase v ≤ p.1 ∧ p.1 < backBase v + v "ell") ∨ p.1 = v "rslot") := by
  simp only [backCells, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    mem_zeroBandCells, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | (⟨k, hk, rfl⟩ | rfl))
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr (Or.inl ⟨k, hk, rfl⟩)⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem backCells_fit (v : String → Nat) (g : Geo v) : ∀ p ∈ backCells v, p.1 < v "dim" := by
  intro p hp
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.slot; have := g.slot_dim; have := g.pow_gt
  rcases (backCells_mem v p hp).2 with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | h | h <;>
    unfold ModAddBackRow.flagW at * <;> omega

theorem backCells_off (v : String → Nat) (g : Geo v) :
    ∀ p ∈ backCells v, ∀ q ∈ midRecs v, p.1 ≠ q := by
  intro p hp q hq
  have hb := (mem_midRecs v g q).mp hq
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.slot; have := g.pow_gt
  rcases (backCells_mem v p hp).2 with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | h | h <;>
    unfold ModAddBackRow.flagW at * <;> omega

/-- An admitted label meets the add-back's parsed input facts at its own rail-1 word. -/
theorem input_facts (v : String → Nat) (g : Geo v) (f : Nat → Bool)
    (hf : Meets (backCells v) f) :
    HoareModAddBackLabels.InputFacts (v "helpBase") (v "ell") (backBase v)
      (v "rslot" - backBase v) (rail1W v f) f := by
  have := g.slot
  have mem (p : Nat × Bool) (hp : p ∈ backCells v) : f p.1 = p.2 := hf p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem _ (List.mem_cons_self)
  · intro k hk
    exact mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))
  · intro k hk
    exact (testBit_bitWord (fun k ↦ f (v "helpBase" + (3 * k + 1))) _ k hk).symm
  · intro k hk
    exact mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))
  · intro k hk
    exact mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
      ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))))
  · rw [show backBase v + (v "rslot" - backBase v) = v "rslot" by omega]
    exact mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_singleton.mpr rfl))))

/-- The add-back's output label of a reading of the saved sign. -/
def backL (v : String → Nat) (m : Nat) (f : Nat → Bool) : Nat → Bool :=
  HoareModAddBackFamily.label (v "helpBase") (v "ell") (backBase v) (v "rslot" - backBase v)
    (bitWord f (v "dim")) (result (v "ell") (v "modulus") (rail1W v f)) m

/-- The add-back's phase of a reading of the saved sign. -/
noncomputable def backPhase (v : String → Nat) (m : Nat) (f : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ (m * wrap (v "ell") (rail1W v f))

theorem input_vec (v : String → Nat) (g : Geo v) (f : Nat → Bool)
    (hf : Meets (backCells v) f) :
    f_to_vec (v "dim") (HoareModAddBackSourceConsume.inputLabel (backVals v)
      (bitWord f (v "dim"), rail1W v f)) = f_to_vec (v "dim") f := by
  apply f_to_vec_congr
  intro q hq
  exact (HoareModAddBackBasisLabels.input_label (v "dim") (v "helpBase") (v "ell") (backBase v)
    (v "rslot" - backBase v) (rail1W v f) f
    (HoareLoop3A2ArithmeticLabels.input_cells _ _ _ _ _ f (input_facts v g f hf)) q hq).symm

/-! ### The add-back on a pair -/

/-- The parsed conditional add-back row on an admitted pair: the saved record is classical and
each reading keeps the half weight, both saved-sign phases and the output labels. -/
theorem back_pair (B : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (m : Fin (2 ^ 1))
    (rs : List Nat) (hcover : ∀ q, backBase v ≤ q → q < backBase v + v "ell" → q ∈ rs)
    (f f' : Nat → Bool) (hf : Meets (backCells v) f) (hf' : Meets (backCells v) f') :
    RecordPartition.ClassicalOn (v "dim") (v "rslot") 1
        (c_eval (backC v) (outerOf (v "dim") f f')) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (v "rslot") 1 m
        (c_eval (backC v) (outerOf (v "dim") f f'))) =
      forgetRest (v "dim") rs ((backPhase v m.val f * star (backPhase v m.val f') *
        (1 / 2 : ℂ)) • outerOf (v "dim") (backL v m.val f) (backL v m.val f')) := by
  have g := geo v h
  have hlay : HoareModAddBackPlacement.Layout (backVals v "dim") (backVals v "base")
      (backVals v "bits") (backVals v "cb") (backVals v "rOff") :=
    HoareLoop3A2Parameters.back_layout v h
  let canon : Bool → HoareModAddBackFamily.Index := fun z ↦
    (bitWord (if z then f' else f) (v "dim"), rail1W v (if z then f' else f))
  have hcan : ∀ i ∈ (Finset.univ : Finset Bool),
      canon i ∈ HoareModAddBackFamily.indices (backVals v "dim") (backVals v "bits") := by
    intro i _
    exact (HoareModAddBackFamily.mem_indices _ _ _).mpr ⟨bitWord_lt _ _, bitWord_lt _ _⟩
  let a0 : Bool → ℂ := Pi.single false 1
  let a1 : Bool → ℂ := Pi.single true 1
  have hp := HoareModAddBackSourceConsume.row_on_pairs B (backCtx c v) (backVals v)
    (back_vals c v hv) hlay rfl Finset.univ a0 a1 canon hcan
    rs hcover (backC v) (back_rows B c v hv) m
  dsimp only at hp
  have hslot : backVals v "cb" + backVals v "rOff" = v "rslot" :=
    HoareLoop3A2Parameters.persistent v h
  have hin : (∑ i ∈ (Finset.univ : Finset Bool), a0 i • f_to_vec (backVals v "dim")
        (HoareModAddBackSourceConsume.inputLabel (backVals v) (canon i))) *
      (∑ i ∈ (Finset.univ : Finset Bool), a1 i • f_to_vec (backVals v "dim")
        (HoareModAddBackSourceConsume.inputLabel (backVals v) (canon i)))ᴴ =
      outerOf (v "dim") f f' := by
    show (∑ i ∈ (Finset.univ : Finset Bool), a0 i • f_to_vec (v "dim")
        (HoareModAddBackSourceConsume.inputLabel (backVals v) (canon i))) *
      (∑ i ∈ (Finset.univ : Finset Bool), a1 i • f_to_vec (v "dim")
        (HoareModAddBackSourceConsume.inputLabel (backVals v) (canon i)))ᴴ =
      outerOf (v "dim") f f'
    simp only [a0, a1, Fintype.sum_bool, Pi.single_apply, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, one_smul, zero_smul, add_zero,
      zero_add, canon]
    unfold outerOf
    rw [input_vec v g f hf, input_vec v g f' hf']
  have hout : (∑ i ∈ (Finset.univ : Finset Bool), (a0 i *
        (-1 : ℂ) ^ (m.val * wrap (backVals v "bits") (canon i).2)) •
        f_to_vec (backVals v "dim") (HoareModAddBackSourceConsume.outputLabel (backVals v)
          m.val (canon i))) *
      (∑ i ∈ (Finset.univ : Finset Bool), (a1 i *
        (-1 : ℂ) ^ (m.val * wrap (backVals v "bits") (canon i).2)) •
        f_to_vec (backVals v "dim") (HoareModAddBackSourceConsume.outputLabel (backVals v)
          m.val (canon i)))ᴴ =
      (backPhase v m.val f * star (backPhase v m.val f')) •
        outerOf (v "dim") (backL v m.val f) (backL v m.val f') := by
    show (∑ i ∈ (Finset.univ : Finset Bool), (a0 i *
        (-1 : ℂ) ^ (m.val * wrap (v "ell") (canon i).2)) •
        f_to_vec (v "dim") (HoareModAddBackSourceConsume.outputLabel (backVals v)
          m.val (canon i))) *
      (∑ i ∈ (Finset.univ : Finset Bool), (a1 i *
        (-1 : ℂ) ^ (m.val * wrap (v "ell") (canon i).2)) •
        f_to_vec (v "dim") (HoareModAddBackSourceConsume.outputLabel (backVals v)
          m.val (canon i)))ᴴ = _
    simp only [a0, a1, Fintype.sum_bool, Pi.single_apply, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, zero_smul,
      add_zero, zero_add, canon]
    unfold outerOf backPhase backL
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rfl
  rw [hin, hslot] at hp
  refine ⟨hp.1, hp.2.trans ?_⟩
  rw [hout]
  show forgetRest (v "dim") rs ((1 / 2 : ℂ) • ((backPhase v m.val f *
    star (backPhase v m.val f')) • outerOf (v "dim") (backL v m.val f) (backL v m.val f'))) = _
  rw [smul_smul, mul_comm (1 / 2 : ℂ)]

/-! ### The add-back on a retained pair-sum marginal -/

theorem backL_keep (v : String → Nat) (g : Geo v) (m : Nat) (f : Nat → Bool) (q : Nat)
    (hq : v "cb" ≤ q ∧ q < backBase v) : backL v m f q = f q := by
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.slot; have := g.slot_dim; have := g.pow_gt
  unfold backL HoareModAddBackFamily.label HoareConstAddCoherent.labIn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by unfold ModAddBackRow.flagW; omega),
    if_neg (by omega)]
  exact testBit_bitWord _ _ _ (by omega)

theorem rail1W_congr (v : String → Nat) (f f' : Nat → Bool)
    (h : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 1)) = f' (v "helpBase" + (3 * k + 1))) :
    rail1W v f = rail1W v f' :=
  bitWord_congr _ _ _ h

theorem backL_congr (v : String → Nat) (g : Geo v) (m : Nat) (f f' : Nat → Bool)
    (hoff : ∀ q, q < v "dim" → q ∉ midRecs v → f q = f' q) :
    ∀ q, q < v "dim" → q ∉ midRecs v → backL v m f q = backL v m f' q := by
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.slot; have := g.slot_dim; have := g.pow_gt
  have hr : rail1W v f = rail1W v f' := rail1W_congr v f f' (fun k hk ↦
    hoff _ (by omega) (fun hm ↦ by have := (mem_midRecs v g _).mp hm; omega))
  intro q hq hqm
  unfold backL HoareModAddBackFamily.label HoareConstAddCoherent.labIn
  rw [hr, testBit_bitWord _ _ _ hq, testBit_bitWord _ _ _ hq, hoff q hq hqm]

/-- One reading of the saved sign: the add-back on a retained pair-sum marginal. -/
theorem back_stage (B : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (m : Fin (2 ^ 1))
    (sigma : DensityMat (v "dim")) (hpos : sigma.PosSemidef)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 → Meets (backCells v) (Fl x) ∧ Meets (backCells v) (Gl x))
    (he : forgetRest (v "dim") (midRecs v) sigma =
      forgetRest (v "dim") (midRecs v) (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    forgetRest (v "dim") (recBack v ++ midRecs v) (RecordPartition.branch (v "dim")
        (v "rslot") 1 m (c_eval (backC v) sigma)) =
      forgetRest (v "dim") (recBack v ++ midRecs v) (∑ x ∈ T,
        (w x * (backPhase v m.val (Fl x) * star (backPhase v m.val (Gl x)) * (1 / 2 : ℂ))) •
          outerOf (v "dim") (backL v m.val (Fl x)) (backL v m.val (Gl x))) := by
  have g := geo v h
  have := g.slot; have := g.slot_dim
  have hL := backCells_fit v g
  have hLK := backCells_off v g
  have hsupp := ReadoutGraphSupport.supported_of_satCells (backCells v) hL sigma
    (ReadoutGraphSupport.satCells_of_marginal (midRecs v) (midRecs_dim v g) (backCells v) hL
      hLK sigma hpos T w Fl Gl he hmeet)
  have hR : ∀ q ∈ recBack v, q < v "dim" := fun q hq ↦ by
    have := (mem_recs_iff _ _ _).mp hq; omega
  have stage := marginal_stage (midRecs v) (recBack v) (midRecs_dim v g) hR
    (Meets (backCells v)) (meets_invariant (midRecs v) (backCells v) hL hLK)
    (selectLin (backC v) (v "rslot") 1 m)
    (fun f f' ↦ backPhase v m.val f * star (backPhase v m.val f') * (1 / 2 : ℂ))
    (backL v m.val)
    (fun f _ q hq ↦ backL_keep v g m.val f q ((mem_midRecs v g q).mp hq))
    (fun f f' _ _ hoff q hq hr ↦ backL_congr v g m.val f f' hoff q hq hr)
    (fun f f' e e' hf hf' he' he'' hoff ↦ by
      show backPhase v m.val f * star (backPhase v m.val f') * (1 / 2 : ℂ) =
        backPhase v m.val e * star (backPhase v m.val e') * (1 / 2 : ℂ)
      have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.pow_gt
      have := g.back_eq
      have r1 : rail1W v f = rail1W v e := rail1W_congr v f e (fun k hk ↦
        (hoff _ (by omega) (fun hm ↦ by have := (mem_midRecs v g _).mp hm; omega)).1)
      have r2 : rail1W v f' = rail1W v e' := rail1W_congr v f' e' (fun k hk ↦
        (hoff _ (by omega) (fun hm ↦ by have := (mem_midRecs v g _).mp hm; omega)).2)
      unfold backPhase
      rw [r1, r2])
    (fun f f' hf hf' ↦ (back_pair B c v hv h m (recBack v ++ midRecs v)
      (fun q hlo hhi ↦ List.mem_append_left _ ((mem_recs_iff _ _ _).mpr ⟨hlo, hhi⟩))
      f f' hf hf').2)
    sigma hsupp T w Fl Gl hmeet he
  exact stage

/-! ### The uncopies -/

/-- The two uncopies' output below the record band depends only on the input there. -/
theorem uncopied_congr (v : String → Nat) (g : Geo v) (f f' : Nat → Bool)
    (hf : ∀ w, w < v "cb" → f w = f' w) (w : Nat) (hw : w < v "cb") :
    HoareLoop3CoherentCopies.uncopied v f w = HoareLoop3CoherentCopies.uncopied v f' w := by
  have hd := g.dlog_res; have hr := g.res_help; have hh := g.help_addr
  have ha := g.addr_pp; have hp := g.pp_cb; have hpg := g.pow_gt
  have ctl (high : Bool) (i : Nat) (hi : i < v "w3") :
      HoareLoop3CopyContract.values v high "cBase" + 3 * i < v "cb" := by
    simp only [Nat.add_mul, Nat.one_mul] at hd hr
    cases high <;> simp [HoareLoop3CopyContract.values] <;> omega
  have tgt (high : Bool) (i : Nat) (hi : i < v "w3") :
      HoareLoop3CopyContract.values v high "tBase" + 1 * i < v "cb" := by
    cases high <;> simp [HoareLoop3CopyContract.values] <;> omega
  unfold HoareLoop3CoherentCopies.uncopied HoareLoop3CoherentCopies.act
  apply HoareUnloop3StepCells.cascade_congr _ _ _ _ (· < v "cb") _ _ _ (v "w3") (ctl true)
    (tgt true) w hw
  exact HoareUnloop3StepCells.cascade_congr _ _ _ _ (· < v "cb") _ _ hf (v "w3") (ctl false)
    (tgt false)

/-- The two uncopies. -/
noncomputable def uncopyC (v : String → Nat) : BaseCom (v "dim") :=
  .useq (copyC v false) (copyC v true)

theorem uncopy_pair (R : Nat) (c : Ctx) (v : String → Nat) (h : StepLayout v)
    (f f' : Nat → Bool) :
    c_eval (uncopyC v) (outerOf (v "dim") f f') =
      outerOf (v "dim") (HoareLoop3CoherentCopies.uncopied v f)
        (HoareLoop3CoherentCopies.uncopied v f') :=
  HoareUnloop3StepCells.uncopies_pair R c v (fun high ↦ HoareLoop3CopyContract.geometry v h high)
    (fun high ↦ HoareLoop3A2Callees.copies R c v high) f f'

/-- The two uncopies on a retained pair-sum marginal over record wires. -/
theorem uncopy_stage (R : Nat) (c : Ctx) (v : String → Nat) (h : StepLayout v)
    (K : List Nat) (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < v "dim") (sigma : DensityMat (v "dim"))
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    forgetRest (v "dim") K (c_eval (uncopyC v) sigma) =
      forgetRest (v "dim") K (∑ x ∈ T, w x •
        outerOf (v "dim") (HoareLoop3CoherentCopies.uncopied v (Fl x))
          (HoareLoop3CoherentCopies.uncopied v (Gl x))) := by
  have g := geo v h
  have ha := g.addr_pp; have hp := g.pp_cb; have hpg := g.pow_gt
  have hbe := g.back_eq; have hsl := g.slot; have hsd := g.slot_dim
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ (hK q hq).2
  have stage := marginal_stage K [] hKdim (by simp) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (evalLin (uncopyC v)) (fun _ _ ↦ (1 : ℂ)) (HoareLoop3CoherentCopies.uncopied v)
    (fun f _ q hq ↦ HoareLoop3CoherentCopies.uncopied_off v f q
      (Or.inr (by have := (hK q hq).1; omega)))
    (fun f f' _ _ hoff q hq hr ↦ by
      by_cases hc : q < v "cb"
      · exact uncopied_congr v g f f' (fun w' hw' ↦ hoff w' (by omega)
          (fun hm ↦ by have := (hK w' hm).1; omega)) q hc
      · rw [HoareLoop3CoherentCopies.uncopied_off v f q (Or.inr (by omega)),
          HoareLoop3CoherentCopies.uncopied_off v f' q (Or.inr (by omega))]
        exact hoff q hq hr)
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun f f' _ _ ↦ by
      rw [one_smul]
      exact congrArg _ (uncopy_pair R c v h f f'))
    sigma (fun _ _ _ ↦ ⟨trivial, trivial⟩) T w Fl Gl (fun _ _ _ ↦ ⟨trivial, trivial⟩) he
  simpa only [List.nil_append, mul_one] using stage

/-- One branch of a record band, as a linear map. -/
noncomputable def branchLin (dim base width : Nat) (m : Fin (2 ^ width)) :
    DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun rho := RecordPartition.branch dim base width m rho
  map_add' x y := by
    simp only [RecordPartition.branch, Matrix.mul_add, Matrix.add_mul]
  map_smul' k x := by
    simp only [RecordPartition.branch_smul, RingHom.id_apply]

/-- The uncopies commute with every branch of the saved record. -/
theorem uncopy_branch (R : Nat) (c : Ctx) (v : String → Nat) (h : StepLayout v)
    (m : Fin (2 ^ 1)) (X : DensityMat (v "dim")) :
    RecordPartition.branch (v "dim") (v "rslot") 1 m (c_eval (uncopyC v) X) =
      c_eval (uncopyC v) (RecordPartition.branch (v "dim") (v "rslot") 1 m X) := by
  have g := geo v h
  have hs := g.slot; have hsd := g.slot_dim; have ha := g.addr_pp; have hp := g.pp_cb
  have hb : v "rslot" + 1 ≤ v "dim" := hsd
  let L : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    selectLin (uncopyC v) (v "rslot") 1 m -
      (evalLin (uncopyC v)).comp (branchLin (v "dim") (v "rslot") 1 m)
  have hL (Y : DensityMat (v "dim")) : L Y =
      RecordPartition.branch (v "dim") (v "rslot") 1 m (c_eval (uncopyC v) Y) -
        c_eval (uncopyC v) (RecordPartition.branch (v "dim") (v "rslot") 1 m Y) := rfl
  have hz := linear_zero_of_supported (fun _ ↦ True) L (fun f f' _ _ ↦ by
    rw [hL, uncopy_pair R c v h, HoareUnloop3StepCells.branch_outerOf hb,
      HoareUnloop3StepCells.branch_outerOf hb, c_eval_smul, uncopy_pair R c v h, sub_eq_zero]
    have e (u : Nat → Bool) : ewWord (v "rslot") 1 (HoareLoop3CoherentCopies.uncopied v u) =
        ewWord (v "rslot") 1 u := by
      apply bitWord_congr
      intro j hj
      exact HoareLoop3CoherentCopies.uncopied_off v u _ (Or.inr (by
        have := g.back_eq; have := g.pow_gt; omega))
    rw [e, e]) X (fun _ _ _ ↦ ⟨trivial, trivial⟩)
  rw [hL] at hz
  exact sub_eq_zero.mp hz

#verify_clean back_vals
#verify_clean back_rows
#verify_clean backCells_mem
#verify_clean backCells_fit
#verify_clean backCells_off
#verify_clean input_facts
#verify_clean input_vec
#verify_clean back_pair
#verify_clean backL_keep
#verify_clean backL_congr
#verify_clean back_stage
#verify_clean uncopied_congr
#verify_clean uncopy_pair
#verify_clean uncopy_stage
#verify_clean uncopy_branch

end FormalRV.Audit.Gidney2025.HoareLoop3StepCells
