import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.Record.RecordMixtureConsume
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSemantic
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphConsume

/-!
# The complete readout channel from the authored conditional rows

This module reconstructs the complete readout channel by consuming every authored conditional row. Four
amplitude instances of the parsed row determine every cross term (`selected_pairs`), the source rows also
establish full record classicality for cross terms (`classical_pairs`), and `mixed_graph` consumes the same
parsed row on arbitrary finite linear combinations of graph pairs, including mixed spectators.
`parsed_mixed_graph` binds that consequence to the actual parsed gadget and evaluated arguments.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphChannel

open scoped BigOperators Classical
open Matrix FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Audit.Gidney2025.HoareReadoutContracts (Geometry)
open ReadoutGraphValues (defs word)
open ReadoutGraphSourceCheck (row bound inputKet outputKet)
open ReadoutGraphAssertions (Values names var_value graphWord)
open ReadoutGraphSemantic (reading values reading_values)
open ReadoutGraphDensity (indices)
open ReadoutGraphFamily (input output sign)

theorem requires_of_geometry (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) (ht : v "top" ≤ v "cb") : SProp'.holds defs F c row.requires := by
  rw [ReadoutGraphSourceCheck.new_guard]
  have hv (s : String) (hs : s ∈ names) := var_value F c v hc s hs
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hv _ (by simp [names]))
    hg.stride_pos, ?_, holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])))
      (hv _ (by simp [names])) hg.record_fit, ?_,
    holds_le _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])) ht⟩
  · intro k hk
    rw [valN_toN (hv _ (by simp [names]))] at hk
    have hck := ReadoutGraphSource.values_bind hc "k" (by simp [names]) (k : ℂ)
    exact holds_lt _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (var_value _ _ v hck _ (by simp [names]))
        (evalF_mul_nat _ _ _ _ _ _ _ (var_value _ _ v hck _ (by simp [names]))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (var_value _ _ v hck _ (by simp [names])) (hg.data_fit k hk)
  · intro i hi j hj
    rw [valN_toN (hv _ (by simp [names]))] at hi
    have hci := ReadoutGraphSource.values_bind hc "i" (by simp [names]) (i : ℂ)
    have hcij := ReadoutGraphSource.values_bind hci "j" (by simp [names]) (j : ℂ)
    rw [valN_toN (var_value _ _ v hci _ (by simp [names]))] at hj
    exact holds_ne _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (var_value _ _ v hcij _ (by simp [names]))
        (evalF_mul_nat _ _ _ _ _ _ _ (var_value _ _ v hcij _ (by simp [names]))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (evalF_add_nat _ _ _ _ _ _ _ (var_value _ _ v hcij _ (by simp [names]))
        (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))) (hg.separated i j hi hj)

theorem geometry_values (v : String → Nat) (hg : Geometry v) (m : Nat) :
    Geometry (values v m) := by
  exact ⟨hg.stride_pos, hg.data_fit, hg.record_fit, hg.separated⟩

noncomputable def inputState (v : String → Nat) (a b : Nat → ℂ) : DensityMat (v "dim") :=
  superOf (v "dim") (indices v) a
    (fun z ↦ input (v "base") (v "stride") (v "W") (word (v "W") (b z)) z)

noncomputable def outputState (v : String → Nat) (a b : Nat → ℂ)
    (m : Fin (2 ^ v "W")) : DensityMat (v "dim") :=
  (1 / 2 : ℂ) ^ v "W" • superOf (v "dim") (indices v)
    (fun z ↦ a z * sign (v "W") m.val (word (v "W") (b z)))
    (output (v "cb") (v "W") m.val)

theorem selected (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    (a b : Nat → ℂ) (m : Fin (2 ^ v "W")) :
    RecordPartition.ClassicalOn (v "dim") (v "cb") (v "W")
        (c_eval C (inputState v a b)) ∧
      RecordPartition.branch (v "dim") (v "cb") (v "W") m
        (c_eval C (inputState v a b)) = outputState v a b m := by
  have hc' := reading_values c v hc m.val a b
  have hm : m.val < toN (SExpr.evalF defs (F + 2) c bound) := by
    rw [bound, valN_toN (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (var_value _ _ v hc _ (by simp [names])))]
    exact m.isLt
  unfold SourceRow RecordRows.Row at rows
  rw [ReadoutGraphSourceCheck.binders] at rows
  have hreq := requires_of_geometry (F + 2) (reading c m.val a b) (values v m.val) hc'
    (geometry_values v hg m.val) ht
  have rr := rows m.val hm a b hreq
  have h := ReadoutGraphConsume.at_row F (reading c m.val a b) (values v m.val) hc'
    hr m rfl hreq C rr
  rw [ReadoutGraphDensity.input_density F _ _ hc',
    ReadoutGraphDensity.output_density F _ _ hc'] at h
  simpa only [inputState, outputState, indices, graphWord, reading, values,
    String.reduceEq, ite_false, ite_true, Ctx.lookupAmp, List.append_assoc,
    List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true, ↓reduceIte] using! h

theorem family (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    (a b : Nat → ℂ) : c_eval C (inputState v a b) = ∑ m, outputState v a b m := by
  have h := selected F c v hc hr hg ht C rows a b ⟨0, by positivity⟩
  calc
    c_eval C (inputState v a b) =
        ∑ m, RecordPartition.branch (v "dim") (v "cb") (v "W") m
          (c_eval C (inputState v a b)) := h.1
    _ = ∑ m, outputState v a b m := by
      apply Finset.sum_congr rfl
      intro m _
      exact (selected F c v hc hr hg ht C rows a b m).2

#verify_clean requires_of_geometry
#verify_clean geometry_values
#verify_clean selected
#verify_clean family

/-- The finite amplitude sum, as a linear map. -/
noncomputable def familyKet (dim : Nat) (S : Finset Nat)
    (ket : Nat → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ where
  toFun a := ∑ z ∈ S, a z • ket z
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k a := by
    simp only [Pi.smul_apply, smul_eq_mul, SemigroupAction.mul_smul,
      Finset.smul_sum, RingHom.id_apply]

/-- Vector form of the existing parsed graph input family. -/
noncomputable def graphKet (v : String → Nat) (b : Nat → ℂ) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  familyKet (v "dim") (indices v) (fun z ↦ f_to_vec (v "dim")
    (input (v "base") (v "stride") (v "W") (word (v "W") (b z)) z))

/-- Vector form of its selected output, before the source weight. -/
noncomputable def signedKet (v : String → Nat) (b : Nat → ℂ) (m : Fin (2 ^ v "W")) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  familyKet (v "dim") (indices v) (fun z ↦
    sign (v "W") m.val (word (v "W") (b z)) •
      f_to_vec (v "dim") (output (v "cb") (v "W") m.val z))

/-- Four amplitude instances of the parsed row determine every cross term. -/
theorem selected_pairs (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    (a a' b : Nat → ℂ) (m : Fin (2 ^ v "W")) :
    RecordPartition.branch (v "dim") (v "cb") (v "W") m
      (c_eval C (graphKet v b a * (graphKet v b a')ᴴ)) =
      (1 / 2 : ℂ) ^ v "W" • (signedKet v b m a * (signedKet v b m a')ᴴ) := by
  let L : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    { toFun := fun rho ↦ RecordPartition.branch (v "dim") (v "cb") (v "W") m (c_eval C rho)
      map_add' := fun x y ↦ by
        simp only [c_eval_add, RecordPartition.branch, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun k x ↦ by
        simp only [c_eval_smul, RecordPartition.branch_smul, RingHom.id_apply] }
  let R : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    (1 / 2 : ℂ) ^ v "W" • LinearMap.id
  apply linear_pair_of_pure_family L R _ (signedKet v b m) ?_ a a'
  intro x
  simpa only [L, R, familyKet, graphKet, signedKet, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.coe_mk, AddHom.coe_mk, inputState, outputState, superOf_eq_ket, smul_smul] using!
    (selected F c v hc hr hg ht C rows x b m).2

/-- Source rows also establish full record classicality for cross terms. -/
theorem classical_pairs (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    (a a' b : Nat → ℂ) : RecordPartition.ClassicalOn (v "dim") (v "cb") (v "W")
      (c_eval C (graphKet v b a * (graphKet v b a')ᴴ)) := by
  let L : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    { toFun := c_eval C
      map_add' := c_eval_add C
      map_smul' := fun k x ↦ c_eval_smul C k x }
  let R : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    { toFun := fun rho ↦ ∑ m, RecordPartition.branch (v "dim") (v "cb") (v "W") m
        (c_eval C rho)
      map_add' := fun x y ↦ by
        simp only [c_eval_add, RecordPartition.branch, Matrix.mul_add,
          Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun k x ↦ by
        simp only [c_eval_smul, RecordPartition.branch_smul, Finset.smul_sum,
          RingHom.id_apply] }
  apply linear_pair_of_pure_family L R (graphKet v b) (graphKet v b) ?_ a a'
  intro x
  have h := (selected F c v hc hr hg ht C rows x b ⟨0, by positivity⟩).1
  simpa only [RecordPartition.ClassicalOn, L, R, graphKet, familyKet,
    LinearMap.coe_mk, AddHom.coe_mk, inputState, superOf_eq_ket] using! h

/-- Consume the same parsed row on arbitrary finite linear combinations of graph pairs.
This includes mixed spectators and their correlations, provided the input has this form. -/
theorem mixed_graph (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    {ι : Type} (S : Finset ι) (p : ι → ℂ) (a a' : ι → Nat → ℂ) (b : Nat → ℂ)
    (m : Fin (2 ^ v "W")) :
    RecordPartition.ClassicalOn (v "dim") (v "cb") (v "W")
        (c_eval C (∑ i ∈ S, p i • (graphKet v b (a i) * (graphKet v b (a' i))ᴴ))) ∧
      RecordPartition.branch (v "dim") (v "cb") (v "W") m
        (c_eval C (∑ i ∈ S, p i • (graphKet v b (a i) * (graphKet v b (a' i))ᴴ))) =
      ∑ i ∈ S, p i • ((1 / 2 : ℂ) ^ v "W" •
        (signedKet v b m (a i) * (signedKet v b m (a' i))ᴴ)) := by
  apply RecordMixtureConsume.row_on_sum (v "dim") (v "cb") (v "W") C S p _ [] m _
    (fun i rho ↦ rho = graphKet v b (a i) * (graphKet v b (a' i))ᴴ) (fun _ _ ↦ rfl)
  intro i hi rho hin
  subst rho
  exact ⟨classical_pairs F c v hc hr hg ht C rows (a i) (a' i) b,
    selected_pairs F c v hc hr hg ht C rows (a i) (a' i) b m⟩

#verify_clean selected_pairs
#verify_clean classical_pairs
#verify_clean mixed_graph

/-- Bind the mixed-input consequence to the actual parsed gadget and evaluated arguments. -/
theorem parsed_mixed_graph (F G : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (env : VarEnv) (aenv : ArrEnv)
    {ι : Type} (S : Finset ι) (p : ι → ℂ) (a a' : ι → Nat → ℂ) (b : Nat → ℂ)
    (m : Fin (2 ^ v "W")) :
    ∃ C : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt ReadoutGraphSourceCheck.gadgets aenv (G + 6) env
        (.call row.unit [.lit (v "W"), .lit (v "base"), .lit (v "stride"),
          .lit (v "cb")] .idM)).toBaseCom aenv (v "dim") env 0 = some C ∧
      RecordPartition.ClassicalOn (v "dim") (v "cb") (v "W")
        (c_eval C (∑ i ∈ S, p i • (graphKet v b (a i) * (graphKet v b (a' i))ᴴ))) ∧
      RecordPartition.branch (v "dim") (v "cb") (v "W") m
        (c_eval C (∑ i ∈ S, p i • (graphKet v b (a i) * (graphKet v b (a' i))ᴴ))) =
      ∑ i ∈ S, p i • ((1 / 2 : ℂ) ^ v "W" •
        (signedKet v b m (a i) * (signedKet v b m (a' i))ᴴ)) := by
  obtain ⟨C, hl, rows, _⟩ := ReadoutGraphSemantic.parsed_rows F G c v hc hr env aenv
  exact ⟨C, hl, mixed_graph F c v hc hr hg ht C rows S p a a' b m⟩

#verify_clean parsed_mixed_graph

end ReadoutGraphChannel

end FormalRV.Audit.Gidney2025
