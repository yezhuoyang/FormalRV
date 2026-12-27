import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeCells
import FormalRV.QParamSpec.Hoare.Coherent.CoherentReindex
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure

/-!
# Cascade row on arbitrary amplitude families of the two bands

This module consumes the parsed coherent `cxCascade` row on arbitrary finite amplitude families of the two
bands: `source_family`. The row names every wire; the band marginal of a state is carried through the
lowered command because the command avoids every other wire (`c_eval_forgetRest_comm`, `rest_avoids`), and
on the marginal, a pure family state whose spectator word is zero (`vector_forget`), the row applies at the
collected amplitude. Reindexing retains collisions and all off-diagonal terms (`reindex_vector`). No circuit
action is reproved.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareCascadeFamily

open scoped BigOperators Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.QParamSpec.BasisForget (forgetRest_pure clearOn)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open SemanticProof HoareCascadeContract HoareCascadeCells

def wires (v : String → Nat) : List Nat :=
  strideWires (v "cBase") (v "cStride") (v "n") ++
    strideWires (v "tBase") (v "tStride") (v "n")

noncomputable def vector {ι : Type*} (v : String → Nat) (S : Finset ι)
    (α : ι → ℂ) (x y : ι → Nat) : Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  ∑ i ∈ S, α i • f_to_vec (v "dim") (state v (x i) (y i))

/-- The existing marginal assertion, with a finite coherent vector in place of source syntax. -/
noncomputable def assertion {ι : Type*} (v : String → Nat) (S : Finset ι)
    (α : ι → ℂ) (x y : ι → Nat) : Predicate (v "dim") := fun ρ ↦
  forgetRest (v "dim") (restWires (v "dim") (wires v)) ρ =
    forgetRest (v "dim") (restWires (v "dim") (wires v))
      (vector v S α x y * (vector v S α x y)ᴴ)

def packed (n x y : Nat) := x + 2 ^ n * y

theorem packed_lt (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    packed n x y < 2 ^ (2 * n) := HoareCascadeCells.packed_lt n x y hx hy

theorem packed_values (n x y : Nat) (hx : x < 2 ^ n) :
    packed n x y % 2 ^ n = x ∧ packed n x y >>> n = y :=
  HoareCascadeCells.packed_values n x y hx

/-- the family index of a band pair: spectator word `0`, the packed operand. -/
def key (v : String → Nat) {ι : Type*} (x y : ι → Nat) (i : ι) : Index :=
  (0, packed (v "n") (x i) (y i))

noncomputable def amplitudeContext {ι : Type*} (c : Ctx) (v : String → Nat) (S : Finset ι)
    (α : ι → ℂ) (x y : ι → Nat) : Ctx :=
  { c with amps := ("α", collectAmplitude S α (key v x y) (encode v)) :: c.amps }

theorem state_eq_label (v : String → Nat) (t : Nat → Nat) (a b : Nat) (ha : a < 2 ^ v "n") :
    label v t (0, packed (v "n") a b) = state v a (t (packed (v "n") a b)) := by
  unfold label state
  dsimp only
  rw [(packed_values _ _ _ ha).1]
  congr 1
  congr 1
  funext q
  rw [writeBits_range]
  simp

theorem reindex_vector {ι : Type*} (v : String → Nat) (S : Finset ι) (α : ι → ℂ)
    (x y : ι → Nat) (hx : ∀ i ∈ S, x i < 2 ^ v "n") (hy : ∀ i ∈ S, y i < 2 ^ v "n")
    (t : Nat → Nat) (f : ι → Nat)
    (ht : ∀ i ∈ S, t (packed (v "n") (x i) (y i)) = f i) (c : Ctx) :
    (∑ p ∈ indices v, (amplitudeContext c v S α x y).lookupAmp "α" (encode v p) •
        f_to_vec (v "dim") (label v t p)) = vector v S α x f := by
  classical
  unfold vector
  simp only [amplitudeContext, Ctx.lookupAmp, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some]
  rw [sum_collectAmplitude S (indices v) α (key v x y) (encode v)
    (fun i hi ↦ (mem_indices v _).mpr
      ⟨Nat.two_pow_pos _, packed_lt _ _ _ (hx i hi) (hy i hi)⟩)
    (fun p hp q hq he ↦ encode_injective v p q hp hq he)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [key, state_eq_label v t _ _ (hx i hi), ht i hi]

theorem rest_avoids (v : String → Nat) :
    ∀ w ∈ restWires (v "dim") (wires v), ComAvoids w (command v) := by
  intro w hw
  have hnot := of_decide_eq_true (List.mem_filter.mp hw).2
  apply command_avoids
  · intro i hi he
    exact hnot (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩))
  · intro i hi he
    exact hnot (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩))

theorem rest_lt (v : String → Nat) : ∀ w ∈ restWires (v "dim") (wires v), w < v "dim" := by
  intro w hw
  exact List.mem_range.mp (List.mem_filter.mp hw).1

/-! ### the family vector has spectator word zero, so forgetting the other wires leaves it alone -/

theorem resetAt_outerOf (dim w : Nat) (hw : w < dim) (f g : Nat → Bool) (hfg : f w = g w) :
    c_eval (resetAt dim w) (outerOf dim f g) =
      outerOf dim (update f w false) (update g w false) := by
  have key : ∀ (a : Nat → Bool) (b : Bool), a w = b →
      (if b then update a w (!b) else a) = update a w false := by
    intro a b hab
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [← hab]
      exact (update_self a w).symm
    · rfl
  show c_eval (writeCell dim w w) (outerOf dim f g) = _
  rw [writeCell_pair_channel dim w w hw hw, hfg, ite_eq_left rfl, one_smul, key f (g w) hfg,
    key g (g w) rfl]

theorem forgetRest_outerOf_clean (dim : Nat) : ∀ (rs : List Nat) (f g : Nat → Bool),
    (∀ w ∈ rs, w < dim) → (∀ w ∈ rs, f w = false) → (∀ w ∈ rs, g w = false) →
    forgetRest dim rs (outerOf dim f g) = outerOf dim f g
  | [], _, _, _, _, _ => rfl
  | w :: t, f, g, hlt, hf, hg => by
    rw [forgetRest_cons, resetAt_outerOf dim w (hlt w List.mem_cons_self) f g
      (by rw [hf w List.mem_cons_self, hg w List.mem_cons_self])]
    have hf' : update f w false = f := by
      rw [← hf w List.mem_cons_self]; exact update_self f w
    have hg' : update g w false = g := by
      rw [← hg w List.mem_cons_self]; exact update_self g w
    rw [hf', hg']
    exact forgetRest_outerOf_clean dim t f g (fun w' hw' ↦ hlt w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' ↦ hf w' (List.mem_cons_of_mem _ hw'))
      (fun w' hw' ↦ hg w' (List.mem_cons_of_mem _ hw'))

theorem state_rest (v : String → Nat) (x y : Nat) :
    ∀ w ∈ restWires (v "dim") (wires v), state v x y w = false := by
  intro w hw
  have hnot := of_decide_eq_true (List.mem_filter.mp hw).2
  unfold state
  rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi he ↦ hnot (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩))),
    writeBits_stride_off _ _ _ _ _ _ (fun i hi he ↦ hnot (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩)))]

theorem vector_forget {ι : Type*} (v : String → Nat) (S : Finset ι) (α : ι → ℂ)
    (x y : ι → Nat) :
    forgetRest (v "dim") (restWires (v "dim") (wires v))
      (vector v S α x y * (vector v S α x y)ᴴ) =
      vector v S α x y * (vector v S α x y)ᴴ := by
  unfold vector forgetRest
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Matrix.mul_sum, c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, c_eval_smul, c_eval_smul]
  congr 1
  congr 1
  exact forgetRest_outerOf_clean _ _ _ _ (rest_lt v) (state_rest v _ _) (state_rest v _ _)

/-- All amplitudes pass through the source contract, including colliding family indices. -/
theorem source_family {ι : Type*} (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (row : Block gCxCascReq gDefs (F + (v "n" + 1)) (context c v) (v "dim") (command v))
    (S : Finset ι) (α : ι → ℂ) (x y : ι → Nat)
    (hx : ∀ i ∈ S, x i < 2 ^ v "n") (hy : ∀ i ∈ S, y i < 2 ^ v "n") :
    Triple (assertion v S α x y) (command v)
      (assertion v S α x (fun i ↦ xorNN (v "n") (y i) (x i))) := by
  let ca := amplitudeContext c v S α x y
  have hp := family_vector F ca v h ccPreT (fun z ↦ z >>> v "n")
    (fun z x ↦ (operand_values F ca v z x).2.1)
  have hq := family_vector F ca v h ccPostT
    (fun z ↦ xorNN (v "n") (z >>> v "n") (z % 2 ^ v "n"))
    (fun z x ↦ (operand_values F ca v z x).2.2.1)
  rw [reindex_vector v S α x y hx hy _ y
    (fun i hi ↦ (packed_values _ _ _ (hx i hi)).2) c] at hp
  rw [reindex_vector v S α x y hx hy _ (fun i ↦ xorNN (v "n") (y i) (x i))
    (fun i hi ↦ by rw [(packed_values _ _ _ (hx i hi)).1,
      (packed_values _ _ _ (hx i hi)).2]) c] at hq
  have step : BlockAt gCxCascReq gDefs (F + (v "n" + 1)) (context ca v) (v "dim")
      (command v) := by
    apply row (collectAmplitude S α (key v x y) (encode v))
    exact (geometry_iff _ ca v).mpr h
  intro ρ hρ
  unfold assertion at hρ ⊢
  -- the row on the band marginal, a pure family state
  have hin : AssertionHolds gDefs (F + (v "n" + 1)) (context ca v) (v "dim")
      gCxCascReq.assumes (vector v S α x y * (vector v S α x y)ᴴ) := by
    change satisfiesKetStab gDefs _ (context ca v) _ (family ccPreT) _
    unfold satisfiesKetStab
    rw [names_all _ ca v h, hp]
  have hout := step _ hin
  change satisfiesKetStab gDefs _ (context ca v) _ (family ccPostT) _ at hout
  unfold satisfiesKetStab at hout
  rw [names_all _ ca v h, hq] at hout
  simp only [forgetRest_nil] at hout
  rw [← c_eval_forgetRest_comm _ (rest_avoids v), hρ, vector_forget, hout, vector_forget]

#verify_clean source_family

end FormalRV.Audit.Gidney2025.HoareCascadeFamily
