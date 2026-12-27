import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# Fourth-step arithmetic leaf on its coherent caller labels

The fourth step's arithmetic leaf consumes the placed source row on its actual coherent caller labels. Only
the record-forgotten marginal is used (`sub_marginal`). No arithmetic channel proof is used here; the supplied
leaf clause remains the composition boundary. `context`, `sub_layout`, `input_label` and `output_label` give
the call's context, layout and labels.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4SubConsume

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout)
open HoareLoop4AdderReadout (recordBase)
open HoareCascadeConsume (superOf_congr_on)
open ResourceProof (gDefs)

noncomputable def context (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("base", (v "accBase" : ℂ)),
      ("bits", (v "f" : ℂ)), ("cb", (recordBase v : ℂ))] ++ c.vars }

theorem context_values (c : Ctx) (v : String → Nat) :
    HoareModAddSubCoherent.Values (context c v) (v "dim") (v "accBase") (v "f")
      (recordBase v) := by
  constructor <;> simp [context, Ctx.lookupVar]

theorem sub_layout (v : String → Nat) (h : Layout v) :
    HoareModAddSubCoherent.LayoutAt (v "dim") (v "accBase") (v "f") (recordBase v) := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hg := bands v h
  have hd := h.band_dim
  exact ⟨h.f1, by omega, by omega⟩

noncomputable def index (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool)
    (acc res : Nat) : HoareModAddSubCoherent.Index :=
  (bitWord (g2 v tanf sp acc res) (v "dim"), t1 v tanf res, acc % 2 ^ (v "f" + 1))

theorem index_mem (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool) (acc res : Nat) :
    index v tanf sp acc res ∈ HoareModAddSubCoherent.indices (v "dim") (v "f") := by
  rw [HoareModAddSubCoherent.mem_indices]
  exact ⟨bitWord_lt _ _, t1_lt v tanf res, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem input_label (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (acc res q : Nat) (hq : q < v "dim") :
    HoareModAddSubConsume.familyLabel true (v "accBase") (v "f") (recordBase v)
      (index v tanf sp acc res) q = g2 v tanf sp acc res q := by
  have hg := bands v h
  apply (HoareModAddSubCoherent.labIn_of_facts (v "dim") (v "accBase") (v "f")
    (recordBase v) (t1 v tanf res) (acc % 2 ^ (v "f" + 1))
    (g2 v tanf sp acc res) (g2_rail0 v tanf sp acc res h) ?_ ?_ ?_ q hq).symm
  · intro i hi
    rw [g2_rail1 v tanf sp acc res h i hi, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
  · intro i hi
    exact g2_rail2 v tanf sp acc res h i (by omega)
  · intro i hi
    exact g2_rec v tanf sp acc res h _ ⟨by omega, by omega⟩

theorem output_label (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (acc res q : Nat) (hq : q < v "dim") :
    HoareModAddSubConsume.familyLabel false (v "accBase") (v "f") (recordBase v)
      (index v tanf sp acc res) q = g3 v tanf sp acc res q := by
  change HoareModAddSubCoherent.labOut (v "accBase") (v "f" + 1) (recordBase v)
    (bitWord (g2 v tanf sp acc res) (v "dim")) (t1 v tanf res)
    (acc % 2 ^ (v "f" + 1)) q = _
  by_cases hr : v "accBase" ≤ q ∧ q < v "accBase" + 3 * (v "f" + 1)
  · rcases (show (q - v "accBase") % 3 = 0 ∨ (q - v "accBase") % 3 = 1 ∨
        (q - v "accBase") % 3 = 2 by omega) with h0 | h1 | h2
    · obtain ⟨i, hi, rfl⟩ : ∃ i < v "f" + 1, q = v "accBase" + 3 * i :=
        ⟨(q - v "accBase") / 3, by omega, by omega⟩
      rw [HoareModAddSubCoherent.labOut_rail0 _ _ _ _ _ _ i hi,
        g3_rail0 v tanf sp acc res h i hi]
    · obtain ⟨i, hi, rfl⟩ : ∃ i < v "f" + 1, q = v "accBase" + (3 * i + 1) :=
        ⟨(q - v "accBase") / 3, by omega, by omega⟩
      rw [HoareModAddSubCoherent.labOut_rail1 _ _ _ _ _ _ i hi,
        g3_rail1 v tanf sp acc res h i hi]
      congr 1
      unfold bsum
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
    · obtain ⟨i, hi, rfl⟩ : ∃ i < v "f" + 1, q = v "accBase" + (3 * i + 2) :=
        ⟨(q - v "accBase") / 3, by omega, by omega⟩
      rw [HoareModAddSubCoherent.labOut_rail2 _ _ _ _ _ _ i hi,
        g3_rail2 v tanf sp acc res h i hi]
  unfold HoareModAddSubCoherent.labOut HoareModAddSubCoherent.labIn
  rw [ite_eq_right hr]
  have hread := g3_off v tanf sp acc res h q (fun i hi ↦ by omega)
  by_cases hc : recordBase v ≤ q ∧ q < recordBase v + (v "f" + 1 - 1)
  · rw [ite_eq_left hc]
    have hg := bands v h
    exact (g3_rec v tanf sp acc res h q ⟨by omega, by omega⟩).symm
  · rw [ite_eq_right hc, testBit_bitWord _ _ _ hq, hread]

theorem sub_marginal (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tanf : Nat → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (acc res : ι → Nat)
    (rs : List Nat) (hrs : ∀ q, recordBase v ≤ q → q < recordBase v + v "f" → q ∈ rs)
    (C : BaseCom (v "dim"))
    (callee : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail (context c v)
      (fun cc ↦ SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") C)) :
    forgetRest (v "dim") rs (c_eval C (superOf (v "dim") S α
      (fun x ↦ g2 v tanf (sp x) (acc x) (res x)))) =
      forgetRest (v "dim") rs (superOf (v "dim") S α
        (fun x ↦ g3 v tanf (sp x) (acc x) (res x))) := by
  have hin := superOf_congr_on (v "dim") S α _ _
    (fun x _ q hq ↦ input_label v h tanf (sp x) (acc x) (res x) q hq)
  have hout := superOf_congr_on (v "dim") S α _ _
    (fun x _ q hq ↦ output_label v h tanf (sp x) (acc x) (res x) q hq)
  rw [← hin, ← hout]
  exact HoareModAddSubConsume.row_on_family F (context c v) (v "dim") (v "accBase")
    (v "f") (recordBase v) (context_values c v) (sub_layout v h) S α
    (fun x ↦ index v tanf (sp x) (acc x) (res x))
    (fun x _ ↦ index_mem v tanf (sp x) (acc x) (res x)) rs hrs C callee

#verify_clean context_values
#verify_clean sub_layout
#verify_clean index_mem
#verify_clean input_label
#verify_clean output_label
#verify_clean sub_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4SubConsume
