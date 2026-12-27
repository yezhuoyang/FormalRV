import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# Placed comparison row on the fourth step's flag-one caller family

The fourth step consumes the placed comparison row on its actual flag-one caller family. `context`,
`context_values` and `compare_layout` give the comparator's call context and layout, `input_label` and
`phase_value` its input labels and phase, and `compare_marginal` is the marginal result.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4CompareConsume

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout)
open HoareLoop4StepLowering (cmpBase)
open HoareCompareSweep (comparisonPhase)
open ResourceProof (gDefs gCmpReq)

noncomputable def context (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("base", (v "accBase" : ℂ)),
      ("n", (v "f" + 1 : Nat)), ("cb", (cmpBase v : ℂ))] ++ c.vars }

theorem context_values (c : Ctx) (v : String → Nat) :
    HoareCompareCoherent.Values (context c v) (v "dim") (v "accBase") (v "f" + 1)
      (cmpBase v) := by
  constructor <;> simp [context, Ctx.lookupVar]

theorem compare_layout (v : String → Nat) (h : Layout v) :
    HoareCompareCoherent.LayoutAt (v "dim") (v "accBase") (v "f" + 1) (cmpBase v) := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hg := bands v h
  have hd := h.band_dim
  have hf := h.f1
  constructor <;> omega

noncomputable def index (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool)
    (acc res m1 : Nat) : HoareCompareCoherent.Index :=
  (bitWord (g8 v tanf sp acc res m1) (v "dim"),
    t2 v tanf res + 2 ^ (v "f" + 1) * accOut v tanf acc res)

theorem index_mem (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool)
    (acc res m1 : Nat) :
    index v tanf sp acc res m1 ∈ HoareCompareCoherent.indices (v "dim") (v "f" + 1) := by
  rw [HoareCompareCoherent.mem_indices]
  exact ⟨bitWord_lt _ _, FormalRV.Audit.Gidney2025.HoareCascadeCells.packed_lt _ _ _
    (t2_lt v tanf res) (accOut_lt v tanf acc res)⟩

theorem input_label (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (acc res m1 q : Nat) (hq : q < v "dim") :
    g8 v tanf sp acc res m1 q = HoareCompareCoherent.lab (v "accBase") (v "f" + 1)
      (cmpBase v) (index v tanf sp acc res m1).1 (index v tanf sp acc res m1).2 q := by
  have hg := bands v h
  apply HoareCompareCoherent.lab_of_facts (v "dim") (v "accBase") (v "f" + 1)
    (cmpBase v) (t2 v tanf res) (accOut v tanf acc res) (t2_lt v tanf res)
    (g8 v tanf sp acc res m1) (g8_rail0 v tanf sp acc res h m1)
    (g8_rail1 v tanf sp acc res h m1) (g8_rail2 v tanf sp acc res h m1) ?_ ?_ q hq
  · rw [← flag_eq]
    exact g8_flag v tanf sp acc res h m1
  · intro k hk
    exact g8_rec v tanf sp acc res h m1 _ (by constructor <;> omega)

theorem phase_value (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool)
    (acc res m1 : Nat) :
    HoareCompareConsume.phase (v "f" + 1) true (index v tanf sp acc res m1) =
      comparisonPhase (v "f" + 1) (t2 v tanf res) (accOut v tanf acc res) := by
  unfold HoareCompareConsume.phase index
  simp only [ite_true, HoareCompareCoherent.pack_mod _ _ _ (t2_lt v tanf res),
    HoareCompareCoherent.pack_shr _ _ _ (t2_lt v tanf res)]

theorem compare_marginal (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tanf : Nat → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (acc res : ι → Nat) (m1 : Nat) (rs : List Nat)
    (hrs : ∀ q, cmpBase v ≤ q → q < cmpBase v + (v "f" + 1) → q ∈ rs)
    (C : BaseCom (v "dim"))
    (callee : underBinders gDefs (F + 1) gCmpReq.binders.tail (context c v)
      (fun cc ↦ SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc (v "dim") C)) :
    forgetRest (v "dim") rs (c_eval C (superOf (v "dim") S α
      (fun x ↦ g8 v tanf (sp x) (acc x) (res x) m1))) =
      forgetRest (v "dim") rs (superOf (v "dim") S (fun x ↦ α x *
        comparisonPhase (v "f" + 1) (t2 v tanf (res x)) (accOut v tanf (acc x) (res x)))
        (fun x ↦ g8 v tanf (sp x) (acc x) (res x) m1)) := by
  have he := HoareCompareConsume.row_on_superposition F (context c v) (v "dim")
    (v "accBase") (v "f" + 1) (cmpBase v) (context_values c v) (compare_layout v h)
    S α (fun x ↦ index v tanf (sp x) (acc x) (res x) m1)
    (fun x _ ↦ index_mem v tanf (sp x) (acc x) (res x) m1) _
    (fun x _ q hq ↦ input_label v h tanf (sp x) (acc x) (res x) m1 q hq) rs hrs C callee
  simpa only [phase_value] using! he

#verify_clean context_values
#verify_clean compare_layout
#verify_clean index_mem
#verify_clean input_label
#verify_clean phase_value
#verify_clean compare_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4CompareConsume
