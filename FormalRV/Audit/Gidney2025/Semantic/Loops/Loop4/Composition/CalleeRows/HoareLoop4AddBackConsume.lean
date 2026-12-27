import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# Fourth-step masked add-back consumed at each first-readout branch

The fourth step's masked add-back uses its supplied placed coherent row at each first-readout branch. Its
marginal conclusion keeps every spectator required by the later flag correction. `context` and
`context_values` give the add-back's call context, and `addback_marginal` is the marginal result on a finite
coherent family.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4AddBackConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout)
open HoareLoop4AdderReadout (nextBase)
open HoareConstAddCoherent (Values Index labIn labOut maskedRow)
open HoareCascadeConsume (superOf_congr_on)
open ResourceProof (gDefs)

noncomputable def context (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("base", (v "accBase" : ℂ)),
      ("W", ((v "f" + 1 : Nat) : ℂ)), ("cb", (nextBase v : ℂ)),
      ("d", (v "trunc" : ℂ)), ("p", (v "trunc" : ℂ)),
      ("flag", (ModAddBackRow.flagW (v "f") : ℂ))] ++ c.vars }

theorem context_values (c : Ctx) (v : String → Nat) :
    Values (context c v) (v "dim") (v "accBase") (v "f" + 1) (nextBase v)
      (v "trunc") (ModAddBackRow.flagW (v "f")) := by
  constructor <;> simp [context, Ctx.lookupVar]

noncomputable def index (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool)
    (acc res m1 : Nat) : Index :=
  (bitWord (g5 v tanf sp acc res m1) (v "dim"), wrapN v tanf acc res, bsum v tanf acc res)

theorem index_mem (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool)
    (acc res m1 : Nat) :
    index v tanf sp acc res m1 ∈ HoareConstAddCoherent.indices true (v "dim") (v "f" + 1) := by
  rw [HoareConstAddCoherent.mem_indices]
  exact ⟨bitWord_lt _ _, wrapN_lt v tanf acc res, bsum_lt v tanf acc res⟩

theorem addback_marginal (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (tanf : Nat → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (acc res : ι → Nat) (m1 : Nat)
    (rs : List Nat) (hrs : ∀ q, nextBase v ≤ q → q < nextBase v + v "f" → q ∈ rs)
    (C : BaseCom (v "dim"))
    (callee : underBinders gDefs F maskedRow.binders.tail (context c v)
      (fun cc ↦ SProp'.holds gDefs F cc maskedRow.requires →
        BlockAt maskedRow gDefs F cc (v "dim") C)) :
    forgetRest (v "dim") rs (c_eval C (superOf (v "dim") S α
      (fun x ↦ g5 v tanf (sp x) (acc x) (res x) m1))) =
      forgetRest (v "dim") rs (superOf (v "dim") S α
        (fun x ↦ g6 v tanf (sp x) (acc x) (res x) m1)) := by
  rw [superOf_congr_on (v "dim") S α _ _
    (fun x _ q hq ↦ g5_shape v tanf (sp x) (acc x) (res x) h m1 q hq)]
  exact HoareConstAddConsume.row_on_superposition true F (context c v) (v "dim")
    (v "accBase") (v "f" + 1) (nextBase v) (v "trunc") (ModAddBackRow.flagW (v "f"))
    (context_values c v) (addback_geo v h) S α
    (fun x ↦ index v tanf (sp x) (acc x) (res x) m1)
    (fun x _ ↦ index_mem v tanf (sp x) (acc x) (res x) m1) _ (fun _ _ ↦ rfl)
    rs (by simpa only [Nat.add_sub_cancel] using! hrs) C callee

#verify_clean context_values
#verify_clean index_mem
#verify_clean addback_marginal

end FormalRV.Audit.Gidney2025.HoareLoop4AddBackConsume
