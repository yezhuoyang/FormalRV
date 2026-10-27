import FormalRV.QParamSpec.Hoare.MixAction
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Core.WordContract

/-!
# From a measuring relabelling to a marginal action on words

`MixAct C P R A` states a measuring command on pairs of basis labels: it relabels them by `A` and
leaves its records `R` a uniform mixture.  GE2021's `MargAction C inp rs out` states it on pairs of
basis words, once the wires `rs` are forgotten.  `MixAct.margAction`: when every input word
`inp z` is an admitted label, its relabelling reads `out z` below `dim`, and the records lie among
the forgotten wires, the first gives the second (`outer_label_word`, then
`forgetRest_normalized_mix`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open GEWordContract (MargAction word outer_label_word)

/-- a word below `2^dim`, read as a label and packed again -/
theorem bitWord_testBit_lt {dim z : Nat} (hz : z < 2 ^ dim) :
    FormalRV.QParamSpec.BasisRail.bitWord z.testBit dim = z :=
  (bitWord_eq_iff _ dim z hz).mpr (fun _ _ ↦ rfl)

/-- ★★ **A measuring relabelling is a marginal action** on the words it admits -/
theorem MixAct.margAction {dim : Nat} {C : BaseCom dim} {P : (Nat → Bool) → Prop} {R : List Nat}
    {A : (Nat → Bool) → Nat → Bool} (h : MixAct C P R A) (inp out : Nat → Nat) (rs : List Nat)
    (hR : ∀ w ∈ R, w ∈ rs) (hinp : ∀ z, z < 2 ^ dim → inp z < 2 ^ dim)
    (hout : ∀ z, z < 2 ^ dim → out z < 2 ^ dim) (hP : ∀ z, z < 2 ^ dim → P (inp z).testBit)
    (hA : ∀ z, z < 2 ^ dim → ∀ q, q < dim → A (inp z).testBit q = (out z).testBit q) :
    MargAction C inp rs out := by
  intro z z' hz hz'
  have hpack : ∀ y, y < 2 ^ dim →
      FormalRV.QParamSpec.BasisRail.bitWord (A (inp y).testBit) dim = out y := fun y hy ↦
    (bitWord_eq_iff _ dim _ (hout y hy)).mpr (fun q hq ↦ hA y hy q hq)
  rw [← bitWord_testBit_lt (hinp z hz), ← bitWord_testBit_lt (hinp z' hz'), ← outer_label_word,
    h _ _ (hP z hz) (hP z' hz'),
    FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix dim R rs hR,
    outer_label_word, hpack z hz, hpack z' hz']

#verify_clean MixAct.margAction

end FormalRV.QParamSpec.Hoare
