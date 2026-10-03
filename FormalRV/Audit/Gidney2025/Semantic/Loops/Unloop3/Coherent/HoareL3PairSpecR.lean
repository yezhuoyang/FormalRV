import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareL3PairSpec

/-!
The coherent `gUnloop3Round` row (repair A: `∀ i ∀ rec ∀α`), parsed from the
source.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec

qparmspec_def draftRound from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3Round"

example (F : Nat) (c : Ctx) (hr : SProp'.holds l3Defs F c draftRound.requires) : True := by
  obtain ⟨h1, hA, x3, x4, h5, x6, hB, h8, h9, e1, e2, e3, e4, e5, erv, eht, etop⟩ := hr
  trivial

#eval draftRound.binders

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
