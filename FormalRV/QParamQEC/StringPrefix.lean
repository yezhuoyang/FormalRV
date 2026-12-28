module

import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
import all Init.Data.String.Pattern.String
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice

/-!
# String prefix test as a character-list prefix

This module proves `startsWith`, which states that `line.startsWith key` equals
`key.toList.isPrefixOf line.toList`, and so exposes the character-prefix specification of Lean's
abstract string-pattern instance as a statement about character lists.
-/

public section

namespace FormalRV.QParamQEC.StringPrefix

/-- Expose the character-prefix specification of Lean's abstract string-pattern instance. -/
theorem startsWith (line key : String) :
    line.startsWith key = key.toList.isPrefixOf line.toList := by
  change String.Slice.Pattern.ForwardSliceSearcher.startsWith key.toSlice line.toSlice = _
  apply Bool.eq_iff_iff.mpr
  rw [String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff, List.isPrefixOf_iff_prefix]
  simp only [String.copy_toSlice]
  constructor
  · rintro ⟨tail, h⟩
    exact ⟨tail.toList, by simpa using congrArg String.toList h.symm⟩
  · rintro ⟨tail, h⟩
    refine ⟨String.ofList tail, ?_⟩
    apply String.toList_inj.mp
    simpa using h.symm

end FormalRV.QParamQEC.StringPrefix
