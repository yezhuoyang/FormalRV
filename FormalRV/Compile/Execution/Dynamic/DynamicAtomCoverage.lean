import FormalRV.Compile.Execution.Dynamic.DynamicPreparationMatch

/-!
# Coverage of the executable atom checks

This module proves coverage of the executable atom checks, stated against the independent matching
relations: `execution_complete`, `preparation_complete` and `checkAtoms_complete` show the checks accept
every atom the relations match. No successful check or supplied compiler receipt is a premise.
-/

namespace FormalRV.Compile.DynamicAtomCoverage

open DynamicPreparationMatch

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem execution_complete
    (h : ExecutionMatch.Atom code decls addressing before source target after) :
    ExecutionMatch.checkAtom code decls addressing before source target = some ⟨after, h⟩ := by
  cases h <;> simp [ExecutionMatch.checkAtom, *]

theorem preparation_complete
    (h : PreparationMatch.Atom code decls before source target after) :
    PreparationMatch.checkAtom code decls before source target = some ⟨after, h⟩ := by
  cases h with
  | preparation hk => simp [PreparationMatch.checkAtom, hk]
  | ordinary h =>
    have he := execution_complete h
    cases h <;> simp [PreparationMatch.checkAtom, he]

theorem checkAtoms_complete
    (h : List.Forall₂ (Matched code decls source target) before after) :
    checkAtoms code decls source target before = some ⟨after, h⟩ := by
  induction h with
  | nil => rfl
  | @cons before after rest next head tail ih =>
    simp only [checkAtoms, preparation_complete head, ih]
    rfl

#verify_clean execution_complete
#verify_clean preparation_complete
#verify_clean checkAtoms_complete

end FormalRV.Compile.DynamicAtomCoverage
