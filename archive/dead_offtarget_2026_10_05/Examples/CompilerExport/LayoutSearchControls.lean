import FormalRV.Compile.Register.LayoutSearch

namespace FormalRV.CompilerArtifactTests.LayoutSearchControls

open FormalRV.Compile

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def moved : Fin 2 → Fin 3 := ![2, 0]
def aliased : Fin 2 → Fin 3 := ![1, 1]

theorem moved_generated : (LayoutSearch.generate (n := 2) (k := 1) moved).isSome = true := by
  apply (LayoutSearch.generate_complete (n := 2) (k := 1) moved).mpr
  decide +kernel

theorem aliases_refused : (LayoutSearch.generate (n := 2) (k := 1) aliased).isSome = false := by
  have hn : ¬ Function.Injective aliased := by decide +kernel
  exact Bool.eq_false_iff.mpr (fun h ↦
    hn ((LayoutSearch.generate_complete (n := 2) (k := 1) aliased).mp h))

theorem empty_generated :
    (LayoutSearch.generate (n := 0) (k := 2) Fin.elim0).isSome = true := by
  apply (LayoutSearch.generate_complete _).mpr
  intro i
  exact Fin.elim0 i

#verify_clean moved_generated
#verify_clean aliases_refused
#verify_clean empty_generated

end FormalRV.CompilerArtifactTests.LayoutSearchControls
