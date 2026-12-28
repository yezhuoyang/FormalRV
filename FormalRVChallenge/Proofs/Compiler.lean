import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Compile.Passes.EndToEnd.EndToEnd
import FormalRV.Compile.Passes.EndToEnd.EndToEndPassesM
import FormalRV.Compile.Passes.Link.Contract

/-!
# The compiler: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.Compiler`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.Compiler

theorem endpoint_spec : type_of% @Descent.Passes.endpoint_spec := @Descent.Passes.endpoint_spec

theorem compile_sound : type_of% @Compile.Passes.compile_sound := @Compile.Passes.compile_sound

theorem compile_sound_frontPasses :
    type_of% @Compile.Passes.LayoutM.compile_sound_frontPasses :=
  @Compile.Passes.LayoutM.compile_sound_frontPasses

theorem compiled_contract :
    type_of% @Compile.Passes.Link.compiled_contract :=
  @Compile.Passes.Link.compiled_contract

end FormalRV.Headline.Compiler
