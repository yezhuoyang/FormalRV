import FormalRV.Audit.AliceBob.Semantic.Bindings.Source
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime.Parse
import FormalRV.Verifier.ProofGate

/-!
# The parsed body of `abOnePrime`

`abOnePrimeBody i cb` is the body of the gadget `abOnePrime` of `AliceBob.prog` with its two parameters
abstracted. It is stated from the body of Gidney2025's `gOnePrime` (`ResourceProof.onePrimeBody`): the
calls of `gLoop1`, `gLoop3`, `gLoop4` and `gUnloop3` are that body's, `abReduce` and `abUnreduce` are
called at the arguments of its `gLoop2` and `gUnloop2`, and the swap call `parkCall` stands after
`abReduce` and before `abUnreduce`. `abOnePrime_defines` checks this body and the two parameters against
the program's gadget table `abGadgets`, and `abOnePrimeBody_substE` instantiates the parameters.

It follows Gidney2025's `Resource/Logical/Gadgets/OnePrime/Parse` (`onePrimeBody`, `gOnePrime_defines`,
`onePrimeBody_substE`). `LowerUnit` lowers the call of `abOnePrime` from this body.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof (onePrimeBody)

/-- the swap call of `abOnePrime`: `accYSwapG(1, dlogBase+3*cl+1, 3, dlogBase+3*(D+1)+1, 3)` -/
def parkCall : Circ :=
  .call "accYSwapG"
    [.lit 1, .add (.add (.var "dlogBase") (.mul (.lit 3) (.var "cl"))) (.lit 1), .lit 3,
      .add (.add (.var "dlogBase") (.mul (.lit 3) (.add (.var "D") (.lit 1)))) (.lit 1), .lit 3]
    .idM

/-- The body of `abOnePrime` with its parameters `i` and `cb` abstracted: the six calls of
Gidney2025's `gOnePrime` body, with `abReduce` and `abUnreduce` called at the arguments of `gLoop2`
and `gUnloop2`, and the swap call after `abReduce` and before `abUnreduce`. -/
def abOnePrimeBody (i cb : GExpr) : Circ :=
  match onePrimeBody i cb with
  | .seq loop1 (.seq (.call _ reduceArgs _) (.seq loop3 (.seq loop4 (.seq unloop3
      (.call _ unreduceArgs _))))) =>
      .seq loop1 (.seq (.call "abReduce" reduceArgs .idM) (.seq parkCall (.seq loop3 (.seq loop4
        (.seq unloop3 (.seq parkCall (.call "abUnreduce" unreduceArgs .idM)))))))
  | c => c

/-- The program's gadget table defines `abOnePrime` with the parameters `i` and `cb` and the body
`abOnePrimeBody`. -/
theorem abOnePrime_defines :
    ∃ d : GadgetDef, GadgetEnv.find abGadgets "abOnePrime" = some d
      ∧ d.params = ["i", "cb"] ∧ d.body = abOnePrimeBody (.var "i") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- substituting the two parameters of the body instantiates them -/
theorem abOnePrimeBody_substE (x y : GExpr) :
    (abOnePrimeBody (.var "i") (.var "cb")).substE [("i", x), ("cb", y)] = abOnePrimeBody x y := rfl

#verify_clean abOnePrime_defines
#verify_clean abOnePrimeBody_substE

end FormalRV.Audit.AliceBob.Semantic.OnePrime
