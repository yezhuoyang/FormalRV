import FormalRV.Audit.AliceBob.Semantic.Reduce.ReduceCoherent
import FormalRV.Audit.AliceBob.Semantic.Unreduce.UnreduceRow
import FormalRV.Audit.AliceBob.Semantic.OnePrime.Swap
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeChain

/-!
# The lowered body of `abOnePrime`

`abOnePrime` runs eight calls: the first loop, `abReduce`, the swap that parks the first quotient
qubit on the register's top position, the third loop, the fourth loop, the reverse third loop, the
swap again, and `abUnreduce`. This module names the command they lower to, at the unit's values `v`
and the callee valuations of Gidney2025's unit (`w1v`, `w3v`, `w4v`, `w5v`, the record bases `cb2`
and `cb6`):

- `abBody`: the eight commands composed to the left, the order in which the body is run call by
  call on its master family;
- `abBodyR`: the same commands composed to the right, the order in which the parsed sequence
  lowers; `abBodyR_eval`: the two act alike on every state.

Six of the eight commands are those of Gidney2025's `body`; `Reduce.command` and
`Unreduce.command` stand where it has the commands of `gLoop2` and `gUnloop2`, and `swapCom` is
new.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)

/-- the swap of `abOnePrime`: rail 1 of position `cl` of the dlog register against rail 1 of its
top position `D + 1` -/
noncomputable def parkCom (v : String → Nat) : BaseCom (v "dim") :=
  swapCom (v "dim") (v "dlogBase" + 3 * v "cl" + 1) (v "dlogBase" + 3 * (v "D" + 1) + 1)

/-- the unit's body, call by call -/
noncomputable def abBody (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (.useq (.useq (.useq (.useq (.useq (.useq (HoareLoop1Lowering.command (w1v v) aenv)
    (Reduce.command (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1) (v "dlogBase") (cb2 v)))
    (parkCom v))
    (HoareLoop3A2ParentContract.command (w3v TB v) aenv))
    (HoareLoop4LoopLowering.command (w4v v) aenv tb))
    (HoareUnloop3TopLowering.command (w5v TB v) aenv tb))
    (parkCom v))
    (Unreduce.command (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1) (v "dlogBase") (cb6 v))

/-- the unit's body in the order the parsed sequence lowers it -/
noncomputable def abBodyR (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (HoareLoop1Lowering.command (w1v v) aenv)
    (.useq (Reduce.command (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1) (v "dlogBase") (cb2 v))
    (.useq (parkCom v)
    (.useq (HoareLoop3A2ParentContract.command (w3v TB v) aenv)
    (.useq (HoareLoop4LoopLowering.command (w4v v) aenv tb)
    (.useq (HoareUnloop3TopLowering.command (w5v TB v) aenv tb)
    (.useq (parkCom v)
      (Unreduce.command (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1) (v "dlogBase")
        (cb6 v))))))))

theorem abBodyR_eval (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (ρ : DensityMat (v "dim")) :
    c_eval (abBodyR TB v aenv tb) ρ = c_eval (abBody TB v aenv tb) ρ := by
  simp only [abBodyR, abBody, c_eval_useq]

#verify_clean abBodyR_eval

end FormalRV.Audit.AliceBob.Semantic.OnePrime
