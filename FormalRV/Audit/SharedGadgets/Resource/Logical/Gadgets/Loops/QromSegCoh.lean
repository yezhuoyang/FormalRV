import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# GidneyEkera2021 resource proof: `unaryQROMSegCoh`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.QromSegCoh` that read no
program: `popW`, `qromLeafSum`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.QromSegCoh` keeps the rows that read
`GE2021.prog`.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §15 `unaryQROMSegCoh` — the first genuinely recursive column in this tree, and
    the retraction of "it cannot be stated"

**§10.4 SAYS THIS UNIT IS BLOCKED, AND THE REASON IT GIVES IS WRONG.**  It reads: *"It is
genuinely RECURSIVE, so it is fuel-bounded: a `∀ d` claim at a FIXED fuel is FALSE past that fuel,
and no loop rule applies because there is no loop."*  Both halves of that sentence are true and the
conclusion drawn from them is not.  **THE FUEL DOES NOT HAVE TO BE FIXED.**  `elabAt`'s fuel is an
ordinary `Nat` argument, so the column can be stated at fuel `f + 6·d + 14` — a FUNCTION of the
recursion depth — and then proved by induction on `d` with `f` generalised.  No loop rule is needed
because the induction IS the recursion; `elabAt`'s own `call` rule is the peel.

THE SIX IS MEASURED, NOT CHOSEN.  One level of the body spends `call`(1) + `ite`(1) + seven `seq`s,
and the two recursive calls sit at `+10` and `+8` above the residual fuel `h`.  So the DEEPER call is
reached at `f + 6·(d−1) + 14` — the induction hypothesis at the SAME `f` — while the shallower one is
reached at `f + 6·d + 10 = (f+2) + 6·(d−1) + 14`, the hypothesis at `f + 2`.  Generalising `f` inside
the induction is what makes both instantiations legal, and it is the whole trick.

## WHAT THE TREE ACTUALLY COSTS, AND WHY THE ARRAY-Σ IS NOT A SECOND PROBLEM

`2^d − 1` internal nodes, each `CCX ; CX ; CX ; H ; measure ; when(H;CX;H;X)` =
`{ toff := 1, t := 7, cliff := 7, meas := 1 }`, and `2^d` leaves.  The leaf at recursion base `b`
runs `for j < W: if bit(T[tOff+b], W−1−j) then CX`, i.e. exactly the POPCOUNT of the low `W` bits of
`T[tOff+b]`.  The recursion visits bases `b` and `b + 2^(d−1)`, so the leaf bases enumerate
`base .. base + 2^d − 1` and the tree total is `Σ_{a<2^d} popcount_W (T[tOff+base+a])` — the
`.prog`'s own `cliffQROM` Σ, and `qromLeafSum_succ` is the `Finset.sum_range_add` split that proves
it.

`Finset.sum_range_reflect` is load-bearing: the `resource` line indexes bits by `j`, the CIRCUIT by
`W − 1 − j`.  Those agree only as SUMS, and at a table that is not bit-symmetric they are not
term-equal.

So the ARRAY-Σ half of this unit is `evalF_sum_nat`'s `.idx` arm exactly as §13 spent it; the
`clifford` key is the only one that reads `T`, and it needed no rule §13 did not already have.  The
blocker was never the array. -/

/-- popcount of the low `W` bits — what one QROM leaf emits, one `CX` per set bit. -/
def popW (Wv x : Nat) : Nat := ∑ j ∈ Finset.range Wv, (if x.testBit j then 1 else 0)

/-- the tree's leaf contribution: the `.prog`'s `Σ a < 2^d . Σ j < W . bit(T[tOff+base+a], j)`. -/
def qromLeafSum (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) : Nat :=
  ∑ a ∈ Finset.range (2 ^ dv), popW Wv (tb (tOff + base + a))

end FormalRV.Audit.GidneyEkera2021.ResourceProof
