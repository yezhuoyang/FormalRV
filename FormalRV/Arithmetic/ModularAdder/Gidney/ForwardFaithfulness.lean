import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.AdderAndConstReadFrames
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.DirtyFlagWorkspaceAndUncompute
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.ConditionalAddStateEq
-- `CondAddTightFlag`: the same state equation at `3*bits ≤ flagIdx` instead of `3*bits + 2`.
--   `gLoop2Step` calls `conditionalAddPNC(n, 3*n+1, …)`, one below the general bound, and
--   necessarily so: the flag is `target_idx n`, the bit `l2fix` tests.  The route collapses the
--   conditional gate onto `addConstGate` (no flag hypothesis at all) rather than weakening the
--   five lemmas under `hflagIdx`.
import FormalRV.Arithmetic.ModularAdder.Gidney.CondAddTightFlag
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.ControlledModAddCommute

/-!
# Forward faithfulness of the Gidney modular adder

This module re-exports the proofs that the Gidney modular-adder pipeline computes `(x + c) mod N`, split
into submodules in the same namespace. `ForwardFaithfulness.AdderAndConstReadFrames` gives the adder frame
lemmas and the dirty-flag target decode, `ForwardFaithfulness.DirtyFlagWorkspaceAndUncompute` the
dirty-flag workspace and `flagUncomputeGate_correct`, `ForwardFaithfulness.ConditionalAddStateEq` the clean
gate's `modAddConstGate_state_eq` and `conditionalAddConstGate_state_eq`, and
`ForwardFaithfulness.ControlledModAddCommute` the commute lemmas and first steps of the controlled adder.
It also re-exports `Gidney.CondAddTightFlag`, the conditional add's state equation at the tight bound
`3 * bits ≤ flagIdx` (`condAddGate_state_eq_tight`).
-/
