
-- Re-export shim: split into ForwardFaithfulness/ submodules (same namespace; opens de-duplicated); importers unchanged.
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.AdderAndConstReadFrames
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.DirtyFlagWorkspaceAndUncompute
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.ConditionalAddStateEq
-- ★★★ 2026-08-28 — the SAME state equation at `3*bits ≤ flagIdx` instead of `3*bits + 2`.
--   `gLoop2Step` calls `conditionalAddPNC(n, 3*n+1, …)`, ONE BELOW the shipped bound, and
--   necessarily so: the flag IS `target_idx n`, the bit `l2fix` tests.  The route collapses the
--   conditional gate onto `addConstGate` (no flag hypothesis at all) rather than weakening the
--   five lemmas under `hflagIdx`.
import FormalRV.Arithmetic.ModularAdder.Gidney.CondAddTightFlag
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness.ControlledModAddCommute
