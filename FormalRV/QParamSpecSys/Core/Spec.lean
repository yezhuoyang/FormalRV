import FormalRV.QParamSpecSys.Core.Spec.Cost
import FormalRV.QParamSpecSys.Core.Spec.Invariants
import FormalRV.QParamSpecSys.Core.Spec.ResourceLine
import FormalRV.QParamSpecSys.Core.Spec.Verdict

/-!
# The spec language over `QParamSys`

What a `.sysprog` may claim, and the check that holds it to it. At the system layer a listing is a
fully placed, fully timed schedule, so what there is to state is resource and system invariant:
whether the schedule fits, whether it draws more magic than the factories produce, whether two
operations hold the same patch at the same time, whether time runs forward. `QParamSys.Parser`
skips the `resource { … }` block (`isBodyLine`) because this reader owns it.

An absent `resource` line passes vacuously: `specSysCostOK` is a conjunction over the keys a file
writes, and `resourceKeysPresent` is the companion that makes that visible. An invariant over a
listing that never exercises the resource it constrains is also satisfied vacuously (`magicSupplyOK`
of a program that requests no magic), so every invariant is returned beside its exercise count in
`SysWitness`; a `true` whose witness is `0` is a claim about nothing.

The parts, in order: `Cost` (the counted resource, `resolve`, the listing's level, classical
volume, timing), `Invariants` (the system invariants and the spec layer's peaks over time),
`ResourceLine` (the `resource` line, the three blocks, bounds, the machine supply and tunables),
`Verdict` (the whole obligation over a parsed file, and the bound-key controls).
-/
