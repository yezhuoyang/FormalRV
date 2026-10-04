import FormalRV.QParamSpecSys.Tests.LeafOwnershipAssemblyTests

/-! Guard proof construction as well as truth: the explicit leaf strategy must actually
use the existing primitive-call theorem. A silently selected legacy tactic fails this gate. -/

#verify_clean FormalRV.QParamSpecSys.LeafOwnershipAssemblyTests.sequential
#verify_clean FormalRV.QParamSpecSys.LeafOwnershipAssemblyTests.disjoint
