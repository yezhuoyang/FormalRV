import FormalRV.QParamSys.FromSys

/-!
Read back every positive system artifact derived from the QPPM example corpus. Each command
parses and prints the complete file, including retained loops, gadget bodies, record bands,
magic-state ports, and user-owned resource annotations. This is a text round-trip regression,
not a semantic compiler theorem. The five algorithmic `Bad` controls are never regenerated.

Run this file directly after regeneration: external artifact bytes are not Lake dependencies.
-/

#sys_roundtrip "FormalRV/Examples/Cuccaro/cuccaro.sysprog"
#sys_roundtrip "FormalRV/Examples/DJ/DJ.sysprog"
#sys_roundtrip "FormalRV/Examples/DJ/DJLegacy.sysprog"
#sys_roundtrip "FormalRV/Examples/Gidney/gidney.sysprog"
#sys_roundtrip "FormalRV/Examples/Grover/Grover.sysprog"
#sys_roundtrip "FormalRV/Examples/Grover/GroverLegacy.sysprog"
#sys_roundtrip "FormalRV/Examples/Lookup/Lookup.sysprog"
#sys_roundtrip "FormalRV/Examples/Lookup/LookupLegacy.sysprog"
#sys_roundtrip "FormalRV/Examples/MeasAdder/MeasAdder.sysprog"
#sys_roundtrip "FormalRV/Examples/MeasAdder/MeasAdderLegacy.sysprog"
#sys_roundtrip "FormalRV/Examples/ModMult/modmult.sysprog"
#sys_roundtrip "FormalRV/Examples/Pauli/Pauli.sysprog"
#sys_roundtrip "FormalRV/Examples/PauliCall/PauliCall.sysprog"
#sys_roundtrip "FormalRV/Examples/PauliCond/PauliCond.sysprog"
#sys_roundtrip "FormalRV/Examples/PauliLoop/PauliLoop.sysprog"
#sys_roundtrip "FormalRV/Examples/PauliSeq/PauliSeq.sysprog"
#sys_roundtrip "FormalRV/Examples/Primer/primer.sysprog"
#sys_roundtrip "FormalRV/Examples/QParamPPM/DJ.sysprog"
#sys_roundtrip "FormalRV/Examples/QParamPPM/ZZmerge.sysprog"
#sys_roundtrip "FormalRV/Examples/QParamPPM/LoopMerge.sysprog"
#sys_roundtrip "FormalRV/Examples/QParamPPM/GadgetLoop.sysprog"
#sys_roundtrip "FormalRV/Examples/Shor/Shor_LP2.sysprog"
#sys_roundtrip "FormalRV/Examples/Shor/Shor.sysprog"
#sys_roundtrip "FormalRV/Examples/Shor/ShorLegacy.sysprog"
