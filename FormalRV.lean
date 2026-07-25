/-
  FormalRV — formally-verified resource estimation for fault-tolerant
  Shor's algorithm.

  This root imports the whole library, organized by concern.  Start at
  `FormalRV.Shor.Main` for the headline theorem; see `README.md` for the
  four-layer architecture and the verification status of each part.
-/

-- ★ The main theorem (Shor order-finding success probability), re-exported.
import FormalRV.Shor.Main

-- Definitions: Gate IR + classical/quantum semantics.
import FormalRV.Core
-- L2 logical arithmetic gadgets + correctness.
import FormalRV.Arithmetic
-- L1 algorithm: Shor order finding + QPE.
import FormalRV.Shor
-- Classical number theory: the order→factoring reduction that makes Shor actually factor.
import FormalRV.NumberTheory
-- Quantum phase estimation + quantum Fourier transform (general; siblings of Shor).
import FormalRV.QPE
import FormalRV.QFT
-- Separate, independent resource-counting system (Time: gates/depth; Space: qubits).
import FormalRV.Resource
-- L4 QEC codes.
import FormalRV.QEC
-- Pauli-rotation IR: circuits → ±{π, π/2, π/4, π/8} rotations → parallel layers → PPM.
import FormalRV.PauliRotation
-- L3 Pauli-product measurement + magic factories.
import FormalRV.PPM
-- Lowering the measurement-augmented IR (EGate, Gidney/Berry measured uncompute) to PPM.
import FormalRV.Shor.EGatePPMLowering
-- Lattice surgery.
-- System invariants / scheduling / architecture.
import FormalRV.System
-- The four inter-layer contract interfaces.
import FormalRV.Framework
-- Per-paper reader-facing audit (import-only; #check + #print axioms).
import FormalRV.Audit
-- Teaching entry point: standard textbook Shor + surface-code lattice surgery (START HERE).
import FormalRV.Shor.StandardShor
-- The audited PROGRAM layer: the Shor success bound `≥ κ/(log₂ N)⁴` restated over the frozen AST
-- program (`SpecTransplant.astShorProgram_correct`), which transitively pulls the circuit language
-- (`GateLang`), the gadget library (`Gadgets`) and the gate-for-gate weld against the repo's own
-- `modmult_MCP_gate` (`Equiv`).  `AuditManifest` adds the frozen-program `#guard` digests (they fail
-- the build if the audited program or its gadget list drifts), pulling `ShorFull`.
-- These are in the default target ON PURPOSE: otherwise nothing protects the weld from regression.
-- (`Program.ConcreteCircuit` stays out — it is a printing demo, per the Codegen convention below.)
import FormalRV.Shor.Program.SpecTransplant
import FormalRV.Shor.Program.AuditManifest
-- `Denote` closes the loop: it gives the FROZEN program `ShorFull.shorProgram` a top-level
-- denotation (a structural matcher that reads the oracle arguments out of the program text) and
-- restates the success bound ABOUT that denotation (`Denote.shorProgram_succeeds`). Its `#guard`s
-- are the non-vacuity control — mangled programs must denote `none` — so it belongs in the default
-- target for the same reason `AuditManifest` does.
import FormalRV.Shor.Program.Denote
-- `DenoteU` refines `Denote`: it denotes the frozen program STAGE BY STAGE into the repo's own
-- `npar_H` / `npar`+`control` / `map_qubits` / `QFTinv` / Born-sum, and PROVES (`rfl`) that the
-- composition is `SQIRPort.QPE_var_lsb` — so `Denote`'s assumption A1 shrinks to a three-entry
-- name dictionary and A2 (LSB re-indexing) is discharged. Same default-target reasoning.
import FormalRV.Shor.Program.DenoteU
-- Qualtran physical-parameter bridge.
import FormalRV.Qualtran
-- The verifier: airtight Shor-on-LP-code obligation + the #verify_clean enforcement gate.
import FormalRV.Verifier
-- Code emission: device-program / QASM serializers (library modules; demos are standalone).
import FormalRV.Codegen
