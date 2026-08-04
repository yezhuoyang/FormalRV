/-
  FormalRV.Arithmetic.ModAddReg.Gidney.Def
  ─────────────────────────────────────────
  THE IMPLEMENTATION DATA for Gidney's cost-optimal register-register measured modular adder,
  presented as a `ModAddReg.Impl`.

  This module contains NO proof.  It says only:
    • which `EGate` the gadget is        (`FormalRV.Arithmetic.ModularAdder.GidneyModAddReg`),
    • where its registers live           (`Layout`),
    • which wires play which workspace role (`gidneyRoles`).

  The four certificate modules (`Layout`, `Functional`, `Ancilla`, `Cost`) each import THIS and
  `Contracts`, and none imports another — that is the dependency shape the refactor is testing, and
  `Certified.lean` records it.

  ## Re-homing, not re-proving (B2.4)

  `GidneyModAddReg.gidneyModAddRegMeasured_correct` already proves a SIX-WAY CONJUNCTION bundling
  the target value, the target's bit decomposition, the released top qubit, the released fixup flag,
  the cleared read register and the cleared carries.  That bundle is exactly what the micro-contract
  layer exists to separate; the sibling modules project it, and prove nothing new.
-/
import FormalRV.Arithmetic.ModAddReg.Contracts
import FormalRV.Arithmetic.ModularAdder.GidneyModAddReg

namespace FormalRV.Arithmetic.ModAddReg.Gidney

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.BQAlgo
  (read_idx target_idx carry_idx adder_n_qubits adder_input_F gidney_target_val)
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg (gidneyModAddRegMeasured)

/-! ## §1. The layout

The gadget runs on the Gidney stride-3 frame: value bit `i` at `target_idx i = 3i+1`, addend bit at
`read_idx i = 3i`, carry at `carry_idx i = 3i+2`, and the fixup flag one slot above the block at
`adder_n_qubits (bits+1) = 3(bits+1)+2`.

★ The entry state is `adder_input_F` at the BIASED addend — `Spec.biased`, the convention fixed in
`Spec.lean`.  This is the single point where the specification's bias convention meets the
implementation, and stating it here (rather than inside a proof) is what makes "the lookup table and
the adder agree" a checkable claim. -/

/-- The register layout of the Gidney measured modular adder. -/
def gidneyLayout : Layout where
  inState := fun c => adder_input_F (c.spec.bits + 1) c.biased c.acc
  targetDecode := fun c => gidney_target_val c.spec.bits
  width := fun c => adder_n_qubits (c.spec.bits + 1) + 1

/-- **The implementation.** -/
def gidneyImpl : Impl where
  layout := gidneyLayout
  gate := fun c => gidneyModAddRegMeasured c.spec.bits c.spec.modulus

@[simp] theorem gidneyImpl_gate (c : Config) :
    gidneyImpl.gate c = gidneyModAddRegMeasured c.spec.bits c.spec.modulus := rfl

@[simp] theorem gidneyImpl_inState (c : Config) :
    gidneyImpl.layout.inState c = adder_input_F (c.spec.bits + 1) c.biased c.acc := rfl

/-- The exit state, in the form the re-homed theorem states its conclusions about. -/
theorem gidneyImpl_out (c : Config) :
    gidneyImpl.interp.out gidneyImpl.gate c
      = EGate.applyNat (gidneyModAddRegMeasured c.spec.bits c.spec.modulus)
          (adder_input_F (c.spec.bits + 1) c.biased c.acc) := rfl

/-- `Config.biased` is literally the biased word the keystone theorem is stated at. -/
theorem biased_eq (c : Config) :
    c.biased = 2 ^ (c.spec.bits + 1) - (c.spec.modulus - c.addend) := rfl

/-! ## §2. The workspace roles

★ THE MEASURED/REVERSIBLE DISTINCTION IS REAL HERE (B2.3), and this is where it shows up as data:

* `clean` — the read register, the carries, and the top value bit.  These are reversibly restored
  to `|0⟩`, so `ReturnsZero` is the right obligation.
* `reset` — the fixup FLAG at `adder_n_qubits (bits+1)`.  It is MEASURED (`EGate.mz`), not
  reversibly uncomputed, so its obligation is `ResetSafe` ("ends at its declared value"), which is
  strictly weaker and is the honest one.  `EGateIR.reset_is_not_returnsZero` records that the two
  are genuinely different obligations, so putting the flag in `clean` would be an overclaim.
* `borrowed` — empty.  This gadget owns its whole block.

⚠ `WorkspaceRoles` here is `FormalRV.Contract`'s — roles as PREDICATES on readings — instantiated
through `ofLists` because this gadget's workspace really is a finite enumeration. -/

/-- The clean readings: the read register, the carries, and the released top value bit. -/
def cleanReadings (c : Config) : List ((Nat → Bool) → Nat) :=
  EGateIR.wire (target_idx c.spec.bits)
    :: ((List.range (c.spec.bits + 1)).map (fun i => EGateIR.wire (read_idx i))
        ++ (List.range (c.spec.bits + 1)).map (fun i => EGateIR.wire (carry_idx i)))

/-- The reset readings: the measured fixup flag, declared to end at `0`. -/
def resetReadings (c : Config) : List (((Nat → Bool) → Nat) × Nat) :=
  [(EGateIR.wire (adder_n_qubits (c.spec.bits + 1)), 0)]

/-- **The workspace roles** of the Gidney measured modular adder. -/
def gidneyRoles : WorkspaceRoles Config (Nat → Bool) :=
  WorkspaceRoles.ofLists cleanReadings (fun _ => []) resetReadings

theorem clean_mem_iff (c : Config) (o : (Nat → Bool) → Nat) :
    gidneyRoles.clean c o ↔ o ∈ cleanReadings c := Iff.rfl

theorem reset_mem_iff (c : Config) (o : (Nat → Bool) → Nat) (v : Nat) :
    gidneyRoles.reset c o v ↔ (o, v) ∈ resetReadings c := Iff.rfl

/-- No borrowed workspace: this gadget owns its block, so `RestoresBorrowed` is vacuous.  Stated as
a theorem rather than left implicit — an empty role is a claim, not an absence. -/
theorem borrowed_empty (c : Config) (o : (Nat → Bool) → Nat) :
    ¬ gidneyRoles.borrowed c o := by
  simp [gidneyRoles, WorkspaceRoles.ofLists]

/-! ## §3. Unpacking the precondition

`Config.Pre` is the conjunction the certificates share; these projections are what the re-homed
theorem's five hypotheses are discharged from. -/

theorem Pre.bits {c : Config} (h : c.Pre) : 1 ≤ c.spec.bits := h.1.1
theorem Pre.modulus_pos {c : Config} (h : c.Pre) : 0 < c.spec.modulus := h.1.2.1
theorem Pre.modulus_le {c : Config} (h : c.Pre) : c.spec.modulus ≤ 2 ^ c.spec.bits := h.1.2.2
theorem Pre.acc_lt {c : Config} (h : c.Pre) : c.acc < c.spec.modulus := h.2.1
theorem Pre.addend_lt {c : Config} (h : c.Pre) : c.addend < c.spec.modulus := h.2.2

end FormalRV.Arithmetic.ModAddReg.Gidney
