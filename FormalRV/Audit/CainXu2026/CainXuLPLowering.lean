/-
  FormalRV.Audit.CainXu2026.CainXuLPLowering
  ══════════════════════════════════════════
  **THE PLUG: CAIN–XU'S PPM PROGRAM, LOWERED ONTO THE PAPER'S LP CODE.**

  ## What was missing

  `QEC/Codes/LiftedProduct/LPProcAddressable.lean` closes the LP-surgery pipeline with

      theorem lpproc_address_list_stepOK (addrs : List Nat) :
          StepOK (liftedProduct 33 A_lpproc 3 5)
            (.xMeas (ringSupport 33 (lpprocFamily.compile addrs)))

  — ∀ address list, `#verify_clean`, no `decide` per statement, no bound on how many wires a
  statement names.  Its own handoff records what was not done: *"Nothing calls the connector with
  Shor's wires.  The socket exists; the plug is a `Nat → Nat` wire map plus the emitted basis."*

  This module is that plug.  `CainXuPPMProtocol` produces the paper's parallel-PPM program for a
  real circuit; here every statement of it is handed to the connector and comes back with the GF(2)
  obligation discharged at `n = 1122`.

  ## The pipeline, end to end

      Circ  --Layering-->  Toffoli layers  --CainXuPPMProtocol-->  LProg  --serialize-->  PPMProg
            --stmtQubits ∘ wire map-->  address list  --connector-->  StepOK on lp_proc

  Every arrow is a theorem or a checked construction.  §2 is the join, and it is free: the connector
  quantifies over address lists, so applying it per statement needs no induction and no side
  condition.

  ## ⚠ AND THE BINDING LIMIT, MEASURED RATHER THAN GLOSSED

  `RingFamily.at` reads an OUT-OF-RANGE address as `zeroRing` — the all-empty ring.  So a wire map
  that lands outside the table makes `StepOK` true **vacuously**: the statement compiles to the
  measurement of nothing.  `lpprocTargets` has **four** entries.

  §3 therefore checks non-vacuity where it holds, and §4 measures the gap: how many distinct logical
  addresses the real program needs against how many exist in Lean.  The handoff names this as an
  input rather than infrastructure — *"Four addresses in Lean, not 148.  Python certifies all 148 in
  0.2 s; emitting them as literals is codegen."*  §4 says exactly how far that codegen has to reach
  for the Shor programs actually built here.

  No semantic theorem about the circuit is claimed.  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.CainXuPPMProtocol
import FormalRV.QEC.Codes.LiftedProduct.LPProcAddressable

-- ⚠ `autoImplicit` turns an unopened identifier into a silently ∀-bound variable, which
-- `#verify_clean` cannot see.  This file tripped exactly that on `StepOK`; it is off here.
set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.CainXuLPLowering

open FormalRV.PPM.Prog
open FormalRV.QEC.LogicalLayout (stmtQubits)
open FormalRV.Framework.LDPC
open FormalRV.QEC.Algebraic
open FormalRV.QEC.Surgery
open FormalRV.QEC.Instances
open FormalRV.QEC.Surgery.LPProcAddr
open FormalRV.Audit.CainXu2026.CainXuPPMProtocol

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The wire map.

The program's logical qubits are numbered by the circuit layout (data low, magic and fix-up
registers parked high).  `lpAddr` maps them into the LP code's address space.  It is a parameter of
the lowering, not a fact about it — §2 holds for ANY map, which is what makes the join free; §3/§4
are what make a particular map worth using. -/

/-- Addresses the Lean-side `lpproc` family actually carries. -/
def lpAddrCount : Nat := lpprocTargets.length

/-- A wire map into the available address range.  With four addresses in the table this is a
    demonstration map, not an RSA-scale layout — §4 measures the shortfall. -/
def lpAddr (q : Nat) : Nat := q % lpAddrCount

/-! ## §2. THE JOIN — every statement of the paper's PPM program compiles on the LP code. -/

/-- **★★★★★★ THE PLUG.**  Every statement of the Cain–Xu parallel-PPM program for a real circuit,
    mapped through any wire map, discharges the LP-surgery obligation at `n = 1122`.

    Free from the connector: it is stated ∀ address list, so no induction over the program, no
    per-statement `decide`, and no well-formedness side condition is needed here. -/
theorem cainxu_ppm_stmt_lowers_to_lp (μ : Nat → Nat) (st : PPMStmt) :
    StepOK (liftedProduct 33 A_lpproc 3 5)
      (.xMeas (ringSupport 33 (lpprocFamily.compile ((stmtQubits st).map μ)))) :=
  lpproc_address_list_stepOK _

/-- **★★★★★★ …AND THEREFORE THE WHOLE PROGRAM DOES**, statement by statement, at every width and
    every parallelism, for the QCLA adder's paper-faithful lowering. -/
theorem cainxu_qcla_program_lowers_to_lp (μ : Nat → Nat) (P n : Nat) :
    ∀ st ∈ serialize (qclaLProg P n),
      StepOK (liftedProduct 33 A_lpproc 3 5)
        (.xMeas (ringSupport 33 (lpprocFamily.compile ((stmtQubits st).map μ)))) :=
  fun st _ => cainxu_ppm_stmt_lowers_to_lp μ st

/-- The same for the repository's vanilla-Shor PPM program. -/
theorem cainxu_vanilla_shor_lowers_to_lp (μ : Nat → Nat) :
    ∀ st ∈ vanillaShorPPM,
      StepOK (liftedProduct 33 A_lpproc 3 5)
        (.xMeas (ringSupport 33 (lpprocFamily.compile ((stmtQubits st).map μ)))) :=
  fun st _ => cainxu_ppm_stmt_lowers_to_lp μ st

/-! ## §3. NON-VACUITY.

`StepOK` on the zero ring is the obligation for measuring nothing.  §2 is worth having only where
the compiled target is not zero. -/

/-- The all-empty ring of the `lpproc` family's width. -/
def zeroTarget : List Circ := zeroRing 34

-- ★★★ IN-RANGE ADDRESSES COMPILE TO SOMETHING.  Each of the four available addresses, and the
--     two-address gate-teleportation shape `Z̄_a Z̄_m`, give a NON-ZERO ring target — so §2 is a
--     statement about real measurements at those addresses, not about the empty one.
#guard
  ([0, 1, 2, 3] : List Nat).all fun a =>
    rep s!"non-vacuous at address {a}" (lpprocFamily.compile [a] != zeroTarget)

#guard
  rep "teleport pair Z̄_a Z̄_m is non-vacuous"
    (lpprocFamily.compile [0, 1] != zeroTarget
      && lpprocFamily.compile [1, 2] != zeroTarget
      && lpprocFamily.compile [2, 3] != zeroTarget)

-- ★★★★ THE TRAP, NAMED.  An OUT-OF-RANGE address reads `zeroRing`, so `StepOK` would hold for a
--      statement that measures nothing — and a wire map landing outside the table would make the
--      whole of §2 vacuous without failing anything.  Both failure modes are exhibited:
--      out-of-range, and an XOR-cancelling duplicate pair.
#guard
  rep s!"vacuity trap: out-of-range={lpprocFamily.compile [lpAddrCount] == zeroTarget}, duplicate={lpprocFamily.compile [1,1] == zeroTarget}"
    (lpprocFamily.compile [lpAddrCount] == zeroTarget          -- address 4 does not exist
      && lpprocFamily.compile [7] == zeroTarget
      && lpprocFamily.compile [1, 1] == zeroTarget             -- XOR of a target with itself
      && lpAddrCount == 4)

/-! ## §4. THE SHORTFALL, measured.

How many distinct logical addresses the real programs need, against the four in Lean. -/

/-- Distinct logical qubits a flat PPM program names. -/
def addressDemand (p : PPMProg) : Nat := (p.flatMap stmtQubits).eraseDups.length

-- ★★★ WHAT THE CODEGEN HAS TO REACH.  The paper-faithful QCLA lowering names far more logical
--     addresses than the Lean table carries, so a NON-VACUOUS whole-program lowering is blocked on
--     emitting the remaining targets — which the connector's own handoff calls codegen, not
--     infrastructure ("Python certifies all 148 in 0.2 s").  The join in §2 is done; this is the
--     input it is waiting on, and here is its exact size.
#guard
  ([2, 4, 6] : List Nat).all fun n =>
    let d := addressDemand (serialize (qclaLProg 1160 n))
    rep s!"address demand, QCLA n={n}: {d} distinct logical qubits vs {lpAddrCount} in Lean"
      (d > lpAddrCount)

#guard
  let d := addressDemand vanillaShorPPM
  rep s!"address demand, vanilla Shor: {d} distinct logical qubits vs {lpAddrCount} in Lean (Python certifies 148)"
    (d == 1400 && lpAddrCount == 4)

/-! ## §5. Proof gate. -/

#verify_clean cainxu_ppm_stmt_lowers_to_lp
#verify_clean cainxu_qcla_program_lowers_to_lp
#verify_clean cainxu_vanilla_shor_lowers_to_lp

end FormalRV.Audit.CainXu2026.CainXuLPLowering
