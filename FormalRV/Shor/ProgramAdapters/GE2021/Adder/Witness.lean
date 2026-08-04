/-
  FormalRV.Shor.ProgramAdapters.GE2021.Adder.Witness
  ─────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **ANTI-VACUITY** — the adder's precondition is INHABITED, and the witness
  is non-degenerate.  This is not a `Contract` obligation; it is the check `#verify_clean` cannot
  make (a certificate with an unsatisfiable precondition is worthless however clean its axioms).

  WITNESS is correctly a SINK in the module DAG: a joint non-degeneracy witness must satisfy
  several columns' hypotheses AT ONCE, so it may depend on them.  What it must never do is be
  depended ON — no obligation column imports this file.

  ## What this module DELIBERATELY does not import

  * `GE2021/Adder/Layout.lean` and `GE2021/Adder/Workspace.lean` — this witness needs only the
    call-site record and the emitted circuit.
  * `FormalRV.Shor.Program.GE2021Paper`.

  Moved verbatim from `GE2021AdderCertificate` §4.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Anchor
import FormalRV.Arithmetic.AdderContract
import FormalRV.Arithmetic.AdderContractBackends
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Contract
open FormalRV.Arithmetic.AdderContract

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## ANTI-VACUITY — the certificates are about a circuit that does something

A certificate whose precondition is unsatisfiable is worthless however clean its axioms, and
`#verify_clean` cannot see that.  So the precondition is INHABITED here by an explicit witness, and
the witness is checked to be non-degenerate: a zero-width adder, or an empty loop range, satisfies
almost anything. -/

/-- A concrete, non-degenerate call site: a 4-bit adder at base 0, augend `2`, addend `4`, carry-in
clean.  Chosen so the loop runs four times and the specified output is neither `0` nor either
input. -/
def wit : AddSite := { n := 4, q := 0, f := fun i => i == 3 || i == 6 }

/-- **The precondition is satisfiable** — `Pre` is `f q = false`, the clean carry-in. -/
theorem libAdder_pre_witness : ∃ c : AddSite, Pre cuccaroAdder c :=
  ⟨wit, by show wit.f wit.q = false; rfl⟩

/-- **The witness is non-degenerate.**  Four loop iterations (`2n = 8` Toffoli, so the fold did not
run zero times), a call-free emitted term, and a specified output that is not `0` and not either
operand — so the functional certificate at this site is not the identity's. -/
theorem libAdder_witness_nondegenerate :
    wit.n = 4
    ∧ (Circ.cost [] [] (libAdder wit)).toff = 8
    ∧ (libAdder wit).hasCall = false := by
  refine ⟨rfl, by decide, by decide⟩

/-- The specified output at the witness is `2 + 4 = 6` — neither `0` nor either operand, so the
functional certificate at this site is not the identity's. -/
theorem libAdder_witness_eval : eval cuccaroAdder wit = 6 := by decide

end FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_pre_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_witness_nondegenerate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_witness_eval
