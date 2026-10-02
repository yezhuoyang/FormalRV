/-
# THE SYSTEM-LEVEL OBLIGATIONS OF `Shor`, DISCHARGED AGAINST THE ARTIFACT ITSELF

Every number below is READ from `FormalRV/Examples/Shor/Shor.sysprog` — the machine
parameters, the obligations, and the program alike.  Nothing is retyped into Lean.  Edit the
artifact and this file changes verdict; that is the property the whole arrangement exists for.

★ WHY THIS IS NOT CIRCULAR.  The OCaml compiler emits no `spec { … }` block at all (a grep of
`compiler/lib` is empty; only the two hand-built `SystemDemos` listings carried one before this).
The obligations are AUTHORED and the compiler carries them verbatim through `splice_region`.  A
compiler that computed the spec it is then checked against would prove nothing.

⚠ THESE ARE WITNESS-POINT OBLIGATIONS — `m=4, bits=3, N=3, a=2, ainv=2, rec=19`, the artifact's
own `witness` line.  The `.sysprog` language carries literal `Nat` only, so an RSA-2048 statement
(m=4096, bits=2049) is NOT EXPRESSIBLE HERE.  Those claims live in
`Audit/Vanilla/SystemBounds/Codes.lean` and are PROVED, at a point whose legality
(`Papers.lean` `rsaPoint_legal : rsaPoint.legalAt 20487`) is kernel-checked conjunct for conjunct
against the parsed `requires`.

⚠⚠ A `#guard` HERE IS A KERNEL COMPUTATION OVER THE PARSE, NOT A PROOF ABOUT EXECUTIONS.  There is
no `Exec` at this layer.  The ∀-over-admissible-executions statement is `runtimeLower_sound` in
`SystemBounds/Exec.lean`; this file cannot and does not restate it.
-/
import FormalRV.QParamSpecSys.Check
import FormalRV.QParamSpec.Core.ProgramStr
open FormalRV.QParamSpecSys FormalRV.QParamSys

set_option maxRecDepth 4000000

/-- The artifact's own text.  `include_str` so the blocks below are the FILE's, not a copy. -/
def shorSrc : String := program_str "../../../../Examples/Shor/Shor.sysprog"

/-! The program, parsed from that same artifact. -/
sys_def shorSys from "FormalRV/Examples/Shor/Shor.sysprog"

/-- §1. THE MACHINE, PARSED.  `renderMachine surface_d3` (`System/Machine.lean:316`), proved
well-formed by `surface_d3_ok : MachineOK surface_d3`.  ⚠ `surface_d3`, NOT `ge2021_d27`: the
listing declares `code surface d=3`, and pricing a d=3 schedule on a d=27 machine is the
mispricing `Check.lean:64` names. -/
def shorMachine : List (String × Nat) := parseBlockKV "machine" shorSrc

/-- §2. THE OBLIGATIONS, PARSED. -/
def shorSpec : List (String × Nat) := parseBlockKV "spec" shorSrc

/-! the machine block is COMPLETE — every atomic latency the layer needs is declared -/
#guard (paramsOf shorMachine).isSome
#guard shorMachine.length == 13

/-! the obligations really are the two this file claims, read from the artifact -/
#guard shorSpec == [("peak_qubits_max", 30), ("runtime_ns_max", 9931232600)]

/-! ★★ §3. THE DISCHARGE.  Both authored obligations hold against the program parsed from the
same file.  `[]` is the passing verdict of `specBoundFailures`. -/
#guard (match paramsOf shorMachine with
        | some P => specBoundFailures P shorSys.env shorSys.body shorMachine shorSpec
        | none   => [("machine", "no atomic timing parameters")]).isEmpty

/-! ### ⚠⚠⚠ §4. THE ANTI-VACUITY CONTROLS — without these the `[]` above is unreadable. -/

/-! a qubit ceiling ONE BELOW the computed peak must be REFUSED -/
#guard (match paramsOf shorMachine with
        | some P => specBoundsOK P shorSys.env shorSys.body shorMachine [("peak_qubits_max", 29)]
        | none   => true) == false

/-! a runtime ceiling below the computed makespan must be REFUSED -/
#guard (match paramsOf shorMachine with
        | some P => specBoundsOK P shorSys.env shorSys.body shorMachine [("runtime_ns_max", 9931232599)]
        | none   => true) == false

/-! ★ AND THE LOWER BOUND IS REFUSED, WHICH IS WHY THE ARTIFACT DECLARES NONE.
The only schedule-invariant floor this layer defines is the magic-supply floor
`ceil(magic/factories)*magic_state_latency_ns`.  On the walk that TERMINATES here, `costOf` sees
`magic = 0` — every magic draw is inside a gadget body and this walk prices calls by their declared
span without entering them — so the floor is 0 and any positive claim is refused.  The resolved
walk would see the draws and does not terminate on this listing (`#sys_resource` timed out twice at
28 minutes; 48 gadgets, 8 MB of bodies behind a 236-line program).  One walk cannot see the magic,
the other cannot finish, so at the ARTIFACT level the lower bound is not obtainable today.  It is
not approximated. -/
#guard (match paramsOf shorMachine with
        | some P => specBoundsOK P shorSys.env shorSys.body shorMachine [("runtime_ns_min", 1)]
        | none   => true) == false
