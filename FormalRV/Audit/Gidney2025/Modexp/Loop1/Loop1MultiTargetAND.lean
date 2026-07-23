/-
  FormalRV.Audit.Gidney2025.Loop1MultiTargetAND  —  THIN COMPATIBILITY CLIENT
  ==============================================================================
  The reusable multi-target Toffoli write is now GENERIC and lives in the Arithmetic layer:
  `FormalRV.Arithmetic.PowerProductLookup.MultiTargetWrite` (`multiTargetANDWrite`).  The
  canonical fanout is the shared `FormalRV.BQAlgo.cx_gates_from_indices` embedded through
  `Gate.toUCom` — the earlier bespoke `fanoutCNOTs` and its induction are GONE (no duplicate
  fanout circuit).

  This audit module keeps the paper-facing NAMES (`loop1MultiTargetANDWrite`, `loop1MTResult`,
  the five `#check`ed theorems) as ALIASES onto the generic API, so `Loop1PaperFaithfulGap.lean`
  and prior references keep resolving with NO duplicated proof bodies.  Arithmetic modules import
  NO Audit module; the dependency is one-directional (Audit → Arithmetic).

  Scope unchanged: Logic-equivalent, nonlinear-count-faithful (immediate Clifford corrections
  inside `measANDUncompute`, not the paper's deferred reaction schedule).
-/
import FormalRV.Arithmetic.PowerProductLookup.MultiTargetWrite
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.Loop1MultiTargetAND

open FormalRV.Arithmetic.PowerProductLookup

/-- Compatibility alias — the canonical object is the generic `multiTargetANDWrite`. -/
noncomputable abbrev loop1MultiTargetANDWrite := @multiTargetANDWrite
/-- Compatibility alias — the net classical result function. -/
abbrev loop1MTResult := @multiTargetResult

-- Theorem aliases onto the generic API (no proof bodies duplicated).
alias loop1MultiTargetANDWrite_channel := multiTargetANDWrite_channel
alias loop1MTResult_cleanup := multiTargetResult_cleanup
alias loop1MultiTargetANDWrite_channel_cleanup := multiTargetANDWrite_channel_cleanup
alias loop1MultiTargetANDWrite_wellTyped := multiTargetANDWrite_wellTyped
alias loop1MultiTargetANDWrite_wellTyped_witness := multiTargetANDWrite_wellTyped_witness
alias loop1MultiTargetANDWrite_resource_projections := multiTargetANDWrite_resource_projections
alias loop1MultiTargetANDWrite_nonvacuous := multiTargetANDWrite_nonvacuous

end FormalRV.Audit.Gidney2025.Loop1MultiTargetAND

/-!
  ## ANTI-CHEAT GATE — the generic capstones remain axiom-clean in their Arithmetic home.
-/
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_wellTyped
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_resource_projections
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_nonvacuous
