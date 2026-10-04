import FormalRV.QParamSpecSys.Certificate.MagicUse

/-!
Small physical provenance controls, not claimed to be R2 output or T-channel proofs.
The claim marks an opaque route/gate/readout region; only its typed input discipline
is certified here. Actual compiler artifacts receive separate source-linked certificates.
-/

namespace FormalRV.QParamSpecSys.MagicUseTests

open FormalRV.System.SysProg FormalRV.QParamSpecSys.MagicUse

def timing : SysParams := ⟨1, 1, 1, 1, 1, 1, 3, 1⟩
def env : String → Nat := fun _ => 0
def a : Site := .ancAt (.lit 0)
def work : Site := .ancAt (.lit 1)
def data : Site := .dataAt (.lit 0)
def port : List Lifetimes.Key := [(.anc, 0)]

def op (kind : SysOpKind) (time : Nat) (qubits : List Site) : SysOp :=
  { kind, qubits, startAt := ⟨.lit time, .ns⟩ }

def request (time : Nat) : SysOp :=
  { op (.requestMagic 0) time [a] with work := [work] }

def body : List SysOp :=
  [op (.requestAncilla (.lit 1)) 0 [a], request 1,
   op (.releaseAncilla (.lit 1)) 4 [work], op .route 4 [data, a],
   op (.gate2q 0) 5 [data, a],
   { op (.measure 0) 6 [a] with writes := [⟨.lit 0, .lit 0, .c⟩] },
   op (.releaseAncilla (.lit 1)) 7 [a],
   { op (.decodeSyndrome (.lit 1)) 7 [] with reads := [⟨.lit 0, .lit 0, .c⟩] }]

def claim : Claim := ⟨1, .t, port, 3, 6⟩
def accepted (ops : List SysOp) (claims : List Claim) : Bool :=
  (check timing env ops claims).isSome

theorem ready_t_region_accepted : accepted body [claim] = true := by decide +kernel

theorem request_mints_pending_full_port :
    (run timing env body [] (body.take 2) {}).map State.available =
      some [⟨1, .t, port, 4⟩] := by decide +kernel

theorem workspace_release_preserves_output :
    (run timing env body [] (body.take 3) {}).map State.available =
      some [⟨1, .t, port, 4⟩] := by decide +kernel

theorem ordinary_allocation_has_no_token :
    (run timing env body [] (body.take 1) {}).map State.available = some [] := by decide +kernel

theorem missing_delivery_refused :
    accepted (body.set 1 (op (.gate1q 0) 1 [a])) [claim] = false := by decide +kernel

theorem wrong_species_refused :
    accepted (body.set 1 { request 1 with kind := .requestMagic 1 }) [claim] = false := by
  decide +kernel

theorem wrong_full_port_refused :
    accepted body [{ claim with port := [(.anc, 0), (.anc, 1)] }] = false := by decide +kernel

theorem allocation_is_not_a_producer :
    accepted body [{ claim with producer := 0 }] = false := by decide +kernel

theorem before_delivery_completion_refused :
    accepted (body.set 3 (op .route 3 [data, a])) [claim] = false := by decide +kernel

theorem duplicate_claim_refused : accepted body [claim, claim] = false := by decide +kernel

def insertTouch (touch : SysOp) : List SysOp := body.take 3 ++ [touch] ++ body.drop 3
def shiftedClaim : Claim := { claim with begin := 4, endExclusive := 7 }

theorem intervening_gate_invalidates :
    accepted (insertTouch (op (.gate1q 0) 4 [a])) [shiftedClaim] = false := by decide +kernel

theorem intervening_frame_invalidates :
    accepted (insertTouch (op .pauliFrameUpdate 4 [a])) [shiftedClaim] = false := by decide +kernel

theorem intervening_route_preserves :
    accepted (insertTouch (op .route 4 [data, a])) [shiftedClaim] = true := by decide +kernel

/-- This is a provenance-only neutral-service control, not a decoder protocol certificate. -/
theorem intervening_decoder_preserves :
    accepted (insertTouch (op (.decodeSyndrome (.lit 1)) 4 [])) [shiftedClaim] = true := by
  decide +kernel

theorem release_inside_reservation_refused :
    accepted (body.set 4 (op (.releaseAncilla (.lit 1)) 5 [a])) [claim] = false := by
  decide +kernel

theorem allocation_inside_reservation_refused :
    accepted (body.set 4 (op (.requestAncilla (.lit 1)) 5 [a])) [claim] = false := by
  decide +kernel

theorem replacement_magic_inside_reservation_refused :
    accepted (body.set 4 (request 5)) [claim] = false := by decide +kernel

theorem workspace_overlap_inside_reservation_refused :
    accepted (body.set 4 { op (.requestMagic 0) 5 [work] with work := [a] }) [claim] = false := by
  decide +kernel

def twice : List SysOp := body.take 6 ++
  [op .route 7 [data, a], op (.gate2q 0) 8 [data, a], op (.measure 0) 9 [a]] ++ body.drop 6

theorem measured_port_cannot_be_claimed_again :
    accepted twice [claim, { claim with begin := 6, endExclusive := 9 }] = false := by
  decide +kernel

theorem final_boundary_closes :
    accepted (body.take 6) [claim] = true := by decide +kernel

theorem claim_beyond_trace_refused :
    accepted body [{ claim with begin := 20, endExclusive := 21 }] = false := by decide +kernel

def unvisitedClaim : Claim :=
  ⟨claim.producer, claim.species, claim.port, body.length, body.length + 1⟩

theorem never_opened_claim_not_ignored :
    accepted body [unvisitedClaim] = false := by decide +kernel

theorem unfinished_claim_refused :
    accepted body [{ claim with endExclusive := body.length + 1 }] = false := by decide +kernel

theorem zero_length_claim_refused :
    accepted body [{ claim with endExclusive := claim.begin }] = false := by decide +kernel

def recycled : List SysOp :=
  body.take 3 ++ [op (.releaseAncilla (.lit 1)) 4 [a],
    op (.requestAncilla (.lit 1)) 4 [a], request 5,
    op (.releaseAncilla (.lit 1)) 8 [work], op .route 8 [data, a],
    op (.gate2q 0) 9 [data, a], op (.measure 0) 10 [a],
    op (.releaseAncilla (.lit 1)) 11 [a]]

def recycledClaim : Claim := { claim with producer := 5, begin := 7, endExclusive := 10 }

theorem fresh_recycled_producer_accepted : accepted recycled [recycledClaim] = true := by
  decide +kernel

theorem stale_recycled_producer_refused :
    accepted recycled [{ recycledClaim with producer := 1 }] = false := by decide +kernel

def replaced : List SysOp := body.take 3 ++
  [request 4, op (.releaseAncilla (.lit 1)) 7 [work], op .route 7 [data, a],
   op (.gate2q 0) 8 [data, a], op (.measure 0) 9 [a],
   op (.releaseAncilla (.lit 1)) 10 [a]]

def replacementClaim : Claim := { claim with producer := 3, begin := 5, endExclusive := 8 }

theorem fresh_replacement_accepted : accepted replaced [replacementClaim] = true := by
  decide +kernel

theorem replaced_producer_refused :
    accepted replaced [{ replacementClaim with producer := 1 }] = false := by decide +kernel

def cczSite : Site := ⟨.anc, .lit 0, some (.lit 2), none⟩
def cczWork : Site := .ancAt (.lit 3)
def cczBody : List SysOp :=
  [op (.requestAncilla (.lit 3)) 0 [cczSite],
   { op (.requestMagic 1) 1 [cczSite] with work := [cczWork] },
   op (.releaseAncilla (.lit 1)) 4 [cczWork],
   op (.releaseAncilla (.lit 3)) 4 [cczSite]]

theorem ccz_delivery_disposal_accepted : accepted cczBody [] = true := by decide +kernel

theorem ccz_mints_one_joint_token :
    (run timing env cczBody [] (cczBody.take 2) {}).map State.available =
      some [⟨1, .ccz, [(.anc, 0), (.anc, 1), (.anc, 2)], 4⟩] := by decide +kernel

theorem ccz_partial_t_claim_refused :
    accepted (cczBody.take 3 ++ [op .route 4 [data, a]])
      [{ claim with endExclusive := 4 }] = false := by decide +kernel

def cczClaim : Claim := ⟨1, .ccz, [(.anc, 0), (.anc, 1), (.anc, 2)], 3, 4⟩

theorem ccz_consumer_contract_not_assumed :
    accepted (cczBody.take 3 ++ [op .route 4 [data, cczSite]])
      [cczClaim] = false := by decide +kernel

def orderedPort : List Lifetimes.Key := [(.anc, 0), (.anc, 1)]
def orderedSite : Site := ⟨.anc, .lit 0, some (.lit 1), none⟩
def orderedBody : List SysOp :=
  [op (.requestAncilla (.lit 2)) 0 [orderedSite],
   { op (.requestMagic 0) 1 [orderedSite] with work := [.ancAt (.lit 2)] },
   op (.releaseAncilla (.lit 1)) 4 [.ancAt (.lit 2)], op .route 4 [data, orderedSite],
   op (.releaseAncilla (.lit 2)) 5 [orderedSite]]

theorem complete_ordered_port_accepted :
    accepted orderedBody [{ claim with port := orderedPort, endExclusive := 4 }] = true := by
  decide +kernel

theorem permuted_port_refused :
    accepted orderedBody [{ claim with port := orderedPort.reverse, endExclusive := 4 }] =
      false := by decide +kernel

theorem chunking_keeps_global_origin :
    ((run timing env body [claim] (body.take 4) {}).bind
      (run timing env body [claim] (body.drop 4))).map State.next = some 8 := by decide +kernel

theorem restarting_chunk_cursor_refused :
    run timing env body [claim] (body.drop 4) {} = none := by decide +kernel

#verify_clean ready_t_region_accepted
#verify_clean request_mints_pending_full_port
#verify_clean workspace_release_preserves_output
#verify_clean ordinary_allocation_has_no_token
#verify_clean missing_delivery_refused
#verify_clean wrong_species_refused
#verify_clean wrong_full_port_refused
#verify_clean allocation_is_not_a_producer
#verify_clean before_delivery_completion_refused
#verify_clean duplicate_claim_refused
#verify_clean intervening_gate_invalidates
#verify_clean intervening_frame_invalidates
#verify_clean intervening_route_preserves
#verify_clean intervening_decoder_preserves
#verify_clean release_inside_reservation_refused
#verify_clean allocation_inside_reservation_refused
#verify_clean replacement_magic_inside_reservation_refused
#verify_clean workspace_overlap_inside_reservation_refused
#verify_clean measured_port_cannot_be_claimed_again
#verify_clean final_boundary_closes
#verify_clean claim_beyond_trace_refused
#verify_clean never_opened_claim_not_ignored
#verify_clean unfinished_claim_refused
#verify_clean zero_length_claim_refused
#verify_clean fresh_recycled_producer_accepted
#verify_clean stale_recycled_producer_refused
#verify_clean fresh_replacement_accepted
#verify_clean replaced_producer_refused
#verify_clean ccz_delivery_disposal_accepted
#verify_clean ccz_mints_one_joint_token
#verify_clean ccz_partial_t_claim_refused
#verify_clean ccz_consumer_contract_not_assumed
#verify_clean complete_ordered_port_accepted
#verify_clean permuted_port_refused
#verify_clean chunking_keeps_global_origin
#verify_clean restarting_chunk_cursor_refused

end FormalRV.QParamSpecSys.MagicUseTests
