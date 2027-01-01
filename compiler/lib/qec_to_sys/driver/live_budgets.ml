(* The live ancillas a unit may hold. *)

open Sysc_ir
open Compile_job

(* refused before anything is scheduled (F50), at the parameter point where the width reads
   the program's parameters *)
let check_storage ({ data_width; background_measure; machine; _ } as job : t) : unit =
  match (eval_at_point job data_width, eval_at_point job background_measure) with
  | Some dw, Some bm when dw + bm > machine.Sysc_machine.qubits ->
      refuse
        "C6 (machine qubits) refused: the data register (%d qubits) and the measure qubits of its maintained \
         blocks (%d) are %d qubits, above the machine's %d, before any ancilla is requested"
        dw bm (dw + bm) machine.Sysc_machine.qubits
  | _ -> ()

(* Live-ancilla budgets from the authored contracts and the machine: a round
   helper may hold (contract qubits - block size) ancillas; the program
   (qubits - data width).  Other gadgets are checked by the VM against their
   contracts. *)
let budgets ({ data_width; background_measure; machine; opts; _ } as job : t) : unit_ -> int option =
  let program_qubits =
    match contract_qubits job "program" with
    | Some q -> min q machine.Sysc_machine.qubits
    | None -> machine.Sysc_machine.qubits
  in
  (* `program-room`: an authored gadget is scheduled within the room the program leaves, the
     machine's qubits less the data register and its blocks' measure qubits.  No call of the gadget
     can hold more private ancillas than that, so a schedule above it would only be refused at its
     call (the loose contracts of a paper machine bound nothing). *)
  let program_room =
    if not (List.mem "program-room" opts) then None
    else
      match (eval_at_point job data_width, eval_at_point job background_measure) with
      | Some dw, Some bm -> Some (max 0 (program_qubits - dw - bm))
      | _ -> None
  in
  fun (u : unit_) ->
    cap_private job u.uname
    @@
    if Expand_env.is_round_helper u.uname then round_room job u.uname
    else if u.uprogram then
      (* at the parameter point when the widths read the program's parameters, as the check before
         scheduling: without it a `--point` compile has no live budget, and a schedule above the
         machine's qubits reaches the VM *)
      match (eval_at_point job data_width, eval_at_point job background_measure) with
      | Some dw, Some bm ->
          if program_qubits - dw - bm < 0 then
            refuse
              "C6 (program qubits) refused: the data register (%d qubits) and the measure qubits of its \
               maintained blocks (%d) are above the program's qubit limit %d"
              dw bm program_qubits;
          Some (program_qubits - dw - bm)
      | _ -> None
    else
      (* An authored gadget: its private ancillas may not exceed its contract's qubits (the
         VM checks borrowed plus private against the same number). *)
      let b =
        match (contract_qubits job u.uname, program_room) with
        | Some q, Some r -> Some (min q r)
        | q, None -> q
        | None, r -> r
      in
      Service_load.share_budget u.uname b
