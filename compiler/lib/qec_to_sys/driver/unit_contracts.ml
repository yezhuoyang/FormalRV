(* Exactly the contracts of the emitted units: each emitted gadget and the program must have one; a contract for a
   unit that is not emitted is dropped. *)

open Gexpr
open Sysc_ir
open Compile_job

(* A representative helper is introduced by the compiler, so its contract is too:
   its own span, the machine's services, and the qubits it may borrow (a block and cq). *)
let derived ({ machine; _ } as job : t) (scheduled : (unit_ * (Sys_ast.prog * idx)) list) name : string =
  let table_max (e : Gexpr.idx) =
    (* every table read at its largest entry: an upper bound of a monotone span *)
    let rec go e =
      match e with
      | (Arr (t, _) | TableMax (t, _)) when Hashtbl.mem Sys_ast.listing_tables t ->
          Lit (Array.fold_left max 0 (Hashtbl.find Sys_ast.listing_tables t))
      | Add (a, b) -> Add (go a, go b)
      | Mul (a, b) -> Mul (go a, go b)
      | Div (a, b) -> Div (go a, b)
      | Sum (_, bound, body) -> Mul (go bound, go body)
      | e -> e
    in
    fold (go e)
  in
  let span =
    match List.find_opt (fun (u, _) -> u.uname = name) scheduled with
    | Some (_, (_, sp)) -> (
        match table_max (fold sp) with
        | Lit v -> v
        | e -> refuse "representative helper `%s` has the symbolic span `%s`" name (pp e))
    | None -> refuse "representative helper `%s` was not scheduled" name
  in
  (* Services: the measured peaks, over every segment and every nested loop.  A
     service an operation of symbolic demand may use (a frame update over a band of
     symbolic width: placed alone and unmeasured) is declared at the machine's
     capacity, which no emitted operation exceeds.  A call's own callees are charged by
     the VM from their contracts, so a helper that calls (a walk) is at capacity too. *)
  let pk = Packed_items.derived_services machine ~walk:(Expand_env.is_walk name) name in
  Printf.sprintf
    "spec %s:\n\
    \  resource { qubits: %d total, runtime: %d ns, gates: %d total, factories: %d total, decoders: %d \
     total, classical_data_bandwidth: %d bits/us, qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: \
     %d qubits/us }"
    name
    (if Expand_env.is_walk name then machine.Sysc_machine.qubits else Option.get (helper_qubits job name))
    (max 1 span) pk.(0) pk.(1) pk.(2) pk.(3) pk.(4) pk.(5)

let contract (job : t) scheduled name =
  match declaration job name with
  | Some d -> d.System_contracts.text
  | None
    when Expand_env.is_derived_helper name || Expand_env.is_walk name || Expand_env.is_round_helper name
         || Expand_windows.is_window_unit name ->
      derived job scheduled name
  | None -> refuse "missing system resource contract for `%s`" name
