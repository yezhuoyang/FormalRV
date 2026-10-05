(* Partition an ordered physical gate ladder into machine-sized route groups.
   Only static physical operands are inspected. Source loops and calls stay opaque. *)
open Gexpr
open Sys_ast

let same a b = reg_pretty a.sreg = reg_pretty b.sreg &&
  equal_shared (fold a.sidx) (fold b.sidx) &&
  (* Preserve the original, unfolded comparison of optional upper endpoints. *)
  match a.shi,b.shi with
  | None,None -> true
  | Some x,Some y -> equal_shared x y
  | _ -> false

let unique sites = List.fold_left (fun acc st ->
  let st = {st with sidx=fold st.sidx; spauli=None} in
  if List.exists (same st) acc then acc else acc @ [st]) [] sites

let capacity ~qubits_per_us ~latency_ns =
  match Decode_batch.rounds_per_job ~bits_per_us:qubits_per_us ~latency_ns ~checks:1 with
  | Ok n when n >= 2 -> Ok n
  | _ -> Error (Printf.sprintf
      "routing: %d qubits/us over %d ns cannot route two qubits, or the bandwidth-time product overflows"
      qubits_per_us latency_ns)

(* The gate payload is deliberately opaque: partitioning cannot change its kind,
   order, Pauli sign, controls, or physical operand expressions. *)
let groups ~limit ~sites gates =
  if limit < 2 then invalid_arg "routing group capacity must be at least two";
  let rec collect done_rev pending_rev keys = function
    | [] -> List.rev (if pending_rev=[] then done_rev else
        (keys,List.rev pending_rev)::done_rev)
    | gate::rest ->
        let operands=sites gate in
        if List.exists (fun st -> st.shi<>None) operands then
          invalid_arg "routing ladder expects individual physical gate operands";
        let own=unique operands in
        if List.length own > limit then invalid_arg "one gate exceeds routing capacity";
        let combined=unique (keys @ own) in
        if List.length combined <= limit then
          collect done_rev (gate::pending_rev) combined rest
        else collect ((keys,List.rev pending_rev)::done_rev) [gate] own rest
  in collect [] [] [] gates
