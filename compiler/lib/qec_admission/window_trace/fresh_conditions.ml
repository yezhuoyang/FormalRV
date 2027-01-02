(* Fresh blocks under conditions (Qec_window_trace, the two rules on them). *)

open Logical_operation

(* The places in [ops] of the operations on each fresh qubit, and of the readers of each outcome. *)
let users (ops : op array) : (int * int * int, int list) Hashtbl.t * (int, int list) Hashtbl.t =
  let on = Hashtbl.create 256 and readers = Hashtbl.create 256 in
  Array.iteri
    (fun i (o : op) ->
      List.iter (function OFresh (c, b, l), _ -> Table_lists.add on (c, b, l) i | _ -> ()) o.ops;
      List.iter (function ROut x, _ -> Table_lists.add readers x i | _ -> ()) o.reads)
    ops;
  (on, readers)

(* A measurement on fresh qubits alone is under every condition that all the other operations on them are under,
   when every reader of its outcome is under them too. Changes [ops]. *)
let extend_measurements (ops : op array) ~on ~readers : unit =
  let under r k = List.mem r ops.(k).reads in
  Array.iteri
    (fun i (o : op) ->
      let qubits = List.filter_map (function OFresh (c, b, l), _ -> Some (c, b, l) | _ -> None) o.ops in
      if (o.kind = "measure" || o.kind = "read out") && o.ops <> [] && List.length qubits = List.length o.ops
      then
        let others =
          List.sort_uniq compare (List.filter (fun j -> j <> i) (List.concat_map (Hashtbl.find on) qubits))
        in
        match others with
        | [] -> ()
        | j :: rest ->
            let common = List.filter (fun r -> List.for_all (under r) rest) ops.(j).reads in
            let missing = List.filter (fun r -> not (List.mem r o.reads)) common in
            let read_under =
              match o.outcome with
              | Some x ->
                  List.for_all
                    (fun k -> List.for_all (fun r -> under r k) missing)
                    (Table_lists.find readers x)
              | None -> true
            in
            if missing <> [] && read_under then ops.(i) <- { o with reads = o.reads @ missing })
    ops

(* A block created under a guard is used under that guard alone. *)
let check_guarded (ops : op array) ~on (guarded : (int * (read * bool) list) list) : unit =
  let under conds k = List.for_all (fun r -> List.mem r ops.(k).reads) conds in
  List.iter
    (fun (c, conds) ->
      Hashtbl.iter
        (fun (c', _, _) users ->
          if c' = c && not (List.for_all (under conds) users) then
            unsupported "a fresh block created under a guard is used outside it")
        on)
    guarded

let apply (ops : op array) ~guarded : unit =
  let on, readers = users ops in
  extend_measurements ops ~on ~readers;
  check_guarded ops ~on guarded
