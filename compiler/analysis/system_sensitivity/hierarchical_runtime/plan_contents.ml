(* The longest path: the program wires and the records a plan touches, sorted.

   Each instance and each shared call is read once (only shared calls are shared nodes).  A shared call contributes the
   records that outlive it: a record of the frame of a gadget called inside dies with that call.

   The tables are a cache: past [budget] words in all (FORMALRV_HRS_CONTENTS_INTS) both start again, and a node's
   contents are computed afresh, the same.  A stage whose shared calls are many and found again rarely keeps every
   call's contents otherwise (Jacinto2026's PPM stage: about 6 KB per unit applied, 17 GB after 16 minutes). *)

open Gap_floor
open Unit_forms
open Plan_records

(* Plans are DAGs: a node is identified physically. *)
module Node_key = Hashtbl.Make (struct
  type t = Walk_costs.execution_plan

  let equal = ( == )
  let hash = Hashtbl.hash
end)

type t = {
  lp : Unit_forms.t;
  calls : (int, int array * int array) Hashtbl.t;
  nodes : (int array * int array) Node_key.t; (* the other nodes *)
  budget : int;
  mutable words : int;
}

let create lp : t =
  let budget =
    match Sys.getenv_opt "FORMALRV_HRS_CONTENTS_INTS" with Some v -> int_of_string v | None -> 200_000_000
  in
  { lp; calls = Hashtbl.create 256; nodes = Node_key.create 256; budget; words = 0 }

let rec of_plan (t : t) (p : Walk_costs.execution_plan) =
  let lp = t.lp in
  let wires = Hashtbl.create 64 and recs = Hashtbl.create 64 in
  let seen_inst = Hashtbl.create 64 and seen_shared = Hashtbl.create 16 in
  let rec go (p : Walk_costs.execution_plan) =
    match p with
    | Plan_empty -> ()
    | Plan_charges cs ->
        List.iter
          (fun (tag, n) ->
            let iid = Z.to_int n in
            if tag = Unit_keys.id_tag && not (Hashtbl.mem seen_inst iid) then begin
              Hashtbl.add seen_inst iid ();
              let inst = Hashtbl.find lp.instances iid in
              Array.iter (fun w -> Hashtbl.replace wires w ()) inst.wires;
              iter_ids (fun id -> if lp.record_kind.(id) <> k_dropped then Hashtbl.replace recs id ()) inst
            end
            else if tag = guard_tag then
              (* the records of a guard are read by everything under it *)
              iter_ids
                (fun id -> if lp.record_kind.(id) <> k_dropped then Hashtbl.replace recs id ())
                (Hashtbl.find lp.instances iid))
          cs
    | Plan_seq (a, b) | Plan_envelope (a, b) ->
        go a;
        go b
    | Plan_repeat (_, b) -> go b
    | Plan_shared (id, b) when not (Hashtbl.mem seen_shared id) ->
        Hashtbl.add seen_shared id ();
        let w, r = of_call t id b in
        Array.iter (fun x -> Hashtbl.replace wires x ()) w;
        Array.iter (fun x -> Hashtbl.replace recs x ()) r
    | Plan_shared _ -> ()
    | Plan_parallel _ | Plan_parallel_repeat _ ->
        fail "parallel plans are composed by their dependencies, not declared"
  in
  go p;
  (* A body that touches a program cell moves Program_all's marks (its writes
     raise them, its writes wait for them): Program_all is one of its records,
     so a skipped cycle shifts it and a memoized result restores it. *)
  if
    lp.program_all >= 0
    && lp.record_kind.(lp.program_all) <> k_dropped
    && Hashtbl.fold (fun id () b -> b || program_cell lp id) recs false
  then Hashtbl.replace recs lp.program_all ();
  let sorted t =
    let a = Array.of_seq (Hashtbl.to_seq_keys t) in
    Array.sort Int.compare a;
    a
  in
  (sorted wires, sorted recs)

(* of a shared call: the records that outlive it *)
and of_call t id b =
  let lp = t.lp in
  match Hashtbl.find_opt t.calls id with
  | Some s -> s
  | None ->
      let w, r = of_plan t b in
      (* a cell of a relocated loop's frame lives to the end of its trip, past the call *)
      let outlive =
        List.filter
          (fun x ->
            let s = lp.record_scope.(x) in
            s < 0 || Hashtbl.mem lp.loops s)
          (Array.to_list r)
      in
      if List.exists (fun x -> lp.record_kind.(x) <> k_marks) outlive then
        fail "a range outside a gadget's frame";
      let s = (w, Array.of_list outlive) in
      Hashtbl.add t.calls id s;
      t.words <- t.words + Array.length w + Array.length (snd s);
      s

(* The wires and the records of a shared call or a loop body, once per node. *)
let of_node (t : t) (p : Walk_costs.execution_plan) : int array * int array =
  let contents =
    match p with
    | Plan_shared (id, b) -> of_call t id b
    | _ -> (
        match Node_key.find_opt t.nodes p with
        | Some c -> c
        | None ->
            let ((w, r) as c) = of_plan t p in
            Node_key.add t.nodes p c;
            t.words <- t.words + Array.length w + Array.length r;
            c)
  in
  if t.words > t.budget then begin
    Hashtbl.reset t.calls;
    Node_key.reset t.nodes;
    t.words <- 0
  end;
  contents
