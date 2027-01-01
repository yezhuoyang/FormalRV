(* The longest path, frames that two calls of a gadget cross. *)

open Gap_floor
open Unit_forms
open Plan_records

(* A unit's use of a record: the unit's label, the first event of it that
   writes the record (or reads it, when none writes it) by its place and its
   kind, and whether the unit writes the record. *)
type frame_use = { unit_label : string; event : int; gate : string; write : bool }

(* The two uses a call of [gadget] by itself lies between, with the record
   each names (one identity, or two ranges of one register that meet). *)
type crossing = {
  gadget : string;
  first : frame_use;
  first_record : record_key;
  second : frame_use;
  second_record : record_key;
}

exception Frame_crossed of crossing

(* What a refusal says. [record] names a record in the layer's words and
   [statements] gives the statements of a unit, where the layer has them. Two
   runs that meet are named by the records they share; a unit that writes any
   record of a run writes the run, which is all the walk knows of it. *)
let crossing_text ?record ?(statements = fun (_ : string) -> ([] : string list)) (c : crossing) =
  let record k =
    match Option.bind record (fun f -> f k) with
    | Some s -> s
    | None -> (
        match k with
        | K_run (_, reg, lo, hi) -> Printf.sprintf "records [%d,%d) of register %d" lo hi reg
        | K_band_read (_, reg, lo, hi) | K_band_write (_, reg, lo, hi) ->
            Printf.sprintf "bits [%d,%d) of register %d" lo hi reg
        | K_frame (_, k) -> Printf.sprintf "record %d" k
        | _ -> "a record")
  in
  let shared a b =
    match (a, b) with
    | K_run (s, reg, lo, hi), K_run (_, _, lo', hi') -> K_run (s, reg, imax lo lo', imin hi hi')
    | ( (K_band_read (s, reg, lo, hi) | K_band_write (s, reg, lo, hi)),
        (K_band_read (_, _, lo', hi') | K_band_write (_, _, lo', hi')) ) ->
        K_band_read (s, reg, imax lo lo', imin hi hi')
    | _ -> a
  in
  let named = record (shared c.first_record c.second_record) in
  (* a guard's use is the read of its record by what comes under it *)
  let guard (u : frame_use) = u.gate = "guard" && not u.write in
  let use (u : frame_use) k =
    if guard u then Printf.sprintf "read by what is under the guard %s" u.unit_label
    else
      Printf.sprintf "%s by %s (event %d of the unit, %s)"
        (match (k, u.write) with
        | K_run _, true -> "in a run of records written"
        | _, true -> "written"
        | _, false -> "read")
        u.unit_label u.event u.gate
  in
  let listing side (u : frame_use) =
    match statements u.unit_label with
    | [] -> ""
    | lines ->
        let shown = List.filteri (fun i _ -> i < 12) lines in
        Printf.sprintf "\n  %s, %s:\n%s%s"
          (if guard u then "the guard" else side ^ " the call")
          u.unit_label
          (String.concat "\n" (List.map (fun l -> "    " ^ l) shown))
          (if List.length lines > 12 then Printf.sprintf "\n    (and %d more lines)" (List.length lines - 12)
           else "")
  in
  Printf.sprintf
    "%s is walked through its calls and calls itself between two uses of a record of its frame: %s, %s \
     before the call and %s after it. The call starts the frame of %s afresh, so the second use would not \
     wait for the first. Keep %s as one unit (it is walked through its calls when `decompose` names it or \
     when it is larger than one unit), or change the stage so that no record of %s is used on both sides of \
     a call of %s.%s%s"
    c.gadget named (use c.first c.first_record) (use c.second c.second_record) c.gadget c.gadget c.gadget
    c.gadget (listing "before" c.first) (listing "after" c.second)

(* The calls checked and the gadgets they are calls of; Frame_crossed for a
   plan that is refused. *)
let check_frames lp (plan : Layer_walk.execution_plan) =
  let checked = ref 0 and gadgets = ref [] in
  if Hashtbl.length lp.scopes > 0 then begin
    let name_of = Hashtbl.create 16 in
    Hashtbl.iter (fun name s -> Hashtbl.replace name_of s name) lp.scopes;
    let inst_scopes = Hashtbl.create 1024 in
    (* per form: for each of its records, its first event and its first write, -1 where none *)
    let form_events = Hashtbl.create 64 in
    let events_of id =
      match Hashtbl.find_opt form_events id with
      | Some x -> x
      | None ->
          let f = Hashtbl.find lp.forms id in
          let first = Array.make f.nrecords (-1) and write = Array.make f.nrecords (-1) in
          Array.iteri
            (fun e (ev : Prog_events.event) ->
              Array.iter (fun x -> if first.(x) < 0 then first.(x) <- e) ev.reads;
              Array.iter
                (fun x ->
                  if first.(x) < 0 then first.(x) <- e;
                  if write.(x) < 0 then write.(x) <- e)
                ev.writes)
            f.events;
          Hashtbl.add form_events id (f, first, write);
          (f, first, write)
    in
    (* per instance: its uses of the records of gadgets' frames *)
    let inst_uses = Hashtbl.create 1024 in
    let uses s iid =
      let all =
        match Hashtbl.find_opt inst_uses iid with
        | Some l -> l
        | None ->
            let (i : instance) = Hashtbl.find lp.instances iid in
            let f, first, write = events_of i.form in
            let l = ref [] in
            let add id cs =
              let scope = lp.record_scope.(id) and kind = lp.record_kind.(id) in
              if scope >= 0 && (not (Hashtbl.mem lp.loops scope)) && kind <> k_dropped then begin
                let least a =
                  Array.fold_left (fun m c -> if a.(c) >= 0 && (m < 0 || a.(c) < m) then a.(c) else m) (-1) cs
                in
                let w = least write and r = least first in
                (* a band is written or read as it is named *)
                let writes =
                  if kind = k_band_write then true else if kind = k_band_read then false else w >= 0
                in
                let e = if writes && w >= 0 then w else r in
                if e >= 0 then
                  l :=
                    (scope, id, { unit_label = f.label; event = e; gate = f.events.(e).gate; write = writes })
                    :: !l
              end
            in
            Array.iteri (fun k id -> add id [| f.named.(k) |]) i.records;
            Array.iteri (fun g id -> add id f.runs.(g)) i.runs;
            Hashtbl.add inst_uses iid !l;
            !l
      in
      List.filter_map (fun (scope, id, u) -> if scope = s then Some (id, u) else None) all
    in
    let union a b = List.fold_left (fun acc s -> if List.mem s acc then acc else s :: acc) a b in
    (* per call: the frame it starts afresh, and the frames started afresh inside it *)
    let known = Hashtbl.create 1024 in
    let rec inside (p : Layer_walk.execution_plan) =
      match p with
      | Plan_empty | Plan_charges _ -> []
      | Plan_seq (a, b) | Plan_envelope (a, b) -> union (inside a) (inside b)
      | Plan_repeat (_, b) -> inside b
      | Plan_shared (id, b) ->
          let own, below = call id b in
          union own below
      | Plan_parallel _ | Plan_parallel_repeat _ ->
          fail "parallel plans are composed by their dependencies, not declared"
    and call id b =
      match Hashtbl.find_opt known id with
      | Some r -> r
      | None ->
          let own = body_scopes lp inst_scopes b and below = inside b in
          Hashtbl.add known id (own, below);
          List.iter
            (fun s ->
              if List.mem s below then begin
                incr checked;
                let name = Hashtbl.find name_of s in
                if not (List.mem name !gadgets) then gadgets := name :: !gadgets;
                follow s name b
              end)
            own;
          (own, below)
    (* the plan [b] of a call that uses the frame [s] and holds calls that start it afresh *)
    and follow s name b =
      (* the uses before the last fresh start (a record's writing use, if it has one), the
         runs and bands among them by register, and the uses since *)
      let before = Hashtbl.create 16 and ranges = Hashtbl.create 4 and since = ref [] and guards = ref [] in
      let earlier id (u : frame_use) =
        match lp.record_kind.(id) with
        | 0 -> (
            match Hashtbl.find_opt before id with
            | Some (e : frame_use) when e.write || u.write -> Some (id, e)
            | _ -> None)
        | (1 | 3) as kind ->
            let key, lo, hi = range_of lp id in
            List.find_map
              (fun j ->
                let _, l, h = range_of lp j and (e : frame_use) = Hashtbl.find before j in
                if l < hi && lo < h && (e.write || (kind = 3 && u.write)) then Some (j, e) else None)
              (Option.value ~default:[] (Hashtbl.find_opt ranges key))
        | _ -> None
      in
      let use (id, (u : frame_use)) =
        (match earlier id u with
        | Some (j, e) ->
            raise
              (Frame_crossed
                 {
                   gadget = name;
                   first = e;
                   first_record = lp.record_key.(j);
                   second = u;
                   second_record = lp.record_key.(id);
                 })
        | None -> ());
        since := (id, u) :: !since
      in
      let fresh () =
        List.iter
          (fun (id, (u : frame_use)) ->
            let kind = lp.record_kind.(id) in
            (* a read of a band orders nothing that comes after it *)
            if kind <> k_band_read then
              match Hashtbl.find_opt before id with
              | Some (e : frame_use) -> if u.write && not e.write then Hashtbl.replace before id u
              | None ->
                  Hashtbl.add before id u;
                  if kind <> k_marks then begin
                    let key, _, _ = range_of lp id in
                    Hashtbl.replace ranges key (id :: Option.value ~default:[] (Hashtbl.find_opt ranges key))
                  end)
          !since;
        since := [];
        (* what comes under a guard after the fresh start reads the guard's records *)
        List.iter (List.iter use) !guards
      in
      let rec go (p : Layer_walk.execution_plan) =
        match p with
        | Plan_empty -> ()
        | Plan_charges cs ->
            List.iter (fun (tag, n) -> if tag = Unit_keys.id_tag then List.iter use (uses s (Z.to_int n))) cs
        | Plan_seq (a, b) ->
            go a;
            go b
        | Plan_envelope (Plan_charges cs, b) when List.exists (fun (tag, _) -> tag = guard_tag) cs ->
            let gs =
              List.concat_map
                (fun (tag, n) ->
                  if tag <> guard_tag then []
                  else
                    List.map
                      (fun (id, (u : frame_use)) -> (id, { u with gate = "guard"; write = false }))
                      (uses s (Z.to_int n)))
                cs
            in
            List.iter use gs;
            guards := gs :: !guards;
            go b;
            guards := List.tl !guards;
            List.iter use gs
        | Plan_envelope (a, b) ->
            go a;
            go b
        | Plan_repeat (n, b) ->
            for _ = 1 to if Z.geq n (Z.of_int 3) then 3 else Z.to_int n do
              go b
            done
        | Plan_shared (id, b) ->
            let own, below = call id b in
            if List.mem s own || List.mem s below then fresh ()
        | Plan_parallel _ | Plan_parallel_repeat _ ->
            fail "parallel plans are composed by their dependencies, not declared"
      in
      go b
    in
    ignore (inside plan)
  end;
  (!checked, List.rev !gadgets)

(* A checker over the same forms and instances (the same plan), with its own
   memo and no certificates until they are loaded. *)
let checker_of lp =
  {
    lp with
    mode = `Check;
    memo = Unit_memo.create 4096;
    certificates = Hashtbl.create 4096;
    translations = Hashtbl.copy lp.translations;
    record_index = Hashtbl.copy lp.record_index;
    applied = 0;
    memo_hits = 0;
    shared_hits = 0;
    checked = 0;
    beside = false;
    feed = None;
    beside_check = None;
  }
