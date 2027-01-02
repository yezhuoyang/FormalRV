(* The longest path: the units under a guard that write a record the guard reads.

   The walk reads a guard once, at its latest write, so a unit under it that writes one of its records is refused before
   the walk, by the records it names.  A record the guard reads is one of its own, a run or band of the same frame
   register over a range that meets one of its own (an outcome guard over a run of its frame), every program record when
   it reads Program_all, and Program_all when it reads a program cell.  A shared call's body is looked through once for
   each set of guard records around it; a loop's body once, at any of its trips (a frame record of a relocated loop
   stands for the cell of every trip, so a write of it at another trip is refused too). *)

open Gap_floor
open Unit_forms
open Plan_records

(* The records written by each instance, each form and each instance read once. *)
let records_written lp : int -> int list =
  let form_writes = Hashtbl.create 64 and written = Hashtbl.create 1024 in
  let writes_of_form fid =
    match Hashtbl.find_opt form_writes fid with
    | Some w -> w
    | None ->
        let f = Hashtbl.find lp.forms fid in
        let w = Array.make f.nrecords false in
        Array.iter (fun (e : Prog_events.event) -> Array.iter (fun x -> w.(x) <- true) e.writes) f.events;
        Hashtbl.add form_writes fid w;
        w
  in
  fun iid ->
    match Hashtbl.find_opt written iid with
    | Some l -> l
    | None ->
        let (i : instance) = Hashtbl.find lp.instances iid in
        let f = Hashtbl.find lp.forms i.form and w = writes_of_form i.form in
        let l = ref [] in
        Array.iteri (fun k id -> if w.(f.named.(k)) then l := id :: !l) i.records;
        Array.iteri (fun g id -> if Array.exists (fun c -> w.(c)) f.runs.(g) then l := id :: !l) i.runs;
        Hashtbl.add written iid !l;
        !l

(* the records that the guards of a plan's charges read *)
let guard_ids lp cs : int list =
  List.concat_map
    (fun (tag, n) ->
      if tag <> guard_tag then []
      else
        let l = ref [] in
        iter_ids (fun id -> l := id :: !l) (Hashtbl.find lp.instances (Z.to_int n));
        !l)
    cs
  |> List.sort_uniq compare

(* Whether guards that read the records [gs] read a record. *)
let reads_of lp (gs : int list) : int -> bool =
  let is_run id = match lp.record_key.(id) with K_run _ -> true | _ -> false in
  let is_band id = match lp.record_key.(id) with K_band_read _ | K_band_write _ -> true | _ -> false in
  let ranges =
    List.filter_map (fun id -> if is_run id || is_band id then Some (range_of lp id) else None) gs
  in
  let meets id =
    let key, lo, hi = range_of lp id in
    List.exists (fun (key', lo', hi') -> key = key' && lo < hi' && lo' < hi) ranges
  in
  let all = lp.program_all >= 0 && List.mem lp.program_all gs and cell = List.exists (program_cell lp) gs in
  fun id ->
    List.mem id gs
    || (is_run id && meets id)
    || (is_band id && meets id)
    || (all && program_cell lp id)
    || (cell && id = lp.program_all)

(* (record written, unit label) for each, once per unit form and record *)
let find lp (plan : Walk_costs.execution_plan) : (int * string) list =
  let ids_written = records_written lp in
  let hits = Hashtbl.create 16 and looked = Hashtbl.create 64 and scanned = Hashtbl.create 64 in
  let rec under ((gs, reads) as g) (p : Walk_costs.execution_plan) =
    match p with
    | Plan_empty -> ()
    | Plan_charges cs ->
        List.iter
          (fun (tag, n) ->
            if tag = Unit_keys.id_tag || tag = guard_tag then begin
              let iid = Z.to_int n in
              List.iter
                (fun id ->
                  if reads id then
                    Hashtbl.replace hits
                      (id, (Hashtbl.find lp.forms (Hashtbl.find lp.instances iid).form).label)
                      ())
                (ids_written iid)
            end)
          cs
    | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) ->
        under g a;
        under g b
    | Plan_repeat (_, b) | Plan_parallel_repeat (_, b) -> under g b
    | Plan_shared (id, b) ->
        if not (Hashtbl.mem looked (id, gs)) then (
          Hashtbl.add looked (id, gs) ();
          under g b)
  in
  let rec scan (p : Walk_costs.execution_plan) =
    match p with
    | Plan_envelope (Plan_charges cs, b) when List.exists (fun (tag, _) -> tag = guard_tag) cs ->
        let gs = guard_ids lp cs in
        if gs <> [] then under (gs, reads_of lp gs) b;
        scan b
    | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) ->
        scan a;
        scan b
    | Plan_repeat (_, b) | Plan_parallel_repeat (_, b) -> scan b
    | Plan_shared (id, b) ->
        if not (Hashtbl.mem scanned id) then (
          Hashtbl.add scanned id ();
          scan b)
    | Plan_empty | Plan_charges _ -> ()
  in
  scan plan;
  List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) hits [])

let text lp hits : string =
  String.concat "; "
    (List.map
       (fun (id, label) ->
         Printf.sprintf "%s writes %s" label
           (match lp.record_key.(id) with
           | K_program c -> Printf.sprintf "program record %d" c
           | K_wire w -> Printf.sprintf "the frame record of wire %d" w
           | K_frame (s, k) -> Printf.sprintf "frame record %d of scope %d" k s
           | K_run (o, r, lo, hi) -> Printf.sprintf "run [%d, %d) of register %d of scope %d" lo hi r o
           | K_band_read (o, r, lo, hi) ->
               Printf.sprintf "band read [%d, %d) of register %d of scope %d" lo hi r o
           | K_band_write (o, r, lo, hi) ->
               Printf.sprintf "band [%d, %d) of register %d of scope %d" lo hi r o
           | K_program_all -> "every program record"))
       hits)
