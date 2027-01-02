(* The records of a unit's events at the PPM layer (Ppm_events.ppm_extract), as the walk names them. *)

open Layer_messages

(* A record of a call frame: register 0 as measured, register 1 as settled, and its index there. *)
let register r = if r land 7 = 3 then 1 else 0
let index r = (r lsr 3) land ((1 lsl 33) - 1)

(* An outcome of the call frame a run of statements belongs to (frame 1 of the run). *)
let of_owner r = (r land 7 = 2 || r land 7 = 3) && Event_services.record_frame r = Some 1

(* [l] in increasing order, cut into runs [lo, hi) of consecutive numbers. *)
let rec consecutive = function
  | [] -> []
  | lo :: rest ->
      let rec extend hi = function k :: rest when k = hi -> extend (hi + 1) rest | rest -> (hi, rest) in
      let hi, rest = extend (lo + 1) rest in
      (lo, hi) :: consecutive rest

(* The run of consecutive indices around each record of the owner's frame that [events] name. *)
let runs_of_owner (events : Prog_events.event array) =
  let seen = [| Hashtbl.create 64; Hashtbl.create 64 |] in
  let see r = if of_owner r then Hashtbl.replace seen.(register r) (index r) () in
  Array.iter
    (fun (e : Prog_events.event) ->
      Array.iter see e.reads;
      Array.iter see e.writes)
    events;
  let runs = Hashtbl.create 64 in
  Array.iteri
    (fun register indices ->
      let sorted = List.sort Int.compare (Hashtbl.fold (fun k () l -> k :: l) indices []) in
      List.iter
        (fun (lo, hi) ->
          for k = lo to hi - 1 do
            Hashtbl.replace runs (register, k) (lo, hi)
          done)
        (consecutive sorted))
    seen;
  runs

(* A source record is the program's. An outcome of the frame of [owner], the gadget a run of statements belongs
   to, is a record of that frame, fresh at each call; the run's outcomes are named in runs of consecutive
   indices, each run as one record (naming several records alike only adds dependencies; a table write's row
   then names two runs, not two records per cell). An outcome of a unit gadget's frames lives inside the unit.
   The frame record of a data wire is that wire's (moved with it), an ancilla's is local. *)
let name ~owner events =
  let runs = if owner = None then Hashtbl.create 1 else runs_of_owner events in
  fun r ->
    match r land 7 with
    | 0 | 1 -> Unit_forms.Program r
    | 2 | 3 -> (
        match owner with
        | Some owner when of_owner r ->
            let lo, hi = Hashtbl.find runs (register r, index r) in
            Run (owner, register r, lo, hi)
        | _ -> Local)
    | 4 ->
        let wire = r lsr 3 in
        if Event_services.ppm_ancilla wire then Local else Wire_frame wire
    | 5 -> Program_all
    | _ -> fail "an unknown PPM record kind"

(* The source cell of a record, raw or settled (Event_services.source_record). *)
let cell cells r =
  if r land 7 > 1 then None
  else
    let payload = r lsr 3 in
    let kind = (r land 1) + (2 * (payload land 1)) in
    Some (kind, Event_index.cell_form cells ~moved_base:Event_index.ppm_moved_base (payload lsr 1))

(* What a refusal calls a record of a frame. *)
let text : Unit_forms.record_key -> string option = function
  | K_run (_, register, lo, hi) ->
      let indices =
        if hi = lo + 1 then Printf.sprintf "m[%d]" lo else Printf.sprintf "m[%d] to m[%d]" lo (hi - 1)
      in
      Some (indices ^ if register = 1 then " as settled" else " as measured")
  | _ -> None
