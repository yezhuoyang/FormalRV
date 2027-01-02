(* The events of one .qec unit in their order.

   An event belongs to a Toffoli request when it touches the blocks a CCZ or AutoCCZ request filled, or reads an outcome
   such an event wrote; [classify] receives that flag.  Each magic request is a zero-time "request" event on the data
   blocks its Toffoli touches, followed by the production of the state on its own blocks: a state is asked for when its
   data are free, never ahead.  The blocks of a request are those of the events on its state's blocks (the state never
   leaves its unit, so these are the same in every cut of a stage) and, beyond them, those of every event of the unit
   that reads, through any chain of records, what such an event wrote: an over-approximation, which only adds
   dependencies and whose reach ends with the unit, so a coarser cut of a stage can give a longer path than a finer one.

   A wide event reads every source cell at once ([Unit_records.All_sources]), since naming each would be too many.
   A source cell written after one in the same unit is refused, since nothing in the unit would order the two; one
   written before it in the unit is read by it as well: across units [All_sources] stands for every source cell, but
   inside a unit only the records an event names order it.  With [wide_inputs] such a later write is not refused: it
   reads a record the latest wide event wrote, and each wide event reads the one before it, so the write follows every
   wide event of the unit. *)

open Event_index
open Prog_events

type request = {
  index : int; (* of its zero-time event *)
  mutable blocks : int list; (* the data blocks of its Toffoli *)
}

type t = {
  records : Unit_records.t;
  classify : template:bool -> string -> int;
  event_limit : int;
  whole_blocks : bool;
      (* interned data wires are whole blocks: logicals of one multi-logical block (LP24) are one operand, so a block
         takes part in one operation at a time *)
  wide_inputs : bool;
  mutable events : event list; (* latest first *)
  mutable count : int;
  mutable guarded : int; (* events that read a record *)
  requests : (int, request) Hashtbl.t; (* by the record the request writes *)
  request_wires : (int, int) Hashtbl.t; (* the blocks of a state: its request *)
  request_records : (int, int) Hashtbl.t; (* a record an event of a request wrote: the request *)
  mutable wide : bool; (* a wide event was read *)
  mutable wide_record : int option; (* under [wide_inputs]: a record the latest wide event wrote *)
  written : (int, unit) Hashtbl.t; (* the source cells written so far, *)
  mutable written_list : int list; (* latest first *)
}

let create ~records ~classify ~event_limit ~whole_blocks ~wide_inputs : t =
  {
    records;
    classify;
    event_limit;
    whole_blocks;
    wide_inputs;
    events = [];
    count = 0;
    guarded = 0;
    requests = Hashtbl.create 1024;
    request_wires = Hashtbl.create 1024;
    request_records = Hashtbl.create 1024;
    wide = false;
    wide_record = None;
    written = Hashtbl.create 64;
    written_list = [];
  }

(* The reads of an event with those that order it against the wide events and the source cells of the unit. *)
let ordered_reads (t : t) reads writes : int list =
  let reads =
    if t.wide && List.exists (Unit_records.is_source_cell t.records) writes then
      match t.wide_record with
      | Some w when t.wide_inputs -> w :: reads
      | _ -> refuse "a source cell written after a wide parity in one unit"
    else reads
  in
  let wide = Unit_records.reads_all_sources t.records reads in
  let reads = if wide then reads @ List.rev t.written_list else reads in
  let after_wide = match t.wide_record with Some w when wide && t.wide_inputs -> [ w ] | _ -> [] in
  if wide && t.wide_inputs then begin
    t.wide <- true;
    t.wide_record <- List.nth_opt writes 0
  end;
  let note w =
    if Unit_records.is_source_cell t.records w && not (Hashtbl.mem t.written w) then begin
      Hashtbl.add t.written w ();
      t.written_list <- w :: t.written_list
    end
  in
  List.iter note writes;
  after_wide @ reads

(* Whether an event belongs to a Toffoli request; the requests it belongs to take its data blocks and its records.
   [starts]: the request whose state the event makes. *)
let of_request (t : t) ?starts quantum reads writes : bool =
  let owners =
    List.sort_uniq compare
      (Option.to_list starts
      @ List.filter_map (Hashtbl.find_opt t.request_wires) quantum
      @ List.filter_map (Hashtbl.find_opt t.request_records) reads)
  in
  Option.iter (fun r -> List.iter (fun w -> Hashtbl.replace t.request_wires w r) quantum) starts;
  let data = List.filter (fun w -> w land 1 = 0) quantum in
  List.iter
    (fun r ->
      List.iter (fun record -> Hashtbl.replace t.request_records record r) writes;
      let request = Hashtbl.find t.requests r in
      request.blocks <- data @ request.blocks)
    owners;
  owners <> []

(* The next event.  [frame_writes]: Pauli frames it writes, which order classical updates but never mark a later event as
   part of a Toffoli request. *)
let emit (t : t) ?starts ?(frame_writes = []) gate ~quantum ~reads ~writes : unit =
  t.count <- t.count + 1;
  if t.count > t.event_limit then refuse "QEC event limit exceeded";
  let operands = List.sort_uniq compare quantum in
  let quantum = if t.whole_blocks then operands else quantum in
  if List.length operands <> List.length quantum then refuse "QEC %s aliases its operands" gate;
  if reads <> [] then t.guarded <- t.guarded + 1;
  let reads = ordered_reads t reads writes in
  let template = of_request t ?starts quantum reads writes in
  let event =
    {
      gate;
      quantum = Array.of_list quantum;
      reads = Array.of_list reads;
      writes = Array.of_list (writes @ frame_writes);
      service = t.classify ~template gate;
    }
  in
  t.events <- event :: t.events

(* A Toffoli state asked for, then made on [wires]. *)
let request_state (t : t) gate ~wires ~reads : unit =
  let asked = Unit_records.fresh t.records in
  Hashtbl.replace t.requests asked { index = t.count; blocks = [] };
  emit t "request" ~quantum:[] ~reads ~writes:[ asked ];
  emit t ~starts:asked gate ~quantum:wires ~reads:(asked :: reads) ~writes:[]

(* The events in their order, each request on the data blocks of its Toffoli. *)
let events (t : t) : event array =
  let events = Array.of_list (List.rev t.events) in
  Hashtbl.iter
    (fun _ { index; blocks } ->
      events.(index) <- { (events.(index)) with quantum = Array.of_list (List.sort_uniq compare blocks) })
    t.requests;
  events
