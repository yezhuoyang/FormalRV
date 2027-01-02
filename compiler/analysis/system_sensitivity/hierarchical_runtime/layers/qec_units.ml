(* The units of a QEC stage: each extracted once, its data blocks put on the walk's wires and its records named
   for the walk.

   Data blocks are program wires, and their Pauli frame records move with them; a source cell is the program's;
   the bands of a run of statements are its gadget's frame's (Qec_events.qec_extract ~record_names); every other
   record and every logical ancilla lives inside its unit. A logical ancilla used in one unit and allocated in
   another is refused: nothing would order the two. *)

open Formalrv_compile
open Layer_messages

(* What names a unit's wires and records: each data wire's block, the ancillas allocated outside the unit, each
   record the walk may share, and the needs of its moved source cells. *)
type names = {
  data : (int, Block_wires.block) Hashtbl.t;
  outside : (int, unit) Hashtbl.t;
  records : (int, Qec_events.qec_record_name) Hashtbl.t;
  needs : Event_index.form list ref;
}

type t = {
  table : (Unit_keys.unit_key, Event_index.slot list) Unit_table.t;
  blocks : Block_wires.t;
  duration : string -> int;
  events : names -> Qec_plan.segment option -> string -> Event_index.slot list -> Prog_events.extraction;
      (** the events of a run of statements, or of a gadget with the values of its formals *)
  composite : (string, unit) Hashtbl.t;  (** the gadgets with calls inside *)
  large : (string, int) Hashtbl.t;  (** how often each was extracted above [composite_limit] *)
  bodies : (string, Qec_ast.prog) Hashtbl.t;  (** the statements of each run, for a refusal that names it *)
}

let create lp ~duration ~events (file : Qec_ast.qec_file) =
  let composite = Hashtbl.create 64 in
  List.iter
    (fun (g : Qec_ast.gadget) -> if Qec_exprs.has_call g.gbody then Hashtbl.replace composite g.gname ())
    file.gadgets;
  {
    table = Unit_table.create lp ~is_run:Unit_keys.is_run;
    blocks = Block_wires.create ();
    duration;
    events;
    composite;
    large = Hashtbl.create 16;
    bodies = Hashtbl.create 64;
  }

(* A unit gadget with calls inside (a lookup and its table writes) is walked through its loops and calls once it
   has been extracted for more than [repeats] distinct arguments at more than [composite_limit] events each: its
   large callees then depend on fewer arguments than it does (not on the window's address register), so they are
   extracted once and shared by every window instead of once per window. A large unit extracted for few
   arguments stays whole. *)
let composite_limit = 1_000_000
let repeats = 16

let check_size t gadget events =
  if Hashtbl.mem t.composite gadget && events > composite_limit then begin
    let extractions = 1 + Option.value ~default:0 (Hashtbl.find_opt t.large gadget) in
    Hashtbl.replace t.large gadget extractions;
    if extractions > repeats then raise (Unit_keys.Unit_too_large gadget)
  end

(* The walk's name of a record of the unit, whose run belongs to the frame of [owner]; [data] gives the walk's
   wire of a data wire. *)
let record_id names ~owner ~data r : Unit_forms.record_id =
  let register = function Qec_ast.CSyn -> 0 | Qec_ast.CRec -> 1 in
  match Hashtbl.find_opt names.records r with
  | Some (Qec_events.Qec_frame w) -> if w land 1 = 0 then Wire_frame (data w) else Local
  | Some (Qec_band_read (reg, lo, hi)) -> Band_read (Option.get owner, register reg, lo, hi)
  | Some (Qec_band_write (reg, lo, hi)) -> Band_write (Option.get owner, register reg, lo, hi)
  | Some Qec_all_sources -> Program_all
  | Some (Qec_source _ | Qec_cell _) | None -> Local

(* The source cell of a record: its register and whether it is origin-relative, and its form. *)
let cell names r =
  match Hashtbl.find_opt names.records r with
  | Some (Qec_events.Qec_source (c, origin, index)) ->
      Some (((if c then 1 else 0) + if origin then 2 else 0), ([], index))
  | Some (Qec_cell (c, coefficients, zero)) -> Some ((if c then 1 else 0), (coefficients, zero))
  | _ -> None

(* Extract the unit and register it. A run of statements too large for one event list is refused as the
   extractor words it: this layer walks no loop of a run. *)
let register t unit slots segment placement =
  let names =
    { data = Hashtbl.create 64; outside = Hashtbl.create 16; records = Hashtbl.create 64; needs = ref [] }
  in
  let label, limit =
    match (unit, segment) with
    | _, Some (name, _, body) ->
        Hashtbl.replace t.bodies name body;
        (name, None)
    | Unit_keys.Unit_gadget gadget, None -> (gadget, Some "source events: QEC event limit exceeded")
    | Unit_segment _, None -> fail "segment unit without its statements"
  in
  let x = Unit_table.extract t.table ~label ?limit (fun () -> t.events names segment label slots) in
  let count = Array.length x.events in
  if not (Unit_keys.is_run unit) then check_size t label count;
  if Hashtbl.length names.outside > 0 then
    fail
      (Printf.sprintf "%s uses %d logical ancillas allocated in another unit" label
         (Hashtbl.length names.outside));
  let data w =
    match Hashtbl.find_opt names.data w with
    | Some block -> Block_wires.wire t.blocks block
    | None -> fail ("unnamed data wire in " ^ label)
  in
  let on_wires (e : Prog_events.event) =
    { e with quantum = Array.map (fun w -> if w land 1 = 0 then data w else w) e.quantum }
  in
  let events = Array.map on_wires x.events in
  extracted label count;
  Unit_table.register t.table ~label ~needs:!(names.needs)
    ~durations:(Array.map (fun (e : Prog_events.event) -> t.duration e.gate) events)
    ~is_local:(fun w -> w land 1 = 1)
    ~record_id:(record_id names ~owner:(Unit_keys.owner unit label) ~data)
    ~cell_of:(cell names) placement events

(* The charge of one call, as the planner asks for it (Qec_plan.plan). *)
let charge t unit slots segment relocation placement =
  Unit_table.charge t.table ~unit ~slots ~relocation ~moved:(Block_wires.move t.blocks t.table.lp) placement
    (fun () -> register t unit slots segment placement)

(* The statements of the run [label], for a refusal that names it. *)
let statements t label =
  match Hashtbl.find_opt t.bodies label with
  | Some body -> ( try Qec_print.prog_lines "" 0 body with _ -> [])
  | None -> []

(* What a refusal calls a record of a frame. *)
let record_text : Unit_forms.record_key -> string option = function
  | K_band_read (_, register, lo, hi) | K_band_write (_, register, lo, hi) ->
      Some (Printf.sprintf "%s[%d,%d)" (if register = 0 then "syndrome" else "c") lo hi)
  | _ -> None
