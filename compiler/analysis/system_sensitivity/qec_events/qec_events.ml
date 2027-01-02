(* The timed events of one .qec unit: a gadget, a call of it, or a run of statements.

   Records are bands local to their call frame, plus absolute source cells.  Guards are all-taken; a trip count read
   from an unavailable table is reserved at its largest value, as a guard is reserved as taken.  Gate names carry the
   rounds they take.  The events of each statement are in [Statement_events] and [Joint_events], the operands in
   [Unit_scope], the order of Toffoli requests and wide events in [Event_log]. *)

open Formalrv_compile
open Event_index
open Prog_events
open Qec_ast
open Unit_scope

(* What a unit is.  A QEC gadget may read `params` that it does not take (an entry contract's declared sizes do):
   [globals] of [qec_extract] are their values, after the formals, which shadow them. *)
type unit_ =
  | Macro of string * argument list
    (* a gadget at its own frame: its source parameters at the arguments, the five relocation bases 0 *)
  | Call of string * slot list (* a gadget at the value of each formal *)
  | Statements of string * env * prog (* a run of statements with explicit bindings, and its name *)

(* ---- The walk *)

let gadget_of u name =
  match Hashtbl.find_opt u.gadgets name with Some g -> g | None -> refuse "unknown QEC gadget: %s" name

let trip_bound u s hi : int =
  match symbolic u s hi with
  | n -> natural "loop bound" n
  | exception Withheld x -> (
      match try interval ~arrays:u.arrays ~unknown:u.unknown s.env hi with Withheld _ -> (0, None) with
      | _, Some upper ->
          u.envelopes <- u.envelopes + 1;
          upper
      | _, None -> refuse "unavailable input %s gives a QEC loop no finite bound" x)

let rec walk u ~fuel s : prog -> unit = function
  | Skip -> ()
  | Seq (a, b) ->
      walk u ~fuel s a;
      walk u ~fuel s b
  | ForRange (v, lo, hi, b) ->
      let hi = trip_bound u s hi in
      for i = plain u s "loop bound" lo to hi - 1 do
        walk u ~fuel (with_name s v i) b
      done
  | Guard (sels, b) -> walk u ~fuel { s with reads = selectors u s sels @ s.reads } b
  | Call (name, args) ->
      let g = gadget_of u name in
      if List.length args <> List.length g.gformals then refuse "QEC call arity: %s" name;
      (* a family formal receives a family name, not a number *)
      let slot formal arg =
        match formal with
        | FFam _ -> Hidden
        | FIdx _ -> known_or_hidden ~arrays:u.arrays ~unknown:u.unknown s.env arg
      in
      call u ~fuel:(fuel - 1) ~stack:s.stack ~reads:s.reads name (List.map2 slot g.gformals args)
  | Stmt stmt -> Statement_events.statement u s stmt

and call u ~fuel ~stack ~reads name (values : slot list) : unit =
  if fuel <= 0 then refuse "recursive QEC macro or excessive call depth";
  u.calls <- u.calls + 1;
  Hashtbl.replace u.invocations name (1 + Option.value ~default:0 (Hashtbl.find_opt u.invocations name));
  let g = gadget_of u name in
  if g.gmagic_in <> [] then refuse "QEC gadget %s expects a prefetched magic state" name;
  if List.length values <> List.length g.gformals then refuse "QEC call arity: %s" name;
  let bound formal value = match formal with FIdx x -> [ (x, value) ] | FFam _ -> [] in
  let env = List.concat (List.map2 bound g.gformals values) @ u.globals in
  walk u ~fuel (frame_scope u ~stack:(name :: stack) ~reads env) g.gbody

(* the values of a macro's formals *)
let macro_slots (g : gadget) (arguments : argument list) : slot list =
  let indices = List.filter_map (function FIdx x -> Some x | FFam _ -> None) g.gformals in
  let bases, params = List.partition (String.starts_with ~prefix:"rv_") indices in
  if List.length bases <> 5 || List.length params <> List.length arguments then
    refuse "QEC macro %s: %d parameters and %d relocation bases for %d source arguments" g.gname
      (List.length params) (List.length bases) (List.length arguments);
  if List.length (List.filter (( = ) Record_origin) arguments) > 1 then refuse "more than one record origin";
  let source = List.combine params (List.map argument_slot arguments) in
  let slot = function
    | FIdx x -> Option.value ~default:(Known (const 0)) (List.assoc_opt x source)
    | FFam _ -> Hidden
  in
  List.map slot g.gformals

(* ---- A unit *)

let gadget_table (file : qec_file) =
  let gadgets = Hashtbl.create 64 in
  let add (g : gadget) =
    if Hashtbl.mem gadgets g.gname then refuse "duplicate QEC gadget: %s" g.gname;
    Hashtbl.add gadgets g.gname g
  in
  List.iter add file.gadgets;
  gadgets

let family_codes (file : qec_file) =
  let codes = Hashtbl.create 8 in
  let add = List.iter (function FFam (code, _, name) -> Hashtbl.replace codes name code | FIdx _ -> ()) in
  add file.prog_formals;
  List.iter (fun (g : gadget) -> add g.gformals) file.gadgets;
  codes

(* The events of [unit_].

   [wide_parity]: a parity over more than this many source cells reads every source cell at once.  [wide_inputs] (`walk
   wide-inputs`): a merge whose family selects its members by host-input source cells (`mask=input`) reads every source
   cell at once instead of the cells, which only adds dependencies.

   What the extraction hands to a caller that composes units: [data_names] receives each interned data wire's family and
   block, [outside] each logical-ancilla wire first used here but allocated elsewhere, [record_names] the names of the
   records that other units may access, [cell_needs] the needs of the moved source cells.  With [record_names], a run of
   statements refuses a decode of bits it did not write: which blocks wrote them is not known here. *)
let qec_extract ?(wide_parity = max_int) ?(wide_inputs = false) ?(globals = []) ?(event_limit = 8_000_000)
    ?(intern_data = false) ?data_names ?outside ?record_names ?cell_needs ~unknown_tables ~arrays
    ~(classify : template:bool -> string -> int) (file : qec_file) (unit_ : unit_) : extraction =
  let records = Unit_records.create ?names:record_names ?needs:cell_needs () in
  let crossing = match unit_ with Statements _ -> record_names <> None | Macro _ | Call _ -> false in
  let u =
    {
      arrays;
      unknown = unknown_tables;
      globals;
      gadgets = gadget_table file;
      codes = family_codes file;
      intern_data;
      crossing;
      wide_parity;
      wide_inputs;
      records;
      bands = Record_bands.create ();
      log = Event_log.create ~records ~classify ~event_limit ~whole_blocks:intern_data ~wide_inputs;
      data_wires = Hashtbl.create 1024;
      data_names;
      outside;
      frames = 0;
      calls = 0;
      invocations = Hashtbl.create 16;
      envelopes = 0;
    }
  in
  let fuel = 128 in
  let enter name values = call u ~fuel ~stack:[] ~reads:[] name values in
  (match unit_ with
  | Statements (name, bindings, body) ->
      walk u ~fuel (frame_scope u ~stack:[ name ] ~reads:[] (bindings @ globals)) body
  | Call (name, values) -> enter name values
  | Macro (name, arguments) -> enter name (macro_slots (gadget_of u name) arguments));
  {
    events = Event_log.events u.log;
    calls = u.calls;
    invocations = Hashtbl.fold (fun k v acc -> (k, v) :: acc) u.invocations [] |> List.sort compare;
    envelopes = u.envelopes;
    guarded_events = u.log.guarded;
    relative_records = records.relative = Some true;
  }
