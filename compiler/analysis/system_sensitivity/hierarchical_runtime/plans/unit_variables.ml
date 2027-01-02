(* The variables that key each unit of a plan. A unit's key holds the value of
   every variable that decides an event or a wire. A variable that only places
   source cells is a placement of the unit: the unit is extracted once, with
   each placement at the record base (Event_index.Placed), and is told the
   value of each at every call, so that a cell stored in one unit and read in
   another is one record, the program's. Every other variable is given as
   Event_index.Rebased, which no cell index may read.

   Names are unavailable when the input point gives them no value, when a table
   among [unknown_tables] hides them and, for a formal of a walked gadget, when
   one call passes an unavailable value. A walked gadget's formal that is
   unavailable at one call is unavailable at every call, and its units then
   reserve what it decides, where the gadget as one unit is keyed call by call:
   an over-approximation of the walked cut, which only adds events. *)
open Formalrv_compile
open Formal_roles

type 'p t = {
  program : 'p program;
  unknown_gadget : string -> formal list;  (** refuses the name in the layer's words *)
  walked : string -> bool;
  inputs : string list;  (** the names that the input point gives *)
  unavailable : string -> bool;  (** a name that is no formal and no loop variable has no value *)
  unknown_tables : string list;
  relative : string -> bool;  (** a name of the language that decides nothing *)
  fixed_cells : string list;  (** the units that take their placements in the key *)
  blocked : facts;  (** the formals of walked gadgets that receive an unavailable value *)
  deciding : facts;
  places : facts;
  stiff : facts;
}

let formals v gadget =
  match Hashtbl.find_opt v.program.gadgets gadget with Some g -> g.formals | None -> v.unknown_gadget gadget

(* The names [owner] binds as formals; the program binds none. *)
let bound v owner = if owner = Unit_keys.program_name then [] else List.map formal_name (formals v owner)

(* A name that the enclosing gadget binds is that formal, not the program's
   parameter of the same name: it is available unless it is blocked. *)
let available v ~owner ~scope e =
  let bound = bound v owner in
  (not (Unit_keys.idx_mentions_tables v.unknown_tables e))
  && List.for_all
       (fun x ->
         List.mem x scope || ((not (holds v.blocked owner x)) && (List.mem x bound || not (v.unavailable x))))
       (Sysc_ir.expr_vars e)

let block_unavailable v =
  close (fun add ->
      let scan owner =
        List.iter (fun call ->
            if v.walked call.callee then
              iter_arguments (formals v call.callee) call (fun x a ->
                  if not (available v ~owner ~scope:call.scope a) then add v.blocked call.callee x))
      in
      scan Unit_keys.program_name v.program.main_calls;
      Hashtbl.iter (fun name g -> if v.walked name then scan name g.calls) v.program.gadgets)

let analyse ?(relative = fun _ -> false) ~unknown_gadget ~unavailable ~timed ~decompose ~fixed_cells ~point
    ~unknown_tables program =
  let places, stiff = placing program in
  let v =
    {
      program;
      unknown_gadget;
      walked = walked ~timed ~decompose program;
      inputs = List.map fst point;
      unavailable;
      unknown_tables;
      relative;
      fixed_cells;
      blocked = Hashtbl.create 64;
      deciding = deciding ~unknown_tables program;
      places;
      stiff;
    }
  in
  block_unavailable v;
  v

let value = function Some n -> Event_index.Value n | None -> Event_index.Withheld_argument
let placement j = Event_index.Placed (j, Unit_keys.record_base)
let rebased = Event_index.Rebased Unit_keys.record_base

(* A body that becomes a run: every index expression in it, and the names it binds. *)
type body = { exprs : Gexpr.idx list; binders : string list; roles : roles }

(* A run of statements: its free variables. [known] are keyed, and have a value;
   [hidden] are keyed without one; [placed] place source cells. *)
type run = { known : string list; hidden : string list; placed : string list; rebased : string list }

(* A program parameter that the run names, not shadowed by a formal or a loop
   variable, is keyed by its input value (it names one record either way). *)
let run v ~owner ~scope body =
  let vars =
    List.sort_uniq compare (List.concat_map Sysc_ir.expr_vars body.exprs)
    |> List.filter (fun x -> not (List.mem x body.binders))
  in
  let bound = bound v owner in
  let constant x = List.mem x v.inputs && (not (List.mem x bound)) && not (List.mem x scope) in
  let keyed x =
    ((not (v.relative x)) && (List.mem x body.roles.deciding || constant x))
    || List.mem x body.roles.stiff
    || (List.mem owner v.fixed_cells && List.mem x body.roles.cells)
  in
  let keyed, free = List.partition keyed vars in
  let known, hidden = List.partition (fun x -> available v ~owner ~scope (Gexpr.Var x)) keyed in
  let placed, rebased = List.partition (fun x -> List.mem x body.roles.cells) free in
  { known; hidden; placed; rebased }

let run_names r = r.known @ r.hidden @ r.placed @ r.rebased

(* The arguments of a run, in the order of [run_names]: the values of its keyed
   variables, then those below. *)
let unkeyed_arguments r =
  List.map (fun _ -> Event_index.Withheld_argument) r.hidden
  @ List.mapi (fun j _ -> placement j) r.placed
  @ List.map (fun _ -> rebased) r.rebased

let run_arguments r values = List.map value values @ unkeyed_arguments r
let bindings names arguments = List.map2 (fun x a -> (x, Event_index.argument_slot a)) names arguments

(* A run without binders is the same unit, moved, wherever its expressions agree
   up to one move of its data: its key is the value of every other expression,
   and of the data relative to the lowest. The textbook transform's controlled
   rotations are then extracted once per distance, not once per pair of qubits.
   [data] are the expressions that place the data, among the expressions of the
   run; None when one of them has no value. *)
let relocation v ~arrays body ~data bindings : (Unit_keys.relocation_key * int) option =
  let others = List.filter (fun e -> not (List.memq e data)) body.exprs in
  let slot = Event_index.known_or_hidden ~arrays ~unknown:v.unknown_tables bindings in
  match
    let at =
      List.map (fun e -> match slot e with Known x when not x.origin -> x.base | _ -> raise Exit) data
    in
    let low = List.fold_left min max_int at in
    ((List.map (fun x -> x - low) at, List.map slot others), low)
  with
  | key -> Some key
  | exception (Exit | Gexpr.Refused _ | Event_index.Withheld _) -> None

(* An argument of a unit gadget's call, by what the gadget does with it. *)
type argument =
  | Keyed of Gexpr.idx
  | Unknown  (** keyed, and unavailable; or a family of blocks *)
  | Cell of Gexpr.idx  (** it places source cells *)
  | Free

let call v ~owner ~scope gadget arguments =
  List.map2
    (fun formal a ->
      match formal with
      | Family _ -> Unknown
      | Index x ->
          let places = holds v.places gadget x in
          if
            ((not (v.relative x)) && holds v.deciding gadget x)
            || holds v.stiff gadget x
            || (List.mem gadget v.fixed_cells && places)
          then if available v ~owner ~scope a then Keyed a else Unknown
          else if places then Cell a
          else Free)
    (formals v gadget) arguments

(* The variables that the keyed arguments read. The call is keyed by them and
   evaluates its arguments itself: an argument beyond the machine integers (an
   all-ones mask of 2,048 bits) is an unavailable input, whose bits are
   reserved as taken. *)
let call_inputs arguments = List.concat_map (function Keyed a -> Sysc_ir.expr_vars a | _ -> []) arguments
let call_cells arguments = List.filter_map (function Cell a -> Some a | _ -> None) arguments

let call_arguments v ~arrays bindings arguments =
  let evaluated a =
    match Event_index.known_or_hidden ~arrays ~unknown:v.unknown_tables bindings a with
    | Known x -> Event_index.Value x.base
    | Hidden -> Withheld_argument
  in
  List.fold_left_map
    (fun cells -> function
      | Keyed a -> (cells, evaluated a)
      | Unknown -> (cells, Withheld_argument)
      | Cell _ -> (cells + 1, placement cells)
      | Free -> (cells, rebased))
    0 arguments
  |> snd
