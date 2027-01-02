(* Frames across gadgets (`frame-contracts`, `frame-entries`), one implementation for every user of `Pbc_frame`.

   [frame-contracts]: every gadget tries to export the frame it leaves; a caller reads it after the call, through the
   call's arguments, instead of the gadget materializing it at its exit.  A callee whose frame a caller would have to
   materialize stops exporting ([Import_failed]), and so does one whose exported frame has no fixed point within
   eight passes (a recursion that keeps widening it).  The pass kept is one whose imports are exactly the frames its
   exporters leave.  [frame-entries]: a gadget called under an incoming frame F gets a copy conjugated by F, keyed by
   F pulled back to its formals (a wire that is exactly one argument as the call maps it; a family's base and range
   likewise), at most [entry_cap] copies a gadget; the copy starts with F, marked as imported, and exports its exit
   frame, which the call then leaves.  A copy that would materialize F, a frame that does not pull back, a callee
   past its cap, or a copy already being built (a recursion) is refused: F is materialized before the call. *)

open Gexpr
open Qppm_ast
open Frame_quarters
open Frame_choices

(** What one body's pass reads to carry frames across its calls. *)
type crossing = {
  import : ast -> quarter list option;
  entry : ast -> quarter list -> (ast * quarter list) option;
}

type result = {
  bodies : ast list;  (** the bodies given, in order *)
  copies : gadget list;  (** `frame-entries` copies, in the order made *)
  exports : (string * int) list;  (** gadgets exporting their exit frame, its quarters *)
  copy_of : (string * string) list;  (** each copy and the gadget it conjugates *)
}

(** The pass of one body: [export] receives the frame it leaves, [initial] is the frame it starts with. *)
type pass =
  name:string ->
  copy:bool ->
  crossing:crossing option ->
  export:quarter list ref option ->
  initial:quarter list ->
  ast ->
  ast

(* A copy is known by its gadget and the frame it is conjugated by. *)
type copy_key = string * string

type state = {
  pass : pass;
  gadgets : gadget list;
  entry_cap : int;
  mutable with_entries : bool;
  exporting : (string, unit) Hashtbl.t;  (** the gadgets that may still export *)
  exports : (string, quarter list) Hashtbl.t;  (** the frames that the callers of a round read *)
  produced : (string, quarter list) Hashtbl.t;  (** the frames that the gadgets of a round leave *)
  copies : (copy_key, string * quarter list) Hashtbl.t;  (** of a round: the copy's name and exit frame *)
  copy_count : (string, int) Hashtbl.t;
  building : (copy_key, unit) Hashtbl.t;
  refused : (copy_key, unit) Hashtbl.t;  (** copies whose exit frame a caller had to materialize *)
  mutable made : gadget list;  (** the copies of a round, newest first *)
}

(* A frame's key for the copy table: its rotations and contexts with family binders and group ids numbered in order *)
let frame_key (frame : quarter list) =
  let ids = Hashtbl.create 4 in
  let id k =
    match Hashtbl.find_opt ids k with
    | Some n -> n
    | None ->
        let n = Hashtbl.length ids in
        Hashtbl.add ids k n;
        n
  in
  let key q =
    match q.ctx with
    | Plain -> (q.rotation, `Plain)
    | Fam f ->
        let n = id (`F f.fid) in
        let binder = Var ("f" ^ string_of_int n) in
        ( { q.rotation with raxis = List.map (Grid_layers.subst_factor f.fv binder) q.rotation.raxis },
          `Fam (n, f.flo, f.fhi) )
    | Sel s -> (q.rotation, `Sel (id (`S s.sid), s.arm, s.sel))
  in
  Marshal.to_string (List.map key frame) []

(* The gadget that a statement calls, and the call; none when the arguments do not match its formals. *)
let callee state = function
  | Call (name, actuals, map) -> (
      match List.find_opt (fun g -> g.gname = name) state.gadgets with
      | Some g when List.length g.gparams = List.length actuals ->
          Some (g, { Frame_pullback.formals = g.gparams; actuals; map })
      | _ -> None)
  | _ -> None

let import state statement =
  Option.bind (callee state statement) (fun (g, call) ->
      Option.map (Frame_pullback.to_caller call g.gname) (Hashtbl.find_opt state.exports g.gname))

let rec entry state statement (frame : quarter list) =
  if (not state.with_entries) || Frame_idioms.record_selected frame then None
  else
    Option.bind (callee state statement) (fun ((g : gadget), call) ->
        Option.bind (Frame_pullback.to_callee call g.gname frame) (fun incoming ->
            let key = (g.gname, frame_key incoming) in
            let copy =
              if Hashtbl.mem state.refused key then None
              else
                match Hashtbl.find_opt state.copies key with
                | Some copy -> Some copy
                | None -> build state g key incoming
            in
            Option.map
              (fun (name, exit) ->
                (Call (name, call.actuals, call.map), Frame_pullback.to_caller call name exit))
              copy))

(* The copy of [g] conjugated by [incoming], and its exit frame. *)
and build state (g : gadget) key incoming =
  let number = 1 + Option.value ~default:0 (Hashtbl.find_opt state.copy_count g.gname) in
  if number > state.entry_cap || Hashtbl.mem state.building key then None
  else begin
    Hashtbl.replace state.building key ();
    let exit = ref [] in
    let body =
      try
        Some
          (state.pass ~name:g.gname ~copy:true
             ~crossing:(Some (crossing state))
             ~export:(Some exit) ~initial:incoming g.gbody)
      with Import_failed _ | Refused _ -> None
    in
    Hashtbl.remove state.building key;
    Option.map
      (fun gbody ->
        let gname = Printf.sprintf "%s__frame%d" g.gname number in
        Hashtbl.replace state.copy_count g.gname number;
        Hashtbl.replace state.copies key (gname, !exit);
        state.made <- { g with gname; gbody } :: state.made;
        (gname, !exit))
      body
  end

and crossing state = { import = import state; entry = entry state }

(* One pass over the bodies, and the copies it made. *)
let round state ~contracts bodies =
  Hashtbl.reset state.produced;
  Hashtbl.reset state.copies;
  Hashtbl.reset state.copy_count;
  state.made <- [];
  let crossing = if contracts then Some (crossing state) else None in
  let out =
    List.map
      (fun (name, body) ->
        let export = if contracts && Hashtbl.mem state.exporting name then Some (ref []) else None in
        let out = state.pass ~name ~copy:false ~crossing ~export ~initial:[] body in
        Option.iter (fun left -> Hashtbl.replace state.produced name !left) export;
        out)
      bodies
  in
  (out, List.rev state.made)

(* A caller would materialize the frame that [marker] left: its gadget stops exporting, or the copy is not made
   again. *)
let drop state marker =
  note ("across: a caller materializes " ^ marker);
  if Hashtbl.mem state.exporting marker then begin
    Hashtbl.remove state.exporting marker;
    Hashtbl.remove state.exports marker
  end
  else
    let is_copy (name, _) = "entry:" ^ name = marker || name = marker in
    let key =
      Hashtbl.fold (fun key copy found -> if is_copy copy then Some key else found) state.copies None
    in
    match key with Some key -> Hashtbl.replace state.refused key () | None -> state.with_entries <- false

(* The exporting gadgets that left another frame than their callers read. *)
let changed state =
  let frame table name = Option.value ~default:[] (Hashtbl.find_opt table name) in
  let view = List.map (fun q -> (q.rotation, q.ctx)) in
  Hashtbl.fold
    (fun name () acc ->
      if view (frame state.produced name) = view (frame state.exports name) then acc else name :: acc)
    state.exporting []

let stop_exporting state name =
  Hashtbl.remove state.exporting name;
  Hashtbl.remove state.exports name

let adopt state name =
  match Hashtbl.find_opt state.produced name with
  | Some (_ :: _ as frame) -> Hashtbl.replace state.exports name frame
  | _ -> Hashtbl.remove state.exports name

let most_rounds = 64
let most_tries = 8

(* Rounds until every import is the frame that its exporter leaves. Past [most_rounds] no copy is made and no gadget
   exports; a frame still changing after [most_tries] rounds is no longer exported. *)
let rec settle state ~rounds ~tries bodies =
  if rounds > most_rounds then begin
    state.with_entries <- false;
    Hashtbl.reset state.exporting;
    Hashtbl.reset state.exports
  end;
  let again = settle state ~rounds:(rounds + 1) bodies in
  match round state ~contracts:true bodies with
  | exception Import_failed marker ->
      drop state marker;
      again ~tries
  | result -> (
      match changed state with
      | [] -> result
      | names when tries >= most_tries ->
          List.iter (stop_exporting state) names;
          again ~tries:0
      | names ->
          List.iter (adopt state) names;
          again ~tries:(tries + 1))

(** The pass over every body, with the frames that `frame-contracts` and `frame-entries` carry across calls.
*)
let across ~contracts ~entries ?(entry_cap = 4) ~(gadgets : gadget list) ~(pass : pass)
    (bodies : (string * ast) list) : result =
  let state =
    {
      pass;
      gadgets;
      entry_cap;
      with_entries = contracts && entries;
      exporting = Hashtbl.create 8;
      exports = Hashtbl.create 8;
      produced = Hashtbl.create 8;
      copies = Hashtbl.create 8;
      copy_count = Hashtbl.create 8;
      building = Hashtbl.create 8;
      refused = Hashtbl.create 8;
      made = [];
    }
  in
  let bodies, copies =
    if not contracts then round state ~contracts bodies
    else begin
      List.iter (fun (g : gadget) -> Hashtbl.replace state.exporting g.gname ()) gadgets;
      settle state ~rounds:1 ~tries:0 bodies
    end
  in
  {
    bodies;
    copies;
    exports =
      Hashtbl.fold
        (fun name frame acc -> if frame = [] then acc else (name, List.length frame) :: acc)
        state.exports [];
    copy_of = Hashtbl.fold (fun (name, _) (copy, _) acc -> (copy, name) :: acc) state.copies [];
  }
