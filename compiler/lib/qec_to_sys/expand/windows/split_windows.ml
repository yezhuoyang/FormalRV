(* The split of a window: every ancilla qubit measured in Z, the readout decoded, and the frames that it leaves. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Window_slots
open Window_parities

(* The readout cells from [k] on *)
let readout (b : Qec_ast.band) (k : idx) (length : idx) : band = BQ (Rec, fold (Add (b.lo, k)), length)

(* Every ancilla qubit of the band, in order: one loop (a window of 1,456 ports reads 275k qubits) *)
let reads (e : env) (w : window) (b : Qec_ast.band) : prog list =
  let read k = Op (Meas (Sys_ast.BZ, QG (w.w_group, fold (Add (w.w_off, k))), readout b k (Lit 1))) in
  if w.w_anc <= 2 then List.init w.w_anc (fun k -> read (Lit k))
  else
    let v = fresh e "rv_read" in
    [ For (v, Lit 0, Lit w.w_anc, read (Var v)) ]

(* Graph recovery restores the parent code and the complete target-centralizer state.  It replaces, rather than follows, the
   declared logical `by` corrections.  Each edge's physical Pauli is conditioned on its own decoded Z readout; no guessed
   decoder value.  The adjacent source decode/decode/split bundle observes no outcome between its statements: one joint
   decoder consumes the history and edge readouts, then the logical parity and its decode ([outcomes]) become visible before
   physical recovery. *)
let graph_split (e : env) (w : window) (graph : Graph_protocol.descriptor) ~(outcomes : prog)
    (b : Qec_ast.band) : prog =
  let x = w.w_slots.(0) in
  let rounds, syndrome = Option.get w.w_syn in
  let joint = [ BQ (Syn, syndrome.lo, width_of syndrome); BQ (Rec, b.lo, Lit w.w_anc) ] in
  let recovery edge (row : Code.oper) =
    let site (q, letter) = (block_qubit e x.ws_factor q, paxis_of letter) in
    if row.sites = [] then Skip
    else Op (Frame ([ readout b (Lit (x.ws_aoff + edge)) (Lit 1) ], List.map site row.sites))
  in
  seq_all
    (reads e w b
    @ [ Op (Decode (rounds, joint, None)); outcomes ]
    @ Array.to_list (Array.mapi recovery graph.gd_recovery))

(* A `by` row as frames: the parity of its readout bits, into a record of its own, and the frames of its logical rows on
   that record *)
let frame_row (e : env) (b : Qec_ast.band) (factors : Qec_ast.lfactor list) (bits : int list) : prog =
  match odd_bits bits with
  | [] -> Skip
  | _ when factors = [] -> Skip
  | bits ->
      let r = fresh e "sby" in
      let record = BI (r, Lit 0, Lit 1) in
      seq_all
        [
          IDef (r, Lit 1, Rec);
          parity_of_bits e ~at:(readout b) bits record;
          window_frame_calls e record factors;
        ]

let logical (x : window_slot) (letter, i) : Qec_ast.lfactor =
  { x.ws_factor with logical = Lit i; lkind = letter }

(* The `by` rows of a part: the logical rows, and the readout bits of its ancilla *)
let by_rows (x : window_slot) =
  List.filter_map (function Qec_ast.PrBy (ops, bits) -> Some (ops, bits) | _ -> None) x.ws_part.prows

(* One slot's rows *)
let slot_frames (e : env) (b : Qec_ast.band) (x : window_slot) : prog list =
  let row (ops, bits) = frame_row e b (List.map (logical x) ops) (List.map (( + ) x.ws_aoff) bits) in
  List.map row (by_rows x)

(* A run of slots of one part, its block and part ancilla advancing by one literal step each: each row of the part as one
   loop over the run, the records in one band of the run's length (a window of 1,456 port slots with 127 rows each would
   write 185k frame rows, each resolving its port block). *)
let run_frames (e : env) (b : Qec_ast.band) (x : window_slot) ~(length : int) ~(patch : int) ~(ancilla : int)
    : prog list =
  let row (ops, bits) =
    match odd_bits (List.map (( + ) x.ws_aoff) bits) with
    | [] -> []
    | _ when ops = [] -> []
    | bits ->
        let r = fresh e "sby" in
        let v = fresh e "rv_slot" in
        let trip step = Mul (Lit step, Var v) in
        let record = BI (r, Var v, Lit 1) in
        let factor op = { (logical x op) with Qec_ast.patch = fold (Add (x.ws_factor.patch, trip patch)) } in
        let body () =
          seq_all
            [
              parity_of_bits e ~at:(fun k len -> readout b (fold (Add (k, trip ancilla))) len) bits record;
              window_frame_calls e record (List.map factor ops);
            ]
        in
        let outer = e.loops in
        e.loops <- (v, Lit 0, Lit length) :: outer;
        let body = Fun.protect ~finally:(fun () -> e.loops <- outer) body in
        [ IDef (r, Lit length, Rec); For (v, Lit 0, Lit length, body) ]
  in
  List.concat_map row (by_rows x)

(* The parts' rows, slot by slot *)
let part_frames (e : env) (w : window) (b : Qec_ast.band) : prog list =
  let step (x : window_slot) (x' : window_slot) =
    if x.ws_part.pname <> x'.ws_part.pname || x.ws_factor.lfam <> x'.ws_factor.lfam then None
    else
      Option.map
        (fun patch -> (patch, x'.ws_aoff - x.ws_aoff))
        (Exact_forms.distance x.ws_factor.patch x'.ws_factor.patch)
  in
  let frames = function
    | (x :: _ :: _ :: _ as run), Some (patch, ancilla) ->
        run_frames e b x ~length:(List.length run) ~patch ~ancilla
    | run, _ -> List.concat_map (slot_frames e b) run
  in
  List.concat_map frames (Slot_runs.of_list ~step (Array.to_list w.w_slots))

(* The system's rows, across its slots and bridges *)
let system_frames (e : env) ~(wname : string) (w : window) (b : Qec_ast.band) : prog list =
  let slot i =
    if i < 0 || i >= Array.length w.w_slots then
      refuse "%s: window `%s`: a frame row names slot %d" e.unit_name wname i
    else w.w_slots.(i)
  in
  let bit = function
    | Qec_ast.SbAnc (i, k) -> (slot i).ws_aoff + k
    | Qec_ast.SbBridge bridge -> w.w_parts + bridge
  in
  let row = function
    | Qec_ast.SrBy (ops, bits) ->
        let factor (i, letter, label) = logical (slot i) (letter, label) in
        Some (frame_row e b (List.map factor ops) (List.map bit bits))
    | _ -> None
  in
  List.filter_map row w.w_sys.srows

let split_window ?graph_outcome (e : env) (wname : string) (b : Qec_ast.band) : prog =
  let w = find_window e wname in
  if w.w_syn = None then refuse "%s: window `%s` is split before its extraction" e.unit_name wname;
  if not w.w_decoded then
    refuse "%s: window `%s`: its syndrome band is not decoded before its split" e.unit_name wname;
  Hashtbl.remove windows (e.unit_name, wname);
  require_width "surgery readout band" b (Lit w.w_anc);
  match (w.w_graph, graph_outcome) with
  | Some graph, Some outcomes -> graph_split e w graph ~outcomes b
  | Some _, None -> refuse "%s: graph window `%s` has no adjacent joint-decode bundle" e.unit_name wname
  | None, _ ->
      let timed what frames = Sysc_ir.timed_hook (Printf.sprintf "window split %s %s" what wname) frames in
      let reads = reads e w b in
      let parts = timed "slots" (fun () -> part_frames e w b) in
      let system = timed "system" (fun () -> system_frames e ~wname w b) in
      seq_all (reads @ [ Op (Decode (Lit 1, [ BQ (Rec, b.lo, Lit w.w_anc) ], None)) ] @ parts @ system)
