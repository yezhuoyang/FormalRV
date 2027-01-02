(* The extraction rounds of an open window. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks
open Window_slots

(* The check-band width is the serialized protocol selector: baseline rows retain legacy split frames; the exact larger width
   selects the admitted graph cycles and physical recovery.  Admission and lowering use one descriptor, never
   code-name/provider state. *)
let select_protocol (e : env) (wname : string) (w : window) (checks : Qec_ast.band) : unit =
  let check_rows =
    match fold (width_of checks) with
    | Lit n -> n
    | n -> refuse "%s: window `%s`: symbolic check-band width %s" e.unit_name wname (pp n)
  in
  let of_slots f = Array.to_list (Array.map f w.w_slots) in
  let parts = of_slots (fun x -> x.ws_part) and codes = of_slots (fun x -> factor_code e x.ws_factor) in
  match Graph_protocol.select ~codes ~parts ~system:w.w_sys ~check_rows () with
  | exception Surgery_parts.Invalid m -> refuse "%s: window `%s`: %s" e.unit_name wname m
  | None -> ()
  | Some graph ->
      let x = w.w_slots.(0) in
      let news = Array.append graph.gd_new graph.gd_cycles in
      let unit = x.ws_unit ^ "_graph" in
      register_window_unit e wname x.ws_part ~n:x.ws_n ~base:graph.gd_base ~news ~unit ~nb:0
        ~port:(is_port x.ws_factor);
      w.w_slots <- [| { x with ws_base = graph.gd_base; ws_news = news; ws_roff = 0; ws_unit = unit } |];
      w.w_rows <- Array.length graph.gd_base + Array.length news;
      w.w_graph <- Some graph

(* The slots' arguments in round [round]: the block, the part ancilla, the outcomes, the end of the band, the bridges and
   the selectors' records *)
let arguments (e : env) (w : window) ~(rounds : int) ~(round : string) (syndrome : Qec_ast.band)
    (x : window_slot) : idx list =
  let band = fold (Add (Var (base_var w.w_group), w.w_off)) in
  let in_band i = fold (Add (band, Lit i)) in
  let row =
    if slot_major_windows (Array.length w.w_slots) (Lit rounds) then
      Add (Lit (x.ws_roff * rounds), Mul (Var round, Lit (window_slot_rows x)))
    else Add (Mul (Var round, Lit w.w_rows), Lit x.ws_roff)
  in
  let bridges = Array.to_list (Array.map (fun b -> in_band (w.w_parts + b)) x.ws_bsites) in
  let by_one_base = (Hashtbl.find window_units x.ws_unit).wu_bqbase <> None in
  [
    block_base e x.ws_factor;
    in_band x.ws_aoff;
    fold (Add (qframe e Syn, Add (syndrome.lo, row)));
    in_band w.w_anc;
  ]
  @ (if by_one_base then [ List.hd bridges ] else bridges)
  @ Array.to_list x.ws_masks

(* Do the calls of a run touch disjoint qubits and outcomes?  Every argument that names some must advance by at least what
   one call covers there (a block, the part ancilla, the rows, every bridge site of the unit), and `wtop` not at all.  A
   record that a unit's gates are under is read, not written: no step is asked of it. *)
let disjoint_calls (x : window_slot) (steps : int list) : bool =
  let u = Hashtbl.find window_units x.ws_unit in
  let bridges =
    match u.wu_bqbase with
    | Some offsets -> [ Window_rounds.bridge_span offsets ]
    | None -> List.init u.wu_bridges (fun _ -> u.wu_bridges)
  in
  let covered =
    [ u.wu_n; u.wu_pancilla; u.wu_rows; 0 ] @ bridges @ List.map (fun _ -> 0) (Array.to_list x.ws_masks)
  in
  List.nth steps 3 = 0 && List.for_all2 (fun d c -> c = 0 || abs d >= c) steps covered

(* A run of slots of one round unit whose arguments advance by one literal step (a family `ALL v . LogicalAncilla[f(v)]`, f
   affine) is one loop over the run: a window of 1,456 ports is one call line a round, not 1,456.  Its trips may run
   together (`family_binders`) when they are disjoint. *)
let calls_of_run (e : env) (run, steps) : prog list =
  let x, first = List.hd run and length = List.length run in
  match steps with
  | None -> [ Call (x.ws_unit, first) ]
  | Some steps ->
      let call trip = Call (x.ws_unit, List.map2 (fun a d -> fold (Add (a, trip d))) first steps) in
      if length < 3 then List.init length (fun k -> call (fun d -> Lit (k * d)))
      else begin
        let v = fresh e "rv_slot" in
        if disjoint_calls x steps then Hashtbl.replace family_binders v ();
        [ For (v, Lit 0, Lit length, call (fun d -> Mul (Lit d, Var v))) ]
      end

let step_of_calls (x, from) (x', next) : int list option =
  if x.ws_unit <> x'.ws_unit then None
  else
    let steps = List.map2 Exact_forms.distance from next in
    if List.mem None steps then None else Some (List.map Option.get steps)

(* How many slots call each round unit, for the listing's demand *)
let count_calls (e : env) (wname : string) (w : window) : unit =
  let counts = Hashtbl.create 4 in
  let count x =
    Hashtbl.replace counts x.ws_unit (1 + Option.value ~default:0 (Hashtbl.find_opt counts x.ws_unit))
  in
  Array.iter count w.w_slots;
  Hashtbl.replace window_calls (e.unit_name, wname) (Hashtbl.fold (fun k v acc -> (k, v) :: acc) counts [])

(* Each round calls every slot's round unit. *)
let extract_window (e : env) (wname : string) (rounds : idx) (checks : Qec_ast.band) (syndrome : Qec_ast.band)
    : prog =
  let w = find_window e wname in
  if w.w_syn <> None then refuse "%s: surgery window `%s` extracted twice" e.unit_name wname;
  (* the outcomes read the last round *)
  let count =
    match fold rounds with
    | Lit r when r >= 1 -> r
    | r ->
        refuse "%s: window `%s` is extracted over %s rounds; a literal count of at least 1 is required"
          e.unit_name wname (pp r)
  in
  select_protocol e wname w checks;
  require_width "surgery check band" checks (Lit w.w_rows);
  require_width "surgery syndrome band" syndrome (fold (Mul (rounds, Lit w.w_rows)));
  w.w_syn <- Some (rounds, syndrome);
  let define x =
    if List.mem_assoc x.ws_unit e.qec_gadgets then refuse "gadget `%s` shadows a surgery round unit" x.ws_unit;
    if not (Hashtbl.mem dispatch_units x.ws_unit) then Window_rounds.define e ~wname x
  in
  Array.iter define w.w_slots;
  count_calls e wname w;
  let round = fresh e "rv_r" in
  let call x = (x, arguments e w ~rounds:count ~round syndrome x) in
  let runs = Slot_runs.of_list ~step:step_of_calls (List.map call (Array.to_list w.w_slots)) in
  For (round, Lit 0, rounds, seq_all (List.concat_map (calls_of_run e) runs))
