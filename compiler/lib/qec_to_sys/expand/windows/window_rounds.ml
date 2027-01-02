(* The round unit of a slot: one round of its rows, as a gadget that every slot of its shape calls.  A round written inline
   makes C6's trip check compare every two operations of consecutive rounds on a common qubit (LP24 window0: over 2,000
   s); a call is compared by its footprint. *)

open Gexpr
open Sysc_ir
open Expand_env
open Window_slots

(* The check qubits of a round *)
let group = "sw"

(* How far the bridges of a unit that names them by one formal reach from it *)
let bridge_span (offsets : int array) : int = offsets.(Array.length offsets - 1) + 1

(* Qubit [i] of a slot's rows, as the unit's formals name it *)
let qubit (u : window_unit) (i : int) : qubit =
  let from formal i = fold (Add (Var formal, Lit i)) in
  let bridge = i - u.wu_n - u.wu_pancilla in
  if i < u.wu_n then if u.wu_port then QP (from "dbase" i) else QD (from "dbase" i)
  else if bridge < 0 then QP (from "pbase" (i - u.wu_n))
  else
    match u.wu_bqbase with
    | Some offsets -> QP (from "bqbase" offsets.(bridge))
    | None -> QP (Var (bq_formal bridge))

(* Products under selectors: a new check that holds bridge j is the information vertex of a factor of the product that the
   bridge joins, and its gates run under that product's record `gq<j>`.  The rows under a record, with it *)
let guards (x : window_slot) (u : window_unit) : (int * band) list =
  let record j =
    let g = Var (gq_formal j) in
    match x.ws_source with Some register -> BS (register, g) | None -> BQ (Rec, g, Lit 1)
  in
  let guard i (h : Code.oper) =
    let bridge (q, _) = if q >= u.wu_n + u.wu_pancilla then Some (q - u.wu_n - u.wu_pancilla) else None in
    Option.map (fun j -> (Array.length x.ws_base + i, record j)) (List.find_map bridge h.sites)
  in
  if x.ws_masks = [||] then [] else List.filter_map Fun.id (List.mapi guard (Array.to_list x.ws_news))

(* `layered-windows`: the preparations, the ladders by step, the measurements *)
let layered (e : env) ~(wname : string) (checks : Code.oper array) (circuits : Check_circuit.t array)
    (guards : (int * band) list) : prog list =
  (* A row under a record: its check qubit is the control of every gate of its ladder (a row with an X or a Y on a site, as
     a new check with its ancilla is), prepared by one H.  That H alone is under the record: without it the check qubit
     stays |0>, every gate it controls is the identity, and its readout is a bit of no row.  The ladders stay in the
     round's one run. *)
  let prep j =
    let controls a = function Op (G2 (("CNOT" | "CY" | "CZ"), c, _)) -> c = a | _ -> false in
    match (List.assoc_opt j guards, circuits.(j).prep) with
    | None, prep -> prep
    | Some record, (Op (G1 ("H", a)) as h) :: rest
      when List.for_all (controls a) (Check_circuit.gates circuits.(j)) ->
        Guard ([ record ], h) :: rest
    | Some _, _ ->
        refuse "%s: window `%s`: row %d under a record is not a check qubit in |+> that controls its ladder"
          e.unit_name wname j
  in
  let declared = List.init (Array.length checks) Fun.id in
  let orders = Layered_round.orders checks ~given:declared declared in
  let order, gates = Layered_round.place orders (fun j -> circuits.(j).ladder) in
  List.concat_map prep order @ gates @ List.concat_map (fun j -> circuits.(j).Check_circuit.read) order

(* The facts every call must establish inside the band (proved after P5); the frame's facts and a port block's order against
   the band are added there (Sysc.compile). *)
let band_facts (u : window_unit) : (string * string * idx) list =
  let above_ancilla bridge length = [ ("wtop", bridge, Lit length); (bridge, "pbase", Lit u.wu_pancilla) ] in
  ("wtop", "pbase", Lit u.wu_pancilla)
  ::
  (match u.wu_bqbase with
  | Some offsets -> above_ancilla "bqbase" (bridge_span offsets)
  | None -> List.concat_map (fun j -> above_ancilla (bq_formal j) 1) (List.init u.wu_bridges Fun.id))

(* The unit that slot [x] calls, with the rows C2 checks it against *)
let define (e : env) ~(wname : string) (x : window_slot) : unit =
  let u = Hashtbl.find window_units x.ws_unit and masked = x.ws_masks <> [||] in
  let checks = Array.of_list (slot_rows_list x) in
  let circuit j =
    let outcome = BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1) in
    Check_circuit.of_check ~anc:(QG (group, Lit j)) ~dq:(qubit u) ~out:outcome
  in
  let circuits = Array.mapi circuit checks in
  let row j (h : Code.oper) =
    ( Check_circuit.whole circuits.(j),
      QG (group, Lit j),
      List.map (fun (i, p) -> (qubit u i, p)) h.sites,
      h.negative )
  in
  let rows = List.mapi row (Array.to_list checks) and guards = guards x u in
  if masked && not !layered_windows then
    refuse "%s: window `%s`: products under selectors need `layered-windows`" e.unit_name wname;
  if guards <> [] then Hashtbl.replace window_unit_guards x.ws_unit guards;
  window_certs :=
    { wc_unit = x.ws_unit; wc_name = wname; wc_rows = rows; wc_layered = !layered_windows } :: !window_certs;
  let bridges = if u.wu_bqbase <> None then [ "bqbase" ] else List.init u.wu_bridges bq_formal in
  let records = if masked then List.init u.wu_bridges gq_formal else [] in
  if masked && x.ws_source = None then
    Hashtbl.replace extractor_unit_records x.ws_unit (List.map (fun g -> (g, 1)) records);
  u.wu_facts <- band_facts u;
  let body =
    if !layered_windows then layered e ~wname checks circuits guards
    else List.map (fun (circuit, _, _, _) -> circuit) rows
  in
  Hashtbl.replace dispatch_units x.ws_unit
    {
      uname = x.ws_unit;
      uformals = [ "dbase"; "pbase"; "cbase"; "wtop" ] @ bridges @ records;
      ubody = seq_all (Def (group, Lit u.wu_rows, GPhys) :: body);
      uprogram = false;
    }
