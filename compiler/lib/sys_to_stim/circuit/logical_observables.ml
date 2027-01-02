(* The observables of an experiment, and the hidden logical bits that each must read. *)

module R = Record_tracker

(* the cells whose parity is the observable, and the hidden logicals (by [Sys_expand.Inject] index) it must
   read exactly; None: any nonempty set of them (a product measurement's outcome) *)
type observable = { cells : int list; reads : int list option }

(* an observable as read: its records, corrected by the frame, the logicals in them and its noiseless value *)
type reading = { records : int list; logicals : int list; value : bool }

(* hidden logicals as their variable in the tracker -> index *)
type hidden = (int * int) list

let refuse fmt = Printf.ksprintf (fun m -> raise (R.Not_deterministic m)) fmt

let read_exactly (hidden : hidden) (records : int list) (expression : int list) (logicals : int list) : unit =
  let variable k =
    match List.find_opt (fun (_, k') -> k' = k) hidden with
    | Some (v, _) -> v
    | None -> Sys_expand.unsupported "observable reads logical %d, which was not injected" k
  in
  if expression <> List.sort compare (List.map variable logicals) then
    refuse "an observable of %d records depends on %d outcomes, not exactly the logicals %s"
      (List.length records) (List.length expression)
      (String.concat "," (List.map string_of_int logicals))

(* the logicals of an expression that reads nothing else; the refusal names records whose outcome is random *)
let read_any (tracker : R.t) (hidden : hidden) ~(place : int -> string option) (records : int list)
    (expression : int list) : int list =
  let other v = not (List.mem_assoc v hidden) in
  if expression = [] || List.exists other expression then begin
    let random = List.filter (fun r -> List.exists other (R.expression tracker [ r ]).vs) records in
    let named r = Option.value ~default:(Printf.sprintf "record %d" r) (place r) in
    refuse
      "an observable of %d records depends on outcomes other than hidden logicals; random records among \
       them: %s"
      (List.length records)
      (String.concat "; " (List.map named (List.filteri (fun i _ -> i < 6) random)))
  end;
  List.sort compare (List.map (fun v -> List.assoc v hidden) expression)

let read (cells : Record_cells.t) (hidden : hidden) ~(place : int -> string option) (o : observable) : reading
    =
  let records = Record_cells.corrected cells (Record_cells.read cells o.cells) in
  let { Sysc_stab.vs = expression; c = value } = R.expression cells.tracker records in
  let logicals =
    match o.reads with
    | Some logicals ->
        read_exactly hidden records expression logicals;
        logicals
    | None -> read_any cells.tracker hidden ~place records expression
  in
  { records; logicals; value }

(* Combinations of observables, as a reduced basis over GF(2) on bitmasks of the hidden logicals: pivot bit,
   mask, records. *)
type combinations = (int * int * int list) list

let reduce (basis : combinations) (start : int * int list) : int * int list =
  List.fold_left
    (fun (mask, records) (pivot, row, row_records) ->
      if mask land pivot <> 0 then (mask lxor row, Parity_sets.add records row_records) else (mask, records))
    start basis

let combinations (readings : reading list) : combinations =
  List.fold_left
    (fun basis reading ->
      let mask = List.fold_left (fun m k -> if k < 62 then m lxor (1 lsl k) else m) 0 reading.logicals in
      let mask, records = reduce basis (mask, reading.records) in
      if mask = 0 then basis else (mask land -mask, mask, records) :: basis)
    [] readings

(* The records of observables whose logicals add up to those of [expression]. *)
let equal_to (basis : combinations) (hidden : hidden) (expression : int list) : int list option =
  let mask =
    List.fold_left
      (fun m v -> match List.assoc_opt v hidden with Some k when k < 62 -> m lor (1 lsl k) | _ -> -1)
      0 expression
  in
  if mask <= 0 then None else match reduce basis (mask, []) with 0, records -> Some records | _ -> None
