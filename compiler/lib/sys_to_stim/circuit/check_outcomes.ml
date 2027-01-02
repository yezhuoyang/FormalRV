(* The outcomes of the repeated checks, and the detector that each new one gives.

   An outcome is compared with the previous one of its role or, when that gives no detector, with whichever
   reaches back least far of: nothing (its preparations), another role's last outcome that it equals without
   noise, and a combination of the outcomes and readouts around it. *)

module R = Record_tracker
module N = Check_neighbours

type t = {
  tracker : R.t;
  detectors : Detector_set.t;
  checks : N.t;
  last : (int, int list) Hashtbl.t;  (** role -> the records of its last outcome *)
  by_expression : (int list, int list) Hashtbl.t;  (** what an outcome reads without noise -> the last such *)
  readout : (N.name, int) Hashtbl.t;  (** qubit -> its latest record *)
  name_of : (int, N.name) Hashtbl.t;  (** record -> the qubit measured *)
  measured_by : (N.name, (string * int) list) Hashtbl.t;
      (** qubit -> per gadget, the latest record of that gadget's checks on it *)
}

let create (tracker : R.t) (detectors : Detector_set.t) : t =
  {
    tracker;
    detectors;
    checks = N.create ();
    last = Hashtbl.create 256;
    by_expression = Hashtbl.create 4096;
    readout = Hashtbl.create 256;
    name_of = Hashtbl.create 4096;
    measured_by = Hashtbl.create 1024;
  }

(* is the record a check qubit's, which no ladder touches? *)
let of_check_qubit (t : t) (record : int) : bool =
  match Hashtbl.find_opt t.name_of record with Some name -> not (N.in_ladder t.checks name) | None -> true

(* [records] with a part of [pool] (record sets) whose parity is constant without noise, by elimination over
   GF(2) (pivot: the largest variable); None when there is none. The pool is local by construction.

   The elimination runs on flows (Record_tracker.flow) and must cancel the preparations they rest on, so a
   combination cannot skip a pool outcome that is constant only because its preparation is known (the last
   merged round's check before a split's readout); a check qubit's own preparation is its record's own
   reference, a data or strip qubit's is not. With [from], only pool records from that record on are used and
   only preparations before it must cancel: a merge's fresh strip, prepared after the boundary checks its new
   checks are compared with, is their reference. *)
let constant_with (t : t) ~(from : int) (records : int list) (pool : int list list) : int list option =
  let own = Hashtbl.create 64 in
  List.iter
    (List.iter (fun m ->
         match R.own_prep t.tracker m with
         | Some preparation when of_check_qubit t m -> Hashtbl.replace own preparation ()
         | _ -> ()))
    (records :: pool);
  let must_cancel v =
    match R.prep_time t.tracker v with None -> true | Some k -> (not (Hashtbl.mem own v)) && k < from
  in
  let flow rs = List.filter must_cancel (R.flow t.tracker rs).vs in
  let rows = Hashtbl.create 16 in
  let rec reduce vs rs =
    match List.rev vs with
    | pivot :: _ when Hashtbl.mem rows pivot ->
        let row_vs, row_rs = Hashtbl.find rows pivot in
        reduce (Parity_sets.add vs row_vs) (Parity_sets.add rs row_rs)
    | _ -> (vs, rs)
  in
  let target = flow records in
  (* latest first: of records that rest on the same, the elimination keeps the first as its row *)
  List.filter (fun rs -> Parity_sets.earliest rs >= from) pool
  |> List.stable_sort (fun a b -> compare (Parity_sets.latest b) (Parity_sets.latest a))
  |> List.iter (fun rs ->
         match reduce (flow rs) rs with
         | [], _ -> ()
         | vs, rs -> Hashtbl.replace rows (Parity_sets.latest vs) (vs, rs));
  match reduce target records with [], rs when rs <> [] && R.constant t.tracker rs -> Some rs | _ -> None

(* the same from the latest start that gives one: starts at the pool records' first records *)
let recent_constant (t : t) (records : int list) (pool : int list list) : int list option =
  List.sort_uniq (fun a b -> compare b a) (List.map Parity_sets.earliest pool)
  |> List.find_map (fun from -> constant_with t ~from records pool)

(* The gadget of a site.  A role is stale when another gadget's checks measured its qubits since its previous
   outcome (a block's maintenance rounds around a merge's round units): that outcome is then one option among
   the others below. *)
let gadget_of (site : string) : string =
  match String.index_opt site ':' with Some k -> String.sub site 0 k | None -> site

let stale (t : t) (role : int) (gadget : string) ~(since : int) : bool =
  let measured_by_another name =
    List.exists (fun (g, m) -> g <> gadget && m > since) (N.found t.measured_by name)
  in
  List.exists measured_by_another (N.ladder t.checks role)

let note (t : t) (role : int) (gadget : string) (record : int) : unit =
  List.iter
    (fun name ->
      Hashtbl.replace t.measured_by name
        ((gadget, record) :: List.remove_assoc gadget (N.found t.measured_by name)))
    (N.ladder t.checks role)

(* The last outcome of each role that shares qubits with this one, the records of that role's qubits since, and
   the later outcomes of the roles that share its qubits: the other block's boundary check, measured again
   after the split before the strip was read.  A merge's first round, whose new checks read the blocks'
   boundary checks measured before it, and the round after a split, whose boundary checks read the last merged
   round and the strip's readout, are compared with these. *)
let around (t : t) (role : int) : int list list =
  let of_neighbour j =
    match Hashtbl.find_opt t.last j with
    | None -> []
    | Some last ->
        let since = Parity_sets.latest last in
        let readouts =
          List.filter_map
            (fun name ->
              match Hashtbl.find_opt t.readout name with Some m when m > since -> Some [ m ] | _ -> None)
            (N.ladder t.checks j)
        and outcomes =
          List.filter_map
            (fun k ->
              match Hashtbl.find_opt t.last k with
              | Some rs when k <> role && Parity_sets.latest rs > since -> Some rs
              | _ -> None)
            (N.neighbours t.checks j)
        in
        (last :: readouts) @ outcomes
  in
  List.sort_uniq compare (List.concat_map of_neighbour (N.neighbours t.checks role))

(* A check qubit's outcome is compared with checks prepared before it: one of the same round shares its
   references (a merge's fresh strip) and sees no fault on them. *)
let prepared_before (t : t) (records : int list) : int list -> bool =
  let prepared m = Option.bind (R.own_prep t.tracker m) (R.prep_time t.tracker) in
  match records with
  | [ m ] when of_check_qubit t m -> (
      match prepared m with
      | Some now -> List.for_all (fun r -> match prepared r with Some k -> k < now | None -> true)
      | None -> Fun.const true)
  | _ -> Fun.const true

(* The comparison for an outcome whose own previous one gives no detector, or is stale: the option that reaches
   back least far (Record_tracker.reach), in this order on a tie: its previous outcome; the outcome alone,
   against its preparations; another role's last outcome that it equals without noise (the same operator
   measured again from another instruction, as an unrolled loop's trips are); the outcomes around it. *)
let closest (t : t) (role : int) ~(expression : int list) ~(previous : int list option) (records : int list) :
    int list option =
  let alone = if R.constant t.tracker records then Some records else None in
  let equal =
    match Hashtbl.find_opt t.by_expression expression with
    | Some last when expression <> [] -> Some (Parity_sets.add records last)
    | _ -> None
  in
  let combined = recent_constant t records (List.filter (prepared_before t records) (around t role)) in
  match List.filter_map Fun.id [ previous; alone; equal; combined ] with
  | [] -> None
  | first :: rest ->
      let reach = R.reach t.tracker in
      Some (List.fold_left (fun best rs -> if reach rs > reach best then rs else best) first rest)

(* A new outcome of a role, read at [site]. *)
let outcome (t : t) ~(site : string) (role : int) (records : int list) : unit =
  let expression = (R.expression t.tracker records).vs and gadget = gadget_of site in
  let last = Hashtbl.find_opt t.last role in
  let previous =
    match Option.map (Parity_sets.add records) last with
    | Some rs when rs <> [] && R.constant t.tracker rs -> Some rs
    | _ -> None
  in
  let is_stale =
    match last with Some rs -> stale t role gadget ~since:(Parity_sets.latest rs) | None -> false
  in
  Option.iter (Detector_set.declare t.detectors)
    (if previous <> None && not is_stale then previous else closest t role ~expression ~previous records);
  if expression <> [] then Hashtbl.replace t.by_expression expression records;
  note t role gadget (Parity_sets.latest records);
  Hashtbl.replace t.last role records
