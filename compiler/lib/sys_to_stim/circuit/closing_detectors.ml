(* The detectors after the final readout. *)

module R = Record_tracker
module C = Check_outcomes

(* The parity of a role's last outcome with the final records of the data its ladder touched, else of every
   qubit it touched (a patch held in the ancilla register), when it is constant. *)
let boundary (outcomes : C.t) (role : int) (last : int list) : int list option =
  let ladder = Check_neighbours.ladder outcomes.checks role in
  let data = List.filter (fun (register, _) -> register = "data") ladder in
  List.find_map
    (fun names ->
      let readouts = List.filter_map (Hashtbl.find_opt outcomes.readout) names in
      if names = [] || List.compare_lengths readouts names <> 0 then None
      else
        let records = Parity_sets.odd (last @ readouts) in
        if R.constant outcomes.tracker records then Some records else None)
    [ data; ladder ]

(* The roles whose last outcome has no boundary parity, and that parity by the record of each that has one.
   Latest first: a stabilizer measured under two roles (a block's checks in one merge's round unit, then in
   another's) closes on its latest measurement, and the earlier role's boundary parity, which would span the
   later rounds, is then dependent and left out. *)
let close_on_data (outcomes : C.t) : int list list * (int, int list) Hashtbl.t =
  let closing = Hashtbl.create 256 in
  let roles =
    Hashtbl.fold (fun role last acc -> (Parity_sets.latest last, role, last) :: acc) outcomes.last []
    |> List.sort (fun (a, i, _) (b, j, _) -> compare (b, j) (a, i))
  in
  let open_ =
    List.filter_map
      (fun (_, role, last) ->
        match boundary outcomes role last with
        | None -> Some last
        | Some records ->
            Detector_set.declare outcomes.detectors records;
            (match last with [ record ] -> Hashtbl.replace closing record records | _ -> ());
            None)
      roles
  in
  (open_, closing)

(* A last outcome that reads hidden logicals (a product's) is compared with observables of the same logicals,
   each check in them that closed on its own data replaced by that data: a fault on such a check then meets
   its own two detectors, not a third. *)
let close_on_observables (outcomes : C.t) ~closing ~equal_to (last : int list) : unit =
  match (R.expression outcomes.tracker last).vs with
  | [] -> ()
  | expression ->
      let close observables =
        let records = Parity_sets.add last observables in
        let records =
          List.fold_left
            (fun rs r ->
              match Hashtbl.find_opt closing r with
              | Some boundary when List.mem r rs -> Parity_sets.add rs boundary
              | _ -> rs)
            records records
        in
        if R.constant outcomes.tracker records then Detector_set.declare outcomes.detectors records
      in
      Option.iter close (equal_to expression)

(* Any deterministic record that no declared detector covers gets the detector the tracker found for it: the
   records its expression cancels with, a constant parity by construction (less local than a role's, so only
   where the roles leave a gap). *)
let close_gaps (outcomes : C.t) : unit =
  let tracker = outcomes.tracker in
  Hashtbl.fold (fun m () acc -> m :: acc) tracker.in_span_records []
  |> List.sort compare
  |> List.iter (fun m ->
         match Hashtbl.find_opt tracker.span_detectors m with
         | Some records when R.constant tracker records -> Detector_set.declare outcomes.detectors records
         | _ -> ())

let declare (outcomes : C.t) (hidden : Logical_observables.hidden)
    (observables : Logical_observables.reading list) : unit =
  let open_, closing = close_on_data outcomes in
  let basis = Logical_observables.combinations observables in
  let equal_to = Logical_observables.equal_to basis hidden in
  List.iter (close_on_observables outcomes ~closing ~equal_to) open_;
  close_gaps outcomes
