(* The declared detectors.  They are kept independent: a parity in the span of the declared ones is not declared
   again, so their number is their rank, and equals the detector space exactly when they span it. *)

type t = {
  tracker : Record_tracker.t;
  circuit : Stim_text.t;
  mutable declared : int;
  rows : (int, int list) Hashtbl.t;  (** latest record -> a declared parity, reduced *)
}

let create (tracker : Record_tracker.t) (circuit : Stim_text.t) : t =
  { tracker; circuit; declared = 0; rows = Hashtbl.create 4096 }

(* does a declared detector end on this record? *)
let covers (t : t) (record : int) : bool = Hashtbl.mem t.rows record

(* the records as Stim names them, counted back from the latest *)
let references (tracker : Record_tracker.t) (records : int list) : string =
  String.concat " " (List.map (fun m -> Printf.sprintf "rec[-%d]" (tracker.records - m)) records)

let declare (t : t) (records : int list) : unit =
  let rec independent rs =
    match List.rev rs with
    | [] -> false
    | latest :: _ -> (
        match Hashtbl.find_opt t.rows latest with
        | Some row -> independent (Parity_sets.add rs row)
        | None ->
            Hashtbl.replace t.rows latest rs;
            true)
  in
  if independent records then begin
    t.declared <- t.declared + 1;
    Stim_text.line t.circuit ("DETECTOR " ^ references t.tracker records)
  end
