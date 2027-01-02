(* The record cells of a listing as sets of measurement records, and the Pauli frame updates that change them. *)

module R = Record_tracker

type t = {
  tracker : R.t;
  cells : (int, int list) Hashtbl.t;  (** cell -> the records whose parity it holds *)
  mutable frames : (R.frame * int list) list;
      (** frame updates, newest first, with the records whose parity applies them *)
}

let create (tracker : R.t) : t = { tracker; cells = Hashtbl.create 1024; frames = [] }
let write (t : t) (cell : int) (records : int list) : unit = Hashtbl.replace t.cells cell records

(* the parity of some cells *)
let read (t : t) (cells : int list) : int list =
  Parity_sets.odd
    (List.concat_map
       (fun cell ->
         match Hashtbl.find_opt t.cells cell with
         | Some records -> records
         | None -> Sys_expand.unsupported "record cell %d is read before it is written" cell)
       cells)

let frame_update (t : t) (paulis : (int * Code.pauli) list) ~(cells : int list) : unit =
  t.frames <- (R.frame t.tracker paulis, cells) :: t.frames

(* A parity of records corrected by the frame updates before their measurements: an update that flips an odd
   number of them (its Pauli carried forward through the gates) adds the records it reads.  Newest first: an
   update's cells were written before it, so only older ones flip them. *)
let corrected (t : t) (records : int list) : int list =
  List.fold_left
    (fun rs (frame, cells) ->
      if List.length (List.filter (R.flips frame) rs) mod 2 = 1 then Parity_sets.add rs (read t cells) else rs)
    records t.frames
