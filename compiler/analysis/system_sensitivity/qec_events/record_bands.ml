(* The record bands that the events of a unit wrote, for each call frame and register. *)

open Formalrv_compile
open Event_index
module By_start = Map.Make (Int)

type band = {
  hi : int;
  raw : int; (* the record of its outcomes *)
  mutable settled : int option; (* the record of the decode that settled them *)
  wires : int list; (* the blocks that wrote it *)
}

type place = int * Qec_ast.creg (* a call frame and a register *)
type t = (place, band By_start.t) Hashtbl.t

let create () : t = Hashtbl.create 1024
let at (t : t) (place : place) = Option.value ~default:By_start.empty (Hashtbl.find_opt t place)

(* The bands that meet [lo, hi), each with its start, in order. *)
let meeting (t : t) (place : place) (lo, hi) : (int * band) list =
  let bands = at t place in
  let first = match By_start.find_last_opt (fun k -> k <= lo) bands with Some (k, _) -> k | None -> lo in
  By_start.to_seq_from first bands
  |> Seq.take_while (fun (k, _) -> k < hi)
  |> Seq.filter (fun (_, b) -> b.hi > lo)
  |> List.of_seq

(* The parts of [lo, hi) that no band of this unit covers. *)
let gaps (t : t) (place : place) (lo, hi) : (int * int) list =
  let after (cursor, gaps) (k, b) =
    (max cursor b.hi, if k > cursor then (cursor, min k hi) :: gaps else gaps)
  in
  let cursor, gaps = List.fold_left after (lo, []) (meeting t place (lo, hi)) in
  List.rev (if cursor < hi then (cursor, hi) :: gaps else gaps)

(* A later write to an overlapping band replaces the earlier writer. *)
let write (t : t) (place : place) (lo, hi) ~(raw : int) (wires : int list) : unit =
  if hi <= lo then refuse "empty record band";
  let kept = List.fold_left (fun m (k, _) -> By_start.remove k m) (at t place) (meeting t place (lo, hi)) in
  Hashtbl.replace t place (By_start.add lo { hi; raw; settled = None; wires } kept)

(* the record to read for a band: settled when a decode settled it *)
let current (b : band) : int = Option.value ~default:b.raw b.settled
