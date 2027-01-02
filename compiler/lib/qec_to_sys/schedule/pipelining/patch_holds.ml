(* `reserve-maintenance`: the maintenance of the patches a placed segment requests. *)

open Gexpr
open Sysc_ir
open Service_demand
open Packed_items

let add table key x = Hashtbl.replace table key (x :: Option.value ~default:[] (Hashtbl.find_opt table key))

(* The times of the `patch` releases (or, [requests], requests) of each base among [xs], the base folded once, each list
   in the order of [xs] *)
let release_times ?(requests = false) (xs : (item * int) list) : (idx, int list) Hashtbl.t =
  let times = Hashtbl.create 16 in
  List.iter
    (fun (it, t) ->
      match it with
      | SOp (ReqA (base, _, true), _) when requests -> add times (fold base) t
      | SOp (RelA (base, _, true), _) when not requests -> add times (fold base) t
      | _ -> ())
    (List.rev xs);
  times

(* The maintenance the VM charges the `patch` requests of a segment of [span] ns whose items start at the given times, as
   timed loads (start, duration, services, 0): a request's blocks of [block] qubits at [load] each, from the request to
   the first later release of its base (to [span] when there is none).  With whether a request's size is not a number (it
   is left out) and the blocks still held at [span]. *)
let request_holds ~(block : int) ~(load : int array) (span : int) (xs : (item * int) list) :
    (int * int * int array * int) list * bool * int =
  let symbolic = ref false and open_blocks = ref 0 in
  let releases = release_times xs in
  let held = function
    | SOp (ReqA (base, n, true), _), t -> (
        match lit n with
        | None ->
            symbolic := true;
            None
        | Some qubits ->
            let blocks = Integers.ceil_div qubits block in
            let later = Option.value ~default:[] (Hashtbl.find_opt releases (fold base)) in
            let until =
              match List.find_opt (fun u -> u >= t) later with
              | Some u -> u
              | None ->
                  open_blocks := !open_blocks + blocks;
                  span
            in
            if until > t then Some (t, until - t, Array.map (fun v -> v * blocks) load, 0) else None)
    | _ -> None
  in
  let held = List.filter_map held xs in
  (held, !symbolic, !open_blocks)
