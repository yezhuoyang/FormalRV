(* The ladders of a round of checks, laid out step by step: gates on different qubits share a step, and on every qubit the
   gates of different Paulis keep the order of their checks, so the round is its checks run one after another. *)

open Sysc_ir

type gate = int * Code.pauli * prog

type steps = {
  occupied : (int * int, unit) Hashtbl.t;  (** the site and the step of each gate placed *)
  last : (int * Code.pauli, int) Hashtbl.t;  (** the last step that applies this Pauli to the site *)
}

(* The last step at which the site gets another Pauli than this gate's *)
let other_paulis { last; _ } ((site, letter, _) : gate) : int =
  let step other =
    if other = letter then 0 else Option.value ~default:0 (Hashtbl.find_opt last (site, other))
  in
  List.fold_left (fun m other -> max m (step other)) 0 Code.[ PX; PY; PZ ]

(* The steps that the gates of one check get, group after group: each gate at the least step after the group before that
   its site and the check qubit have free (the sites of a check are distinct). *)
let steps_of (steps : steps) (groups : gate list list) : (int * gate) list =
  let taken = Hashtbl.create 8 in
  let place (after, last, placed) ((site, _, _) as gate) =
    let rec free t =
      if Hashtbl.mem taken t || Hashtbl.mem steps.occupied (site, t) then free (t + 1) else t
    in
    let t = free (max (other_paulis steps gate) after + 1) in
    Hashtbl.replace taken t ();
    (after, max last t, (t, gate) :: placed)
  in
  let place_group (last, placed) group =
    let earliest a b = compare (other_paulis steps a) (other_paulis steps b) in
    let _, last, placed = List.fold_left place (last, last, placed) (List.stable_sort earliest group) in
    (last, placed)
  in
  List.rev (snd (List.fold_left place_group (0, []) groups))

let depth (placed : (int * 'a) list) : int = List.fold_left (fun m (t, _) -> max m t) 0 placed

(* The checks in this order, each ladder at its first free steps.  [split j]: the number of leading gates of check j's
   ladder that run before the rest, or None when its gates may run in any order; either part of a split ladder may go
   first, and the one that finishes sooner does. *)
let layout ~(split : int -> int option) (ladder : int -> gate list) (order : int list) : (int * gate) list =
  let steps = { occupied = Hashtbl.create 4096; last = Hashtbl.create 4096 } in
  let note (t, (site, letter, _)) =
    Hashtbl.replace steps.occupied (site, t) ();
    let last = Option.value ~default:0 (Hashtbl.find_opt steps.last (site, letter)) in
    Hashtbl.replace steps.last (site, letter) (max t last)
  in
  let check j =
    let gates = ladder j in
    let placed =
      match split j with
      | None -> steps_of steps [ gates ]
      | Some k ->
          let first = List.filteri (fun i _ -> i < k) gates
          and rest = List.filteri (fun i _ -> i >= k) gates in
          let forward = steps_of steps [ first; rest ] and backward = steps_of steps [ rest; first ] in
          if depth backward < depth forward then backward else forward
    in
    List.iter note placed;
    placed
  in
  List.concat_map check order

(* The orders worth trying: the given one, its reverse, and the rows as listed, by their least site from either end, and
   with the Z checks or the X checks last. *)
let orders (checks : Code.oper array) ~(given : int list) (rows : int list) : int list list =
  let least_site j = match Code.support checks.(j) with [] -> 0 | l -> List.fold_left min max_int l in
  let by key = List.stable_sort (fun a b -> compare (key a) (key b)) rows in
  let last letter j = (Code.uniform_kind checks.(j) = Some letter, least_site j) in
  let tried =
    [
      given;
      List.rev given;
      List.sort compare rows;
      by least_site;
      by (fun j -> -least_site j);
      by (last Code.PZ);
      by (last Code.PX);
    ]
  in
  List.rev (List.fold_left (fun kept order -> if List.mem order kept then kept else order :: kept) [] tried)

(* The first of the orders whose layout has the fewest steps, and its gates step by step *)
let place ?(split = fun _ -> None) (orders : int list list) (ladder : int -> gate list) : int list * prog list
    =
  let shorter best order =
    let placed = layout ~split ladder order in
    let steps = depth placed in
    match best with Some (least, _, _) when least <= steps -> best | _ -> Some (steps, order, placed)
  in
  match List.fold_left shorter None orders with
  | None -> ([], [])
  | Some (_, order, placed) ->
      let by_step = List.stable_sort (fun (a, _) (b, _) -> compare a b) placed in
      (order, List.map (fun (_, (_, _, gate)) -> gate) by_step)
