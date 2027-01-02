(* Products across bound blocks, seen slot by slot: a product's factors on one slot are its half there. *)

open Surgery_algebra
open Part_support

type t = {
  halves : (Qppm_ast.pkind * int) list list array; (* of each slot, in first-appearance order *)
  products : (int * int) list list; (* each product as (slot, half) *)
  offset : int array; (* of each slot's halves among all halves; the last entry is their number *)
}

let slots t = Array.length t.halves
let count t = t.offset.(slots t)

(* A set of halves, given as (slot, half), as a bit row over all halves. *)
let row t halves = bits_of (count t) (List.map (fun (s, g) -> t.offset.(s) + g) halves)

(* The slots on which a bit row over all halves is nonzero. *)
let slots_of t row =
  List.filter
    (fun s ->
      let rec any i = i < t.offset.(s + 1) && (get row i || any (i + 1)) in
      any t.offset.(s))
    (List.init (slots t) Fun.id)

(* The halves of slot [s] that a bit row over all halves names. *)
let on_slot t row s =
  List.filter (fun g -> get row (t.offset.(s) + g)) (List.init (t.offset.(s + 1) - t.offset.(s)) Fun.id)

let of_products slots (products : (int * Qppm_ast.pkind * int) list list) : t =
  let halves = Array.make slots [] in
  let index = Hashtbl.create 16 in
  let half s ops =
    match Hashtbl.find_opt index (s, ops) with
    | Some i -> i
    | None ->
        let i = List.length halves.(s) in
        Hashtbl.replace index (s, ops) i;
        halves.(s) <- ops :: halves.(s);
        i
  in
  let split j factors =
    if factors = [] then refuse "product %d is empty" j;
    List.iter
      (fun (s, _, _) -> if s < 0 || s >= slots then refuse "product %d names slot %d of %d" j s slots)
      factors;
    let on s = List.filter_map (fun (s', l, i) -> if s' = s then Some (l, i) else None) factors in
    List.map (fun s -> (s, half s (on s))) (List.sort_uniq compare (List.map (fun (s, _, _) -> s) factors))
  in
  let products = List.mapi split products in
  Array.iteri (fun s h -> if h = [] then refuse "slot %d carries no factor of any product" s) halves;
  let halves = Array.map List.rev halves in
  let offset = Array.make (slots + 1) 0 in
  Array.iteri (fun s h -> offset.(s + 1) <- offset.(s) + List.length h) halves;
  { halves; products; offset }

(* The products commute: the anticommuting halves on common slots are even in number (a product meets the others
   only on its own slots). [string s g] is half [g] of slot [s]. *)
let require_commuting t (string : int -> int -> ps) =
  let on_slot = Array.make (slots t) [] in
  List.iteri (fun j -> List.iter (fun (s, g) -> on_slot.(s) <- (j, g) :: on_slot.(s))) t.products;
  let odd = Hashtbl.create 16 in
  let meet s (j, g) (j', g') =
    if j <> j' && not (commute (string s g) (string s g')) then begin
      let pair = (min j j', max j j') in
      Hashtbl.replace odd pair (not (Option.value ~default:false (Hashtbl.find_opt odd pair)))
    end
  in
  let rec pairs s = function
    | [] -> ()
    | x :: rest ->
        List.iter (meet s x) rest;
        pairs s rest
  in
  Array.iteri pairs on_slot;
  Hashtbl.iter (fun (j, j') odd -> if odd then refuse "products %d and %d anticommute" j j') odd
