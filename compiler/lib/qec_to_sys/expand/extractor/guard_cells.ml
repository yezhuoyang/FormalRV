(* The guards' cells of an extractor's merge: each the parity of the source cells of its labels.

   A run of slots is one loop, a trip a slot: a trip writes its slot's cells, which lie together, and reads source cells. A
   loop for each guard would write every slot's cell of that guard, cells a slot's width apart, which the scheduler and the
   VM read as one range. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_checks

(* The members on one block: each label, with the offset of its source cell, by label *)
type word = (int * int) list

let word_of (members : (int * int * int) list) ~(first : int) (block : int) : word =
  List.sort compare
    (List.filter_map (fun (v, b, label) -> if b = block then Some (label, v - first) else None) members)

(* How far the source cells move from a word to the next, where it is on the next block and has the same labels *)
let step ((b, word) : int * word) ((b', word') : int * word) : int option =
  if b' <> b + 1 || List.map fst word <> List.map fst word' then None
  else
    match List.sort_uniq compare (List.map2 (fun (_, a) (_, a') -> a' - a) word word') with
    | [ d ] -> Some d
    | _ -> None

(** The words in runs. [alone]: the first word is a run of its own. *)
let runs ~(alone : bool) (words : (int * word) array) : Extractor_records.run list =
  let n = Array.length words in
  let rec from first =
    if first >= n then []
    else
      let rec extend last by =
        if last + 1 >= n then (last, by)
        else
          match (step words.(last) words.(last + 1), by) with
          | Some d, None -> extend (last + 1) (Some d)
          | Some d, Some d' when d = d' -> extend (last + 1) by
          | _ -> (last, by)
      in
      let last, by = if alone && first = 0 then (first, None) else extend first None in
      { Extractor_records.first; length = last - first + 1; step = Option.value ~default:0 by }
      :: from (last + 1)
  in
  from 0

(* The parity of the source cells at the given offsets of [source], read from a listing table unless they are one run.
   Without offsets the cell is written 0, as the parity of one cell under the mask 0 ([any]: a source cell of the slot).
   [at]: an offset as an index, which moves with the slot in a loop over a run. *)
let parity (e : env) ~(source : idx) ~(any : int) ~(at : int -> idx) (offsets : int list) (into : band) : prog
    =
  let v = fresh e "rv_parity" in
  let cell offset = BS (Qppm_ast.C, fold (Add (source, offset))) in
  let parity_of ?(mask = Lit 1) count offset =
    Op (Parity (v, Lit count, mask, [ cell offset ], into, Lit count))
  in
  match List.sort_uniq compare offsets with
  | [] -> parity_of ~mask:(Lit 0) 1 (at any)
  | [ only ] -> parity_of 1 (at only)
  | least :: _ as offsets ->
      let count = List.length offsets and greatest = List.fold_left max least offsets in
      if greatest - least + 1 = count then parity_of count (Add (at least, Var v))
      else
        let table = Array.of_list (List.map (fun o -> o - least) offsets) in
        let name = Window_parities.content_table "extractorOffs" table in
        parity_of count (Add (at least, Arr (name, Var v)))

(** Every guard's cell of every word, in [cells]: word by word, and there by guard. *)
let write (e : env) (x : Lp_extractor.t) ~(source : idx) ~(cells : string) (words : (int * word) array)
    (runs : Extractor_records.run list) : prog list =
  let guards = Array.length x.guards in
  let of_run ({ first; length; step } : Extractor_records.run) =
    let _, word = words.(first) in
    let any = match word with (_, offset) :: _ -> offset | [] -> 0 in
    let write_word ~at ~cell =
      let write_guard g labels =
        parity e ~source ~any ~at
          (List.filter_map (fun label -> List.assoc_opt label word) labels)
          (BI (cells, cell g, Lit 1))
      in
      Array.to_list (Array.mapi write_guard x.guards)
    in
    if length = 1 then write_word ~at:(fun o -> Lit o) ~cell:(fun g -> Lit ((first * guards) + g))
    else begin
      let t = fresh e "rv_slot" in
      Hashtbl.replace independent_binders t ();
      let at o =
        if step >= 0 then Add (Lit o, Mul (Lit step, Var t)) else Sub (Lit o, Mul (Lit (-step), Var t))
      in
      let cell g = fold (Add (Lit ((first * guards) + g), Mul (Lit guards, Var t))) in
      [ For (t, Lit 0, Lit length, seq_all (write_word ~at ~cell)) ]
    end
  in
  List.concat_map of_run runs
