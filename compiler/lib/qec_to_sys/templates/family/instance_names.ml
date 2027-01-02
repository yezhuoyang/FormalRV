(* C2, families: the value of every name at an instance of a family, and the indices evaluated at them. *)

open Gexpr
open Sysc_ir
open Fragment_simulation

(* [words] picks what the words of a source table read as, any value being allowed: 0 a small number each, 1 zero
   (no member is present), 2 every low bit set (every member is present), another number sampled words. *)
type t = { unit_name : string; words : int; assigned : (string * int) list }

let table n name k =
  match Hashtbl.find_opt Sys_ast.listing_tables name with
  | Some t when k >= 0 && k < Array.length t -> t.(k)
  | Some _ -> mismatch "%s: a table read outside `%s`" n.unit_name name
  | None -> (
      match n.words with
      | 0 -> Hashtbl.hash (name, k) land 7
      | 1 -> 0
      | 2 -> (1 lsl 40) - 1
      | seed -> Hashtbl.hash (name, k, seed))

(* the value of a name `T[k]`, a word of a table *)
let table_word n v =
  let word i = table n (String.sub v 0 i) (int_of_string (String.sub v (i + 1) (String.length v - i - 2))) in
  Option.map word (String.index_opt v '[')

(* The value of an index; a name without one is 0. *)
let eval n e =
  let value v =
    match List.assoc_opt v n.assigned with Some x -> x | None -> Option.value (table_word n v) ~default:0
  in
  idx_eval value e

(* ---- Indices inside the emitted statements ---- *)

(* the names in scope: those assigned, and the loop variables around a statement *)
type scope = (string * idx) list

let scope n : scope = List.map (fun (v, x) -> (v, Lit x)) n.assigned
let bind v k (scope : scope) : scope = (v, Lit k) :: List.remove_assoc v scope

(* table words and maxima at their values *)
let rec resolve n (e : idx) : idx =
  let both make a b = make (resolve n a) (resolve n b) in
  match e with
  | Arr (t, i) -> ( match fold (resolve n i) with Lit k -> Lit (table n t k) | j -> Arr (t, j))
  | TableMax (t, b) -> (
      match fold (resolve n b) with
      | Lit k -> Lit (List.fold_left (fun most i -> max most (table n t i)) 0 (List.init (max k 0) Fun.id))
      | j -> TableMax (t, j))
  | Add (a, b) -> both (fun a b -> Add (a, b)) a b
  | Sub (a, b) -> both (fun a b -> Sub (a, b)) a b
  | Mul (a, b) -> both (fun a b -> Mul (a, b)) a b
  | Div (a, b) -> both (fun a b -> Div (a, b)) a b
  | Mod (a, b) -> both (fun a b -> Mod (a, b)) a b
  | Pow (a, b) -> both (fun a b -> Pow (a, b)) a b
  | e -> e

(* An index closed at the instance.  One whose names all have literal values is evaluated directly (the same
   natural as substituting and folding); a name without a value, a table maximum or an overflow takes the symbolic
   path, which refuses. *)
let close n (scope : scope) e =
  let value v =
    match List.assoc_opt v scope with
    | Some (Lit k) -> k
    | Some _ -> raise Exit
    | None -> ( match table_word n v with Some k -> k | None -> raise Exit)
  in
  match idx_eval value e with
  | k when k >= 0 -> Lit k
  | _ | (exception _) -> fold (resolve n (fold (subst_idx scope e)))

let literal n scope e =
  match close n scope e with
  | Lit k -> k
  | e -> mismatch "%s: `%s` is not a literal at a family instance" n.unit_name (pp e)

let close_qubit n scope = function
  | QD e -> QD (close n scope e)
  | QG (g, e) -> QG (g, close n scope e)
  | QA e -> QA (close n scope e)
  | QP e -> QP (close n scope e)
