(* `table-numbers`: a clock that reads the listing's tables and no variable is written as its number,
   `185878900` for `(Σ i < synthLennZ[4] . synthCodenZStep[i + synthStartnZ[4]])`. *)
open Gexpr

let enabled = ref false

(* entry [i] of a listing table, and the largest of its first [i] entries *)
let largest : (string, int array * int array) Hashtbl.t = Hashtbl.create 8
let entry name i = (Hashtbl.find Sys_ast.listing_tables name).(i)

let largest_before name i =
  let entries = Hashtbl.find Sys_ast.listing_tables name in
  let known =
    match Hashtbl.find_opt largest name with
    | Some (of_entries, known) when of_entries == entries -> known
    | _ ->
        let known = Array.make (Array.length entries + 1) 0 in
        Array.iteri (fun i entry -> known.(i + 1) <- max known.(i) entry) entries;
        Hashtbl.replace largest name (entries, known);
        known
  in
  known.(i)

(* the value of an expression where [env] gives its variables *)
let value env = Index_range.value ~tables:{ entry; largest_before } env
let number = value []

let rec reads_table = function
  | Arr _ | TableMax _ | Sum _ -> true
  | Lit _ | Var _ | IfLt _ | RecBand _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      reads_table a || reads_table b

(** The expression with each part that reads only tables as its number, under the option. *)
let settle (e : idx) : idx =
  let rec go e =
    if not (reads_table e) then e
    else
      match number e with
      | n -> Lit n
      | exception (Index_range.Unknown | Refused _ | Not_found | Invalid_argument _) -> (
          match e with
          | Add (a, b) -> Add (go a, go b)
          | Sub (a, b) -> Sub (go a, go b)
          | Mul (a, b) -> Mul (go a, go b)
          | Div (a, b) -> Div (go a, go b)
          | Mod (a, b) -> Mod (go a, go b)
          | e -> e)
  in
  if !enabled then fold (go e) else e

(* the trips of `for lo <= v < hi`, when they are at most 64 numbers: what each puts into an expression *)
let trips (v : string) (lo : idx) (hi : idx) : (idx -> idx) list option =
  match (fold lo, fold hi) with
  | Lit first, Lit last when !enabled && last - first <= 64 ->
      Some
        (List.init (max 0 (last - first)) (fun k e -> settle (fold (subst_idx [ (v, Lit (first + k)) ] e))))
  | _ -> None

(** [holds] for every trip. A clock that reads a table at a place that [v] decides is a number there. *)
let at_every_trip v lo hi (holds : (idx -> idx) -> bool) : bool =
  match trips v lo hi with Some l -> List.for_all holds l | None -> false

(* the spans of the trips, when each is a number *)
let spans v lo hi (trip : idx) : int list =
  let number at = match at trip with Lit n -> Some n | _ -> None in
  match Option.map (List.map number) (trips v lo hi) with
  | Some spans when List.for_all Option.is_some spans -> List.map Option.get spans
  | _ -> []

(** The longest trip, when the span [trip] is a number in each. *)
let longest_trip v lo hi (trip : idx) : idx option =
  match spans v lo hi trip with [] -> None | spans -> Some (Lit (List.fold_left max 0 spans))

(** The span [trip], or its number when it is the same number in every trip. *)
let common_trip v lo hi (trip : idx) : idx =
  if not (List.mem v (Sysc_ir.expr_vars trip)) then trip
  else match List.sort_uniq compare (spans v lo hi trip) with [ span ] -> Lit span | _ -> trip
