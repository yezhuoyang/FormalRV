(* The value of an index expression at numbers, and the least and greatest value it can take. *)
open Gexpr

exception Unknown

(* a table's entry at a place, and the largest of its entries before a place *)
type tables = { entry : string -> int -> int; largest_before : string -> int -> int }

let no_tables = { entry = (fun _ _ -> raise Unknown); largest_before = (fun _ _ -> raise Unknown) }

(** The value where [env] gives the variables.
    @raise Unknown for another variable, a table that is not known, and a division by zero.
    @raise Refused beyond the machine's integers. *)
let rec value ?(tables = no_tables) (env : (string * int) list) (e : idx) : int =
  let value = value ~tables in
  let divided f a b = match value env b with 0 -> raise Unknown | b -> f (value env a) b in
  match e with
  | Lit n -> n
  | Var v -> ( match List.assoc_opt v env with Some n -> n | None -> raise Unknown)
  | Add (a, b) -> checked_add (value env a) (value env b)
  | Sub (a, b) -> max 0 (value env a - value env b)
  | Mul (a, b) -> checked_mul (value env a) (value env b)
  | Pow (a, b) -> checked_pow (value env a) (value env b)
  | Div (a, b) -> divided ( / ) a b
  | Mod (a, b) -> divided ( mod ) a b
  | IfLt (a, b, less, other) -> value env (if value env a < value env b then less else other)
  | Arr (name, i) -> tables.entry name (value env i)
  | TableMax (name, bound) -> tables.largest_before name (value env bound)
  | Sum (v, n, term) ->
      let total = ref 0 in
      for i = 0 to value env n - 1 do
        total := checked_add !total (value ((v, i) :: env) term)
      done;
      !total
  | RecBand _ -> raise Unknown

(** [holds] on every trip of the loops [nest], the outermost first, each `(v, lo, hi)`: false when a bound is
    not known or when there are more than [budget] trips. *)
let on_every_trip ?(budget = 4096) (nest : (string * idx * idx) list) (holds : (string * int) list -> bool) :
    bool =
  let left = ref budget in
  let rec run env = function
    | [] ->
        decr left;
        !left >= 0 && holds env
    | (v, lo, hi) :: inner ->
        let last = value env hi in
        let rec trips i = i >= last || (run ((v, i) :: env) inner && trips (i + 1)) in
        trips (value env lo)
  in
  try run [] nest with Unknown | Refused _ -> false

(** The least and the greatest value; [None] when they are not known. *)
type t = (int * int) option

let join (a : t) (b : t) : t =
  match (a, b) with Some (a, a'), Some (b, b') -> Some (min a b, max a' b') | _ -> None

(** The values of `v` in `for lo <= v < hi`, [lo] and [hi] in these ranges. *)
let trips (lo : t) (hi : t) : t =
  match (lo, hi) with
  | Some (first, _), Some (_, stop) when first < stop -> Some (first, stop - 1)
  | _ -> None

(** A range of the values where [env] gives the variables' ranges, each variable on its own. *)
let rec range (env : string -> t) (e : idx) : t =
  let both f a b =
    match (range env a, range env b) with
    | Some a, Some b -> ( try f a b with Refused _ -> None)
    | _ -> None
  in
  match e with
  | Lit n -> Some (n, n)
  | Var v -> env v
  | Add (a, b) -> both (fun (a, a') (b, b') -> Some (checked_add a b, checked_add a' b')) a b
  | Sub (a, b) -> both (fun (a, a') (b, b') -> Some (max 0 (a - b'), max 0 (a' - b))) a b
  | Mul (a, b) -> both (fun (a, a') (b, b') -> Some (checked_mul a b, checked_mul a' b')) a b
  | Pow (a, b) ->
      both (fun (a, a') (b, b') -> if a = 0 then None else Some (checked_pow a b, checked_pow a' b')) a b
  | Div (a, b) -> both (fun (a, a') (b, b') -> if b = 0 then None else Some (a / b', a' / b)) a b
  | Mod (a, b) ->
      both
        (fun (a, a') (b, b') -> if b = 0 then None else if a' < b then Some (a, a') else Some (0, b' - 1))
        a b
  | IfLt (_, _, less, other) -> join (range env less) (range env other)
  | Arr _ | TableMax _ | RecBand _ | Sum _ -> None
