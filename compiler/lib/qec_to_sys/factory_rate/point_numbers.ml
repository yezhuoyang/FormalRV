(* The number an index has at a point of numbers. No term is built, so nothing is kept. *)

open Gexpr

(* A read past a table, a name with no value, or a number too large. *)
exception Unknown

type tables = (string, int array) Hashtbl.t

let times a b = if a <> 0 && abs b > max_int / abs a then raise Unknown else a * b

let power a n =
  if n < 0 || n > 4096 then raise Unknown
  else
    let rec go product i = if i = 0 then product else go (times product a) (i - 1) in
    go 1 n

(* A sum over more trips than this is read at [sampled_trips] of them and scaled: these are start times, not a
   bound. *)
let longest_sum = 64
let sampled_trips = 16

let sum trips term =
  let over count trip =
    let total = ref 0 in
    for i = 0 to count - 1 do
      total := !total + term (trip i)
    done;
    !total
  in
  if trips <= longest_sum then over trips Fun.id
  else times (over sampled_trips (fun i -> i * trips / sampled_trips) / sampled_trips) trips

let value (tables : tables) (env : (string * int) list) (e : idx) : int option =
  let table name = match Hashtbl.find_opt tables name with Some cells -> cells | None -> raise Unknown in
  let rec go env = function
    | Lit n -> n
    | Var v -> ( match List.assoc_opt v env with Some n -> n | None -> raise Unknown)
    | Add (a, b) -> go env a + go env b
    | Sub (a, b) -> max 0 (go env a - go env b)
    | Mul (a, b) ->
        let a = go env a in
        if a = 0 then 0 else times a (go env b)
    | Pow (a, b) ->
        let a = go env a in
        power a (go env b)
    | Div (a, b) ->
        let b = go env b in
        if b = 0 then 0 else go env a / b
    | Mod (a, b) ->
        let b = go env b in
        let a = go env a in
        if b = 0 then a else a mod b
    | IfLt (a, b, x, y) -> if go env a < go env b then go env x else go env y
    | Sum (v, trips, term) -> sum (go env trips) (fun i -> go ((v, i) :: env) term)
    | Arr (name, i) ->
        let cells = table name and i = go env i in
        if i >= 0 && i < Array.length cells then cells.(i) else raise Unknown
    (* the largest of the table's first entries *)
    | TableMax (name, count) ->
        let cells = table name in
        Array.fold_left max 0 (Array.sub cells 0 (max 0 (min (go env count) (Array.length cells))))
    | RecBand _ -> raise Unknown
  in
  try Some (go env e) with Unknown -> None
