(* Conservative equality of natural indices for resource admission. Unlike the
   printer normalizer, this cancels common additive terms inside monus and treats
   addition as commutative. No witness values, positivity assumptions, division
   cancellation, or reassociation across subtraction are used.

   Canonical nodes refer to integer child IDs; sum multiplicities stay compressed.
   A shared source expression is visited once, including shared doubling DAGs. *)
open Gexpr
module Terms = Map.Make(Int)

type node =
  | Number of int
  | Variable of string
  | Sum of int * (int * int) list
  | Difference of int * int
  | Product of int * int
  | Power of int * int
  | Quotient of int * int
  | Remainder of int * int
  | Array of string * int
  | Maximum of string * int

let checker () =
  let interned = Hashtbl.create 64 and nodes = Hashtbl.create 64 in
  let memo = IndexNodes.create 64 in
  let intern node = match Hashtbl.find_opt interned node with
    | Some id -> id
    | None -> let id = Hashtbl.length interned in
      Hashtbl.add interned node id; Hashtbl.add nodes id node; id in
  let number n = if n < 0 then raise (Refused "negative natural index") else intern (Number n) in
  let get id = Hashtbl.find nodes id in
  let sum_view id = match get id with
    | Number n -> n,Terms.empty
    | Sum(n,terms) -> n,Terms.of_seq (List.to_seq terms)
    | _ -> 0,Terms.singleton id 1 in
  let sum n terms = match n,Terms.bindings terms with
    | n,[] -> number n
    | 0,[id,1] -> id
    | n,items -> intern (Sum(n,items)) in
  let difference a b =
    let an,at = sum_view a and bn,bt = sum_view b in
    (* (x + shared) - (y + shared) = x - y also for truncated subtraction. *)
    let remaining ours theirs = Terms.merge (fun _ own other ->
      match own,other with
      | None,_ -> None
      | Some k,None -> Some k
      | Some k,Some j -> if k > j then Some(k-j) else None) ours theirs in
    let a = sum (max 0 (an-bn)) (remaining at bt) in
    let b = sum (max 0 (bn-an)) (remaining bt at) in
    match get a,get b with
    | Number x,Number y -> number (max 0 (x-y))
    | _,Number 0 -> a
    | Number 0,_ -> number 0
    | _ -> intern (Difference(a,b)) in
  let rec go term = match IndexNodes.find_opt memo term with
    | Some id -> id
    | None -> let id = step term in IndexNodes.add memo term id; id
  and step = function
    | Lit n -> number n
    | Var name -> intern (Variable name)
    | Add(a,b) ->
        let an,at = sum_view (go a) and bn,bt = sum_view (go b) in
        sum (checked_add an bn) (Terms.union (fun _ x y -> Some(checked_add x y)) at bt)
    | Sub(a,b) -> difference (go a) (go b)
    | Mul(a,b) ->
        let a,b = go a,go b in
        (match get a,get b with
        | Number x,Number y -> number (checked_mul x y)
        | Number 0,_ | _,Number 0 -> number 0
        | Number 1,_ -> b | _,Number 1 -> a
        | _ -> intern (Product(min a b,max a b)))
    | Pow(a,b) -> binary (fun a b -> Power(a,b)) checked_pow a b
    | Div(a,b) -> binary (fun a b -> Quotient(a,b)) (fun x y -> if y=0 then 0 else x/y) a b
    | Mod(a,b) -> binary (fun a b -> Remainder(a,b)) (fun x y -> if y=0 then x else x mod y) a b
    | Arr(name,a) -> intern (Array(name,go a))
    | TableMax(name,a) -> intern (Maximum(name,go a))
    | IfLt _ | RecBand _ | Sum _ as e -> no_index_image e
  and binary node evaluate a b =
    let a,b = go a,go b in
    match get a,get b with
    | Number x,Number y -> number (evaluate x y)
    | _ -> intern (node a b) in
  fun left right -> go left = go right

(* Equality is context-free total-natural arithmetic. A bounded caller may
   reuse immutable canonical nodes across a complete schedule comparison. *)
let active_checker = ref None
let with_cache run =
  let previous = !active_checker in
  active_checker := Some(checker ());
  Fun.protect ~finally:(fun () -> active_checker := previous) run
let equal left right =
  let compare=match !active_checker with Some compare->compare | None->checker () in
  compare left right
