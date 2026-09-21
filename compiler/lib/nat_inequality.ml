(* Conservative inequalities for natural source indices. No witness is used.
   Linearize monus only after proving its subtrahend is at most its minuend;
   otherwise retain that whole monus as an independent nonnegative atom. *)
open Gexpr

type linear = Z.t * (idx * Z.t) list

let add_term atom coefficient terms =
  let old=Option.value ~default:Z.zero (List.assoc_opt atom terms) in
  let coefficient=Z.add old coefficient in
  let rest=List.remove_assoc atom terms in
  if Z.equal coefficient Z.zero then rest else (atom,coefficient)::rest

let plus (a,terms) (b,more) =
  Z.add a b,List.fold_left(fun terms (atom,k)->add_term atom k terms) terms more
let scale k (constant,terms) =
  Z.mul k constant,List.filter(fun(_,v)->not(Z.equal v Z.zero))
    (List.map(fun(atom,v)->atom,Z.mul k v) terms)
let minus a b = plus a (scale Z.minus_one b)

let le left right =
  let budget=ref 512 in
  let tick () = decr budget;if !budget<0 then raise Exit in
  let rec linear expression =
    tick ();
    match fold expression with
    | Lit n when n>=0 -> Z.of_int n,[]
    | Lit _ -> raise Exit
    | Add(a,b) -> plus (linear a) (linear b)
    | Mul(Lit k,a) | Mul(a,Lit k) when k>=0 -> scale (Z.of_int k) (linear a)
    | Sub(a,b) as whole ->
        let difference=minus (linear a) (linear b) in
        if nonnegative difference then difference else Z.zero,[whole,Z.one]
    | atom -> Z.zero,[atom,Z.one]
  and nonnegative ((constant,terms) as value) =
    tick ();
    if Z.sign constant>=0 && List.for_all(fun(_,k)->Z.sign k>=0) terms then true else
    (* For every natural n, 2^n >= n+1. Replacing a positive power term
       by this lower bound can discharge a negative coefficient of n.
       Negative power coefficients cannot use this direction of the bound. *)
    List.exists(function
      | (Sub(a,_) as atom),k when Z.sign k<0 ->
          (* a-b <= a, so a negative coefficient gives a lower bound
             after replacing the monus by a. This covers empty-loop endpoints. *)
          let without=plus value (Z.zero,[atom,Z.neg k]) in
          nonnegative(plus without (scale k (linear a)))
      | (Pow(Lit 2,n) as atom),k when Z.sign k>0 ->
          let without=plus value (Z.zero,[atom,Z.neg k]) in
          nonnegative(plus without (scale k (plus (Z.one,[]) (linear n))))
      | (Mul(a,b) as atom),k when Z.sign k>0 ->
          let without=plus value (Z.zero,[atom,Z.neg k]) in
          let using factor other =
            nonnegative(minus (linear other) (Z.one,[])) &&
            nonnegative(plus without (scale k (linear factor))) in
          using a b || using b a
      | _ -> false) terms
  in
  try nonnegative(minus (linear right) (linear left))
  with Exit | Refused _ -> false
