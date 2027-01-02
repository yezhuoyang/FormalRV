(* Is the end of one allocation at most the start of another, wherever both are present? *)

open Gexpr
open Presence_bounds
open Allocation_extent

(* `small <= big` in a context, then with the prover's costly facts (powers of two, products of facts) *)
let proved (ctx : Sysc_prove.ctx) (small : idx) (big : idx) : bool =
  Sysc_prove.geq ~ctx big small || Sysc_prove.with_strong (fun () -> Sysc_prove.geq ~ctx big small)

(* e <= s outright, or one of the two is absent: the product of their presences with `e - s` is 0. *)
let attempt (known : Known_facts.t) ((e, pe) : bound) ((s, ps) : bound) : bool =
  (* every truncated subtraction kept as a natural atom first: positivity is then often visible monomial by
     monomial, before exact differences hide it *)
  Polynomial_forms.geq s e || Sysc_prove.geq ~ctx:known.ctx s e
  || (not (fold pe = Lit 1 && fold ps = Lit 1))
     && Sysc_prove.equal ~ctx:known.ctx (Mul (Mul (pe, ps), Sub (e, s))) (Lit 0)

(* Where both are present, the argument x of each of their presences `1 - (1 - x)` is at least 1.  A
   variable y >= 1 is then read as y + 1 in the goal and in every fact alike (a change of variable over the
   naturals, so that `y - 1` is exact and 2^(y - 1) a power that the prover relates to 2^y), a variable with
   `1 - y >= 1` as 0, and any other argument is a fact. *)
type presence = { renamed : (string * idx) list; at_least_one : idx list }

let presence (pe : idx) (ps : idx) : presence =
  let rec arguments acc p =
    match fold p with
    | Mul (a, b) -> arguments (arguments acc a) b
    | Sub (Lit 1, Sub (Lit 1, x)) -> x :: acc
    | _ -> acc
  in
  let xs = arguments (arguments [] pe) ps in
  let variables f = List.sort_uniq compare (List.filter_map f xs) in
  let positive = variables (function Var y -> Some y | _ -> None) in
  let zero =
    variables (fun x ->
        match fold x with Sub (Lit 1, Var y) when not (List.mem y positive) -> Some y | _ -> None)
  in
  let renamed = List.map (fun y -> (y, Add (Var y, Lit 1))) positive @ List.map (fun y -> (y, Lit 0)) zero in
  let is_fact x =
    match fold x with
    | Var y -> not (List.mem y positive)
    | Sub (Lit 1, Var y) -> not (List.mem y zero)
    | _ -> true
  in
  { renamed; at_least_one = List.filter is_fact xs }

(* Every power of two of the goal is at least 1 and at least its exponent plus 1 (facts that the strong
   section also has, needed here when it is off; Lean `ProverFacts.pow_pos'`, `pow_ge_succ`). *)
let power_facts (goal : idx list) : (idx * idx) list =
  let rec powers acc e =
    match e with
    | Pow (Lit 2, _) -> e :: acc
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> powers (powers acc a) b
    | _ -> acc
  in
  List.concat_map
    (function Pow (_, x) as power -> [ (power, Lit 1); (power, Add (x, Lit 1)) ] | _ -> [])
    (List.sort_uniq compare (List.fold_left powers [] goal))

let rec reads_table_maximum (e : idx) : bool =
  match e with
  | TableMax _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
      reads_table_maximum a || reads_table_maximum b
  | _ -> false

(* e <= s by the order facts about the goal's quotients by non-literal divisors and its prefix maxima: a
   callee width n/2^s - 1 against a stride n/2 - 1 needs n/2^s <= n/2 for s >= 1.  The quotients are named
   alike in the facts and in the goal.  Three readings are tried:
   - each fact in the context of the ones before it: an atom whose operand is a truncated subtraction (the
     bound `p - nA*q` of a prefix maximum) is then named as in the goal;
   - each fact on its own: a truncated subtraction stays an atom, as the goal's own splits read it;
   - the context as it is, with the facts about quotients only and the strong facts over all of it, for a
     goal without prefix maxima (with them that is slow, and proves nothing more).
   The first two use the strong facts over the goal's atoms only: the cap on their products is then not
   spent on unrelated facts. *)
let by_order_facts (ctx : Sysc_prove.ctx) (facts : (idx * idx) list) (e : idx) (s : idx) : bool =
  let abs = Sysc_prove.quotient_abstract () in
  let attempt ~tables ~assume base =
    match Sysc_prove.order_facts ~tables ~ctx:base ~abs [ s; e ] with
    | [] -> false
    | order ->
        let c = assume base order in
        let s = abs s and e = abs e in
        Sysc_prove.geq ~ctx:c s e || proved (if tables then Sysc_prove.restrict c [ s; e ] else c) e s
  in
  let named = List.map (fun (a, b) -> (abs a, abs b)) facts in
  let with_all assume = attempt ~tables:true ~assume (assume (Sysc_prove.empty ()) named) in
  with_all Sysc_prove.assume_in_turn || with_all Sysc_prove.assume
  || (not (reads_table_maximum (fold e) || reads_table_maximum (fold s)))
     && attempt ~tables:false ~assume:Sysc_prove.assume ctx

let where_both_present (known : Known_facts.t) ((e, pe) : bound) ((s, ps) : bound) : bool =
  let { renamed; at_least_one } = presence pe ps in
  let rename x = if renamed = [] then x else fold (subst_idx renamed x) in
  let e = rename e and s = rename s in
  let known = if renamed = [] then known else Known_facts.subst rename known in
  let present = List.map (fun x -> (rename x, Lit 1)) at_least_one in
  let ctx = Sysc_prove.assume known.ctx (power_facts [ e; s ] @ present) in
  Polynomial_forms.geq s e || proved ctx e s || by_order_facts ctx (known.source @ present) e s

(* The end with its presences at 1 and the start with its presences at 0: a stronger, often linear goal when
   the presences only make the prover split too deep. *)
let with_presences_bounded (known : Known_facts.t) ((e, pe) : bound) ((s, ps) : bound) : bool =
  let e' = fold (bound_presences ~upper:true e) and s' = fold (bound_presences ~upper:false s) in
  (e' <> fold e || s' <> fold s) && attempt known (e', pe) (s', ps)

(* A presence too large to multiply out is read as 1: "e <= s" outright is the stronger goal, so a proof of
   it proves the comparison where both are present. *)
let le (known : Known_facts.t) (e : bound) (s : bound) : bool =
  let readable (x, p) = (x, if small_presence p then p else Lit 1) in
  let e = readable e and s = readable s in
  attempt known e s
  || Sysc_prove.with_strong (fun () -> attempt known e s)
  || where_both_present known e s || with_presences_bounded known e s

let all_before (known : Known_facts.t) (ends : bound list) (starts : bound list) : bool =
  List.for_all (fun e -> List.for_all (fun s -> le known e s) starts) ends

(* every end of one extent is at most every start of the other *)
let before (known : Known_facts.t) (a : Allocation_extent.t) (b : Allocation_extent.t) : bool =
  all_before known a.ends b.starts
