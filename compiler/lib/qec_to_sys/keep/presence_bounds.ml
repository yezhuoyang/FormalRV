(* Bounds of an expression with presence factors, quotients and remainders. *)

open Gexpr
open Canonical_keys

type span_report = {
  mutable span_proved : int;
  mutable span_not_compared : int;
  mutable span_open : string list;
}

(* A bound written as a choice: summands weighted by the presence [X >= 1] (sum A) or by its
   complement [1 - X >= 1] (sum B), with X = B - A, is A when B > A and B otherwise: min(A, B).
   (How the .qec writes `min`; Linear_bounds.choice reads two summands, this any number.) *)
(* A sum of terms weighted by the two presences of one x0, [x0 >= 1] and [x0 = 0]: x0 and the
   two weights, a where x0 >= 1 and b where x0 = 0.  [deep]: a term is any product with one
   presence factor (`5*(k*p)`), not only `c*p`. *)
let presence_split ?(deep = false) (e : idx) : (idx * idx * idx) option =
  let classify t =
    let pres = function
      | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Some (x, false)
      | Sub (Lit 1, Sub (Lit 1, x)) -> Some (x, true)
      | _ -> None
    in
    let rec factors e = match e with Mul (a, b) -> factors a @ factors b | e -> [ e ] in
    if deep then
      match List.partition (fun f -> pres f <> None) (factors t) with
      | [ p ], rest ->
          Option.map
            (fun (x, s) -> (x, s, fold (List.fold_left (fun a f -> Mul (a, f)) (Lit 1) rest)))
            (pres p)
      | _ -> None
    else
      match t with
      | Mul (c, p) when pres p <> None -> Option.map (fun (x, s) -> (x, s, c)) (pres p)
      | Mul (p, c) when pres p <> None -> Option.map (fun (x, s) -> (x, s, c)) (pres p)
      | p -> Option.map (fun (x, s) -> (x, s, Lit 1)) (pres p)
  in
  let ts = List.map classify (summands (fold e)) in
  if List.exists Option.is_none ts then None
  else
    match List.map Option.get ts with
    | [] -> None
    | (x0, _, _) :: _ as ts ->
        if not (List.for_all (fun (x, _, _) -> ck x = ck x0) ts) then None
        else
          let sum s =
            List.fold_left (fun acc (_, s', c) -> if s' = s then fold (Add (acc, c)) else acc) (Lit 0) ts
          in
          Some (x0, sum true, sum false)

(* A minimum written with presences: a where b - a >= 1, else b. *)
let min_arms ?deep (e : idx) : (idx * idx) option =
  match presence_split ?deep e with
  | Some (x0, a, b) when Sysc_prove.equal x0 (Sub (b, a)) -> Some (a, b)
  | _ -> None

(* A maximum written with presences: a where a - b >= 1, else b. *)
let max_arms ?deep (e : idx) : (idx * idx) option =
  match presence_split ?deep e with
  | Some (x0, a, b) when Sysc_prove.equal x0 (Sub (a, b)) -> Some (a, b)
  | _ -> None

(* `lo <= v < hi` has no trip when an arm of hi (a minimum, or hi itself) is an arm of lo (a
   maximum, or lo itself): hi <= X <= lo.  Beverland2022's residue split leaves such loops.
   C6 reads it under `empty-ranges`. *)
let never_runs (lo : idx) (hi : idx) : bool =
  let arms f e = match (f e : (idx * idx) option) with Some (a, b) -> [ a; b ] | None -> [ fold e ] in
  let los = List.map ck (arms (max_arms ~deep:true) lo) in
  List.exists (fun x -> List.mem (ck x) los) (arms (min_arms ~deep:true) hi)

(* The end and the step as one template T at two arguments: the end reads the loop index only
   through one subterm J (end = T(J)), the step is T(K) for the K found where the step differs
   from T's argument, T never decreases in its argument (`nondecreasing`), and J <= K is proved;
   then end = T(J) <= T(K) = step (Lean `Monotone.nondecreasing_sound`, T's argument as the
   variable).  J is tried among the subterms of the end that read the index, largest first. *)
(* 0 / x and 0 mod x are 0 for every natural x (`NExpr.eval`: a / 0 = 0, a % 0 = a) *)
let rec zero_quotients (a : idx) : idx =
  match a with
  | Div (Lit 0, _) | Mod (Lit 0, _) -> Lit 0
  | Add (a1, a2) -> fold (Add (zero_quotients a1, zero_quotients a2))
  | Sub (a1, a2) -> fold (Sub (zero_quotients a1, zero_quotients a2))
  | Mul (a1, a2) -> fold (Mul (zero_quotients a1, zero_quotients a2))
  | Div (a1, a2) -> fold (Div (zero_quotients a1, zero_quotients a2))
  | Mod (a1, a2) -> fold (Mod (zero_quotients a1, zero_quotients a2))
  | _ -> a

(* An upper (lower) bound of an expression: each remainder `x % k` replaced by k - 1 (by 0) and
   each presence `1 - (1 - x)` by 1 (by 0), the sides swapped under the subtracted operand of a
   truncated subtraction, through the bodies of sums (a sum never decreases in its body) and the
   numerators of quotients. *)
let rec bound_mods ~(upper : bool) (e : idx) : idx =
  match e with
  | Mod (_, Lit k) when k >= 1 -> Lit (if upper then k - 1 else 0)
  | Sub (Lit 1, Sub (Lit 1, _)) -> Lit (if upper then 1 else 0)
  | Add (a, b) -> Add (bound_mods ~upper a, bound_mods ~upper b)
  | Mul (a, b) -> Mul (bound_mods ~upper a, bound_mods ~upper b)
  | Sub (a, b) -> Sub (bound_mods ~upper a, bound_mods ~upper:(not upper) b)
  | Div (a, (Lit _ as k)) -> Div (bound_mods ~upper a, k)
  | Sum (w, n, b) -> Sum (w, n, bound_mods ~upper b)
  | e -> e

(* a >= b when the direct proof fails: a's lower bound against b's upper bound (`bound_mods`),
   else by cases on the remainders `x % 2` outside sums (each 0 or 1, the same value on both
   sides; at most 3, 8 cases) *)
let geq_by_bounds (geq : idx -> idx -> bool) (a : idx) (b : idx) : bool =
  let a = fold a and b = fold b in
  (let a' = fold (bound_mods ~upper:false a) and b' = fold (bound_mods ~upper:true b) in
   (a' <> a || b' <> b) && geq a' b')
  ||
  let atoms = ref [] in
  let rec go (e : idx) =
    match e with
    | Mod (_, Lit 2) -> if not (List.mem e !atoms) then atoms := e :: !atoms
    | Add (x, y) | Sub (x, y) | Mul (x, y) | Div (x, y) | Mod (x, y) | Pow (x, y) ->
        go x;
        go y
    | _ -> ()
  in
  go a;
  go b;
  let ms = List.rev !atoms in
  let k = List.length ms in
  k >= 1 && k <= 3
  && List.for_all
       (fun mask ->
         let assign = List.mapi (fun i m -> (m, (mask lsr i) land 1)) ms in
         let put e = fold (Record_items.put_indicators assign e) in
         geq (put a) (put b))
       (List.init (1 lsl k) Fun.id)

(* Every presence `1 - (1 - x)` of an expression replaced by its bound: 1 where a larger value
   makes the expression larger (`upper`), 0 for the lower bound, the sides swapped under the
   subtracted operand of a truncated subtraction.  An upper (lower) bound of the expression. *)
let rec bound_presences ~(upper : bool) (e : idx) : idx =
  match e with
  | Sub (Lit 1, Sub (Lit 1, _)) -> Lit (if upper then 1 else 0)
  | Add (a, b) -> Add (bound_presences ~upper a, bound_presences ~upper b)
  | Mul (a, b) -> Mul (bound_presences ~upper a, bound_presences ~upper b)
  | Sub (a, b) -> Sub (bound_presences ~upper a, bound_presences ~upper:(not upper) b)
  | e -> e

(* A presence the prover may expand: at most [limit] nodes.  A product of larger presences (a
   synthesized rotation's word digits, Beverland2022's psspcExternalRotation0: 900 KB of text)
   exhausts 16 GB when multiplied out.  The allocation check reads such a presence as 1 in a comparison
   (a stronger goal) and takes no fact from such a loop bound (a weaker context): fewer separations
   proved, never a wrong one.  `presence-cap` (off unless named): without it every presence is expanded. *)
let presence_cap = ref false

let small_presence ?(limit = 2000) (e : idx) : bool =
  (not !presence_cap)
  ||
  let n = ref 0 in
  let rec go e =
    incr n;
    !n <= limit
    &&
    match e with
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> go a && go b
    | Arr (_, a) | TableMax (_, a) -> go a
    | IfLt (a, b, c, d) -> go a && go b && go c && go d
    | _ -> true
  in
  go e

(* the product of two presences, read as 1 (present) when either or the product is too large *)
let presence_mul (a : idx) (b : idx) : idx =
  if small_presence a && small_presence b then
    let r = fold (Mul (a, b)) in
    if small_presence r then r else Lit 1
  else Lit 1

let reset () = presence_cap := false
