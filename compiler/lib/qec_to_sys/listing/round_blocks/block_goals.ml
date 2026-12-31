(* The goals `a >= b` of the round-block check (L2b), put to the prover in tiers: the cheap attempts first. *)

open Gexpr
open Listing_walk

type goal = Sysc_prove.ctx * idx * idx (* a >= b, in a context *)
type clock = { mutable times : int; mutable seconds : float }

type t = {
  none : Sysc_prove.ctx; (* the context without facts, told from the others by identity *)
  contexts : clock; (* SYSC_L2B_STATS: contexts built, attempts per tier and per kind *)
  per_tier : clock array;
  per_kind : (string, clock) Hashtbl.t;
}

let clock () = { times = 0; seconds = 0.0 }

let create () : t =
  {
    none = Sysc_prove.empty ();
    contexts = clock ();
    per_tier = Array.init 3 (fun _ -> clock ());
    per_kind = Hashtbl.create 16;
  }

let timed (c : clock) f =
  let t0 = Unix.gettimeofday () in
  c.times <- c.times + 1;
  Fun.protect ~finally:(fun () -> c.seconds <- c.seconds +. Unix.gettimeofday () -. t0) f

(* one attempt, timed under its kind *)
let kind (p : t) (name : string) (attempt : unit -> bool) : bool =
  let c =
    match Hashtbl.find_opt p.per_kind name with
    | Some c -> c
    | None ->
        let c = clock () in
        Hashtbl.replace p.per_kind name c;
        c
  in
  timed c attempt

let print_stats (p : t) =
  let of_tier k =
    let c = p.per_tier.(k) in
    Printf.sprintf "tier %d: %d (%.1f s)" k c.times c.seconds
  in
  Printf.eprintf "[l2b stats] contexts %d (%.1f s); %s\n%!" p.contexts.times p.contexts.seconds
    (String.concat ", " (List.init (Array.length p.per_tier) of_tier));
  Hashtbl.fold (fun k c acc -> (k, c.times, c.seconds) :: acc) p.per_kind []
  |> List.sort compare
  |> List.iter (fun (k, n, s) -> Printf.eprintf "[l2b stats]   %-28s %6d  %8.1f s\n%!" k n s)

(* The facts a >= b as a context: their normal forms in the empty context, and again in that context (where a
   subtraction the facts decide is exact, as it is in a goal); every fact of the second kind holds wherever the first
   ones do.  [again]: one more reading of the facts under the context so far (a fact about `(a - b) - c` is exact only
   under a context that already reads the fact deciding `a - b` exactly). *)
let context ?(again = false) (p : t) (facts : (idx * idx) list) : Sysc_prove.ctx =
  timed p.contexts @@ fun () ->
  let seen = Hashtbl.create 16 in
  let add c p =
    let k = Sysc_prove.pkey p in
    if Sysc_prove.nonneg p || Hashtbl.mem seen k then c
    else (
      Hashtbl.replace seen k ();
      Sysc_prove.extend c p)
  in
  let under base c =
    List.fold_left
      (fun c (a, b) -> add c (Sysc_prove.psub (Sysc_prove.poly base a) (Sysc_prove.poly base b)))
      c facts
  in
  let c1 = under p.none p.none in
  let c2 = under c1 c1 in
  if again then under c2 c2 else c2

let with_flag (r : bool ref) (v : bool) (k : unit -> bool) =
  let saved = !r in
  r := v;
  Fun.protect ~finally:(fun () -> r := saved) k

(* the normal form of a - b without facts *)
let difference (p : t) (a : idx) (b : idx) =
  Sysc_prove.psub (Sysc_prove.poly p.none a) (Sysc_prove.poly p.none b)

(* a - b a literal >= 0: as exact linear forms, or as the prover's normal forms in the empty
   context (which identify sums and products the printer spells differently) *)
let lit_ge (p : t) (a : idx) (b : idx) : bool =
  match lit_diff a b with
  | Some d -> d >= 0
  | None ->
      let d = difference p a b in
      Sysc_prove.Mono.for_all (fun m _ -> m = []) d && Sysc_prove.nonneg d

(* a >= b with no proof search: the normal form of a - b has no negative coefficient (every
   atom is a natural number) *)
let plain_ge (p : t) (a : idx) (b : idx) : bool = lit_ge p a b || Sysc_prove.nonneg (difference p a b)

(* a literal lower bound of an expression: the constant of its normal form when no
   coefficient is negative (every atom is a natural number) *)
let lower (p : t) (e : idx) : int =
  let e = Sysc_prove.poly p.none (fold e) in
  if Sysc_prove.nonneg e then Option.value ~default:0 (Sysc_prove.Mono.find_opt [] e) else 0

(* the costly facts only for a small goal without sums (their nested proofs grow with the
   sums' bodies: a time over table-driven trips) *)
let small (p : t) (a : idx) (b : idx) : bool =
  let d = difference p a b in
  Sysc_prove.Mono.cardinal d <= 16
  && Sysc_prove.Mono.for_all
       (fun m _ -> List.for_all (fun k -> not (String.length k > 4 && String.sub k 0 4 = "{sum")) m)
       d

let rec reads_pow (e : idx) : bool =
  match e with
  | Pow _ -> true
  | Lit _ | Var _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> reads_pow a || reads_pow b
  | Arr (_, a) | TableMax (_, a) -> reads_pow a
  | IfLt (a, b, c, d) -> reads_pow a || reads_pow b || reads_pow c || reads_pow d
  | RecBand (a, b, c) -> reads_pow a || reads_pow b || reads_pow c
  | Sum (_, n, b) -> reads_pow n || reads_pow b

(* a >= b in a context, by tiers: the prover, plainly; then with every truncated subtraction
   kept a natural atom; then with its costly facts, and for a goal that reads a power of two
   once more with a fact times `2^e - 1` (`Sysc_prove.pow_products`: blocks laid out in k rows
   of `2^(k-1) - 1`, Gidney2025's `powerProductRelease`).  In the empty context, the prover's
   own retry *)
let tiers (p : t) (c : Sysc_prove.ctx) : (idx -> idx -> bool) list =
  if c == p.none then
    [
      (fun a b -> Sysc_prove.geq a b);
      (fun a b -> small p a b && with_flag Sysc_prove.strong true (fun () -> Sysc_prove.geq a b));
    ]
  else
    [
      (fun a b -> Sysc_prove.geq ~ctx:c a b);
      (fun a b -> with_flag Sysc_prove.use_monus_facts false (fun () -> Sysc_prove.geq ~ctx:c a b));
      (fun a b ->
        small p a b
        && with_flag Sysc_prove.strong true (fun () ->
               Sysc_prove.geq ~ctx:c a b
               || (reads_pow a || reads_pow b)
                  && with_flag Sysc_prove.pow_products true (fun () -> Sysc_prove.geq ~ctx:c a b)));
    ]

(* one of the goals, each in its context, at tier k *)
let run (p : t) (goals : goal list) (k : int) : bool =
  List.exists
    (fun (c, a, b) ->
      match List.nth_opt (tiers p c) k with
      | Some prove -> timed p.per_tier.(k) (fun () -> prove a b)
      | None -> false)
    goals

let any_geq (p : t) (goals : goal list) : bool =
  List.exists (fun (_, a, b) -> lit_ge p a b) goals || List.exists (run p goals) [ 0; 1; 2 ]

(* a >= b in the context, else at every valuation (a fact the context adds can decide a subtraction into a form the
   prover relates less well: `2^(d - 1 + 1)` against `2*2^(d - 1)` where d >= 1) *)
let geq (p : t) (ctx : Sysc_prove.ctx) (a : idx) (b : idx) : bool =
  any_geq p [ (ctx, a, b) ] || (ctx != p.none && any_geq p [ (p.none, a, b) ])

(* the cheap attempts on a disjunction of goals *)
let quick (p : t) (goals : goal list) : bool =
  List.exists (fun (_, a, b) -> lit_ge p a b) goals || run p goals 0

(* the same, and which goal it proved (the same goals are put, in the same order) *)
let quick_which (p : t) (goals : goal list) : int option =
  let find f =
    let rec go i = function [] -> None | g :: r -> if f g then Some i else go (i + 1) r in
    go 0 goals
  in
  match find (fun (_, a, b) -> lit_ge p a b) with Some i -> Some i | None -> find (fun g -> run p [ g ] 0)

(* the costly attempts, in the full context and in the loops' facts alone (a smaller pool, within which the prover
   multiplies facts by atoms: `d*2^k >= 2^k` from d >= 1) *)
let deep (p : t) (goals : Sysc_prove.ctx -> goal list) (ctx : Sysc_prove.ctx) (lean : Sysc_prove.ctx Lazy.t) :
    bool =
  run p (goals ctx) 1
  || (let l = goals (Lazy.force lean) in
      run p l 0 || run p l 1 || run p l 2)
  || run p (goals ctx) 2

(* a - b = n * P at every valuation the context allows, or at every valuation; P an integer polynomial *)
let congruent (p : t) (ctx : Sysc_prove.ctx) (n : int) (a : idx) (b : idx) : bool =
  let a = fold a and b = fold b in
  let under c =
    (match lit_diff a b with Some d -> d mod n = 0 | None -> false)
    || Sysc_prove.prove ~depth:4 c (fun c ->
           let d = Sysc_prove.psub (Sysc_prove.poly c a) (Sysc_prove.poly c b) in
           (Sysc_prove.Mono.for_all (fun _ k -> k mod n = 0) d, [ d ]))
  in
  under ctx || (ctx != p.none && under p.none)

(* two expressions equal at every valuation: folded to one literal, or by the prover *)
let same (a : idx) (b : idx) : bool =
  (match lit_diff (fold a) (fold b) with Some d -> d = 0 | None -> false) || Sysc_prove.equal a b
