(* The prover, questions: is an expression at least another, equal to it, apart from it; and checks of each answer on sample points. *)

open Gexpr
open Prover_context
open Prover_facts
open Prover_polynomials

(* Prove `goal` in the context, splitting on at most `depth` nested subtractions.  `goal`
   returns the polynomials it compared when it fails. *)
let rec prove ?(depth = 8) (c : ctx) (goal : ctx -> bool * poly list) : bool =
  let ok, ps = goal c in
  ok
  ||
  if depth = 0 || out_of_fuel () then false
  else
    (* the two cases of a subtraction k = a -. b, each with k's value, so that a context fact
      that reads k is decided with it: a >= b + 1 and k = a - b, or b >= a and k = 0 *)
    (* (k's value only for a context atom: the goal is evaluated again in each case anyway, and
      every fact more in the context counts against the capped pool of products) *)
    let split ?(value = false) (k, (pa, pb)) =
      spend ();
      let d = psub pa pb and pk = patom k in
      let c1 = extend c (psub d (pconst 1)) and c2 = extend c (pneg d) in
      let c1 = if value then extend (extend c1 (psub pk d)) (psub d pk) else c1
      and c2 = if value then extend c2 (pneg pk) else c2 in
      prove ~depth:(depth - 1) c1 goal && prove ~depth:(depth - 1) c2 goal
    in
    (* nothing left to split in the goal: a subtraction of the context (a contradiction among
      the facts can hang on it), after the small values below *)
    let context_split () = match pick_key c.ge with Some kab -> split ~value:true kab | None -> false in
    match pick_key ps with
    | None -> (
        (* no subtraction left: an atom of the goal the context bounds by a small literal
          takes each of its values in turn *)
        let atoms =
          List.sort_uniq compare (List.concat_map (fun p -> Mono.fold (fun m _ acc -> m @ acc) p []) ps)
        in
        let bounded =
          List.find_map
            (fun a ->
              if List.mem_assoc a c.values then None
              else
                List.find_opt (fun k -> ge0 c (psub (pconst k) (patom a))) [ 1; 2; 3 ]
                |> Option.map (fun k -> (a, k)))
            atoms
        in
        match bounded with
        | None -> context_split ()
        | Some (a, k) ->
            spend ();
            List.for_all (fun v -> prove ~depth:(depth - 1) (fix c a v) goal) (List.init (k + 1) Fun.id)
            || context_split ())
    | Some kab -> split kab

(* Prover control (SYSC_PROVE_CHECK=1): every context-free verdict "proved" is evaluated at
   random small valuations; a counterexample is a bug of this module and stops the run. *)
let controls = ref 0

(* `Gexpr.idx_eval` with a step budget: a sum with an exponential bound is skipped. *)
let eval_bounded (env : string -> int) (e : idx) : int =
  let fuel = ref 200_000 in
  let rec go env e =
    decr fuel;
    if !fuel < 0 then failwith "budget";
    match e with
    | Lit n -> n
    | Var v -> env v
    | Add (a, b) -> checked_add (go env a) (go env b)
    | Sub (a, b) -> max 0 (go env a - go env b)
    | Mul (a, b) -> checked_mul (go env a) (go env b)
    | Pow (a, b) -> checked_pow (go env a) (go env b)
    | Div (a, b) ->
        let x = go env a and y = go env b in
        if y = 0 then failwith "division by zero" else x / y
    | Mod (a, b) ->
        let x = go env a and y = go env b in
        if y = 0 then failwith "remainder by zero" else x mod y
    | Arr (nm, i) -> env (Printf.sprintf "%s[%d]" nm (go env i))
    | TableMax (nm, bound) ->
        let upper = go env bound in
        if upper > 4096 then failwith "budget";
        let r = ref 0 in
        for i = 0 to upper - 1 do
          r := max !r (env (Printf.sprintf "%s[%d]" nm i))
        done;
        !r
    | Sum (w, n, b) ->
        let upper = go env n in
        if upper > 100_000 then failwith "budget";
        let r = ref 0 in
        for i = 0 to upper - 1 do
          r := checked_add !r (go (fun x -> if x = w then i else env x) b)
        done;
        !r
    | IfLt _ | RecBand _ -> failwith "no index image"
  in
  go env e

let control (what : string) (holds : int -> int -> bool) (a : idx) (b : idx) : unit =
  if Sys.getenv_opt "SYSC_PROVE_CHECK" = Some "1" then begin
    let rng = Random.State.make [| Hashtbl.hash (pp a); Hashtbl.hash (pp b) |] in
    for trial = 1 to 24 do
      let range = if trial <= 8 then 2 else if trial <= 16 then 4 else 9 in
      let memo = Hashtbl.create 16 in
      let env v =
        match Hashtbl.find_opt memo v with
        | Some x -> x
        | None ->
            let x = Random.State.int rng (range + 1) in
            Hashtbl.replace memo v x;
            x
      in
      match try Some (eval_bounded env a, eval_bounded env b) with _ -> None with
      | Some (x, y) ->
          incr controls;
          if not (holds x y) then begin
            Printf.eprintf "[prove] UNSOUND %s: %s versus %s evaluates to %d versus %d at %s\n%!" what (pp a)
              (pp b) x y
              (String.concat ", " (Hashtbl.fold (fun k v acc -> Printf.sprintf "%s=%d" k v :: acc) memo []));
            exit 3
          end
      | None -> ()
    done
  end

(* A valuation where a < b, among random small ones (a diagnostic for a goal that is not
   proved: a hit shows the goal is false, no hit shows nothing). *)
let sample_violation ?(trials = 200) (a : idx) (b : idx) : string option =
  let rng = Random.State.make [| Hashtbl.hash (pp a); Hashtbl.hash (pp b); 17 |] in
  let found = ref None and evaluated = ref 0 in
  (try
     for trial = 1 to trials do
       let range = if trial <= 50 then 2 else if trial <= 120 then 5 else 40 in
       let memo = Hashtbl.create 16 in
       let env v =
         match Hashtbl.find_opt memo v with
         | Some x -> x
         | None ->
             let x = Random.State.int rng (range + 1) in
             Hashtbl.replace memo v x;
             x
       in
       match try Some (eval_bounded env a, eval_bounded env b) with _ -> None with
       | Some (x, y) ->
           incr evaluated;
           if x < y then begin
             found :=
               Some
                 (Printf.sprintf "%d < %d at %s" x y
                    (String.concat ", "
                       (List.sort compare
                          (Hashtbl.fold (fun k v acc -> Printf.sprintf "%s=%d" k v :: acc) memo []))));
             raise Exit
           end
       | None -> ()
     done
   with Exit -> ());
  match !found with
  | Some m -> Some m
  | None -> if !evaluated = 0 then Some "no valuation could be evaluated" else None

(* a >= b at every valuation the context allows. *)
let geq ?depth ?ctx ?(retry = false) (a : idx) (b : idx) : bool =
  (* an attempt with the presences and remainders kept as atoms reads the goal afresh: a polynomial is
     memoized in its context, normalized as the attempt that put it there did (a caller's tier with
     `use_monus_facts` off met the polynomials its first tier memoized) *)
  let attempt ?(fresh = false) () =
    prove ?depth
      (match ctx with
      | Some c -> if fresh || not !use_monus_facts then { c with memo = Phys.create 64 } else c
      | None -> empty ())
      (fun c ->
        let d = psub (poly c a) (poly c b) in
        (ge0 c d, [ d ]))
  in
  let r =
    attempt ()
    (* a context-free goal not proved (or any, with [retry]): once more with the presences and the
       remainders kept as atoms *)
    || (ctx = None || retry)
       && !use_monus_facts
       &&
       (use_monus_facts := false;
        Fun.protect ~finally:(fun () -> use_monus_facts := true) (attempt ~fresh:true))
  in
  if r && ctx = None then control ">=" ( >= ) a b;
  r

let equal ?depth ?ctx (a : idx) (b : idx) : bool =
  a == b
  ||
  let r =
    prove ?depth
      (match ctx with Some c -> c | None -> empty ())
      (fun c ->
        let d = psub (poly c a) (poly c b) in
        (Mono.is_empty d || (ge0 c d && ge0 c (pneg d)), [ d ]))
  in
  if r && ctx = None then control "=" ( = ) a b;
  r

(* The context with more facts `a >= b`, each read in the empty context: a truncated subtraction of one fact
   is not resolved by another. *)
let assume (c : ctx) (facts : (idx * idx) list) : ctx =
  let c0 = empty () in
  List.fold_left (fun c (a, b) -> extend c (psub (poly c0 a) (poly c0 b))) c facts

(* The same, each fact read in the context of the ones before it. *)
let assume_in_turn (c : ctx) (facts : (idx * idx) list) : ctx =
  List.fold_left (fun c (a, b) -> extend c (psub (poly c a) (poly c b))) c facts

(* The context of these facts alone. *)
let context (facts : (idx * idx) list) : ctx = assume (empty ()) facts

(* `lo <= v <= hi - 1`, as facts *)
let in_range (v : string) (lo : idx) (hi : idx) : (idx * idx) list =
  [ (Var v, lo); (hi, Add (Var v, Lit 1)) ]

(* The context restricted to the facts over the goal's atoms only: fewer facts, so that the
   strong products (capped at 24 linear facts) still form when a unit carries many requires.
   Dropping facts only weakens the context.  `~touching:true` keeps the facts that name at least
   one of the goal's atoms instead (more facts, for a goal whose bound needs one more step). *)
let restrict ?(touching = false) (c : ctx) (es : idx list) : ctx =
  let goal = atoms_of (List.map (poly c) es) in
  let keep p =
    if touching then Hashtbl.fold (fun k () ok -> ok || Hashtbl.mem goal k) (atoms_of [ p ]) false
    else Hashtbl.fold (fun k () ok -> ok && Hashtbl.mem goal k) (atoms_of [ p ]) true
  in
  List.fold_left extend (empty ()) (List.rev (List.filter keep c.ge))

(* The quotients by non-literal divisors named by fresh variables (one quotient, one variable),
   for the goal and the facts of `order_facts` alike: an atom's key depends on the context its
   divisor is normalized in (a truncated exponent `lg - 1 - j` is exact under the loop's facts,
   an atom without them), so the facts would not meet the goal's atoms otherwise. *)
let quotient_abstract () : idx -> idx =
  let names : (idx * string) list ref = ref [] in
  let name e =
    match List.assoc_opt e !names with
    | Some x -> x
    | None ->
        let x = Printf.sprintf "rv_quot%d" (List.length !names) in
        names := (e, x) :: !names;
        x
  in
  let rec go (e : idx) : idx =
    match e with
    | Div (a, (Lit _ as b)) -> Div (go a, b)
    | Div (Lit 0, _) -> Lit 0 (* 0/d = 0 (Lean `Nat.zero_div`) *)
    | Div _ -> Var (name e)
    | Add (a, b) -> Add (go a, go b)
    | Sub (a, b) -> Sub (go a, go b)
    | Mul (a, b) -> Mul (go a, go b)
    | Mod (a, b) -> Mod (go a, go b)
    | Pow (a, b) -> Pow (go a, go b)
    | TableMax (t, b) -> TableMax (t, go b)
    | Arr (t, j) -> Arr (t, go j)
    | e -> e
  in
  fun e -> go (fold e)

(* Order facts about the quotients and prefix maxima the expressions read (a quotient by a
   non-literal divisor, such as n/2^s, is an atom the base facts say nothing of; the strong facts
   relate a prefix maximum to entries only), as pairs (big, small) through `abs`
   (`quotient_abstract`, the one the goal is read through):
   - x/d <= x (Lean `ProverFacts.quot_le_self`), and d*(x/d) <= x (`quot_mul_le`);
   - x/d1 <= x/d2 for one numerator where ctx proves d1 >= d2 >= 1 (`quot_anti`);
   - x1/d <= x2/d for one divisor where ctx and the facts above prove x2 >= x1 (`floor_mono`);
   - tablemax(t, b1) <= tablemax(t, b2) where they prove b2 >= b1 (`tableMaximum_mono`).
   The quotients' side conditions are proved with the strong facts (2^s >= 2 from s >= 1).  At most 12
   quotients and 12 prefix maxima are related (pairs grow as their square). *)
let order_facts ?(tables = true) ~(ctx : ctx) ~(abs : idx -> idx) (es : idx list) : (idx * idx) list =
  let divs = ref [] and tmaxs = ref [] in
  let rec go (e : idx) =
    match e with
    | Div (x, d) ->
        if not (List.mem e !divs) then divs := e :: !divs;
        go x;
        go d
    | TableMax (t, b) ->
        if not (List.mem (t, b) !tmaxs) then tmaxs := (t, b) :: !tmaxs;
        go b
    | Arr (_, j) -> go j
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Mod (a, b) | Pow (a, b) ->
        go a;
        go b
    | _ -> ()
  in
  List.iter (fun e -> go (fold e)) es;
  let divs = List.filter_map (function Div (x, d) -> Some (x, d) | _ -> None) !divs in
  let tmaxs = if tables then !tmaxs else [] in
  if (divs = [] && tmaxs = []) || List.length divs > 12 || List.length tmaxs > 12 then []
  else begin
    with_strong @@ fun () ->
    let ge c a b = try geq ~depth:4 ~ctx:c a b with _ -> false in
    let pair (a, b) = (abs a, abs b) in
    let self = List.concat_map (fun (x, d) -> [ pair (x, Div (x, d)); pair (x, Mul (d, Div (x, d))) ]) divs in
    let anti =
      List.concat_map
        (fun (x1, d1) ->
          List.filter_map
            (fun (x2, d2) ->
              if x1 = x2 && d1 <> d2 && ge ctx d1 d2 && ge ctx d2 (Lit 1) then
                Some (pair (Div (x2, d2), Div (x1, d1)))
              else None)
            divs)
        divs
    in
    let ctx' = assume_in_turn ctx (self @ anti) in
    let mono =
      List.concat_map
        (fun (x1, d1) ->
          List.filter_map
            (fun (x2, d2) ->
              if d1 = d2 && x1 <> x2 && ge ctx' (abs x2) (abs x1) then
                Some (pair (Div (x2, d2), Div (x1, d1)))
              else None)
            divs)
        divs
    in
    let ctx'' = assume_in_turn ctx' mono in
    (* (bounds are compared without the strong facts: linear in practice, and many pairs) *)
    let ge_plain c a b =
      strong := false;
      Fun.protect ~finally:(fun () -> strong := true) (fun () -> ge c a b)
    in
    let tables =
      List.concat_map
        (fun (t1, b1) ->
          List.filter_map
            (fun (t2, b2) ->
              if
                t1 = t2 && b1 <> b2
                && (Polynomial_forms.geq (abs b2) (abs b1) || ge_plain ctx'' (abs b2) (abs b1))
              then Some (pair (TableMax (t2, b2), TableMax (t1, b1)))
              else None)
            tmaxs)
        tmaxs
    in
    self @ anti @ mono @ tables
  end

(* Two sum bodies that evaluate apart at one valuation are never proved equal: a context-free
   "proved" holds at every valuation, the variables and the table entries arbitrary naturals (what
   the prover control above evaluates, SYSC_PROVE_CHECK).  A sum's class is looked up by comparing
   its body with every known body of its bound, and those comparisons are many and mostly apart (an
   LP24 lookup's L2 demand: 54,628 comparisons, none equal, 337 s of its 339 s).  A valuation where
   the two differ answers one at once, and the pair is remembered; any other pair goes to the
   prover.  Invariant: `eval_bounded` reads every operation as the prover does (truncated
   subtraction, floor division and remainder, a table entry or a variable any natural, a table
   maximum over the entries it names); a valuation it cannot evaluate (a division by zero, a
   budget, an overflow) decides nothing.  Were the two to disagree, a pair the prover proves equal
   could be answered apart: sound still, but a lost sharing that changes the listing. *)
let apart_pairs : (string * string, unit) Hashtbl.t = Hashtbl.create 1024

let apart (a : idx) (b : idx) : bool =
  let key = (pp a, pp b) in
  Hashtbl.mem apart_pairs key
  ||
  let rng = Random.State.make [| Hashtbl.hash key; 29 |] in
  let rec trial k =
    k <= 24
    && ((let range = if k <= 8 then 1 else if k <= 16 then 3 else 40 in
         let memo = Hashtbl.create 16 in
         let env v =
           match Hashtbl.find_opt memo v with
           | Some x -> x
           | None ->
               let x = Random.State.int rng (range + 1) in
               Hashtbl.replace memo v x;
               x
         in
         match (eval_bounded env a, eval_bounded env b) with x, y -> x <> y | exception _ -> false)
       || trial (k + 1))
  in
  let r = trial 1 in
  if r then Hashtbl.replace apart_pairs key ();
  r

let () = sum_bodies_equal := fun a b -> (not (apart a b)) && equal ~depth:6 a b

let () =
  aux_ge :=
    fun c facts a b ->
      let c0 = empty () in
      let c = List.fold_left (fun c (x, y) -> extend c (psub (poly c0 x) (poly c0 y))) c facts in
      prove ~depth:4 c (fun c ->
          let d = psub (poly c a) (poly c b) in
          (ge0 c d, [ d ]))

let reset () =
  controls := 0;
  Hashtbl.reset apart_pairs
