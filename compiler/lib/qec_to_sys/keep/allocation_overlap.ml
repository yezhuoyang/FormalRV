(* C5: the ancilla allocations of a placed unit never overlap. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Canonical_keys

(* C5: the ancilla allocations of a placed unit never overlap

   Read from the allocated program alone.  An allocation is a request `[base, base + n)`, the
   workspace of a magic request, the frame a call hands its callee (`[frame, frame + width)`,
   the width the callee declares), or the check ancillas of a round-helper call
   (`[abase, abase + |S|)`).

   Every statement gets an extent: candidate starts and candidate ends, each with a presence
   (0 where the statement allocates nothing there, as an empty loop).  Its allocations lie
   between the least present start and the greatest present end.  The checks, each proved
   for every valuation under the ranges of the enclosing loops (`Sysc_prove`):
   - two statements of one block are separated: every end of one is at most every start of
     the other, or one of the two candidates is absent.  Statements that surely allocate are
     compared in program order (each with the next); otherwise every pair is compared;
   - the trips of a loop are separated: every end of trip v is at most every start of trip
     v + 1; the loop's extent is then from its first trip's starts to its last trip's ends,
     present where the loop has a trip;
   - a unit's extent lies inside the frame it declares: `[rv_anc, rv_anc + width)`.
   The arms of a dispatch share one extent (one arm runs).  A loop of at most one trip has
   its trip's extent, present where it has the trip.

   With K5 (every group at one base) and C4b (every element below its group's width), two
   distinct live ancillas then have distinct addresses. *)

type extent = { starts : (idx * idx) list; ends : (idx * idx) list } (* (address, presence) *)

let nothing = { starts = []; ends = [] }

type c5_report = { mutable separations : int; mutable c5_open : string list }

let c5_skipped = "C5 was not run (SYSC_C5=off)"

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
   exhausts 16 GB when multiplied out.  C5 reads such a presence as 1 in a comparison (a stronger
   goal) and takes no fact from such a loop bound (a weaker context): fewer separations proved,
   never a wrong one. *)
(* `presence-cap` (off unless named; Sysc.compile_once): without it every presence is expanded *)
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

(* `point-checks` (off unless named): C5's obligations the symbolic proof
   leaves open are decided at the parameter point.  Sysc.compile_once sets [point_env] to each
   unit's environment there: its formals over the instances called at the point (Sysc_box), then the
   program's parameters.  [c5_point_proved] counts the separations so proved: they hold at the
   point, not at every parameter value. *)
let point_env : (string -> Sysc_box.env option) ref = ref (fun _ -> None)
let c5_point_proved = ref 0
let c6_point_proved = ref 0

(* A unit's environment at the point as a substitution of the names with one value (a formal first,
   then a program parameter of that name) and the bounds of the names with a range, as facts `a >= b` *)
let point_subst (env : Sysc_box.env) : (idx -> idx) * (idx * idx) list =
  let env = List.fold_left (fun acc (x, i) -> if List.mem_assoc x acc then acc else (x, i) :: acc) [] env in
  let one = List.filter_map (fun (x, (lo, hi)) -> if hi = Some lo then Some (x, Lit lo) else None) env in
  let ranged =
    List.concat_map
      (fun (x, (lo, hi)) ->
        if hi = Some lo then []
        else (Var x, Lit lo) :: (match hi with Some h -> [ (Lit h, Var x) ] | None -> []))
      env
  in
  ((fun x -> if one = [] then x else fold (subst_idx one x)), ranged)

(* the prover's context of facts `a >= b` *)
let ctx_of_facts (facts : (idx * idx) list) : Sysc_prove.ctx =
  let c0 = Sysc_prove.empty () in
  List.fold_left
    (fun c (a, b) -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 b)))
    c0 facts

let c5 ~(helper_width : int) ~(width_of : string -> idx option) ~(formals_of : string -> string list)
    ~(framed : string -> bool) ?(requires : Requires.t = []) (rep : c5_report) (u : unit_) : extent =
  let where = u.uname in
  (* the facts at hand: the unit's carried precondition (its unconditional comparisons), then
     the loop ranges around the statement, lo <= v <= hi - 1 for each binder *)
  let c0 = Sysc_prove.empty () in
  let pre =
    List.fold_left
      (fun c (cl : Requires.clause) ->
        match cl with
        | { Requires.qvars = []; premise = []; disj = [ a ] } -> (
            let x = Sysc_prove.poly c0 a.Requires.lhs and y = Sysc_prove.poly c0 a.Requires.rhs in
            match a.Requires.rel with
            | Requires.Lt -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.psub y x) (Sysc_prove.pconst 1))
            | Requires.Le -> Sysc_prove.extend c (Sysc_prove.psub y x)
            | Requires.Eq ->
                Sysc_prove.extend (Sysc_prove.extend c (Sysc_prove.psub y x)) (Sysc_prove.psub x y)
            | Requires.Ne -> c)
        | _ -> c)
      c0 requires
  in
  let ctx = ref pre in
  (* the same facts as expressions, `a >= b`, so that a change of variable can be applied to
     them (the presence attempt below) *)
  let pre_src =
    List.concat_map
      (fun (cl : Requires.clause) ->
        match cl with
        | { Requires.qvars = []; premise = []; disj = [ a ] } -> (
            let x = a.Requires.lhs and y = a.Requires.rhs in
            match a.Requires.rel with
            | Requires.Lt -> [ (y, Add (x, Lit 1)) ]
            | Requires.Le -> [ (y, x) ]
            | Requires.Eq -> [ (y, x); (x, y) ]
            | Requires.Ne -> [])
        | _ -> [])
      requires
  in
  let src = ref pre_src in
  let inside (type a) (v : string) (lo : idx) (hi : idx) (k : unit -> a) : a =
    let saved = !ctx and saved_src = !src in
    let c0 = Sysc_prove.empty () in
    let pv = Sysc_prove.poly c0 (Var v) in
    (* a bound too large to multiply out (a word digit's presence: 300 KB) gives no fact: the
       range is then weaker, never wrong *)
    let lo_ok = small_presence lo and hi_ok = small_presence hi in
    let c = if lo_ok then Sysc_prove.extend saved (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)) else saved in
    ctx :=
      if hi_ok then
        Sysc_prove.extend c
          (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1))
      else c;
    src :=
      (if lo_ok then [ (Var v, lo) ] else [])
      @ (if hi_ok then [ (hi, Add (Var v, Lit 1)) ] else [])
      @ saved_src;
    Fun.protect
      ~finally:(fun () ->
        ctx := saved;
        src := saved_src)
      k
  in
  (* e <= s, or one of the two candidates is absent *)
  let attempt (e, pe) (s, ps) =
    (* every truncated subtraction kept as a natural atom first: positivity is then often
         visible monomial by monomial, before exact differences hide it *)
    Polynomial_forms.geq s e || Sysc_prove.geq ~ctx:!ctx s e
    || (not (fold pe = Lit 1 && fold ps = Lit 1))
       && small_presence pe && small_presence ps
       && Sysc_prove.equal ~ctx:!ctx (Mul (Mul (pe, ps), Sub (e, s))) (Lit 0)
  in
  (* plainly, then with the costly facts (powers of two, products of facts) *)
  let le (e : idx * idx) (s : idx * idx) : bool =
    (* a presence too large to multiply out is read as 1: "e <= s" outright is the stronger
       goal, so a proof of it proves the comparison where both are present *)
    let e = if small_presence (snd e) then e else (fst e, Lit 1)
    and s = if small_presence (snd s) then s else (fst s, Lit 1) in
    attempt e s
    || (Sysc_prove.strong := true;
        Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> attempt e s))
    || ((* only where both allocations are present: the arguments of their presences at least 1
          (a presence `1 - (1 - x)` is x >= 1), as facts *)
        let ex, pe = e
        and sx, ps = s in
        small_presence pe && small_presence ps
        &&
        let rec args acc p =
          match fold p with
          | Mul (a, b) -> args (args acc a) b
          | Sub (Lit 1, Sub (Lit 1, x)) -> x :: acc
          | _ -> acc
        in
        match args (args [] pe) ps with
        | xs ->
            let saved = !ctx in
            let c0 = Sysc_prove.empty () in
            (* a variable y >= 1 is read as y + 1, in the goal and in every fact of the context
               alike (a change of variable over the naturals, so that `y - 1` is exact and
               2^(y - 1) a power the prover relates to 2^y without the strong facts); any other
               argument is added as a fact *)
            let shift =
              List.sort_uniq compare (List.filter_map (function Var y -> Some y | _ -> None) xs)
            in
            (* `1 - y >= 1` for a variable y is y = 0 *)
            let zero =
              List.sort_uniq compare
                (List.filter_map
                   (fun x ->
                     match fold x with Sub (Lit 1, Var y) when not (List.mem y shift) -> Some y | _ -> None)
                   xs)
            in
            let sh =
              List.map (fun y -> (y, Add (Var y, Lit 1))) shift @ List.map (fun y -> (y, Lit 0)) zero
            in
            let sub e = if sh = [] then e else fold (subst_idx sh e) in
            let ex = sub ex and sx = sub sx in
            let base =
              if sh = [] then saved
              else
                List.fold_left
                  (fun c (a, b) ->
                    Sysc_prove.extend c
                      (Sysc_prove.psub (Sysc_prove.poly c0 (sub a)) (Sysc_prove.poly c0 (sub b))))
                  c0 !src
            in
            (* every power of two of the goal is at least 1 and at least its exponent plus 1
               (facts the strong section also has, needed here when it is off;
               Lean `ProverFacts.pow_pos'`, `pow_ge_succ`) *)
            let rec pows acc e =
              match e with
              | Pow (Lit 2, _) -> e :: acc
              | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> pows (pows acc a) b
              | _ -> acc
            in
            let base =
              List.fold_left
                (fun c pw ->
                  let c =
                    Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 pw) (Sysc_prove.pconst 1))
                  in
                  match pw with
                  | Pow (_, x) ->
                      Sysc_prove.extend c
                        (Sysc_prove.psub (Sysc_prove.poly c0 pw)
                           (Sysc_prove.padd (Sysc_prove.poly c0 x) (Sysc_prove.pconst 1)))
                  | _ -> c)
                base
                (List.sort_uniq compare (pows (pows [] ex) sx))
            in
            ctx :=
              List.fold_left
                (fun c x ->
                  match fold x with
                  | Var y when List.mem y shift -> c
                  | Sub (Lit 1, Var y) when List.mem y zero -> c
                  | _ ->
                      Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 (sub x)) (Sysc_prove.pconst 1)))
                base xs;
            Fun.protect
              ~finally:(fun () -> ctx := saved)
              (fun () ->
                Polynomial_forms.geq sx ex || Sysc_prove.geq ~ctx:!ctx sx ex
                || (Sysc_prove.strong := true;
                    Fun.protect
                      ~finally:(fun () -> Sysc_prove.strong := false)
                      (fun () -> Sysc_prove.geq ~ctx:!ctx sx ex))
                (* with the order facts about the goal's quotients by non-literal divisors and its
                 prefix maxima (F64: a callee width n/2^s - 1 against a stride n/2 - 1 needs
                 n/2^s <= n/2 for s >= 1) *)
                ||
                (* the quotients named alike in the facts and the goal *)
                let abs = Sysc_prove.quotient_abstract () in
                (* the context rebuilt from the facts' expressions read through `abs`, like the
                     goal (the carried requires and the loop ranges, the presences >= 1) *)
                let facts =
                  List.map (fun (a, b) -> (abs (sub a), abs (sub b))) !src
                  @ List.filter_map
                      (fun x ->
                        match fold x with
                        | Var y when List.mem y shift -> None
                        | Sub (Lit 1, Var y) when List.mem y zero -> None
                        | _ -> Some (abs (sub x), Lit 1))
                      xs
                in
                (* two readings of the facts: each in the context of the ones before it (an atom
                     whose operand is a truncated subtraction, a prefix maximum's bound
                     `p - nA*q`, is then keyed as in the goal), or each on its own (a truncated
                     subtraction kept as an atom, as the goal's own splits read it) *)
                (* (and, third, this attempt's own context, its facts as they were read, with
                     the powers-of-two facts, with the quotients' facts only and the strong
                     facts over the whole context, for a goal without prefix maxima: with them
                     that is slow (cxIQFTRead, 27 s -> 142 s, nothing more proved) *)
                let attempt ?base grow =
                  let third = base <> None in
                  let read c l =
                    List.fold_left
                      (fun c (a, b) ->
                        let r = if grow then c else c0 in
                        Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly r a) (Sysc_prove.poly r b)))
                      c l
                  in
                  let base = match base with Some b -> b | None -> read c0 facts in
                  let qf = Sysc_prove.order_facts ~tables:(not third) ~ctx:base ~abs [ sx; ex ] in
                  qf <> []
                  &&
                  let c = read base qf in
                  let sx = abs sx and ex = abs ex in
                  (* plainly, then with the strong facts over the goal's atoms only: the strong
                        products' cap is then not spent on unrelated requires, and the attempt
                        stays cheap (the strong facts over the whole context are not tried) *)
                  Sysc_prove.geq ~ctx:c sx ex
                  ||
                  let c = if third then c else Sysc_prove.restrict c [ sx; ex ] in
                  Sysc_prove.geq ~ctx:c sx ex
                  ||
                  (Sysc_prove.strong := true;
                   Fun.protect
                     ~finally:(fun () -> Sysc_prove.strong := false)
                     (fun () -> Sysc_prove.geq ~ctx:c sx ex))
                in
                let rec has_tmax (e : idx) =
                  match e with
                  | TableMax _ -> true
                  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
                      has_tmax a || has_tmax b
                  | _ -> false
                in
                attempt true || attempt false
                || ((not (has_tmax (fold ex) || has_tmax (fold sx))) && attempt ~base:!ctx false)))
    ||
    (* the end with its presences at 1 and the start with its presences at 0: a stronger,
          often linear goal when the presences only make the prover split too deep *)
    let ex, pe = e and sx, ps = s in
    let ex' = fold (bound_presences ~upper:true ex) and sx' = fold (bound_presences ~upper:false sx) in
    (ex' <> fold ex || sx' <> fold sx)
    && (Polynomial_forms.geq sx' ex' || Sysc_prove.geq ~ctx:!ctx sx' ex'
       || (not (fold pe = Lit 1 && fold ps = Lit 1))
          && small_presence pe && small_presence ps
          && Sysc_prove.equal ~ctx:!ctx (Mul (Mul (pe, ps), Sub (ex', sx'))) (Lit 0))
  in
  (* `point-checks`: [f sub] with every fact of the context rewritten by [sub], which replaces each
     name with one value in the unit's environment at the point by that value (a formal first, then
     a program parameter of that name); a name with a range adds its bounds as facts *)
  let at_point = !point_env u.uname in
  let with_point (f : (idx -> idx) -> bool) : bool =
    match at_point with
    | None -> false
    | Some env ->
        let sub, ranged = point_subst env in
        let saved = !ctx and saved_src = !src in
        let facts = List.map (fun (a, b) -> (sub a, sub b)) saved_src @ ranged in
        ctx := ctx_of_facts facts;
        src := facts;
        let r =
          Fun.protect
            ~finally:(fun () ->
              ctx := saved;
              src := saved_src)
            (fun () -> f sub)
        in
        if r then incr c5_point_proved;
        r
  in
  let sub_extent sub (x : extent) : extent =
    {
      starts = List.map (fun (a, p) -> (sub a, sub p)) x.starts;
      ends = List.map (fun (a, p) -> (sub a, sub p)) x.ends;
    }
  in
  let before (a : extent) (b : extent) : bool =
    List.for_all (fun e -> List.for_all (fun s -> le e s) b.starts) a.ends
  in
  let sure (x : extent) = List.for_all (fun (_, p) -> fold p = Lit 1) (x.starts @ x.ends) in
  (* the first of each (end, presence) by canonical keys, in order (keys computed once each) *)
  let dedup l =
    let seen = Hashtbl.create 16 in
    List.filter
      (fun (x, p) ->
        let k = (ck x, ck p) in
        if Hashtbl.mem seen k then false
        else (
          Hashtbl.replace seen k ();
          true))
      l
  in
  (* Of the ends that differ by a literal at every valuation and have the same presence, only the
     largest bounds the others (both are present together, the others never later); of such
     starts only the smallest.  A trip comparison of every end with every next start then
     compares the bounding ones only (a loop body of a lookup has hundreds of each). *)
  let prune (x : extent) : extent =
    let pick better l =
      let best = Hashtbl.create 16 and order = ref [] in
      List.iter
        (fun (e, p) ->
          let terms, c = Exact_forms.exact (fold e) in
          let k = (ck p, List.sort compare terms) in
          match Hashtbl.find_opt best k with
          | None ->
              Hashtbl.replace best k (c, (e, p));
              order := k :: !order
          | Some (c0, _) -> if better c c0 then Hashtbl.replace best k (c, (e, p)))
        l;
      List.rev_map (fun k -> snd (Hashtbl.find best k)) !order
    in
    { starts = pick (fun c c0 -> c < c0) x.starts; ends = pick (fun c c0 -> c > c0) x.ends }
  in
  let join_all (xs : extent list) =
    {
      starts = dedup (List.concat_map (fun x -> x.starts) xs);
      ends = dedup (List.concat_map (fun x -> x.ends) xs);
    }
  in
  let band (b : idx) (n : idx) = { starts = [ (fold b, Lit 1) ]; ends = [ (fold (Add (b, n)), Lit 1) ] } in
  let show l = String.concat " | " (List.map (fun (e, _) -> pp (fold e)) l) in
  let rec go (p : prog) : extent =
    match p with
    | Skip | Def _ | IDef _ -> nothing
    | Op (ReqA (b, n, _)) -> band b n
    | Op (Magic (_, _, (QA first :: _ as work))) -> band first (Lit (List.length work))
    | Op _ -> nothing
    | Call (n, args) ->
        if n = Expand_env.round_data || n = Expand_env.round_port then (
          match args with
          | [ _; abase; _ ] -> band abase (Lit helper_width)
          | _ ->
              rep.c5_open <- (where ^ ": a round-helper call without three arguments") :: rep.c5_open;
              nothing)
        else if framed n then begin
          let k = List.length args in
          match width_of n with
          | Some w when k >= 3 ->
              let frame = List.nth args (k - 3) in
              let fs = formals_of n in
              let w = if List.length fs = k then fold (subst_idx (List.combine fs args) w) else w in
              band frame w
          | _ ->
              rep.c5_open <-
                Printf.sprintf "%s: the call of `%s` has no declared ancilla width" where n :: rep.c5_open;
              nothing
        end
        else nothing
    | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (sel, alts) ->
        (* an arm allocates only where the dispatch selects it: its extent weighted by that
           condition (a recursion's step and base case are told apart) *)
        let arm_presence j =
          match (fold sel, j) with
          | Sub (Lit 1, Sub (Lit 1, x)), 1 -> Sub (Lit 1, Sub (Lit 1, x))
          | Sub (Lit 1, Sub (Lit 1, x)), 0 -> Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x)))
          | _ -> Qec_ast.idx_equal sel (Lit j)
        in
        (* one join of all arms (the same first occurrences, in order, as joining them one by one) *)
        join_all
          (List.map
             (fun (j, b) ->
               let x = go b in
               let w = arm_presence j in
               let weigh l = List.map (fun (e, p) -> (e, presence_mul w p)) l in
               { starts = weigh x.starts; ends = weigh x.ends })
             alts)
    | For (v, lo, hi, b) ->
        let x = prune (inside v lo hi (fun () -> go b)) in
        if x.starts = [] then nothing
        else begin
          let at k e = fold (subst_idx [ (v, k) ] e) in
          let pat k p = if small_presence p then at k p else Lit 1 in
          let count = fold (Sub (hi, lo)) in
          if at_most_one lo hi then
            {
              starts = List.map (fun (s, p) -> (at lo s, presence_mul count (pat lo p))) x.starts;
              ends = List.map (fun (e, p) -> (at lo e, presence_mul count (pat lo p))) x.ends;
            }
          else begin
            let next = Add (Var v, Lit 1) in
            let ok =
              inside v lo hi (fun () ->
                  List.for_all
                    (fun (e, pe) -> List.for_all (fun (s, ps) -> le (e, pe) (at next s, at next ps)) x.starts)
                    x.ends)
              (* counted from zero: v = v' + lo with 0 <= v' < hi - lo (a change of variable
                 over the naturals), so that `v - lo` and its kin are exact *)
              || (fold lo <> Lit 0
                 && (not (Gexpr.mentions v lo))
                 &&
                 let sh e = fold (subst_idx [ (v, Add (Var v, lo)) ] e) in
                 inside v (Lit 0)
                   (fold (Sub (hi, lo)))
                   (fun () ->
                     List.for_all
                       (fun (e, pe) ->
                         List.for_all
                           (fun (s, ps) -> le (sh e, sh pe) (sh (at next s), sh (at next ps)))
                           x.starts)
                       x.ends))
              (* `point-checks`: the same at the parameter point *)
              || with_point (fun sub ->
                     inside v (sub lo) (sub hi) (fun () ->
                         List.for_all
                           (fun (e, pe) ->
                             List.for_all
                               (fun (s, ps) -> le (sub e, sub pe) (sub (at next s), sub (at next ps)))
                               x.starts)
                           x.ends))
            in
            if ok then rep.separations <- rep.separations + 1
            else begin
              rep.c5_open <-
                Printf.sprintf
                  "%s: the trips of the loop over `%s` are not proved separated (ends %s; next starts %s)"
                  where v (show x.ends)
                  (show (List.map (fun (s, p) -> (at next s, p)) x.starts))
                :: rep.c5_open
            end;
            (* present where the loop has a trip *)
            let some = fold (Sub (Lit 1, Sub (Lit 1, count))) in
            let last = fold (Sub (hi, Lit 1)) in
            {
              starts = List.map (fun (s, p) -> (at lo s, presence_mul some (pat lo p))) x.starts;
              ends = List.map (fun (e, p) -> (at last e, presence_mul some (pat last p))) x.ends;
            }
          end
        end
    | Seq _ -> (
        let xs = List.filter (fun x -> x.starts <> []) (List.map go (items p)) in
        match xs with
        | [] -> nothing
        | [ x ] -> x
        | first :: _ ->
            let rec chain = function a :: (b :: _ as rest) -> before a b && chain rest | _ -> true in
            if List.for_all sure xs && chain xs then begin
              rep.separations <- rep.separations + List.length xs - 1;
              { starts = first.starts; ends = (List.nth xs (List.length xs - 1)).ends }
            end
            else begin
              let arr = Array.of_list xs in
              let n = Array.length arr in
              if n > 600 then
                rep.c5_open <-
                  Printf.sprintf "%s: a block of %d allocations is not in increasing order" where n
                  :: rep.c5_open
              else begin
                (* through a hub: an item surely present whose every start is at most its every
                    end.  Item i before hub k and hub k before item j put i before j wherever both
                    are present (E_i <= S_k <= E_k <= S_j); one comparison per neighbour instead of
                    one per pair.  A pair not ordered so is compared directly, both ways. *)
                let hub =
                  Array.map
                    (fun x ->
                      sure x
                      && List.for_all
                           (fun (s, _) -> List.for_all (fun (e, _) -> le (s, Lit 1) (e, Lit 1)) x.ends)
                           x.starts)
                    arr
                in
                let memo = Hashtbl.create 64 in
                let rec ordered i j =
                  match Hashtbl.find_opt memo (i, j) with
                  | Some r -> r
                  | None ->
                      let rec first_hub k =
                        if k >= j then None else if hub.(k) then Some k else first_hub (k + 1)
                      in
                      let r =
                        match first_hub (i + 1) with
                        | Some k -> (ordered i k && ordered k j) || before arr.(i) arr.(j)
                        | None -> before arr.(i) arr.(j)
                      in
                      Hashtbl.replace memo (i, j) r;
                      r
                in
                for i = 0 to n - 1 do
                  for j = i + 1 to n - 1 do
                    if
                      ordered i j
                      || before arr.(j) arr.(i)
                      || with_point (fun sub ->
                             let a = sub_extent sub arr.(i) and b = sub_extent sub arr.(j) in
                             before a b || before b a)
                    then rep.separations <- rep.separations + 1
                    else begin
                      let a = arr.(i) and b = arr.(j) in
                      rep.c5_open <-
                        Printf.sprintf "%s: two allocations are not proved separated: [%s, %s) and [%s, %s)"
                          where (show a.starts) (show a.ends) (show b.starts) (show b.ends)
                        :: rep.c5_open
                    end
                  done
                done
              end;
              join_all xs
            end)
  in
  (* `SYSC_C5=off` (a long paper compile): not run, and said so once *)
  (* SYSC_C5_UNITS=a,b (development): only these units are checked *)
  if
    match Sys.getenv_opt "SYSC_C5_UNITS" with
    | Some l -> not (List.mem u.uname (String.split_on_char ',' l))
    | None -> false
  then nothing
  else if Sys.getenv_opt "SYSC_C5" = Some "off" then begin
    if not (List.mem c5_skipped rep.c5_open) then rep.c5_open <- c5_skipped :: rep.c5_open;
    nothing
  end
  else
    let x = go u.ubody in
    (* inside the frame the unit declares *)
    (match width_of u.uname with
    | Some w when framed u.uname || u.uprogram ->
        let origin = if u.uprogram then Lit 0 else Var Sysc_alloc.frame_anc in
        List.iter
          (fun s ->
            if le (origin, Lit 1) s then rep.separations <- rep.separations + 1
            else
              rep.c5_open <-
                Printf.sprintf "%s: an allocation at %s is not proved at or above the frame of the unit" where
                  (pp (fold (fst s)))
                :: rep.c5_open)
          x.starts;
        (* the width's factors (a power of two times a sum of parameters) need a product of a
          fact and an atom: the strong facts, (few comparisons) *)
        let le_width e s =
          le e s
          ||
          (Sysc_prove.strong := true;
           Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> attempt e s))
        in
        List.iter
          (fun e ->
            if
              le_width e (fold (Add (origin, w)), Lit 1)
              || with_point (fun sub ->
                     le_width (sub (fst e), sub (snd e)) (sub (fold (Add (origin, w))), Lit 1))
            then rep.separations <- rep.separations + 1
            else begin
              rep.c5_open <-
                Printf.sprintf "%s: an allocation ending at %s is not proved inside the declared width %s"
                  where
                  (pp (fold (fst e)))
                  (pp (fold w))
                :: rep.c5_open
            end)
          x.ends
    | _ -> ());
    x

let reset () =
  presence_cap := false;
  (point_env := fun _ -> None);
  c5_point_proved := 0;
  c6_point_proved := 0
