(* C6, dependences between the trips of a loop (F32). *)

open Gexpr
module S = Sys_ast
open Canonical_keys
open Operation_keys
open Scope_order

(* C6, dependences between the trips of a loop (F32)

   C6 dependences compare the operations of one scope in program order.  A loop whose trips
   overlap in time (a period below its trip's span: `pipeline-loops`, and the options built on
   it) also needs every operation of trip v to end before a conflicting operation of a later
   trip v + d starts: end_x <= d * per + start_y, for every pair on a common cell with one
   writing.  This check reads the listing alone.  A cell's address is linear in the loop
   index (`exact` form); trip v + d shifts it by d times its coefficient of v.  For a literal
   period and trip span S, the distances d < ceil(S / per) are compared one by one (further
   trips start after trip v ends); otherwise d >= 1 is compared at once, as d = 1 + e.  A
   body with control statements, an address non-linear in the index, a symbolic length:
   not compared (counted). *)
type c6_trips_report = {
  mutable trip_pairs : int;
  mutable trip_not_compared : int;
  mutable trip_open : string list;
  mutable trip_unverified : string list;
}

(* an access of a loop's trip: its space and index-free terms (the key, and the terms as a
   form), the index's coefficient (a literal and a symbolic part), the nested indices'
   coefficients, a patch form (block size, injective block index), its constant range, whether
   it writes *)
type trip_acc = {
  t_sp : string;
  t_key : string;
  t_rest : (string * int) list;
  t_kv : int;
  t_ks : idx option;
  t_kin : (string * int) list;
  t_patch : (int * string) option;
  t_lo : int;
  t_hi : int;
  t_w : bool;
  t_exact : bool;
      (* exactly these cells on every trip (not a guarded, dispatched, nested or footprint over-approximation) *)
      (* SYSC_TRIPS_UNCOMPARED=report: a loop whose trips may overlap but that the check cannot compare
     is reported, not refused (development) *)
}

(* [nondecreasing v e]: at every valuation of the other variables, `e` does not decrease when `v`
   grows.  Values are naturals: sums, products, the left of a truncated subtraction, a numerator,
   a base under a fixed exponent, an exponent over a literal base >= 1, the bound of a prefix
   maximum, and the bound and the terms of a sum all keep the order. *)
(* `empty-ranges` (off unless named; Sysc.compile_once): C6 reads a loop by its trip count: one
   from a maximum to a minimum that share an arm runs no trip (`never_runs`), and one of one trip at
   most is its body at its only index (C6 spans and C6 trips) *)
let empty_ranges = ref false

let rec nondecreasing (v : string) (e : Gexpr.expr) : bool =
  let open Gexpr in
  (not (mentions v e))
  ||
  match e with
  | Lit _ | Var _ -> true
  | Add (a, b) | Mul (a, b) -> nondecreasing v a && nondecreasing v b
  | Sub (a, b) | Div (a, b) -> nondecreasing v a && not (mentions v b)
  | Pow (a, b) -> (
      ((not (mentions v b)) && nondecreasing v a)
      || match a with Lit k -> k >= 1 && nondecreasing v b | _ -> false)
  | TableMax (_, x) -> nondecreasing v x
  | Sum (w, n, b) -> nondecreasing v n && (w = v || nondecreasing v b)
  | Mod _ | Arr _ | IfLt _ | RecBand _ -> false

(* `point-checks`: an expression read at the point whose remainders by a literal, x % k, all lie
   where a larger value never makes it smaller is at most its value with each at k - 1 (x % k <= k - 1;
   `nondecreasing` in a fresh name for them).  Beverland2022's word walk at the point: a trip of the
   loop over q27 ends at i*(S(i) + 40), i = (10*u1 + q27) % 2048, S a sum nondecreasing in i, and its
   step is that end at i = 2047 plus 1,177,880.  None when there is no such remainder. *)
let remainders_at_most (e : Gexpr.expr) : Gexpr.expr option =
  let open Gexpr in
  let ks = ref [] in
  let z k = "rv_rem" ^ string_of_int k in
  let memo = Sysc_ir.PhysNode.create 64 in
  let rec go (e : expr) : expr =
    match Sysc_ir.PhysNode.find_opt memo e with
    | Some r -> r
    | None ->
        let r =
          match e with
          | Mod (_, Lit k) when k >= 1 ->
              if not (List.mem k !ks) then ks := k :: !ks;
              Var (z k)
          | Lit _ | Var _ -> e
          | Add (a, b) -> Add (go a, go b)
          | Sub (a, b) -> Sub (go a, go b)
          | Mul (a, b) -> Mul (go a, go b)
          | Div (a, b) -> Div (go a, go b)
          | Mod (a, b) -> Mod (go a, go b)
          | Pow (a, b) -> Pow (go a, go b)
          | Arr (t, a) -> Arr (t, go a)
          | TableMax (t, a) -> TableMax (t, go a)
          | IfLt (a, b, c, d) -> IfLt (go a, go b, go c, go d)
          | RecBand (a, b, c) -> RecBand (go a, go b, go c)
          | Sum (w, n, b) -> Sum (w, go n, go b)
        in
        Sysc_ir.PhysNode.replace memo e r;
        r
  in
  let e1 = go (fold e) in
  if !ks = [] || not (List.for_all (fun k -> nondecreasing (z k) e1) !ks) then None
  else Some (fold (subst_idx (List.map (fun k -> (z k, Lit (k - 1))) !ks) e1))

let rec gcd_int a b = if b = 0 then abs a else gcd_int b (a mod b)

(* The declared-step loops whose trips run one after another, proved by the span check (C6
   spans, which runs first): every trip ends by B + its step (the fit) and every operation of
   a trip starts at or after B.  Trip v occupies [B + C(v), B + C(v + 1)) then, C the steps
   summed (Lean Spans.clock_prefix).  Keyed by the unit, the binder and the printed step, and
   counted: two loops of one unit may share binder and step (a peeled trip and the loop it was
   peeled from, two arms of a dispatch), and the proof of one says nothing of the other.  C6 trips
   takes a loop as serial by fit only when every loop of its unit with that binder and step has
   its proof (`clocked_loops`). *)
let serial_fits : (string * string * string, int) Hashtbl.t = Hashtbl.create 16

(* the declared-step loops of a unit's body, counted by binder and printed step *)
let clocked_loops (body : S.prog) : (string * string, int) Hashtbl.t =
  let h = Hashtbl.create 8 in
  let rec go (p : S.prog) =
    match p with
    (* `empty-ranges`: a loop of one trip at most is its body at its only index (C6 spans and C6
       trips read it so) *)
    | S.ForRange (v, lo, hi, _, b) when !empty_ranges && Sysc_ir.at_most_one lo hi ->
        go (S.map_indices (fun e -> fold (subst_idx [ (v, lo) ] e)) b)
    | S.ForRange (v, _, _, per, b) ->
        if S.declared_step v per then begin
          let k = (v, pp (fold per)) in
          Hashtbl.replace h k (1 + Option.value ~default:0 (Hashtbl.find_opt h k))
        end;
        go b
    | S.Seq (a, b) ->
        go a;
        go b
    | S.Guard (_, b) | S.GuardNot (_, b) -> go b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> go b) arms
    | S.Skip | S.Op _ | S.Call _ -> ()
  in
  go body;
  h

let rec c6_trips ~(dur : S.op -> idx) (rep : c6_trips_report) (name : string) (body : S.prog) : unit =
  (* the unit's carried preconditions as facts (every call establishes them), then its frame
     facts (P6: its invented frames lie above its `.qec` frames' extents) *)
  let framed pre () =
    Linear_bounds.with_facts ~ge:(frame_forms name) (fun () -> c6_trips_in ~pre ~dur rep name body)
  in
  let q0 = !Conditional_facts.quantified in
  Fun.protect ~finally:(fun () -> Conditional_facts.quantified := q0) @@ fun () ->
  match Hashtbl.find_opt Expand_env.unit_requires name with
  | Some r ->
      Conditional_facts.quantified := Conditional_facts.quantified_of r;
      let ge, ne = Linear_bounds.facts_of_requires r in
      Linear_bounds.with_facts ~ge ~ne (framed (Linear_bounds.ge_pairs r))
  | None ->
      Conditional_facts.quantified := [];
      framed [] ()

and c6_trips_in ~pre ~(dur : S.op -> idx) (rep : c6_trips_report) (name : string) (body : S.prog) : unit =
  let clocked = lazy (clocked_loops body) in
  (* a >= b: a literal difference, the linear prover under the unit's facts, the polynomial
     prover (with the precondition and `extra`, pairs x >= y, as its context) *)
  (* x + p >= x + q exactly when p >= q (naturals): the summands both sides share are dropped *)
  let strip_common a b =
    let rec summands = function Add (x, y) -> summands x @ summands y | e -> [ e ] in
    let sa = summands (fold a) and sb = summands (fold b) in
    let rec drop x = function
      | [] -> None
      | y :: r -> if y = x then Some r else Option.map (fun r -> y :: r) (drop x r)
    in
    let ra, rb =
      List.fold_left
        (fun (ra, rb) x -> match drop x rb with Some rb' -> (ra, rb') | None -> (x :: ra, rb))
        ([], sb) sa
    in
    let sum = function [] -> Lit 0 | x :: r -> List.fold_left (fun acc y -> Add (acc, y)) x r in
    (fold (sum (List.rev ra)), fold (sum rb))
  in
  (* facts on the powers of a goal: k^x >= 1 for a literal k >= 1, k^x >= k^y where x >= y, and
     k^x >= k k^y where x >= y + 1 *)
  let rec pow_facts ~extra a b =
    let pows = ref [] in
    let rec go e =
      (match e with
      | Pow (Lit k, x) when k >= 1 -> if not (List.mem (k, x) !pows) then pows := (k, x) :: !pows
      | _ -> ());
      match e with
      | Add (x, y) | Sub (x, y) | Mul (x, y) | Div (x, y) | Mod (x, y) | Pow (x, y) ->
          go x;
          go y
      | _ -> ()
    in
    go a;
    go b;
    let ps = !pows in
    if List.length ps > 6 then []
    else
      List.map (fun (k, x) -> (Pow (Lit k, x), Lit 1)) ps
      @ List.concat_map
          (fun (k, x) ->
            List.filter_map
              (fun (k', y) ->
                if k = k' && x <> y && proved_ge_at ~extra x y then
                  Some
                    ( Pow (Lit k, x),
                      if proved_ge_at ~extra x (Add (y, Lit 1)) then Mul (Lit k, Pow (Lit k, y))
                      else Pow (Lit k, y) )
                else None)
              ps)
          ps
  and proved_ge ?(extra = []) a b =
    let a', b' = strip_common a b in
    let at a b =
      proved_ge_at ~extra a b
      ||
      let pf = pow_facts ~extra a b in
      pf <> []
      &&
      (* the polynomial prover does not read facts on powers: each power becomes a fresh
             variable in the goal and every fact (a goal that holds for all values meeting the
             facts holds for the powers) *)
      let names = Hashtbl.create 8 in
      let rec sub e =
        match e with
        | Pow (Lit k, _) when k >= 1 -> (
            match Hashtbl.find_opt names e with
            | Some x -> Var x
            | None ->
                let x = Printf.sprintf "rv_pow%d" (Hashtbl.length names) in
                Hashtbl.replace names e x;
                Var x)
        | Add (x, y) -> Add (sub x, sub y)
        | Sub (x, y) -> Sub (sub x, sub y)
        | Mul (x, y) -> Mul (sub x, sub y)
        | Div (x, y) -> Div (sub x, sub y)
        | Mod (x, y) -> Mod (sub x, sub y)
        | e -> e
      in
      let pair (x, y) = (sub x, sub y) in
      let a' = sub a and b' = sub b in
      proved_ge_at ~pre_:(List.map pair pre) ~extra:(List.map pair (extra @ pf)) a' b'
    in
    ((a', b') <> (fold a, fold b) && (match (a', b') with Lit _, Lit _ -> false | _ -> true) && at a' b')
    || at a b
  and proved_ge_at ?(pre_ = pre) ?(extra = []) a b =
    match Listing_walk.lit_diff a b with
    | Some k -> k >= 0
    | None -> (
        (let ta, ka = exact_of a and tb, kb = exact_of b in
         Linear_bounds.provable_ge (Linear_facts.fsub (ta, ka) (tb, kb)))
        || (try Sysc_prove.geq a b with _ -> false)
        || (pre_ <> [] || extra <> [])
           &&
           try
             let c0 = Sysc_prove.empty () in
             let ctx =
               List.fold_left
                 (fun c (x, y) ->
                   Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
                 c0 (pre_ @ extra)
             in
             Sysc_prove.geq ~ctx a b
           with _ -> false)
  in
  (* lo <= u <= hi - 1, as facts (a truncated subtraction the bounds decide is exact) *)
  let range_facts u lo_ hi_ =
    let fv = ([ (u, 1) ], 0) in
    [ Linear_facts.fsub fv (exact_of lo_); Linear_facts.fsub (exact_of hi_) (Linear_facts.fadd fv ([], 1)) ]
  in
  let rec loops (p : S.prog) =
    match p with
    | S.Seq _ -> List.iter loops (s_items p)
    (* `empty-ranges`: a loop of one trip at most has no two trips to order; its loops are read at
       its only index, as the span check reads them (their steps are the ones its fits name) *)
    | S.ForRange (v, lo, hi, _, b) when !empty_ranges && Sysc_ir.at_most_one lo hi -> loops (only_trip v lo b)
    | S.ForRange (v, lo, hi, per, b) ->
        one v lo hi per b;
        (* the loops of the body run within one trip of this loop: its range holds for them (an
           address `(k + a - (1 + v)) - 1280` of an inner loop is linear only once v <= k - 1 is
           known, and until then its block is not proved apart from any other) *)
        Linear_bounds.with_facts ~ge:(range_facts v lo hi) (fun () -> loops b)
    | S.Guard (_, b) | S.GuardNot (_, b) -> loops b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> loops b) arms
    | _ -> ()
  (* every start and end of a body, the times of nested loops at their first and last trips; each
     with the facts under which it exists (a nested loop's times exist when it runs a trip:
     hi >= lo + 1), as pairs (x, y) for x >= y *)
  (* a loop of at most one trip (a presence: `< x % 2`, or hi <= lo + 1) *)
  and at_most_one lo2 hi2 =
    match (fold lo2, fold hi2) with
    | Lit 0, Mod (_, Lit (1 | 2)) -> true
    | _ -> ( match Listing_walk.lit_diff hi2 lo2 with Some k -> k <= 1 | None -> false)
  (* its one trip: the body at v2 := lo2 *)
  and only_trip v2 lo2 b2 = S.map_indices (fun e -> fold (subst_idx [ (v2, lo2) ] e)) b2
  and times (p : S.prog) : (idx * (idx * idx) list) list * (idx * (idx * idx) list) list =
    match p with
    | S.Op o -> ([ (fold o.S.at, []) ], [ (fold (Add (o.S.at, dur o)), []) ])
    | S.Call (n, args, at) -> (
        let span =
          match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) !c6_gadgets with
          | Some g when List.length g.S.gformals = List.length args ->
              Some (Table_numbers.settle (fold (subst_idx (List.combine g.S.gformals args) g.S.gspan)))
          | _ -> None
        in
        match span with Some sp -> ([ (fold at, []) ], [ (fold (Add (at, sp)), []) ]) | None -> raise Exit)
    | S.Seq _ ->
        List.fold_left
          (fun (a, b) it ->
            let a', b' = times it in
            (a @ a', b @ b'))
          ([], []) (s_items p)
    | S.ForRange (v2, lo2, _, _, b2)
      when at_most_one lo2 (match p with S.ForRange (_, _, h, _, _) -> h | _ -> lo2) ->
        times (only_trip v2 lo2 b2)
    | S.ForRange (v2, lo2, hi2, per2, b2) ->
        (* trip i runs the body at v2 := i plus (i - lo2) periods; with times that never decrease
           in v2, the first trip holds the earliest start and the last trip the latest end *)
        if S.declared_step v2 per2 then raise Exit;
        let st, en = times b2 in
        if not (List.for_all (fun (e, _) -> nondecreasing v2 e) (st @ en)) then raise Exit;
        let at i e = fold (subst_idx [ (v2, i) ] e) in
        let at_facts i fs =
          (fold hi2, fold (Add (lo2, Lit 1))) :: List.map (fun (x, y) -> (at i x, at i y)) fs
        in
        let last = fold (Mul (Sub (Sub (hi2, lo2), Lit 1), per2)) in
        let hl = fold (Sub (hi2, Lit 1)) in
        ( List.map (fun (e, fs) -> (at lo2 e, at_facts lo2 fs)) st,
          List.map (fun (e, fs) -> (fold (Add (at hl e, last)), at_facts hl fs)) en )
    | S.Guard (_, b2) | S.GuardNot (_, b2) -> times b2
    | S.Case (_, arms) ->
        List.fold_left
          (fun (a, b) (_, b2) ->
            let a', b' = times b2 in
            (a @ a', b @ b'))
          ([], []) arms
    | _ -> ([], [])
  (* the trips of a loop run one after another: the period at least every end over every start
     (the largest end and smallest start of each literal-equivalent class) *)
  and sequential_loop ?(lo = Lit 0) ?hi v per b =
    let extra = (Var v, lo) :: (match hi with Some h -> [ (h, Add (Var v, Lit 2)) ] | None -> []) in
    match try Some (times b) with Exit -> None with
    | None -> false
    | Some ([], _) | Some (_, []) -> true
    | Some (starts, ends) ->
        let pick better l =
          let groups = Hashtbl.create 16 in
          List.iter
            (fun (e, fs) ->
              let terms, c = exact_of e in
              let k = (List.sort compare terms, fs) in
              match Hashtbl.find_opt groups k with
              | Some (c0, _) when not (better c c0) -> ()
              | _ -> Hashtbl.replace groups k (c, (e, fs)))
            l;
          Hashtbl.fold (fun _ (_, e) acc -> e :: acc) groups []
        in
        let ends = pick ( > ) ends and starts = pick ( < ) starts in
        List.for_all
          (fun (e, efs) ->
            List.for_all
              (fun (t, tfs) ->
                let nt = fold (Add (per, subst_idx [ (v, Add (Var v, Lit 1)) ] t)) in
                (* the end of trip v and the start of trip v + 1, each where it exists *)
                let next (x, y) =
                  ( fold (subst_idx [ (v, Add (Var v, Lit 1)) ] x),
                    fold (subst_idx [ (v, Add (Var v, Lit 1)) ] y) )
                in
                let extra = extra @ efs @ List.map next tfs in
                let r =
                  proved_ge ~extra nt e
                  (* an end that never decreases in v, against a next start that does not read v:
               v <= hi - 2 where trips v and v + 1 both run, so the end at hi - 2 bounds it *)
                  ||
                  match hi with
                  | Some h when Gexpr.mentions v e && (not (Gexpr.mentions v nt)) && nondecreasing v e ->
                      let e2 = fold (subst_idx [ (v, Sub (h, Lit 2)) ] e) in
                      let ok = proved_ge ~extra:[ (h, Add (lo, Lit 2)) ] nt e2 in
                      if (not ok) && Sys.getenv_opt "SYSC_TRIPS_DEBUG" <> None then
                        Printf.eprintf "[seq-mono] %s >= %s (with %s >= %s + 2; powers %s)%s%!" (pp nt)
                          (pp e2) (pp h) (pp lo)
                          (String.concat ", "
                             (List.map
                                (fun (x, y) -> pp x ^ " >= " ^ pp y)
                                (pow_facts ~extra:[ (h, Add (lo, Lit 2)) ] nt e2)))
                          (String.make 1 (Char.chr 10));
                      ok
                  | _ -> false
                in
                (* SYSC_TRIPS_DEBUG=1: the comparisons the test could not prove *)
                if (not r) && Sys.getenv_opt "SYSC_TRIPS_DEBUG" <> None then begin
                  let a', b' = strip_common nt e in
                  Printf.eprintf "[seq] %s: per %s, start %s, end %s; residual %s >= %s\n%!" name (pp per)
                    (pp t) (pp e) (pp a') (pp b')
                end;
                r)
              starts)
          ends
  (* a loop the check does not compare: fine when its trips run one after another; otherwise
     refused (its trips may overlap and nothing checks them) *)
  and uncompared ?lo ?hi v per b why =
    rep.trip_not_compared <- rep.trip_not_compared + 1;
    if not (sequential_loop ?lo ?hi v per b) then
      rep.trip_unverified <-
        Printf.sprintf "%s: the trips of the loop over `%s` may overlap and are not compared (%s)" name v why
        :: rep.trip_unverified
  and one v lo hi per b =
    k6_where := Printf.sprintf "trips %s: loop over %s: reading" name v;
    if S.declared_step v per then begin
      (* a declared trip clock: trip v runs at its body's times plus the steps before it, so trip
         v + 1 starts `per` (the step of trip v) after trip v.  Its trips run one after another
         when every start of trip v + 1, plus that step, is at or after every end of trip v: the
         sequential test with the step as the period.  Proved: counted as ordered.  Otherwise
         listed (its trips may overlap and nothing else compares them). *)
      let step = pp (fold per) in
      (* serial by the span check's fit, when each loop of the unit with this binder and step has
         one: the proofs are counted, not attached to a loop *)
      let fits =
        match
          (Hashtbl.find_opt serial_fits (name, v, step), Hashtbl.find_opt (Lazy.force clocked) (v, step))
        with
        | Some proofs, Some loops -> proofs >= loops
        | _ -> false
      in
      if fits || sequential_loop ~lo ~hi v per b then rep.trip_pairs <- rep.trip_pairs + 1
      else begin
        rep.trip_not_compared <- rep.trip_not_compared + 1;
        rep.trip_unverified <-
          Printf.sprintf
            "%s: the trips of the declared-step loop over `%s` are not proved to run one after another" name v
          :: rep.trip_unverified
      end
    end
    else begin
      let ok = ref true and why = ref "" in
      let fail w =
        if !ok then why := w;
        ok := false
      in
      (* an address the check cannot read (an index through a quotient, a remainder, a product):
         the access is opaque (never exact), the loop is listed as not compared, and its other
         accesses are still compared for a definite conflict *)
      let opaque = ref None in
      (* an atom's name mentions u as an identifier (an opaque atom, a truncated subtraction or
         any form `exact` keeps whole, is named by its printed expression) *)
      let name_mentions (u : string) (x : string) =
        let n = String.length x and m = String.length u in
        let ident c =
          (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\''
        in
        let rec from i =
          i + m <= n
          && (String.sub x i m = u
              && (i = 0 || not (ident x.[i - 1]))
              && (i + m = n || not (ident x.[i + m]))
             || from (i + 1))
        in
        from 0
      in
      (* a term that reads an index of `vs` other than as itself (a product, a quotient) *)
      let rec reads vs (x : string) =
        List.mem x vs
        || List.exists (fun u -> name_mentions u x) vs
        || (match Hashtbl.find_opt Linear_facts.prod_atoms x with
           | Some (a, b) -> reads vs a || reads vs b
           | None -> false)
        || (match Hashtbl.find_opt Linear_facts.div_atoms x with
           | Some (a, b) -> List.exists (fun u -> Gexpr.mentions u a || Gexpr.mentions u b) vs
           | None -> false)
        ||
        match Hashtbl.find_opt Polynomial_forms.atom_expr x with
        | Some e -> List.exists (fun u -> Gexpr.mentions u e) vs
        | None -> false
      in
      let rec atom_idx x =
        match Hashtbl.find_opt Linear_facts.prod_atoms x with
        | Some (a, b) -> Mul (atom_idx a, atom_idx b)
        | None -> ( match Hashtbl.find_opt Polynomial_forms.atom_expr x with Some e -> e | None -> Var x)
      in
      let sum = function [] -> Lit 0 | x :: r -> List.fold_left (fun acc y -> Add (acc, y)) x r in
      let rec summands = function Add (x, y) -> summands x @ summands y | e -> [ e ] in
      (* u, an argument that is injective in v: v + c, or W - (v + c) where W >= v + c (the
         subtraction exact on the loop's range) *)
      let injective_arg u =
        match fold u with
        | Var x when x = v -> true
        | (Add (Var x, Lit _) | Add (Lit _, Var x)) when x = v -> true
        | Sub (w, ((Var x | Add (Var x, Lit _) | Add (Lit _, Var x)) as vc))
          when x = v && not (Gexpr.mentions v w) ->
            proved_ge w vc
        | _ -> false
      in
      (* G, injective in v: k^u (k >= 2), or a (u % m) + b (u / m) with a >= 1, m >= 1 and
         b >= a (m - 1) + 1 (two arguments with different quotients differ by at least
         b - a (m - 1); with the same quotient, by a nonzero multiple of a) *)
      let injective g =
        match summands (fold g) with
        | [ Pow (Lit k, u) ] -> k >= 2 && injective_arg u
        | ss -> (
            let part = function
              | Mod (u, m) -> Some (`M (Lit 1, u, m))
              | Mul (a, Mod (u, m)) | Mul (Mod (u, m), a) -> Some (`M (a, u, m))
              | Div (u, m) -> Some (`Q (Lit 1, u, m))
              | Mul (b, Div (u, m)) | Mul (Div (u, m), b) -> Some (`Q (b, u, m))
              | _ -> None
            in
            match List.map part ss with
            | [ Some (`M (a, u, m)); Some (`Q (b, u', m')) ] | [ Some (`Q (b, u', m')); Some (`M (a, u, m)) ]
              ->
                u = u' && m = m'
                && (not (Gexpr.mentions v a))
                && (not (Gexpr.mentions v b))
                && (not (Gexpr.mentions v m))
                && injective_arg u && proved_ge m (Lit 1) && proved_ge a (Lit 1)
                && proved_ge b (Add (Mul (a, Sub (m, Lit 1)), Lit 1))
            | _ -> false)
      in
      (* M F + off with literal M >= off + len and F = R + G, R reading no index and G reading v
         alone and injectively: the cells of trip v lie in block R + G(v) of M cells *)
      let patch_of inner e len =
        let rec peel e off =
          match e with Add (x, Lit c) | Add (Lit c, x) -> peel x (off + c) | _ -> (e, off)
        in
        let core, off = peel (fold e) 0 in
        (* M F, the literal on either side *)
        let scaled =
          match core with Mul (Lit m, f) -> Some (m, f) | Mul (f, Lit m) -> Some (m, f) | _ -> None
        in
        match scaled with
        | Some (m, f) when m > 0 && off >= 0 && off + len <= m ->
            let g, r =
              List.partition (fun s -> List.exists (fun u -> Gexpr.mentions u s) (v :: inner)) (summands f)
            in
            if
              g <> []
              && (not (List.exists (fun s -> List.exists (fun u -> Gexpr.mentions u s) inner) g))
              && injective (sum g)
            then Some (m, pp (fold (sum g)), pp (fold (sum r)), off)
            else None
        | _ -> None
      in
      (* an access: its space, its index-free terms (the key), v's coefficient (a literal and a
         symbolic part), the nested indices' coefficients, a patch form, its constant range,
         whether it writes *)
      let lin inner sp e len write =
        let terms, c = exact_of e in
        let coef u = Option.value ~default:0 (List.assoc_opt u terms) in
        let vs = v :: inner in
        let rest = List.filter (fun (x, _) -> not (List.mem x vs)) terms in
        (* v times a factor free of every index: a symbolic part of v's coefficient *)
        let sym, rest =
          List.partition
            (fun (x, _) ->
              match Hashtbl.find_opt Linear_facts.prod_atoms x with
              | Some (a, b) -> (a = v && not (reads vs b)) || (b = v && not (reads vs a))
              | None -> false)
            rest
        in
        let ks =
          match sym with
          | [] -> None
          | _ ->
              Some
                (fold
                   (List.fold_left
                      (fun acc (x, k) ->
                        let a, b = Hashtbl.find Linear_facts.prod_atoms x in
                        Add (acc, Mul (Lit k, atom_idx (if a = v then b else a))))
                      (Lit 0) sym))
        in
        let rest = List.sort compare rest in
        let linear =
          {
            t_sp = sp;
            t_key = sp ^ ":" ^ String.concat "+" (List.map (fun (x, k) -> string_of_int k ^ "*" ^ x) rest);
            t_rest = rest;
            t_kv = coef v;
            t_ks = ks;
            t_patch = None;
            t_kin = List.filter (fun (_, k) -> k <> 0) (List.map (fun u -> (u, coef u)) inner);
            t_lo = c;
            t_hi = c + len;
            t_w = write;
            t_exact = true;
          }
        in
        if List.exists (fun (x, _) -> reads vs x) rest then (
          match patch_of inner e len with
          | Some (m, g, r, off) ->
              {
                linear with
                t_key = sp ^ ":patch " ^ string_of_int m ^ " " ^ r;
                t_rest = [];
                t_kv = 0;
                t_ks = None;
                t_patch = Some (m, g);
                t_kin = [];
                t_lo = off;
                t_hi = off + len;
              }
          | None ->
              if !opaque = None then
                opaque :=
                  Some (Printf.sprintf "an address `%s` that reads an index other than linearly" (pp e));
              { linear with t_exact = false })
        else linear
      in
      (* an item: a label, its start and end, its accesses *)
      let of_op inner (o : S.op) =
        let site (st : S.site) =
          let sp = match st.S.sreg with S.RData -> "data" | _ -> "ancilla" in
          let n =
            match st.S.shi with
            | Some h -> (
                match Listing_walk.lit_diff h st.S.sidx with
                | Some d -> d + 1
                | None ->
                    fail (Printf.sprintf "a symbolic length `%s - %s`" (pp h) (pp st.S.sidx));
                    1)
            | None -> 1
          in
          lin inner sp st.S.sidx n true
        in
        let band write (bd : S.rec_band) =
          let sp =
            match bd.S.rreg with
            | S.CSyn -> "syndrome"
            | S.CRec -> "c"
            | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r
          in
          (* a length written hi + 1 - lo: its literal difference *)
          let lit_len = function Lit n -> Some n | Sub (a, b2) -> Listing_walk.lit_diff a b2 | _ -> None in
          match lit_len (fold bd.S.rlen) with
          | Some n -> lin inner sp bd.S.rbase n write
          | None ->
              let l = fold bd.S.rlen in
              fail (Printf.sprintf "a symbolic length `%s`" (pp l));
              lin inner sp bd.S.rbase 0 write
        in
        ( Sys_lines.op_line o,
          fold o.S.at,
          fold (Add (o.S.at, dur o)),
          List.map site (S.held_sites o @ o.S.work)
          @ List.map (band true) o.S.writes
          @ List.map
              (band
                 (match o.S.kind with
                 | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ -> true
                 | _ -> false))
              o.S.reads )
      in
      (* a call: from its time over the span it charges, on its callee's footprint (every entry
         written: the footprint does not tell reads apart) *)
      let of_call inner n args at =
        match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) !c6_gadgets with
        | Some g when List.length g.S.gformals = List.length args -> (
            match footprint_of g with
            | Some fps ->
                let bind = List.combine g.S.gformals args in
                let span = Table_numbers.settle (fold (subst_idx bind g.S.gspan)) in
                [
                  ( "call " ^ n,
                    fold at,
                    fold (Add (at, span)),
                    List.filter_map
                      (fun (sp, f, l, h) ->
                        match List.assoc_opt f bind with
                        | Some base ->
                            Some
                              { (lin inner sp (fold (Add (base, Lit l))) (h - l) true) with t_exact = false }
                        | None ->
                            fail "a footprint on a formal the call does not bind";
                            None)
                      fps );
                ]
            | None ->
                fail "a callee without a footprint";
                [])
        | _ ->
            fail "a callee without a footprint";
            []
      in
      (* the items of a body: a guarded body and every arm of a dispatch as if they ran (more
         items only add comparisons); an item of a nested loop as the hull of its trips (from its
         first start to its last end, the times never decreasing in the nested index), over
         literal bounds on its cells over every nested index, over symbolic bounds only where no
         address reads the nested index *)
      let inexact its =
        List.map (fun (l, t, e, acc) -> (l, t, e, List.map (fun a -> { a with t_exact = false }) acc)) its
      in
      let rec walk inner (p : S.prog) =
        match p with
        | S.Skip -> []
        | S.Seq _ -> List.concat_map (walk inner) (s_items p)
        | S.Op o -> [ of_op inner o ]
        | S.Call (n, args, at) -> of_call inner n args at
        | S.Guard (_, b2) | S.GuardNot (_, b2) -> inexact (walk inner b2)
        | S.Case (_, arms) -> inexact (List.concat_map (fun (_, b2) -> walk inner b2) arms)
        | S.ForRange (v2, lo2, hi2, _, b2) when at_most_one lo2 hi2 -> walk inner (only_trip v2 lo2 b2)
        | S.ForRange (v2, lo2, hi2, per2, b2) ->
            if S.declared_step v2 per2 then (
              fail "a nested loop with a declared step";
              [])
            else begin
              let its =
                Linear_bounds.with_facts ~ge:(range_facts v2 lo2 hi2) (fun () -> walk (v2 :: inner) b2)
              in
              let at i e = fold (subst_idx [ (v2, i) ] e) in
              let first e =
                if nondecreasing v2 e then at lo2 e
                else (
                  fail "a nested time that decreases in its index";
                  e)
              and last e =
                if nondecreasing v2 e then
                  fold (Add (at (fold (Sub (hi2, Lit 1))) e, Mul (Sub (Sub (hi2, Lit 1), lo2), per2)))
                else (
                  fail "a nested time that decreases in its index";
                  e)
              in
              match (fold lo2, fold hi2) with
              | Lit l2, Lit h2 when h2 <= l2 -> []
              | Lit l2, Lit h2 ->
                  let widen a =
                    match List.assoc_opt v2 a.t_kin with
                    | Some k2 ->
                        let x = k2 * l2 and y = k2 * (h2 - 1) in
                        {
                          a with
                          t_kin = List.remove_assoc v2 a.t_kin;
                          t_lo = a.t_lo + min x y;
                          t_hi = a.t_hi + max x y;
                        }
                    | None -> a
                  in
                  inexact (List.map (fun (l, t, e, acc) -> (l, first t, last e, List.map widen acc)) its)
              | _ ->
                  if
                    List.exists
                      (fun (_, _, _, acc) -> List.exists (fun a -> List.mem_assoc v2 a.t_kin) acc)
                      its
                  then (
                    fail "a nested loop of symbolic bounds whose addresses read its index";
                    [])
                  else inexact (List.map (fun (l, t, e, acc) -> (l, first t, last e, acc)) its)
            end
      in
      (* the accesses are read with lo <= v <= hi - 1, and the frame facts re-derived there *)
      Linear_bounds.with_facts ~ge:(range_facts v lo hi) @@ fun () ->
      Linear_bounds.with_facts ~ge:(frame_forms name) @@ fun () ->
      let parts = walk [] b in
      (* a body none of whose items could be read has no parts and is not compared either: the
         failure is asked first (otherwise a loop of one call to a callee without a footprint is
         passed over in silence) *)
      if not !ok then uncompared ~lo ~hi v per b !why
      else if parts = [] then ()
      else
        let definite_only = !opaque <> None in
        if definite_only then uncompared ~lo ~hi v per b (Option.get !opaque);
        (* a pair of trips v and v + d >= v + 1 runs only where v <= hi - 2 (each access's form was
           read on the whole range, so it holds at v + d too) *)
        (* a bound written `a - x` (truncated; min(a, b) is `a - (a - b)`) is at most a *)
        let below_minuend =
          match fold hi with Sub (a, _) -> [ Linear_facts.fsub (exact_of a) (exact_of hi) ] | _ -> []
        in
        Linear_bounds.with_facts ~ge:(Linear_facts.fsub (exact_of hi) ([ (v, 1) ], 2) :: below_minuend)
        @@ fun () ->
        Linear_bounds.with_facts ~ge:(frame_forms name) @@ fun () ->
        begin
          let arr = Array.of_list parts in
          k6_where := Printf.sprintf "trips %s: loop over %s, %d items: comparing" name v (Array.length arr);
          let t_cmp = Unix.gettimeofday () in
          let lbl i =
            let l, _, _, _ = arr.(i) in
            l
          and st i =
            let _, t, _, _ = arr.(i) in
            t
          and fin i =
            let _, _, e, _ = arr.(i) in
            e
          and accs i =
            let _, _, _, a = arr.(i) in
            a
          in
          let n = Array.length arr in
          (* times relative to a common symbolic base (None when the starts and ends differ in
           their symbolic terms or read the index) *)
          let base_terms e = List.sort compare (fst (exact_of e)) in
          let rel =
            if n = 0 then None
            else
              let t0 = base_terms (st 0) in
              if
                List.for_all
                  (fun i ->
                    base_terms (st i) = t0
                    && base_terms (fin i) = t0
                    && (not (Gexpr.mentions v (st i)))
                    && not (Gexpr.mentions v (fin i)))
                  (List.init n Fun.id)
              then Some (fun e -> snd (exact_of e))
              else None
          in
          let dists = match (fold per, rel) with Lit p, Some r when p > 0 -> `Lit (p, r) | _ -> `Any in
          let fdiv a b = if a >= 0 then a / b else -((-a + b - 1) / b) in
          let lo_lit = match fold lo with Lit l -> Some l | _ -> None in
          (* some trip index w with A < D w < B, lo <= w, and w <= hi - 1 - d when the loop's bound
           is a literal (the earlier trip of a pair at distance d; without a literal bound, no
           upper limit: a superset of the trips) *)
          let hi_lit = match fold hi with Lit h -> Some h | _ -> None in
          let some_index ?(d = 1) dd a b =
            let below w = match hi_lit with Some h -> w <= h - 1 - d | None -> true in
            if dd = 0 then a < 0 && 0 < b
            else
              match lo_lit with
              | None -> true
              | Some l ->
                  (* the least w >= l inside the open interval, when there is one *)
                  if dd > 0 then
                    let w = max l (fdiv a dd + 1) in
                    dd * w < b && below w
                  else
                    let c = -dd in
                    let w = max l (fdiv (-b) c + 1) in
                    -c * w > a && below w
          in
          let memo = Hashtbl.create 64 in
          let hi_form = exact_of hi in
          let proved_form f =
            match Hashtbl.find_opt memo (!Linear_facts.facts_gen, f) with
            | Some r -> r
            | None ->
                (* past two facts: an exact Farkas certificate over the facts that share its atoms *)
                let r =
                  Linear_bounds.provable_ge f
                  ||
                  let fs = Farkas_certificates.relevant !Linear_facts.facts_ge f in
                  fs <> [] && try Farkas_certificates.farkas fs f with _ -> false
                in
                Hashtbl.replace memo (!Linear_facts.facts_gen, f) r;
                r
          in
          (* C d >= k for every d >= 1: C >= k and C >= 0.  A stride that is not proved nonnegative
           proves nothing here (`n*(K - 1 - v)` strides down by n: with k <= 0 it would be taken
           as apart) *)
          let apart_by c k = proved_ge c (Lit (max k 0)) in
          (* both in blocks of g cells (g the gcd of every coefficient) cut at one shift s: a
           range g I + [lo, hi) with lo = s + g q + r, 0 <= r and r + (hi - lo) <= g, lies in
           block I + q.  Apart when the block indices differ, x's at v and y's at v + d, with d a
           fresh variable (1 <= d, v + d <= hi - 1, d <= dmax), the unit's quantified clauses
           instantiated at v and v + d.  The shifts tried are 0 and each range's own start (a
           register whose blocks do not start at a multiple of g, or whose offset is negative
           after an exact subtraction). *)
          let dvar = "rv_tripd" in
          let blocks_apart (x : trip_acc) (y : trip_acc) range =
            x.t_patch = None && y.t_patch = None
            &&
            let rec lit_factor e =
              match fold e with
              | Lit k -> Some k
              | Mul (Lit k, _) | Mul (_, Lit k) -> Some k
              | Add (a, b2) -> (
                  match (lit_factor a, lit_factor b2) with Some p, Some q -> Some (gcd_int p q) | _ -> None)
              | _ -> Some 1
            in
            let coefs (a : trip_acc) =
              List.map snd a.t_rest @ [ a.t_kv ]
              @ match a.t_ks with Some e -> [ Option.value ~default:1 (lit_factor e) ] | None -> []
            in
            let g = List.fold_left (fun acc k -> gcd_int acc (abs k)) 0 (coefs x @ coefs y) in
            g > 1
            &&
            let fdiv a b = if a >= 0 then a / b else -((-a + b - 1) / b) in
            let block s (a : trip_acc) =
              let q = fdiv (a.t_lo - s) g in
              if a.t_hi - s - (q * g) <= g then Some q else None
            in
            let residue lo = lo - (g * fdiv lo g) in
            let rec div_by e =
              match fold e with
              | Lit k -> Lit (k / g)
              | Mul (Lit k, a) | Mul (a, Lit k) -> fold (Mul (Lit (k / g), a))
              | Add (a, b2) -> Add (div_by a, div_by b2)
              | e -> e
            in
            let index (a : trip_acc) at =
              fold
                (List.fold_left
                   (fun acc (t, k) -> Add (acc, Mul (Lit (k / g), atom_idx t)))
                   (Add
                      ( Mul (Lit (a.t_kv / g), at),
                        match a.t_ks with Some e -> Mul (div_by e, at) | None -> Lit 0 ))
                   a.t_rest)
            in
            let later = Add (Var v, Var dvar) in
            let dfacts =
              [ ([ (dvar, 1) ], -1); Linear_facts.fsub hi_form ([ (v, 1); (dvar, 1) ], 1) ]
              @ match range with `Upto dmax -> [ ([ (dvar, -1) ], dmax) ] | `From1 -> []
            in
            Linear_bounds.with_facts ~ge:dfacts (fun () ->
                let qg, qn =
                  if !Conditional_facts.quantified = [] then ([], [])
                  else Conditional_facts.instances [ Var v; later ]
                in
                Linear_bounds.with_facts ~ge:qg ~ne:qn (fun () ->
                    (* any shift at which both ranges fit a block and the indices are known distinct *)
                    List.exists
                      (fun s ->
                        match (block s x, block s y) with
                        | Some qx, Some qy -> (
                            let ix = fold (Add (index x (Var v), Lit (qx - min qx qy)))
                            and iy = fold (Add (index y later, Lit (qy - min qx qy))) in
                            try Conditional_facts.known_distinct ix iy with _ -> false)
                        | _ -> false)
                      (List.sort_uniq compare [ 0; residue x.t_lo; residue y.t_lo ])))
          in
          (* the last resort, memoized on what it reads *)
          let blocks_memo = Hashtbl.create 64 in
          let blocks_apart_m (x : trip_acc) (y : trip_acc) range =
            let k =
              ( (x.t_key, x.t_kv, x.t_ks, x.t_lo, x.t_hi),
                (y.t_key, y.t_kv, y.t_ks, y.t_lo, y.t_hi),
                match range with `Upto d -> d | `From1 -> -1 )
            in
            match Hashtbl.find_opt blocks_memo k with
            | Some r -> r
            | None ->
                let r = blocks_apart x y range in
                Hashtbl.replace blocks_memo k r;
                r
          in
          (* may x's cells in trip v meet y's in trip v + d, for some d in the range (`Upto dmax,
           or `From1: every d >= 1)?  x: R_x + c_x v + [a_x, b_x), y: R_y + c_y (v + d) + [a_y, b_y) *)
          let cells_meet (x : trip_acc) (y : trip_acc) range =
            x.t_sp = y.t_sp && (x.t_w || y.t_w)
            (* `frame-order` (C4c): a `.qec` record and an invented record of one run share no cell,
             in whatever trips *)
            && (not
                  (x.t_patch = None && y.t_patch = None
                  && Address_separation.frame_apart_terms x.t_rest y.t_rest))
            &&
            match (x.t_patch, y.t_patch) with
            | Some (mx, gx), Some (my, gy) ->
                (* the same injective block index on both: distinct trips, distinct blocks *)
                not (mx = my && gx = gy && x.t_key = y.t_key)
            | Some _, _ | _, Some _ -> true
            | None, None ->
                if x.t_ks <> None || y.t_ks <> None then
                  (* a symbolic coefficient C (the same on both, the same key): trip v + d's
                       cells start C d above trip v's, so C >= b_x - a_y keeps them apart *)
                  let cof (a : trip_acc) = fold (Add (Lit a.t_kv, Option.value ~default:(Lit 0) a.t_ks)) in
                  (not (x.t_key = y.t_key && cof x = cof y && apart_by (cof x) (x.t_hi - y.t_lo)))
                  && not (blocks_apart_m x y range)
                else if x.t_key = y.t_key then begin
                  let cx = x.t_kv
                  and cy = y.t_kv
                  and ax = x.t_lo
                  and bx = x.t_hi
                  and ay = y.t_lo
                  and by = y.t_hi in
                  match range with
                  | `Upto dmax ->
                      if cx = cy then
                        (* c_y d in (a_x - b_y, b_x - a_y) *)
                        let lo_d, hi_d =
                          if cy = 0 then if ax - by < 0 && 0 < bx - ay then (1, max_int) else (1, 0)
                          else if cy > 0 then (fdiv (ax - by) cy + 1, fdiv (bx - ay - 1) cy)
                          else
                            let c = -cy in
                            (fdiv (ay - bx) c + 1, fdiv (by - ax - 1) c)
                        in
                        max 1 lo_d <= min hi_d dmax
                      else
                        let rec go d =
                          d <= dmax
                          && (some_index ~d (cx - cy) (ay + (cy * d) - bx) (by + (cy * d) - ax) || go (d + 1))
                        in
                        dmax > 4096 || go 1
                  | `From1 ->
                      if cx = cy then
                        if cy = 0 then ax < by && ay < bx
                        else if cy > 0 then
                          let d = max 1 (fdiv (ax - by) cy + 1) in
                          cy * d < bx - ay
                        else
                          let c = -cy in
                          let d = max 1 (fdiv (ay - bx) c + 1) in
                          c * d < by - ax
                      else true
                end
                else begin
                  (* different symbolic terms: apart when y lies above x, or x above y, at both
                       ends of the distance range (each side is linear in d) *)
                  (* d as a form: a literal, or hi - 1 - v (the last trip) *)
                  let dv = ([ (v, y.t_kv - x.t_kv) ], 0) in
                  let above (d : Linear_facts.form) =
                    Linear_facts.fadd
                      (Linear_facts.fsub (y.t_rest, 0) (x.t_rest, 0))
                      (Linear_facts.fadd dv
                         (Linear_facts.fadd (Linear_facts.fscale y.t_kv d) ([], y.t_lo - x.t_hi)))
                  in
                  let below (d : Linear_facts.form) =
                    Linear_facts.fadd
                      (Linear_facts.fsub (x.t_rest, 0) (y.t_rest, 0))
                      (Linear_facts.fsub
                         ([], x.t_lo - y.t_hi)
                         (Linear_facts.fadd dv (Linear_facts.fscale y.t_kv d)))
                  in
                  let lit d = ([], d) in
                  let hi_f = exact_of hi in
                  (* each side is linear in d: it holds on 1 .. min(dmax, hi - 1 - v) when it holds
                       at d = 1 and at that end (d = dmax where v + dmax <= hi - 1, d = hi - 1 - v
                       where v + dmax >= hi); with no literal dmax, at d = 1 and d = hi - 1 - v *)
                  let holds side =
                    match range with
                    | `Upto dmax ->
                        proved_form (side (lit 1))
                        && Linear_bounds.with_facts
                             ~ge:[ Linear_facts.fsub hi_f ([ (v, 1) ], 1 + dmax) ]
                             (fun () -> proved_form (side (lit dmax)))
                        && Linear_bounds.with_facts
                             ~ge:[ Linear_facts.fsub ([ (v, 1) ], dmax) hi_f ]
                             (fun () -> proved_form (side (Linear_facts.fsub hi_f ([ (v, 1) ], 1))))
                    | `From1 ->
                        proved_form (side (lit 1))
                        && proved_form (side (Linear_facts.fsub hi_f ([ (v, 1) ], 1)))
                  in
                  let r = not (holds above || holds below || blocks_apart_m x y range) in
                  if r && Sys.getenv_opt "SYSC_TRIPS_DEBUG" = Some name then begin
                    let pf (t, c) =
                      String.concat " + " (List.map (fun (x, k) -> Printf.sprintf "%d*%s" k x) t)
                      ^ Printf.sprintf " + %d" c
                    in
                    Printf.eprintf "[apart] above(1): %s >= 0; below(1): %s >= 0\n  facts: %s\n%!"
                      (pf (above (lit 1)))
                      (pf (below (lit 1)))
                      (String.concat "; " (List.map pf !Linear_facts.facts_ge))
                  end;
                  r
                end
          in
          let cell (a : trip_acc) =
            Printf.sprintf "%s%s %s"
              (if a.t_w then "write " else "read ")
              a.t_key
              (match a.t_patch with
              | Some (m, g) -> Printf.sprintf "block %s of %d + [%d, %d)" g m a.t_lo a.t_hi
              | None ->
                  Printf.sprintf "%d*%s%s + [%d, %d)" a.t_kv v
                    (match a.t_ks with Some e -> " + (" ^ pp e ^ ")*" ^ v | None -> "")
                    a.t_lo a.t_hi)
          in
          (* the accesses by space *)
          let by_space = Hashtbl.create 16 in
          Array.iteri
            (fun i _ ->
              List.iter
                (fun (a : trip_acc) ->
                  Hashtbl.replace by_space a.t_sp
                    ((i, a) :: Option.value ~default:[] (Hashtbl.find_opt by_space a.t_sp)))
                (accs i))
            arr;
          (match dists with
          | `Lit (p, r) ->
              (* literal times and period: for each pair, the distances where the later trip starts
                before the earlier one's item ends (1 .. dmax), and whether the cells meet there.
                Each item's start and end on the common base are read once (`r` folds and looks up
                the time: read per pair, a loop of 2,510 items spends 35 s on it) *)
              let r_fin = Array.init n (fun i -> r (fin i)) and r_st = Array.init n (fun j -> r (st j)) in
              Hashtbl.iter
                (fun _ l ->
                  let seen = Hashtbl.create 16 in
                  List.iter
                    (fun (i, a) ->
                      List.iter
                        (fun (j, b) ->
                          if not (Hashtbl.mem seen (i, j)) then begin
                            let gap = r_fin.(i) - r_st.(j) in
                            let dmax = if gap <= 0 then 0 else fdiv (gap - 1) p in
                            (* no further than the loop's trips reach: two trips of a loop of n are at most
                      n - 1 apart, and at a greater distance the cells of two rows may coincide *)
                            let dmax =
                              match (fold lo, fold hi) with Lit l, Lit h -> min dmax (h - l - 1) | _ -> dmax
                            in
                            if dmax >= 1 then begin
                              rep.trip_pairs <- rep.trip_pairs + 1;
                              if cells_meet a b (`Upto dmax) then begin
                                Hashtbl.replace seen (i, j) ();
                                (* a definite conflict: the same literal cells at a distance d <= dmax that
                          the loop's literal bounds reach; otherwise not proved apart *)
                                let definite =
                                  a.t_exact && b.t_exact && a.t_key = b.t_key && a.t_ks = None
                                  && b.t_ks = None && a.t_patch = None && b.t_patch = None && a.t_kv = b.t_kv
                                  &&
                                  let cy = b.t_kv in
                                  let lo_d =
                                    if cy = 0 then 1
                                    else if cy > 0 then fdiv (a.t_lo - b.t_hi) cy + 1
                                    else fdiv (b.t_lo - a.t_hi) (-cy) + 1
                                  in
                                  let d = max 1 lo_d in
                                  match (fold lo, fold hi) with
                                  | Lit l, Lit h -> d <= dmax && h - l >= d + 1
                                  | _ -> false
                                in
                                if definite then
                                  rep.trip_open <-
                                    Printf.sprintf
                                      "%s: in the loop over `%s`, trip %s+d's `%s` (1 <= d <= %d) starts \
                                       before trip %s's `%s` ends (by %d ns at d = 1), on a common cell (%s; \
                                       %s)"
                                      name v v (lbl j) dmax v (lbl i)
                                      (r_fin.(i) - p - r_st.(j))
                                      (cell a) (cell b)
                                    :: rep.trip_open
                                else if not definite_only then
                                  rep.trip_unverified <-
                                    Printf.sprintf
                                      "%s: in the loop over `%s`, trip %s+d's `%s` (1 <= d <= %d) starts \
                                       before trip %s's `%s` ends (by %d ns at d = 1), on cells not proved \
                                       apart (%s; %s)"
                                      name v v (lbl j) dmax v (lbl i)
                                      (r_fin.(i) - p - r_st.(j))
                                      (cell a) (cell b)
                                    :: rep.trip_unverified
                              end
                            end
                          end)
                        l)
                    l)
                by_space
          | `Any when definite_only || not (sequential_loop ~lo ~hi v per b) ->
              (* a definite conflict at d = 1: the same exact cells on every trip (no index in the
                address), trip v + 1's item provably starting before trip v's ends (a literal
                difference), in a loop of at least two trips *)
              let two_trips =
                match (fold lo, fold hi) with
                | Lit l, Lit h -> h - l >= 2
                | _ -> proved_ge hi (Add (lo, Lit 2))
              in
              let found = ref false in
              if two_trips then begin
                (* the candidates by cell key; each item's end and next-trip start as linear forms,
                  read once *)
                let groups = Hashtbl.create 64 in
                Hashtbl.iter
                  (fun _ l ->
                    List.iter
                      (fun (i, (a : trip_acc)) ->
                        if a.t_exact && a.t_kv = 0 && a.t_ks = None && a.t_patch = None && a.t_kin = [] then
                          Hashtbl.replace groups a.t_key
                            ((i, a) :: Option.value ~default:[] (Hashtbl.find_opt groups a.t_key)))
                      l)
                  by_space;
                let form e =
                  let t, c = exact_of e in
                  (List.sort compare t, c)
                in
                let finf = Hashtbl.create 64 and nstf = Hashtbl.create 64 in
                let fin_f i =
                  match Hashtbl.find_opt finf i with
                  | Some f -> f
                  | None ->
                      let f = form (fin i) in
                      Hashtbl.replace finf i f;
                      f
                in
                let nst_f j =
                  match Hashtbl.find_opt nstf j with
                  | Some f -> f
                  | None ->
                      let f = form (fold (Add (per, subst_idx [ (v, Add (Var v, Lit 1)) ] (st j)))) in
                      Hashtbl.replace nstf j f;
                      f
                in
                Hashtbl.iter
                  (fun _ l ->
                    List.iter
                      (fun (i, a) ->
                        List.iter
                          (fun (j, b) ->
                            if (not !found) && (a.t_w || b.t_w) && a.t_lo < b.t_hi && b.t_lo < a.t_hi then begin
                              let tf, cf = fin_f i and tn, cn = nst_f j in
                              if tf = tn && cf - cn > 0 then begin
                                found := true;
                                rep.trip_open <-
                                  Printf.sprintf
                                    "%s: in the loop over `%s`, trip %s+1's `%s` starts %d ns before trip \
                                     %s's `%s` ends, on a common cell (%s; %s)"
                                    name v v (lbl j) (cf - cn) v (lbl i) (cell a) (cell b)
                                  :: rep.trip_open
                              end
                            end)
                          l)
                      l)
                  groups
              end;
              if (not definite_only) && not !found then begin
                if
                  List.exists
                    (fun i -> Gexpr.mentions v (st i) || Gexpr.mentions v (fin i))
                    (List.init n Fun.id)
                then
                  rep.trip_unverified <-
                    Printf.sprintf
                      "%s: the trips of the loop over `%s` may overlap and their times read the index" name v
                    :: rep.trip_unverified
                else
                  (* a symbolic period: the later trip at d = 1 (later trips start later still) *)
                  Hashtbl.iter
                    (fun _ l ->
                      let seen = Hashtbl.create 16 in
                      List.iter
                        (fun (i, a) ->
                          List.iter
                            (fun (j, b) ->
                              if (not (Hashtbl.mem seen (i, j))) && cells_meet a b `From1 then begin
                                rep.trip_pairs <- rep.trip_pairs + 1;
                                let ex = fin i and sy = fold (Add (per, st j)) in
                                if not (proved_ge sy ex) then begin
                                  Hashtbl.replace seen (i, j) ();
                                  rep.trip_unverified <-
                                    Printf.sprintf
                                      "%s: in the loop over `%s`, trip %s+1's `%s` starts at %s, not proved \
                                       after trip %s's `%s` ends (at %s), on cells not proved apart (%s; %s)"
                                      name v v (lbl j) (pp sy) v (lbl i) (pp ex) (cell a) (cell b)
                                    :: rep.trip_unverified
                                end
                              end)
                            l)
                        l)
                    by_space
              end
          | `Any -> rep.trip_pairs <- rep.trip_pairs + 1);
          if k6_stats then
            Printf.eprintf "[trips] %s %s: %d items, compare %.1f s over %s\n%!" name v n
              (Unix.gettimeofday () -. t_cmp)
              (match dists with `Lit (p, _) -> Printf.sprintf "period %d" p | `Any -> "any distance")
        end
    end
  in
  loops body

let reset () =
  empty_ranges := false;
  Hashtbl.reset serial_fits
