(* P6 schedule, trip clocks: loops whose trips last different times. *)

open Gexpr
open Sysc_ir
open Service_demand
open Span_bounds

(* Optimization `trip-clocks` (design 4.6a, DECLARED_TRIP_CLOCKS.md): a loop whose trip span
   depends on its index declares that span as its trip clock (`step S(v)`), and lasts the sum
   of its trips, instead of every trip lasting the largest.  Trips stay serial; only the clock
   is exact.  The VM checks S(v) >= width(v) (fit) and sums the steps symbolically. *)
let trip_clocks = ref false

(* A trip span the VM sums in closed form: the index occurs only in sums, products, table
   reads, bounded sums and floors or residues by a divisor free of it (split exactly at their
   breakpoints, DECLARED_TRIP_CLOCKS.md 2 and 5), never in a divisor, an exponent, a table
   maximum or a conditional (a bit of a constant, `c / 2^i % 2`, has no closed-form sum). *)
(* Optimization `set-bits` (opt-in; Pinnacle F22): a `case` on a bit of a table the point gives
   entry by entry, `T[e]/2^k % 2` or its presence form, lasts its selected arm, not the longer: its
   span is B[e*w + k]*s1 + (1 - B[e*w + k])*s0, with B the table of T's bits (`rvBits_T_w`, entry
   e*w + k = bit k of T[e], w above T's widest entry and every k, registered as a listing table).  An
   enclosing loop then reads its index in that span only through a table read, so `trip-clocks`
   declares its exact step and a word costs its set bits only.  The listing's selector still reads
   T, and the VM checks each trip's declared step against the arm T selects there, so a B that
   disagreed with T would be a refused listing, not a shorter figure.  [point_tables]: the point's
   tables, from `--point`. *)
let set_bits = ref false
let point_tables : (string, int array) Hashtbl.t = Hashtbl.create 4
let max_bit_entries = 1_000_000

(* the bits tables registered by this compile: a later compile's point may give T other entries *)
let bits_registered : (string, unit) Hashtbl.t = Hashtbl.create 4

(* the bits table of T at width w (at least T's widest entry): entry e*w + k = bit k of T[e] *)
let bits_of_table (t : string) (need : int) : (string * int) option =
  match Hashtbl.find_opt point_tables t with
  | Some a when Array.length a > 0 && Array.for_all (fun x -> x >= 0) a ->
      let widest = Array.fold_left max 0 a in
      let rec width w = if w >= 62 || widest lsr w = 0 then w else width (w + 1) in
      let w = max 1 (max need (width 0)) in
      if w > 62 || Array.length a * w > max_bit_entries then None
      else begin
        let name = Printf.sprintf "rvBits_%s_%d" t w in
        if not (Hashtbl.mem bits_registered name) then begin
          Hashtbl.replace bits_registered name ();
          Sys_ast.register_table name
            (Array.init (Array.length a * w) (fun i -> (a.(i / w) lsr (i mod w)) land 1))
        end;
        Some (name, w)
      end
  | _ -> None

(* The bit of a point table a selector tests, as that table's bits table read: B[e*w + k], w above every
   value k takes ([upper]: k's largest value over the enclosing loops) *)
let selected_bit ~(upper : idx -> int option) (sel : idx) : idx option =
  if not !set_bits then None
  else
    let bit = match fold sel with Sub (Lit 1, Sub (Lit 1, x)) -> fold x | x -> x in
    match bit with
    | Mod (Div (Arr (t, e), Pow (Lit 2, k)), Lit 2) -> (
        let top = match fold k with Lit n -> Some n | k' -> upper k' in
        match top with
        | Some h when h >= 0 ->
            Option.map (fun (name, w) -> fold (Arr (name, Add (Mul (e, Lit w), k)))) (bits_of_table t (h + 1))
        | _ -> None)
    | _ -> None

let rec clockable (v : string) (e : idx) : bool =
  (not (List.mem v (expr_vars e)))
  ||
  match e with
  | Lit _ | Var _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) -> clockable v a && clockable v b
  | Div (a, b) | Mod (a, b) -> clockable v a && not (List.mem v (expr_vars b))
  | Arr (_, a) -> clockable v a
  | Sum (w, n, b) -> w <> v && clockable v n && clockable v b
  | Pow _ | TableMax _ | IfLt _ | RecBand _ -> false

(* Optimization `dyadic-clocks` (design 4.6a, S3): a loop whose trip span reads its index in a
   dyadic quotient A / 2^E (E moving by one per trip; `clockable` refuses an index in an
   exponent or a divisor) declares a step that telescopes, so that the loop lasts a closed form
   with no sum, instead of every trip lasting the longest:

     E never decreases in v:  A / 2^E  <=  (2A)/2^E - (2A)/2^E[v + 1]      summed: H(lo) - H(hi)
     E never increases in v:  A / 2^E  <=  (2A)/2^E - A/2^E                summed: (2A)/2^E(hi-1) - A/2^E(lo)
     (A/2^E + 1) / 2, E never decreasing:  =  A/2^E - A/2^E[v + 1]         summed: m(lo) - m(hi)
     (A/2^E + 1) / 2, E never increasing:  =  A/2^E - A/2^(E+1)            summed: A/2^E(hi-1) - A/2^(E(lo)+1)

   The first and third are differences P(v) - P(v + 1) of one expression.  The second and
   fourth are F(v) - G(v) with F(v) = G(v + 1) only where a trip follows (v <= hi - 2: there
   E(v) = E(v + 1) + 1, and an exponent is a truncated subtraction that stops at 0), so they sum
   to F(hi - 1) - G(lo), nothing being read past the last trip.

   by (2A)/2^(e+1) = A/2^e, (2A)/d >= 2 (A/d), A/2^e >= 2 (A/2^(e+1)), equal exponents give
   equal quotients, and (A/2^e + 1)/2 + A/2^(e+1) = A/2^e (`dyadic_facts`; Lean ProverFacts).  A constant subtracted from the trip span is dropped (a longer step).  Trips
   stay serial.  Used only where no other rule applies (not pipelined, not independent, not
   table-clocked), and only when step >= trip span is proved here; C6 spans proves it again
   from the listing, and the loop's end from the telescoped sum. *)
let dyadic_clocks = ref false

(* `exact-clocks` (with `dyadic-clocks`): a constant subtracted from the trip span stays in the step
   and in the total, where the step is proved at least that constant on every trip.  A power
   product's level of 2^i - 1 pipelined trips lasts (2^i - 2) P + S; its clock kept 2^i P + S, an idle
   tail of 2P after each level (Gidney2025 F16). *)
let exact_clocks = ref false

(* `level-clocks` (with `dyadic-clocks`): a trip span L 2^E with L falling by a constant per trip also telescopes
   (CainXu2026 F05, the decoded lookup's copy tree); see `dyadic_clock`. *)
let level_clocks = ref false

(* e never decreases (`up`) or never increases (`not up`) in v, at every natural valuation *)
let rec mono (up : bool) (v : string) (e : idx) : bool =
  (not (List.mem v (expr_vars e)))
  ||
  match e with
  | Var _ -> up
  | Add (a, b) | Mul (a, b) -> mono up v a && mono up v b
  | Sub (a, b) -> mono up v a && mono (not up) v b
  | Div (a, Lit k) when k >= 1 -> mono up v a
  | Div (a, Pow (Lit k, x)) when k >= 1 -> mono up v a && mono (not up) v x
  | Pow (Lit k, x) when k >= 1 -> mono up v x
  | _ -> false

(* The dyadic quotients N / 2^E of the expressions, and the facts between them, as pairs
   (x, y) for x >= y; `equal` decides the side conditions (under the caller's range). *)
let dyadic_facts ~(equal : idx -> idx -> bool) (es : idx list) : (idx * idx) list =
  let atoms = ref [] and halves = ref [] in
  let rec go (e : idx) =
    match e with
    | Div (n, Pow (Lit 2, x)) ->
        if not (List.mem (e, n, x) !atoms) then atoms := (e, n, x) :: !atoms;
        go n;
        go x
    (* the upper half (a + 1) / 2 of a quotient a *)
    | Div (Add ((Div (_, Pow (Lit 2, _)) as a), Lit 1), Lit 2)
    | Div (Add (Lit 1, (Div (_, Pow (Lit 2, _)) as a)), Lit 2) ->
        if not (List.mem (e, a) !halves) then halves := (e, a) :: !halves;
        go a
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
        go a;
        go b
    | _ -> ()
  in
  List.iter (fun e -> go (fold e)) es;
  List.concat_map
    (fun (a1, n1, e1) ->
      List.concat_map
        (fun (a2, n2, e2) ->
          if a1 = a2 then []
          else begin
            let twice = equal n1 (Mul (Lit 2, n2)) and same_n = equal n1 n2 in
            (if twice && equal e1 e2 then [ (a1, Mul (Lit 2, a2)) ] else [])
            @ (if twice && equal e1 (Add (e2, Lit 1)) then [ (a1, a2); (a2, a1) ] else [])
            @ (if same_n && equal e2 (Add (e1, Lit 1)) then
                 (a1, Mul (Lit 2, a2)) (* the upper half of a1 and a2, its lower half, make a1 *)
                 :: List.concat_map
                      (fun (h, a) -> if a = a1 then [ (Add (h, a2), a1); (a1, Add (h, a2)) ] else [])
                      !halves
               else [])
            @ if same_n && equal e1 e2 then [ (a1, a2) ] else []
          end)
        !atoms)
    !atoms

(* The dyadic quotients of the expressions named by fresh variables (the same quotient, the
   same variable): what `dyadic_facts` says of them is all a fit needs, and an exponent's own
   truncated subtractions then cost the prover no case. *)
let dyadic_abstract (es : idx list) : idx -> idx =
  let names : (idx * string) list ref = ref [] in
  let name e =
    match List.assoc_opt e !names with
    | Some x -> x
    | None ->
        let x = Printf.sprintf "rv_dyadic%d" (List.length !names) in
        names := (e, x) :: !names;
        x
  in
  let rec go (e : idx) : idx =
    match e with
    | Div (_, Pow (Lit 2, _)) -> Var (name e)
    | Add (a, b) -> Add (go a, go b)
    | Sub (a, b) -> Sub (go a, go b)
    | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b)
    | Mod (a, b) -> Mod (go a, go b)
    | e -> e
  in
  List.iter (fun e -> ignore (go (fold e))) es;
  fun e -> go (fold e)

(* The step and the closed-form total of a dyadic trip span, or None. *)
let rec dyadic_clock ?(keep = !exact_clocks) (v : string) (lo : idx) (hi : idx) (trip : idx) :
    (idx * idx) option =
  let kept = ref [] in
  let free e = not (List.mem v (expr_vars e)) in
  let at x e = fold (subst_idx [ (v, x) ] e) in
  let next e = at (Add (Var v, Lit 1)) e in
  let count = Sub (hi, lo) in
  let rec go (e : idx) : (idx * idx) option =
    if free e then Some (e, Mul (count, e))
    else
      match e with
      | Add (a, b) -> (
          match (go a, go b) with
          | Some (sa, ta), Some (sb, tb) -> Some (Add (sa, sb), Add (ta, tb))
          | _ -> None)
      | Mul (c, a) when free c -> Option.map (fun (sa, ta) -> (Mul (c, sa), Mul (c, ta))) (go a)
      | Mul (a, c) when free c -> Option.map (fun (sa, ta) -> (Mul (c, sa), Mul (c, ta))) (go a)
      (* `level-clocks`: a count that falls by a constant per trip, times a power of two whose exponent rises by
       one per trip (a copy tree's levels: level v copies a - v words of 2^v each):
         L 2^E  =  P(v + 1) - P(v)  with  P = (L + 2 d) 2^E,  d = L - L[v + 1]      summed: P(hi) - P(lo)
       as (L - d + 2 d) 2^(E+1) - (L + 2 d) 2^E = L 2^E.  The fit below proves it on the loop's range. *)
      | (Mul (l, (Pow (Lit 2, x) as p)) | Mul ((Pow (Lit 2, x) as p), l))
        when !level_clocks && (not (free l)) && mono false v l && mono true v x ->
          (* d read at the first trip; the fit below proves the step covers every trip, and the total is the
           telescoped sum of the steps whatever d is *)
          let d =
            match (fold (Sub (l, next l)), fold (Sub (at lo l, at (Add (lo, Lit 1)) l))) with
            | Lit d, _ | _, Lit d -> d
            | _ -> 1
          in
          let pp = Mul (Add (l, Lit (2 * d)), p) in
          Some (Sub (next pp, pp), Sub (at hi pp, at lo pp))
      | (Mul (l, Add (a, b)) | Mul (Add (a, b), l)) when !level_clocks && not (free l) ->
          go (Add (Mul (l, a), Mul (l, b)))
      | (Mul (l, Mul (c, a)) | Mul (Mul (c, a), l)) when !level_clocks && free c && not (free l) ->
          Option.map (fun (sa, ta) -> (Mul (c, sa), Mul (c, ta))) (go (Mul (l, a)))
      | Sub (a, c) when free c && keep ->
          Option.map
            (fun (sa, ta) ->
              kept := (sa, c) :: !kept;
              (Sub (sa, c), Sub (ta, Mul (count, c))))
            (go a)
      | Sub (a, c) when free c -> go a
      | Div (n, Pow (Lit 2, x)) when free n && mono true v x ->
          let h = Div (Mul (Lit 2, n), Pow (Lit 2, x)) in
          Some (Sub (h, next h), Sub (at lo h, at hi h))
      | Div (n, Pow (Lit 2, x)) when free n && mono false v x ->
          let f = Div (Mul (Lit 2, n), Pow (Lit 2, x)) in
          Some (Sub (f, e), Sub (at (Sub (hi, Lit 1)) f, at lo e))
      | (Div (Add (Div (n, Pow (Lit 2, x)), Lit 1), Lit 2) | Div (Add (Lit 1, Div (n, Pow (Lit 2, x))), Lit 2))
        when free n && mono true v x ->
          let m = Div (n, Pow (Lit 2, x)) in
          Some (Sub (m, next m), Sub (at lo m, at hi m))
      | (Div (Add (Div (n, Pow (Lit 2, x)), Lit 1), Lit 2) | Div (Add (Lit 1, Div (n, Pow (Lit 2, x))), Lit 2))
        when free n && mono false v x ->
          let m = Div (n, Pow (Lit 2, x)) and q = Div (n, Pow (Lit 2, Add (x, Lit 1))) in
          Some (Sub (m, q), Sub (at (Sub (hi, Lit 1)) m, at lo q))
      (* A power of two whose exponent moves with v (a loop over the levels of a power product):
         E never decreasing:  2^E  <=  2^E[v + 1] - 2^E     summed: 2^E(hi) - 2^E(lo)
         E never increasing:  2^E  <=  2^(E+1) - 2^(E[v + 1] + 1)    summed: 2^(E(lo)+1) - 2^(E(hi)+1)
       The first is F(v) - G(v) with F = G(v + 1), the second P(v) - P(v + 1); each fits when E
       moves by one per trip, which the fit below proves with the facts on powers of two. *)
      | Pow (Lit 2, x) when mono true v x ->
          let f = next e in
          Some (Sub (f, e), Sub (at (Sub (hi, Lit 1)) f, at lo e))
      | Pow (Lit 2, x) when mono false v x ->
          (* P = 2^(E+1).  An exponent a - (v + c) is written a - (v + c - 1): equal where a >= v + c,
           and free of the truncation that P(v + 1) would otherwise meet at the last trip. *)
          let succ =
            match x with
            | (Sub (a, Add (Var w, Lit c)) | Sub (a, Add (Lit c, Var w))) when w = v && c >= 1 ->
                Sub (a, if c = 1 then Var v else Add (Var v, Lit (c - 1)))
            | _ -> Add (x, Lit 1)
          in
          let p = Pow (Lit 2, succ) in
          Some (Sub (p, next p), Sub (at lo p, at hi p))
      | _ -> None
  in
  match go (fold trip) with
  | None -> None
  | Some (step, total) ->
      (* step >= trip span on lo <= v <= hi - 1, with the dyadic facts *)
      let c0 = Sysc_prove.empty () in
      let pv = Sysc_prove.poly c0 (Var v) in
      let ctx =
        Sysc_prove.extend
          (Sysc_prove.extend c0 (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
          (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1))
      in
      let equal a b = try Sysc_prove.equal ~ctx a b with _ -> false in
      let facts = dyadic_facts ~equal [ step; trip ] in
      let abs = dyadic_abstract (step :: trip :: List.concat_map (fun (x, y) -> [ x; y ]) facts) in
      let ctx =
        List.fold_left
          (fun c (x, y) ->
            Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 (abs x)) (Sysc_prove.poly c0 (abs y))))
          ctx facts
      in
      let fits () =
        try
          Sysc_prove.geq ~ctx (abs step) (abs trip)
          && List.for_all (fun (sa, c) -> Sysc_prove.geq ~ctx (abs sa) (abs c)) !kept
        with _ -> false
      in
      (* the facts on powers of two are the prover's strong ones *)
      let ok =
        fits ()
        ||
        (Sysc_prove.strong := true;
         Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) fits)
      in
      if Sys.getenv_opt "SYSC_DYADIC_TRACE" <> None then
        List.iter
          (fun (x, y) -> Printf.eprintf "[dyadic]   fact %s >= %s\n%!" (pp x) (pp y))
          (dyadic_facts ~equal [ step; trip ]);
      if Sys.getenv_opt "SYSC_DYADIC_TRACE" <> None then
        Printf.eprintf "[dyadic] loop %s: trip %s, step %s, total %s, fits %b\n%!" v
          (pp (fold trip))
          (pp step)
          (pp (fold total))
          ok;
      if ok && !kept <> [] then
        (* the sum of a step with a subtraction does not telescope: the loop lasts the sum itself *)
        let w = fresh_sum "rv_trip" in
        Some (step, Sum (w, count_bound lo hi, fold (subst_idx [ (v, Add (lo, Var w)) ] step)))
      else if ok then Some (step, fold total)
      else if keep then dyadic_clock ~keep:false v lo hi trip
      else None

let reset () =
  set_bits := false;
  Hashtbl.reset point_tables;
  Hashtbl.reset bits_registered;
  exact_clocks := false;
  trip_clocks := false;
  dyadic_clocks := false;
  level_clocks := false
