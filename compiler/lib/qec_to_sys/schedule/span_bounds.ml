(* P6 schedule, spans and trip counts: exact simplification and upper bounds. *)

open Gexpr
open Sysc_ir
open Service_demand
open Schedule_profile

(* A clock or span, exactly simplified and kept as a polynomial when small. *)
let prof_count (cat : string) =
  if profiling then begin
    let c =
      match Hashtbl.find_opt prof_times cat with
      | Some c -> c
      | None ->
          let c = ref 0. in
          Hashtbl.replace prof_times cat c;
          c
    in
    c := !c +. 1.
  end

(* `clean` depends on the expression, the facts in force (`Linear_facts.facts_gen` changes whenever
   they do) and the unit's quantified requires (the memo is cleared per unit), so equal
   expressions under one generation clean alike (P6 performance; SYSC_CLEAN_MEMO=0 turns it off;
   byte-identical listings on the corpus and GE2021). *)
(* `List.mem v (expr_vars e)` (v free in e: a sum's binder hides its body's occurrences), answered by a walk
   that stops at the first occurrence.  A placed packed loop is emitted by rewriting every index of its listing
   that reads its start; the listing is read again at every placement, and building each index's variable list
   would be 105 of the 106 s of emission in a CainXu unit (282 placements, 564,208 indices).  Those indices
   are small (at most 99 nodes, 6 on average) and every placement's start is a fresh variable, so they are
   walked directly; an index of more than `occurs_budget` nodes is walked with a memo per variable that reads
   each shared node once (physical identity).  A memo for every index would cost 14 of the 15 s of emission:
   similar indices hash alike, and chains of thousands of entries are scanned. *)
let occurs_budget = 256

let occurs (v : string) (e : idx) : bool =
  let budget = ref occurs_budget in
  let rec small (x : idx) =
    match x with
    | Lit _ -> false
    | Var u -> String.equal u v
    | _ -> (
        decr budget;
        if !budget < 0 then raise_notrace Exit;
        match x with
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> small a || small b
        | Arr (_, a) | TableMax (_, a) -> small a
        | IfLt (a, b, c, d) -> small a || small b || small c || small d
        | RecBand (a, b, c) -> small a || small b || small c
        | Sum (w, n, b) -> small n || ((not (String.equal w v)) && small b)
        | Lit _ | Var _ -> false)
  in
  match small e with
  | r -> r
  | exception Exit ->
      (* at most 2,000,000 entries over all the variables' memos (each could hold as many before) *)
      if !occurs_entries > 2_000_000 then begin
        Hashtbl.reset occurs_memo;
        occurs_entries := 0
      end;
      let memo =
        match Hashtbl.find_opt occurs_memo v with
        | Some m -> m
        | None ->
            if Hashtbl.length occurs_memo >= 64 then begin
              Hashtbl.reset occurs_memo;
              occurs_entries := 0
            end;
            let m = Sysc_ir.PhysNode.create 1024 in
            Hashtbl.replace occurs_memo v m;
            m
      in
      let rec go (x : idx) =
        match x with
        | Lit _ -> false
        | Var u -> String.equal u v
        | _ -> (
            match Sysc_ir.PhysNode.find_opt memo x with
            | Some r -> r
            | None ->
                let r =
                  match x with
                  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
                      go a || go b
                  | Arr (_, a) | TableMax (_, a) -> go a
                  | IfLt (a, b, c, d) -> go a || go b || go c || go d
                  | RecBand (a, b, c) -> go a || go b || go c
                  | Sum (w, n, b) -> go n || ((not (String.equal w v)) && go b)
                  | Lit _ | Var _ -> false
                in
                incr occurs_entries;
                Sysc_ir.PhysNode.replace memo x r;
                r)
      in
      go e

let clean_memo_on = Sys.getenv_opt "SYSC_CLEAN_MEMO" <> Some "0"

let clean (e : idx) : idx =
  prof "clean" (fun () ->
      prof_count "clean calls";
      let raw () = Polynomial_forms.normalize ~limit:128 (Polynomial_forms.simplify_exact (fold e)) in
      if not clean_memo_on then raw ()
      else begin
        let key = (!Linear_facts.facts_gen, e) in
        match Hashtbl.find_opt clean_memo key with
        | Some r ->
            prof_count "clean memo hits";
            r
        | None ->
            let r = raw () in
            (* 50,000 entries: a clock's normal form is kilobytes, and 200,000 hold a gigabyte (IonQ's P6) *)
            if Hashtbl.length clean_memo > 50_000 then Hashtbl.reset clean_memo;
            Hashtbl.replace clean_memo key r;
            r
      end)

(* A span as the caller's clock advances by it: every 0/1 presence left after exact
   simplification (a block-aliasing indicator over address parameters) bounded by 1.
   An upper bound of the span: what follows starts no earlier than it may, and a
   loop's period still covers every trip.  A unit's own declared span stays exact. *)
(* In a self-recursive unit the presences of its rank (the step and base-case guards) stay
   exact while its body is placed: the recurrence S(r) >= step + k S(r-1) bounds the body
   only if the guard not taken takes no time.  A guard not taken but charged at its bound
   placed the base case after two phantom children (found by the VM's CALL_SPAN). *)
let exact_ranks : string list ref = ref []

(* `P·x + (1 − P)·y`, P = [X >= 1] and 1 − P = [1 − X >= 1] (how the `.qec` writes a minimum or a
   choice), is at most max(x, y) = x + (y − x); bounding each presence by 1 would charge x + y.
   Applied before the presences are bounded.
   `min-arms` (off by default; finding F41): when X is y − x, the pair is the minimum of x and y
   (P holds exactly when y is the larger), so it is at most x, P's own arm.  Charging the
   maximum gives a call `cxCascade(min(w, m − j w))` the span of m − j w qubits at every trip. *)
let min_arms = ref false

let exclusive_max (e : idx) : idx =
  let pres = function
    | Sub (Lit 1, Sub (Lit 1, x)) when not (List.exists (fun r -> List.mem r (expr_vars x)) !exact_ranks) ->
        Some x
    | _ -> None
  in
  let weighted = function
    | Mul (p, x) when pres p <> None -> Some (Option.get (pres p), x)
    | Mul (x, p) when pres p <> None -> Some (Option.get (pres p), x)
    | _ -> None
  in
  let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let rec go e =
    match e with
    | Add _ -> (
        let ts = List.map go (summands e) in
        let rec pair acc = function
          | [] -> List.rev acc
          | t :: rest -> (
              match weighted t with
              | Some (x1, a) -> (
                  let partner =
                    List.find_opt
                      (fun u ->
                        match weighted u with
                        | Some (x2, _) -> fold x1 = fold (Sub (Lit 1, x2)) || fold x2 = fold (Sub (Lit 1, x1))
                        | None -> false)
                      rest
                  in
                  match partner with
                  | Some u ->
                      let x2, b = Option.get (weighted u) in
                      (* the arm of the presence itself (px its argument, pv its value), and the
                           complement's value *)
                      let px, pv, cv = if fold x2 = fold (Sub (Lit 1, x1)) then (x1, a, b) else (x2, b, a) in
                      let minimum = !min_arms && try Sysc_prove.equal px (Sub (cv, pv)) with _ -> false in
                      pair
                        ((if minimum then pv else Add (a, Sub (b, a))) :: acc)
                        (List.filter (fun v -> v != u) rest)
                  | None -> pair (t :: acc) rest)
              | None -> pair (t :: acc) rest)
        in
        match pair [] ts with [] -> Lit 0 | t :: rest -> List.fold_left (fun a b -> Add (a, b)) t rest)
    | Sub (a, b) -> Sub (go a, b)
    | Mul (a, b) -> Mul (go a, go b)
    | e -> e
  in
  go e

(* `bit-slots` (off unless named): in a span, a bit of a parameter table (`T[e] / c % 2`: the trip count of a
   frame update or of a gate under a table bit) is charged as set, and where a span falls with it as clear.  A
   span then reads no table: a loop over a table's bits has a period where `trip-clocks` gives it a step, and
   the units above it have spans and time stamps without the table.  The VM, given a table by its bounds
   only, charges a trip count that reads it at its maximum and fixes a step's table bits one value at a
   time, at most 64 combinations; it refuses a table read in a period or in a time stamp.  Without the
   option, in a small exponentiation (words of 16 bits, their write a loop over the addresses at each
   literal bit) the loop over the steps of a multiplication has the table bits of a whole lookup in its
   step, and the VM refuses it; a loop over the bits of a word, the bit's position in an exponent, is
   never clocked.  `bits_up` is an
   upper bound and `bits_down` a lower one: sums and products of naturals grow with their parts, a truncated
   subtraction falls with its right part, a quotient grows with its numerator. *)
let bit_slots = ref false

let rec reads_table (e : idx) : bool =
  match e with
  | Arr _ -> true
  | Lit _ | Var _ | RecBand _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      reads_table a || reads_table b
  | TableMax (_, a) -> reads_table a
  | IfLt (a, b, c, d) -> reads_table a || reads_table b || reads_table c || reads_table d
  | Sum (_, n, b) -> reads_table n || reads_table b

let rec bits_bound (up : bool) (e : idx) : idx =
  if not (reads_table e) then e
  else
    match e with
    | Mod (_, Lit 2) -> Lit (if up then 1 else 0)
    | Add (a, b) -> Add (bits_bound up a, bits_bound up b)
    | Mul (a, b) -> Mul (bits_bound up a, bits_bound up b)
    | Sub (a, b) -> Sub (bits_bound up a, bits_bound (not up) b)
    | Div (a, b) when not (reads_table b) -> Div (bits_bound up a, b)
    | Sum (w, n, b) -> Sum (w, bits_bound up n, bits_bound up b)
    | e -> e

let bits_up (e : idx) : idx = if !bit_slots then bits_bound true e else e

(* An upper bound of a loop's trip count hi - lo, for its span.  A minimum in hi is at most
   either argument and a maximum in lo at least either (choices as `Linear_bounds.choice` reads
   them), so each pairing bounds the count; the one whose linear form is shortest is used, so
   `min(A, k w + w) - k w` is bounded by w, not by A + w.  The loop keeps its exact bounds. *)
let count_bound (lo : idx) (hi : idx) : idx =
  let choice e =
    match Linear_bounds.choice e with Some c -> Some c | None -> Linear_bounds.choice (fold e)
  in
  let ups = match choice hi with Some (Linear_bounds.Min (a, b)) -> [ a; b ] | _ -> [ hi ]
  and downs = match choice lo with Some (Linear_bounds.Max (a, b)) -> [ a; b ] | _ -> [ lo ] in
  match (ups, downs) with
  | [ _ ], [ _ ] -> fold (bits_up (Sub (hi, lo)))
  | _ ->
      let size e =
        let t, c = Exact_forms.exact e in
        (List.fold_left (fun n (a, _) -> n + String.length a) 0 t, c)
      in
      let cands = List.concat_map (fun u -> List.map (fun d -> fold (Sub (u, d))) downs) ups in
      List.fold_left
        (fun best e -> if compare (size e) (size best) < 0 then e else best)
        (List.hd cands) (List.tl cands)

(* A presence of a remainder (`1 - (1 - x % g)`, the leftover job of a decode batch) stays
   exact: it is a function of the count alone, and bounding it by 1 reserves the leftover's
   slot at every count the batch divides (finding F15). *)
let rec remainder_test (x : idx) : bool =
  match x with Mod (_, Lit g) -> g > 0 | Mul (Lit _, y) | Mul (y, Lit _) -> remainder_test y | _ -> false

let span_bound (e : idx) : idx =
  prof "span_bound" @@ fun () ->
  Table_numbers.settle
  @@ clean
       (presence_rewrite
          (function
            | Sub (_, Sub (_, x)) ->
                (not (remainder_test x)) && not (List.exists (fun v -> List.mem v (expr_vars x)) !exact_ranks)
            | _ -> true)
          (clean (exclusive_max (fold (bits_up e)))))

let callee_span ctx name args =
  prof "callee_span" @@ fun () ->
  match Hashtbl.find_opt ctx.spans name with
  | None -> refuse "call to `%s` before its span is known" name
  | Some sp ->
      let fs = Hashtbl.find ctx.formals name in
      if List.length fs <> List.length args then refuse "call `%s`: arity" name;
      span_bound (subst_idx (List.combine fs args) sp)

let reset () =
  bit_slots := false;
  exact_ranks := [];
  min_arms := false
