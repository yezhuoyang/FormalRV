(* Kept operations, the canonical keys of indices. *)

open Gexpr

exception Changed of string

let changed fmt = Printf.ksprintf (fun s -> raise (Changed s)) fmt

(* SYSC_C6_STATS=1: canonical keys counted and timed (K6 keys every operation by them) *)
let ck_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"

let ck_n = ref 0
and ck_t = ref 0.0
and ck_len = ref 0
and ck_max = ref 0
and ck_last = ref 0.0

(* The checkers' canonical keys, memoised by the folded expression's structure: a lookup's
   dispatch keys the same operands in every arm, and a key costs a normal form (`Polynomial_forms.poly`).
   Two structurally equal expressions are equal values, so they may share a key (an expression
   too large for a normal form is otherwise keyed by its physical identity). *)
let ck_memo : (idx, string) Hashtbl.t = Hashtbl.create 4096

(* Indices are shared DAGs whose tree size can be exponential: each shared node is rebuilt once
   (physical identity, a memo of this call), and a node none of whose children changed is returned
   as it is, so the result is the input itself wherever `merge` never applies (a tree walk takes
   GE2021's P6 from 6 minutes to hours).  `merge a' b'` is asked at every subtraction `a - b`, with
   its children already rebuilt, and may give the one subtraction that the nest `a' - b'` is;
   `div a' b'` likewise at every division `a / b`. *)
let rebuild_subs ?(div = fun _ _ -> None) (merge : idx -> idx -> idx option) (e : idx) : idx =
  let memo = Sysc_ir.PhysNode.create 64 in
  let rec go (e : idx) : idx =
    match Sysc_ir.PhysNode.find_opt memo e with
    | Some r -> r
    | None ->
        let two mk a b =
          let a' = go a and b' = go b in
          if a' == a && b' == b then e else mk a' b'
        in
        let r =
          match e with
          | Sub (a, b) -> (
              let a' = go a and b' = go b in
              match merge a' b' with Some m -> m | None -> if a' == a && b' == b then e else Sub (a', b'))
          | Add (a, b) -> two (fun a b -> Add (a, b)) a b
          | Mul (a, b) -> two (fun a b -> Mul (a, b)) a b
          | Pow (a, b) -> two (fun a b -> Pow (a, b)) a b
          | Div (a, b) -> (
              let a' = go a and b' = go b in
              match div a' b' with Some m -> m | None -> if a' == a && b' == b then e else Div (a', b'))
          | Mod (a, b) -> two (fun a b -> Mod (a, b)) a b
          | Arr (n, a) ->
              let a' = go a in
              if a' == a then e else Arr (n, a')
          | TableMax (n, a) ->
              let a' = go a in
              if a' == a then e else TableMax (n, a')
          | IfLt (a, b, c, d) ->
              let a' = go a and b' = go b and c' = go c and d' = go d in
              if a' == a && b' == b && c' == c && d' == d then e else IfLt (a', b', c', d')
          | RecBand (a, b, c) ->
              let a' = go a and b' = go b and c' = go c in
              if a' == a && b' == b && c' == c then e else RecBand (a', b', c')
          | Sum (v, a, b) -> two (fun a b -> Sum (v, a, b)) a b
          | Lit _ | Var _ -> e
        in
        Sysc_ir.PhysNode.replace memo e r;
        r
  in
  go e

(* `(c*x)/d` is `(c/d)*x` when d divides c (floor division of a multiple is exact): one value, two
   spellings (P6 folds Pinnacle's `2^(2*w3 - 2*w3/2)` to `2^w3`, the ASC keeps `2*w3/2`, and K6
   would count a |Y+> request of `pnVentApply` as dropped), so they get one key *)
let exact_div (a : idx) (b : idx) : idx option =
  if not !Linear_facts.normal_keys then None
  else
    match (a, b) with
    | (Mul (Lit c, x) | Mul (x, Lit c)), Lit d when d > 0 && c >= 0 && c mod d = 0 ->
        Some (if c / d = 1 then x else Mul (Lit (c / d), x))
    | _ -> None

(* `(x - a) - b` is `x - (a + b)` for literals a, b under truncated subtraction, and `fold` keeps
   the nest: one value, two spellings (P5 writes a fresh |Y+> block of Gidney2025's `gidneyCompare`
   at `287025*((n - 1) - 1)`, the listing prints `287025*(n - 2)`), so they get one key *)
let merge_monus : idx -> idx =
  rebuild_subs ~div:exact_div (fun a b ->
      match (a, b) with
      | Sub (x, Lit c), Lit b when c >= 0 && b >= 0 -> Some (Sub (x, Lit (Gexpr.checked_add c b)))
      | _ -> None)

(* The same identity for any subexpressions: `(x - c) - b` is `x - (c + b)` at every valuation,
   since every index denotes a natural (`NExpr.eval` is into `Nat`, where it is `Nat.sub_sub`; the
   parsers, `checked_add` and the normaliser service admit no negative literal, and
   `Polynomial_forms.poly` already reads a difference with nonnegative coefficients as never truncating).
   GE2021's inverse QFT read cut by `distance-loops`: the ASC holds a workspace at
   `(q - (q - z)) - 1`, the listing at `q - (1 + (q - z))`.  Used only by `ck_nest`, K6's second
   reading of a scope whose plain keys disagree: every node it rebuilds is new to `Sysc_lin`'s
   memo of normal forms, so keying every operand this way (K4 and K5 compare operands through
   `ck`) would hold GE2021's K5 for more than ten minutes where it takes 30 s *)
let merge_monus_nest : idx -> idx =
  rebuild_subs (fun a b -> match a with Sub (x, c) -> Some (Sub (x, Add (c, b))) | _ -> None)

let ck_plain (e : idx) : string =
  let t0 = if ck_stats then Unix.gettimeofday () else 0.0 in
  (* a variable, a literal, or a variable plus a nonzero literal is its own fold, so it is looked
     up as it is: folding a freshly built `base + k` (~400 ns) would be most of a key's cost, and K6 keys
     every operand of every operation (35 million keys in the CainXu2026 fan ladders) *)
  (* `fold_shared`: the same expression, built on the operand's own nodes (K5 keys every placed
     address `base + k`; `fold` copies its base each time, which doubles IonQ's K5 footprint) *)
  let f = match e with Var _ | Lit _ -> e | Add (Var _, Lit k) when k <> 0 -> e | _ -> fold_shared e in
  let r =
    match Hashtbl.find_opt ck_memo f with
    | Some k -> k
    | None ->
        (* without a nest of subtractions the input is returned as it is: no second fold *)
        let m = merge_monus f in
        let k = if m == f then Polynomial_forms.canon_key f else Polynomial_forms.canon_key (fold m) in
        if Hashtbl.length ck_memo > 200_000 then Hashtbl.reset ck_memo;
        Hashtbl.replace ck_memo f k;
        k
  in
  if ck_stats then begin
    let now = Unix.gettimeofday () in
    incr ck_n;
    ck_t := !ck_t +. (now -. t0);
    ck_len := !ck_len + String.length r;
    ck_max := max !ck_max (String.length r);
    if now -. !ck_last > 60.0 then begin
      ck_last := now;
      Printf.eprintf "[ck stats] %d keys (%.1f s), memo %d entries, %d chars, longest %d\n%!" !ck_n !ck_t
        (Hashtbl.length ck_memo) !ck_len !ck_max
    end
  end;
  r

(* Keys under the symbolic nest identity, for K6's second reading of a scope (`k6_scope`): only
   the operations whose plain keys did not match are keyed so, never a scope K6 accepts *)
let nest_keys = ref false
let ck_nest_memo : (idx, string) Hashtbl.t = Hashtbl.create 64

let ck_nest (e : idx) : string =
  let f = fold e in
  match Hashtbl.find_opt ck_nest_memo f with
  | Some k -> k
  | None ->
      let m = merge_monus f in
      let g = if m == f then f else fold m in
      let k = Polynomial_forms.canon_key (merge_monus_nest g) in
      if Hashtbl.length ck_nest_memo > 200_000 then Hashtbl.reset ck_nest_memo;
      Hashtbl.replace ck_nest_memo f k;
      k

let ck (e : idx) : string = if !nest_keys then ck_nest e else ck_plain e

(* `f` with every key read under the nest identity; the plain keys again after it, also when it raises *)
let with_nest_keys f =
  nest_keys := true;
  Fun.protect ~finally:(fun () -> nest_keys := false) f

(* `Exact_forms.exact` of a folded expression, memoised by structure like `ck` (C6 reads the cells
   of every operation of a lookup's dispatch arms, the same operands arm after arm) *)
let exact_memo : (idx, (string * int) list * int) Hashtbl.t = Hashtbl.create 4096
let exact_fact_memo : (int * idx, (string * int) list * int) Hashtbl.t = Hashtbl.create 4096

let exact_of (e : idx) : (string * int) list * int =
  let f = fold_shared e in
  (* under a unit's facts a subtraction can be exact: Sysc_lin keeps those forms per fact
     context, so they never reach this context-free memo *)
  (* under Sysc_lin's product rules (`with_fact_atoms`) products multiply out: never memoized *)
  if !Linear_bounds.fact_atoms then Exact_forms.exact f
  else if Linear_bounds.has_facts () then begin
    let k = (!Linear_facts.facts_gen, f) in
    match Hashtbl.find_opt exact_fact_memo k with
    | Some r -> r
    | None ->
        let r = Exact_forms.exact f in
        if Hashtbl.length exact_fact_memo > 200_000 then Hashtbl.reset exact_fact_memo;
        Hashtbl.replace exact_fact_memo k r;
        r
  end
  else
    match Hashtbl.find_opt exact_memo f with
    | Some r -> r
    | None ->
        let r = Exact_forms.exact f in
        if Hashtbl.length exact_memo > 200_000 then Hashtbl.reset exact_memo;
        Hashtbl.replace exact_memo f r;
        r

(* where K6 and C6 are (a tool's heartbeat thread prints it) *)
let k6_where = ref "start"

(* SYSC_C6_STATS=1 also times K6 (below): `same` by how it decides *)
let k6_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"

let k6_st = Array.make 8 0.0
and k6_cnt = Array.make 8 0

let k6_last = ref 0.0

let k6_note k t0 =
  let now = Unix.gettimeofday () in
  k6_st.(k) <- k6_st.(k) +. (now -. t0);
  k6_cnt.(k) <- k6_cnt.(k) + 1;
  if now -. !k6_last > 60.0 then begin
    k6_last := now;
    Printf.eprintf
      "[k6 stats] same: physical %d, keys %d (%.1f s), prover %d (%.1f s); k6_scope %d (%.1f s); requests %d \
       (%.1f s); c6_order %d (%.1f s); canonical keys %d (%.1f s, %d chars, longest %d)\n\
       %!"
      k6_cnt.(0) k6_cnt.(1) k6_st.(1) k6_cnt.(2) k6_st.(2) k6_cnt.(3) k6_st.(3) k6_cnt.(4) k6_st.(4)
      k6_cnt.(5) k6_st.(5) !ck_n !ck_t !ck_len !ck_max
  end

let same (a : idx) (b : idx) : bool =
  if not k6_stats then a == b || ck a = ck b || Sysc_prove.equal a b
  else if a == b then (
    k6_note 0 (Unix.gettimeofday ());
    true)
  else begin
    let t0 = Unix.gettimeofday () in
    let r = ck a = ck b in
    k6_note 1 t0;
    r
    ||
    let t1 = Unix.gettimeofday () in
    let r = Sysc_prove.equal a b in
    k6_note 2 t1;
    r
  end

let reset () =
  ck_n := 0;
  ck_t := 0.0;
  ck_len := 0;
  ck_max := 0;
  ck_last := 0.0;
  Hashtbl.reset ck_memo;
  Hashtbl.reset ck_nest_memo;
  nest_keys := false;
  Hashtbl.reset exact_memo;
  Hashtbl.reset exact_fact_memo;
  k6_where := "start";
  Array.fill k6_st 0 (Array.length k6_st) 0.0;
  Array.fill k6_cnt 0 (Array.length k6_cnt) 0;
  k6_last := 0.0
