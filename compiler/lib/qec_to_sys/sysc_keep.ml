(* P4, P5 and P6 keep each unit's operations (design 4.8; finding F20).

   C2 validates the gate content of the expanded program (VPC).  The three checks here carry
   that result to the listing: each compares a pass's output with its input, unit by unit,
   symbolically, so the comparison holds at every parameter point.

   K4  P4 only inserts system calls: the VSC without its requests, releases and routes is
       the VPC, statement for statement.
   K5  P5 only chooses addresses: the ASC is the VSC with every group qubit `g[e]` at
       `base(g) + e` and every invented record `g[e]` at `base(g) + e`, for one base per
       group; a `.qec` record stays at its place in the unit's `.qec` frame; a call passes
       the same arguments, with the group bases substituted.
   K6  P6 only chooses times: in every scope the listing holds the ASC's operations and calls
       (as a multiset: a segment is emitted in program order, but the check does not rely on
       it) and its loops, guards and dispatches in order, with equal bounds, conditions and
       selectors.  Three shapes P6 introduces are recognized: a request of `count` qubits at
       `base` split into batches of at most L (trip v requests `min(L, count - v*L)` qubits at
       `base + v*L`, for `[count >= 1] + (count - 1)/L` trips), an operation of symbolic width
       under a 0/1-trip loop, and two exclusive 0/1-trip loops merged into a dispatch.

   Not checked here: that distinct groups get disjoint addresses (C5), and that the times
   respect the dependences (C6). *)

open Gexpr
open Sysc_ir
module S = Sys_ast

exception Changed of string
let changed fmt = Printf.ksprintf (fun s -> raise (Changed s)) fmt

(* SYSC_C6_STATS=1: canonical keys counted and timed (K6 keys every operation by them) *)
let ck_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"
let ck_n = ref 0 and ck_t = ref 0.0 and ck_len = ref 0 and ck_max = ref 0 and ck_last = ref 0.0
(* The checkers' canonical keys, memoised by the folded expression's structure: a lookup's
   dispatch keys the same operands in every arm, and a key costs a normal form (`Sysc_lin.poly`).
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
  let rec go (e : idx) : idx = match Sysc_ir.PhysNode.find_opt memo e with
    | Some r -> r
    | None ->
        let two mk a b = let a' = go a and b' = go b in if a' == a && b' == b then e else mk a' b' in
        let r = match e with
          | Sub (a, b) ->
              let a' = go a and b' = go b in
              (match merge a' b' with
               | Some m -> m
               | None -> if a' == a && b' == b then e else Sub (a', b'))
          | Add (a, b) -> two (fun a b -> Add (a, b)) a b
          | Mul (a, b) -> two (fun a b -> Mul (a, b)) a b
          | Pow (a, b) -> two (fun a b -> Pow (a, b)) a b
          | Div (a, b) ->
              let a' = go a and b' = go b in
              (match div a' b' with
               | Some m -> m
               | None -> if a' == a && b' == b then e else Div (a', b'))
          | Mod (a, b) -> two (fun a b -> Mod (a, b)) a b
          | Arr (n, a) -> let a' = go a in if a' == a then e else Arr (n, a')
          | TableMax (n, a) -> let a' = go a in if a' == a then e else TableMax (n, a')
          | IfLt (a, b, c, d) ->
              let a' = go a and b' = go b and c' = go c and d' = go d in
              if a' == a && b' == b && c' == c && d' == d then e else IfLt (a', b', c', d')
          | RecBand (a, b, c) ->
              let a' = go a and b' = go b and c' = go c in
              if a' == a && b' == b && c' == c then e else RecBand (a', b', c')
          | Sum (v, a, b) -> two (fun a b -> Sum (v, a, b)) a b
          | Lit _ | Var _ -> e in
        Sysc_ir.PhysNode.replace memo e r; r in
  go e
(* `(c*x)/d` is `(c/d)*x` when d divides c (floor division of a multiple is exact): one value, two
   spellings (P6 folds Pinnacle's `2^(2*w3 - 2*w3/2)` to `2^w3`, the ASC keeps `2*w3/2`, and K6
   would count a |Y+> request of `pnVentApply` as dropped), so they get one key *)
let exact_div (a : idx) (b : idx) : idx option = if not !Sysc_lin.normal_keys then None else match a, b with
  | (Mul (Lit c, x) | Mul (x, Lit c)), Lit d when d > 0 && c >= 0 && c mod d = 0 ->
      Some (if c / d = 1 then x else Mul (Lit (c / d), x))
  | _ -> None
(* `(x - a) - b` is `x - (a + b)` for literals a, b under truncated subtraction, and `fold` keeps
   the nest: one value, two spellings (P5 writes a fresh |Y+> block of Gidney2025's `gidneyCompare`
   at `287025*((n - 1) - 1)`, the listing prints `287025*(n - 2)`), so they get one key *)
let merge_monus : idx -> idx =
  rebuild_subs ~div:exact_div (fun a b -> match a, b with
    | Sub (x, Lit c), Lit b when c >= 0 && b >= 0 -> Some (Sub (x, Lit (Gexpr.checked_add c b)))
    | _ -> None)
(* The same identity for any subexpressions: `(x - c) - b` is `x - (c + b)` at every valuation,
   since every index denotes a natural (`NExpr.eval` is into `Nat`, where it is `Nat.sub_sub`; the
   parsers, `checked_add` and the normaliser service admit no negative literal, and
   `Sysc_lin.poly` already reads a difference with nonnegative coefficients as never truncating).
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
  let f = match e with
    | Var _ | Lit _ -> e
    | Add (Var _, Lit k) when k <> 0 -> e
    | _ -> fold_shared e in
  let r = match Hashtbl.find_opt ck_memo f with
    | Some k -> k
    | None ->
        (* without a nest of subtractions the input is returned as it is: no second fold *)
        let m = merge_monus f in
        let k = if m == f then Sysc_lin.canon_key f else Sysc_lin.canon_key (fold m) in
        if Hashtbl.length ck_memo > 200_000 then Hashtbl.reset ck_memo;
        Hashtbl.replace ck_memo f k; k in
  if ck_stats then begin
    let now = Unix.gettimeofday () in
    incr ck_n; ck_t := !ck_t +. (now -. t0);
    ck_len := !ck_len + String.length r; ck_max := max !ck_max (String.length r);
    if now -. !ck_last > 60.0 then begin
      ck_last := now;
      Printf.eprintf "[ck stats] %d keys (%.1f s), memo %d entries, %d chars, longest %d\n%!"
        !ck_n !ck_t (Hashtbl.length ck_memo) !ck_len !ck_max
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
      let k = Sysc_lin.canon_key (merge_monus_nest g) in
      if Hashtbl.length ck_nest_memo > 200_000 then Hashtbl.reset ck_nest_memo;
      Hashtbl.replace ck_nest_memo f k; k
let ck (e : idx) : string = if !nest_keys then ck_nest e else ck_plain e
(* `f` with every key read under the nest identity; the plain keys again after it, also when it raises *)
let with_nest_keys f = nest_keys := true; Fun.protect ~finally:(fun () -> nest_keys := false) f
(* `Sysc_lin.exact` of a folded expression, memoised by structure like `ck` (C6 reads the cells
   of every operation of a lookup's dispatch arms, the same operands arm after arm) *)
let exact_memo : (idx, (string * int) list * int) Hashtbl.t = Hashtbl.create 4096
let exact_fact_memo : (int * idx, (string * int) list * int) Hashtbl.t = Hashtbl.create 4096
let exact_of (e : idx) : (string * int) list * int =
  let f = fold_shared e in
  (* under a unit's facts a subtraction can be exact: Sysc_lin keeps those forms per fact
     context, so they never reach this context-free memo *)
  (* under Sysc_lin's product rules (`with_fact_atoms`) products multiply out: never memoized *)
  if !Sysc_lin.fact_atoms then Sysc_lin.exact f else
  if Sysc_lin.has_facts () then begin
    let k = (!Sysc_lin.facts_gen, f) in
    match Hashtbl.find_opt exact_fact_memo k with
    | Some r -> r
    | None ->
        let r = Sysc_lin.exact f in
        if Hashtbl.length exact_fact_memo > 200_000 then Hashtbl.reset exact_fact_memo;
        Hashtbl.replace exact_fact_memo k r; r
  end else
  match Hashtbl.find_opt exact_memo f with
  | Some r -> r
  | None ->
      let r = Sysc_lin.exact f in
      if Hashtbl.length exact_memo > 200_000 then Hashtbl.reset exact_memo;
      Hashtbl.replace exact_memo f r; r
(* where K6 and C6 are (a tool's heartbeat thread prints it) *)
let k6_where = ref "start"
(* SYSC_C6_STATS=1 also times K6 (below): `same` by how it decides *)
let k6_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"
let k6_st = Array.make 8 0.0 and k6_cnt = Array.make 8 0
let k6_last = ref 0.0
let k6_note k t0 =
  let now = Unix.gettimeofday () in
  k6_st.(k) <- k6_st.(k) +. (now -. t0); k6_cnt.(k) <- k6_cnt.(k) + 1;
  if now -. !k6_last > 60.0 then begin
    k6_last := now;
    Printf.eprintf "[k6 stats] same: physical %d, keys %d (%.1f s), prover %d (%.1f s); k6_scope %d (%.1f s); requests %d (%.1f s); c6_order %d (%.1f s); canonical keys %d (%.1f s, %d chars, longest %d)\n%!"
      k6_cnt.(0) k6_cnt.(1) k6_st.(1) k6_cnt.(2) k6_st.(2) k6_cnt.(3) k6_st.(3) k6_cnt.(4) k6_st.(4) k6_cnt.(5) k6_st.(5) !ck_n !ck_t !ck_len !ck_max
  end
let same (a : idx) (b : idx) : bool =
  if not k6_stats then a == b || ck a = ck b || Sysc_prove.equal a b
  else if a == b then (k6_note 0 (Unix.gettimeofday ()); true)
  else begin
    let t0 = Unix.gettimeofday () in
    let r = ck a = ck b in
    k6_note 1 t0;
    r || (let t1 = Unix.gettimeofday () in let r = Sysc_prove.equal a b in k6_note 2 t1; r)
  end

(* K4 *)

let syscall = function Op (Req _ | Rel _ | Route _) -> true | _ -> false

let rec k4 (where : string) (vpc : prog) (vsc : prog) : unit =
  let a = items vpc and b = List.filter (fun it -> not (syscall it)) (items vsc) in
  if List.length a <> List.length b then
    changed "%s: the system-call pass (P4) changed the number of statements of a block (%d, was %d)" where (List.length b) (List.length a);
  List.iter2 (fun x y ->
    if x == y then () else
    match x, y with
    | For (v, lo, hi, p), For (v', lo', hi', q) when v = v' && same lo lo' && same hi hi' -> k4 where p q
    | Guard (bs, p), Guard (bs', q) when bs == bs' || bs = bs' -> k4 where p q
    | GuardNot (bs, p), GuardNot (bs', q) when bs == bs' || bs = bs' -> k4 where p q
    | Cases (s, alts), Cases (s', alts') when same s s' && List.map fst alts = List.map fst alts' ->
        List.iter2 (fun (_, p) (_, q) -> k4 where p q) alts alts'
    | Seq _, Seq _ -> k4 where x y
    | _ -> changed "%s: the system-call pass (P4) changed a statement: `%s` became `%s`" where
             (String.concat " " (prog_lines "" x)) (String.concat " " (prog_lines "" y))) a b

(* K5 *)

(* One base per group: the first pair (address, element) seen; every later pair must
   differ from it by the same amount on both sides. *)
type bases = (string, idx * idx) Hashtbl.t

(* An address P5 built as `base + d` on the same base node as the group's first one is compared by
   its offset: x + d1 + e0 = x + d0 + elem wherever d1 + e0 = d0 + elem (sums cancel).  A base near
   the normal form's 256 terms otherwise tips the sum into an opaque atom, a fresh one at every
   operand, and each pair goes to the prover (IonQ's K5: 6 GB in three minutes).  The whole
   expressions are compared when the shapes differ. *)
let offsets (addr : idx) (a0 : idx) : (idx * idx) option =
  let parts e = match e with Add (x, d) -> Some (x, d) | _ -> None in
  match parts addr, parts a0 with
  | Some (x1, d1), Some (x0, d0) when x1 == x0 -> Some (d1, d0)
  | Some (x1, d1), _ when x1 == a0 -> Some (d1, Lit 0)
  | _, Some (x0, d0) when x0 == addr -> Some (Lit 0, d0)
  | _ -> None

let at_base (t : bases) (where : string) (g : string) (addr : idx) (elem : idx) : unit =
  match Hashtbl.find_opt t g with
  | None -> Hashtbl.replace t g (addr, elem)
  | Some (a0, e0) ->
      let by_offset = match offsets addr a0 with
        | Some (d1, d0) -> same (Add (d1, e0)) (Add (d0, elem))
        | None -> false in
      if not (by_offset || same (Add (addr, e0)) (Add (a0, elem))) then
        changed "%s: group `%s` is not laid out at one base: element %s at %s, element %s at %s" where g
          (pp (fold e0)) (pp (fold a0)) (pp (fold elem)) (pp (fold addr))

let k5 (vsc : unit_) (asc : unit_) : unit =
  let where = vsc.uname in
  let groups : bases = Hashtbl.create 64 and records : bases = Hashtbl.create 64 in
  let kinds : (string, ckind) Hashtbl.t = Hashtbl.create 16 in
  let widths : (string, idx) Hashtbl.t = Hashtbl.create 64 in
  let frame k = let f = match k with Syn -> Sysc_expand.qec_syn_frame | Rec -> Sysc_expand.qec_rec_frame in
    if List.mem f vsc.uformals then Var f else Lit 0 in
  let qubit (x : qubit) (y : qubit) = match x, y with
    | QD e, QD e' | QP e, QP e' | QA e, QA e' -> if not (same e e') then changed "%s: the allocator (P5) moved a qubit: %s became %s" where (qubit_pretty x) (qubit_pretty y)
    | QG (g, e), QA a -> at_base groups where g a e
    | _ -> changed "%s: the allocator (P5) changed a qubit's register: %s became %s" where (qubit_pretty x) (qubit_pretty y) in
  let band (x : band) (y : band) = match x, y with
    | BQ (k, lo, len), BA (k', a, len') when k = k' ->
        if not (same len len' && same a (Add (frame k, lo))) then
          changed "%s: the allocator (P5) moved a .qec record: %s became %s" where (band_pretty x) (band_pretty y)
    | BI (g, lo, len), BA (k', a, len') ->
        if Hashtbl.find_opt kinds g <> Some k' || not (same len len') then
          changed "%s: the allocator (P5) changed an invented record: %s became %s" where (band_pretty x) (band_pretty y);
        at_base records where g a lo
    | BS (r, i), BS (r', i') when r = r' && same i i' -> ()
    | BA _, BA _ when x = y -> ()
    | _ -> changed "%s: the allocator (P5) changed a record: %s became %s" where (band_pretty x) (band_pretty y) in
  let list2 what f xs ys =
    if List.length xs <> List.length ys then changed "%s: the allocator (P5) changed the number of %s of an operation" where what;
    List.iter2 f xs ys in
  let op (x : op) (y : op) = match x, y with
    | G1 (g, q), G1 (g', q') when g = g' -> qubit q q'
    | G2 (g, a, b), G2 (g', a', b') when g = g' -> qubit a a'; qubit b b'
    | Meas (k, q, r), Meas (k', q', r') when k = k' -> qubit q q'; band r r'
    | Decode (n, bs, h), Decode (n', bs', h') when same n n' && h = h' -> list2 "bands" band bs bs'
    | Frame (bs, ss), Frame (bs', ss') ->
        list2 "bands" band bs bs';
        list2 "sites" (fun (q, a) (q', a') -> if a <> a' then changed "%s: the allocator (P5) changed a frame axis" where; qubit q q') ss ss'
    | Parity (v, n, m, bs, d, bits), Parity (v', n', m', bs', d', bits') when v = v' && same n n' && same m m' && same bits bits' ->
        list2 "bands" band bs bs'; band d d'
    | Magic (k, out, work), Magic (k', out', work') when k = k' ->
        list2 "output qubits" qubit out out'; list2 "workspace qubits" qubit work work'
    | Rotate (ng, e, m, r, b, ss), Rotate (ng', e', m', r', b', ss') when ng = ng' && same e e' && same m m' && same r r' && same b b' ->
        list2 "sites" (fun (q, a) (q', a') -> if a <> a' then changed "%s: the allocator (P5) changed a rotation axis" where; qubit q q') ss ss'
    | Route qs, Route qs' -> list2 "route qubits" qubit qs qs'
    | Premise (n, qs, bs), Premise (n', qs', bs') when n = n' ->
        list2 "premise qubits" qubit qs qs'; list2 "bands" band bs bs'
    | (Req g, ReqA (base, w, _) | Rel g, RelA (base, w, _)) ->
        at_base groups where g base (Lit 0);
        (match Hashtbl.find_opt widths g with
         | Some w0 when same w w0 -> ()
         | _ -> changed "%s: group `%s` is requested or released with width %s, not its defined width" where g (pp (fold w)))
    | _ -> changed "%s: the allocator (P5) changed an operation: `%s` became `%s`" where (op_pretty x) (op_pretty y) in
  (* a call argument `rv_base_g + rest` names the group's base *)
  let argument (x : idx) (y : idx) =
    match List.filter Sysc_expand.is_base_var (expr_vars x) with
    | [] -> if not (same x y) then changed "%s: the allocator (P5) changed a call argument: %s became %s" where (pp (fold x)) (pp (fold y))
    | [ bv ] ->
        let rest = fold (subst_idx [ (bv, Lit 0) ] x) in
        if not (same x (Add (Var bv, rest))) then
          changed "%s: a call argument is not a group base plus an offset: %s" where (pp (fold x));
        let g = Sysc_expand.group_of_base_var bv in
        at_base (if Hashtbl.mem kinds g then records else groups) where g y rest
    | _ -> changed "%s: a call argument names two group bases: %s" where (pp (fold x)) in
  let rec go (p : prog) (q : prog) =
    let a = List.filter (function
      | Def (g, w, _) -> Hashtbl.replace widths g w; false
      | IDef (g, _, k) -> Hashtbl.replace kinds g k; false
      | Skip -> false | _ -> true) (items p)
    and b = items q in
    if List.length a <> List.length b then
      changed "%s: the allocator (P5) changed the number of statements of a block (%d, was %d)" where (List.length b) (List.length a);
    List.iter2 (fun x y -> match x, y with
      | Op o, Op o' -> op o o'
      | For (v, lo, hi, p), For (v', lo', hi', q) when v = v' && same lo lo' && same hi hi' -> go p q
      | Guard (bs, p), Guard (bs', q) | GuardNot (bs, p), GuardNot (bs', q) -> list2 "guard bands" band bs bs'; go p q
      | Cases (s, alts), Cases (s', alts') when List.map fst alts = List.map fst alts' ->
          argument s s';
          List.iter2 (fun (_, p) (_, q) -> go p q) alts alts'
      | Call (n, args), Call (n', args') when n = n' ->
          let k = List.length args in
          if List.length args' < k then changed "%s: the allocator (P5) dropped arguments of a call of `%s`" where n;
          List.iteri (fun i x -> argument x (List.nth args' i)) args
      | _ -> changed "%s: the allocator (P5) changed a statement: `%s` became `%s`" where
               (String.concat " " (prog_lines "" x)) (String.concat " " (prog_lines "" y))) a b in
  go vsc.ubody asc.ubody

(* K6 *)

let qkey = function
  | QD e -> "data:" ^ ck e
  | QA e | QP e -> "ancilla:" ^ ck e
  | QG (g, _) -> changed "an unallocated qubit of `%s` reached scheduling" g

let bkey = function
  | BA (Syn, b, n) -> "syndrome[" ^ ck b ^ "+" ^ ck n ^ "]"
  | BA (Rec, b, n) -> "c[" ^ ck b ^ "+" ^ ck n ^ "]"
  | BS (r, i) -> "source " ^ Qppm_ast.creg_pretty r ^ "[" ^ ck i ^ "+1]"
  | b -> changed "an unallocated record %s reached scheduling" (band_pretty b)

let axis = S.paxis_pretty
let basis = S.basis_pretty

let request_key (base : idx) (n : idx) : string =
  let s = S.site_block S.RAnc base n in
  "request:ancilla:" ^ ck s.S.sidx ^ ":" ^ (match s.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n

(* `monus-keys`: a magic request's first qubit is keyed after rewriting truncated subtractions to one form,
   (a - b) - c = a - (b + c) and (x + m) - (y + n) = (x + (m - k)) - (y + (n - k)) with k = min(m, n), both exact
   in the naturals.  A rotation word's offsets read its depth, min(i mod n + 1, 32), and the allocated program
   and the listing write that minimum differently (`(1 + (s - q)) - 32` and `s - (31 + q)`). *)
let monus_keys = ref false

let rec monus_norm (e : idx) : idx =
  let lit_parts e =
    let rec go acc k = function
      | Add (a, b) -> let acc, k = go acc k a in go acc k b
      | Lit c -> (acc, k + c)
      | x -> (x :: acc, k) in
    let parts, k = go [] 0 e in
    ((match List.rev parts with [] -> Lit 0 | x :: r -> List.fold_left (fun a b -> Add (a, b)) x r), k) in
  let plus x k = if k = 0 then x else (match x with Lit 0 -> Lit k | _ -> Add (x, Lit k)) in
  (* [a] and [b] already in this form *)
  let rec sub a b = match a with
    | Sub (x, y) -> sub x (Add (y, b))
    | _ ->
        let a', ka = lit_parts a and b', kb = lit_parts b in
        let m = min ka kb in
        if m = 0 then Sub (a, b) else sub (plus a' (ka - m)) (plus b' (kb - m)) in
  match e with
  | Sub (a, b) -> sub (monus_norm a) (monus_norm b)
  | Add (a, b) -> Add (monus_norm a, monus_norm b)
  | Mul (a, b) -> Mul (monus_norm a, monus_norm b)
  | Div (a, b) -> Div (monus_norm a, monus_norm b)
  | Mod (a, b) -> Mod (monus_norm a, monus_norm b)
  | Pow (a, b) -> Pow (monus_norm a, monus_norm b)
  | Arr (t, i) -> Arr (t, monus_norm i)
  | TableMax (t, i) -> TableMax (t, monus_norm i)
  | e -> e

let magic_qkey (e : idx) : string = if !monus_keys then ck (fold (monus_norm (fold e))) else ck e

(* The operation as a key; None for a request (P6 may split it into batches). *)
let asc_key (o : op) : string option =
  match o with
  | ReqA _ -> None
  | G1 (g, q) -> Some ("g1:" ^ g ^ ":" ^ qkey q)
  | G2 (g, a, b) -> Some ("g2:" ^ g ^ ":" ^ qkey a ^ "," ^ qkey b)
  | Meas (b, q, r) -> Some ("m:" ^ basis b ^ ":" ^ qkey q ^ "->" ^ bkey r)
  | Route qs -> Some ("route:" ^ String.concat "," (List.map qkey qs))
  | RelA (b, n, _) ->
      (* through the listing's own block operand (its endpoints encode an empty block) *)
      let s = S.site_block S.RAnc b n in
      Some ("release:ancilla:" ^ ck s.S.sidx ^ ":" ^ (match s.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n)
  | Decode (r, bs, _) -> Some ("decode:" ^ ck r ^ ":" ^ String.concat "," (List.map bkey bs))
  | Frame (bs, ss) ->
      Some ("frame:" ^ String.concat "," (List.map bkey bs) ^ ":"
            ^ String.concat "," (List.map (fun (q, a) -> axis a ^ " " ^ qkey q) ss))
  | Parity (v, n, m, bs, d, bits) ->
      let r e = subst_idx [ (v, Var "#") ] e in
      let b = function BA (k, lo, len) -> BA (k, r lo, r len) | BS (c, i) -> BS (c, r i) | x -> x in
      Some ("parity:" ^ ck n ^ ":" ^ ck (r m) ^ ":" ^ String.concat "," (List.map (fun x -> bkey (b x)) bs)
            ^ "->" ^ bkey d ^ ":" ^ ck bits)
  | Magic (k, out, work) ->
      let first = match out with
        | (QD e) :: _ -> "data:" ^ magic_qkey e
        | (QA e | QP e) :: _ -> "ancilla:" ^ magic_qkey e
        | q :: _ -> qkey q
        | [] -> "" in
      Some (Printf.sprintf "magic:%d:%s:%d:%d" k first (List.length out) (List.length work))
  | Premise (n, qs, bs) ->
      (* by name, register, width and records: a block's base prints as the printer normalizes a range's end,
         which the key of one qubit does not reproduce; the VM checks the sites themselves *)
      let reg = match qs with QD _ :: _ -> "data" | (QA _ | QP _) :: _ -> "ancilla" | q :: _ -> qkey q | [] -> "" in
      Some (Printf.sprintf "premise:%s:%s:%d->%s" n reg (List.length qs) (String.concat "," (List.map bkey bs)))
  | Rotate _ | Req _ | Rel _ -> changed "an operation with no listing form reached scheduling: %s" (op_pretty o)


let site_key (s : S.site) : string =
  (match s.S.sreg with
   | S.RData -> "data:" | S.RAnc | S.RAncPatch | S.RSurg -> "ancilla:"
   | S.RPatch | S.RSyn -> changed "a listing operand in a register that holds no qubit") ^ ck s.S.sidx

let band_key (b : S.rec_band) : string =
  (match b.S.rreg with
   | S.CSyn | S.CSeam -> "syndrome" | S.CRec | S.CScratch -> "c"
   | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r) ^ "[" ^ ck b.S.rbase ^ "+" ^ ck b.S.rlen ^ "]"

(* The width of a range whose ends differ by a literal that their linear forms do not show: a rotation word's
   operands, whose offsets read the word's depth through truncated subtractions and table maxima, are printed
   with two differently built ends.  The canonical normal form of the difference (and of the reverse difference,
   for a single qubit) decides it; a width that is truly symbolic stays refused. *)
let canonical_width (h : idx) (lo : idx) : int option =
  (* the same summands, equal as shared expressions (a large one's key is its physical identity, so keys
     would not do), plus two literals *)
  let rec summands acc e = match e with
    | Add (a, b) -> summands (summands acc a) b
    | e -> e :: acc in
  let peel e =
    let parts = summands [] (fold e) in
    (List.filter (function Lit _ -> false | _ -> true) parts,
     List.fold_left (fun k -> function Lit c -> k + c | _ -> k) 0 parts) in
  (* a key blind to how sums and products associate and order, and to (a - b) - c against a - (b + c) (the
     printer hides the first, and a rotation word's depth, min(i mod n, 31), is built both ways) *)
  let memo = Hashtbl.create 64 in
  let rec akey e = match Hashtbl.find_opt memo e with
    | Some k -> k
    | None ->
        let rec chain op e acc = match op, e with
          | `Add, Add (a, b) | `Mul, Mul (a, b) -> chain op a (chain op b acc)
          | _ -> akey e :: acc in
        let k = match e with
          | Lit n -> string_of_int n
          | Var v -> v
          | Add _ -> "(+ " ^ String.concat " " (List.sort compare (chain `Add e [])) ^ ")"
          | Mul _ -> "(* " ^ String.concat " " (List.sort compare (chain `Mul e [])) ^ ")"
          (* (a - b) - c = a - (b + c) in truncated subtraction: the base and the sum of what it loses *)
          | Sub _ ->
              let rec base e acc = match e with Sub (a, b) -> base a (chain `Add b acc) | a -> (a, acc) in
              let a, lost = base e [] in
              "(- " ^ akey a ^ " (+ " ^ String.concat " " (List.sort compare lost) ^ "))"
          | Div (a, b) -> "(/ " ^ akey a ^ " " ^ akey b ^ ")"
          | Mod (a, b) -> "(% " ^ akey a ^ " " ^ akey b ^ ")"
          | Pow (a, b) -> "(^ " ^ akey a ^ " " ^ akey b ^ ")"
          | Arr (t, i) -> t ^ "[" ^ akey i ^ "]"
          | TableMax (t, i) -> "(tablemax " ^ t ^ " " ^ akey i ^ ")"
          | IfLt (a, b, c, d) -> "(iflt " ^ String.concat " " (List.map akey [ a; b; c; d ]) ^ ")"
          | RecBand (a, b, c) -> "(recband " ^ String.concat " " (List.map akey [ a; b; c ]) ^ ")"
          | Sum (v, b, x) -> "(sum " ^ v ^ " " ^ akey b ^ " " ^ akey x ^ ")" in
        Hashtbl.replace memo e k; k in
  let keys parts = List.sort compare (List.map akey parts) in
  let rh, kh = peel h and rl, kl = peel lo in
  if Sys.getenv_opt "SYSC_K6_WIDTH_TRACE" <> None then
    Printf.eprintf "[k6 width] %d .. %d\n  %s\n  %s\n%!" kl kh (String.concat " | " (keys rl)) (String.concat " | " (keys rh));
  if kh >= kl && keys rh = keys rl then Some (kh - kl) else
  match Gexpr.norm (fold (Sub (h, lo))) with
  | Lit d when d >= 1 -> Some d
  | Lit 0 -> (match Gexpr.norm (fold (Sub (lo, h))) with Lit 0 -> Some 0 | _ -> None)
  | _ -> None
  | exception _ -> None

(* The qubits a listing operand list names, as (first, count) when it is one block. *)
let sites_count (ss : S.site list) : int =
  List.fold_left (fun acc (s : S.site) -> match s.S.shi with
    | None -> acc + 1
    | Some h -> (match Sysc_listing.lit_diff h s.S.sidx with
        | Some d -> acc + d + 1
        | None -> (match canonical_width h s.S.sidx with
            | Some d -> acc + d + 1
            | None ->
                let rec shape n e = if n = 0 then "_" else match e with
                  | Lit k -> string_of_int k | Var v -> v
                  | Add (a, b) -> "(+ " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                  | Sub (a, b) -> "(- " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                  | Mul (a, b) -> "(* " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                  | Div (a, b) -> "(/ " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                  | Mod (a, b) -> "(% " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                  | Pow (a, b) -> "(^ " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                  | Arr (t, i) -> t ^ "[" ^ shape (n - 1) i ^ "]"
                  | TableMax (t, i) -> "tablemax(" ^ t ^ "," ^ shape (n - 1) i ^ ")"
                  | IfLt _ -> "iflt" | RecBand _ -> "recband" | Sum _ -> "sum" in
                changed "a listing operand range of symbolic width: %s (folded ends %s .. %s)" (S.site_pretty s)
                  (shape 4 (fold s.S.sidx)) (shape 4 (fold h))))) 0 ss

let listing_key (o : S.op) : string option =
  match o.S.kind, o.S.sites with
  | S.RequestAncilla _, _ -> None
  | S.Gate1q g, [ q ] -> Some ("g1:" ^ g ^ ":" ^ site_key q)
  | S.Gate2q g, [ a; b ] -> Some ("g2:" ^ g ^ ":" ^ site_key a ^ "," ^ site_key b)
  | S.Measure b, [ q ] ->
      (match o.S.writes with
       | [ w ] -> Some ("m:" ^ basis b ^ ":" ^ site_key q ^ "->" ^ band_key w)
       | _ -> changed "a listing measurement writes %d bands" (List.length o.S.writes))
  | S.Route, qs -> Some ("route:" ^ String.concat "," (List.map site_key qs))
  | S.ReleaseAncilla n, [ s ] ->
      Some ("release:ancilla:" ^ ck s.S.sidx ^ ":" ^ (match s.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n)
  | (S.DecodeSyndrome r | S.DecodeSyndromeInput (r, _) | S.DecodeSyndromeStreamed (r, _, _)), [] ->
      Some ("decode:" ^ ck r ^ ":" ^ String.concat "," (List.map band_key o.S.reads))
  | (S.PauliFrameUpdate | S.PauliFrameTable), ss ->
      Some ("frame:" ^ String.concat "," (List.map band_key o.S.reads) ^ ":"
            ^ String.concat "," (List.map (fun (s : S.site) ->
                (match s.S.spauli with Some a -> axis a | None -> changed "a listing frame operand without its axis")
                ^ " " ^ site_key s) ss))
  | S.ParityRecord (v, n, m, bd, bits), [] ->
      let r e = subst_idx [ (v, Var "#") ] e in
      (match o.S.writes with
       | [ d ] ->
           Some ("parity:" ^ ck n ^ ":" ^ ck (r m) ^ ":"
                 ^ String.concat "," (List.map (fun (b : S.rec_band) ->
                     band_key { b with S.rbase = r b.S.rbase; rlen = r b.S.rlen }) bd)
                 ^ "->" ^ band_key d ^ ":" ^ ck bits)
       | _ -> changed "a listing record parity writes %d bands" (List.length o.S.writes))
  | S.RequestMagic k, (q :: _ as out) ->
      let first = if !monus_keys then
          (match q.S.sreg with
           | S.RData -> "data:" | S.RAnc | S.RAncPatch | S.RSurg -> "ancilla:"
           | S.RPatch | S.RSyn -> changed "a listing operand in a register that holds no qubit") ^ magic_qkey q.S.sidx
        else site_key q in
      Some (Printf.sprintf "magic:%d:%s:%d:%d" k first (sites_count out) (sites_count o.S.work))
  | S.Premise n, (q :: _ as ss) ->
      let reg = match q.S.sreg with
        | S.RData -> "data" | S.RAnc | S.RAncPatch | S.RSurg -> "ancilla"
        | S.RPatch | S.RSyn -> changed "a listing premise operand in a register that holds no qubit" in
      Some (Printf.sprintf "premise:%s:%s:%d->%s" n reg (sites_count ss) (String.concat "," (List.map band_key o.S.writes)))
  | S.Premise n, [] -> changed "a listing premise `%s` names no qubit" n
  | k, _ -> changed "a listing operation with an unexpected shape: %s" (S.opkind_pretty k)

(* The statements of a listing sequence, in order (a unit can hold hundreds of thousands). *)
let s_items (p : S.prog) : S.prog list =
  let rec go acc = function
    | S.Skip -> acc
    | S.Seq (a, b) -> go (go acc b) a
    | x -> x :: acc in
  go [] p

(* A batched request: binder, trips, the count and the first qubit of trip v. *)
let batch (p : S.prog) : (string * idx * idx * idx) option = match p with
  | S.ForRange (v, lo, trips, _, S.Op { S.kind = S.RequestAncilla amount; S.sites = [ site ]; _ })
    when fold lo = Lit 0 -> Some (v, trips, amount, site.S.sidx)
  | _ -> None

(* Is the batch loop the request of `count` qubits at `base`? *)
let batch_of (base : idx) (count : idx) ((v, trips, amount, first) : string * idx * idx * idx) : bool =
  let at k e = fold (subst_idx [ (v, Lit k) ] e) in
  match Sysc_listing.lit_diff (at 1 first) (at 0 first) with
  | Some l when l >= 1 ->
      let step = Mul (Var v, Lit l) in
      same first (Add (base, step))
      && same amount (Sub (Lit l, Sub (Lit l, Sub (count, step))))
      && same trips (Add (Sub (Lit 1, Sub (Lit 1, count)), Div (Sub (count, Lit 1), Lit l)))
  | _ -> false

let presence (e : idx) : idx option = match fold e with Sub (Lit 1, Sub (Lit 1, x)) -> Some x | _ -> None

let call_key (n : string) (args : idx list) : string = "call:" ^ n ^ ":" ^ String.concat "," (List.map ck args)

(* C6, dependences within a scope (first part)

   P6 places the operations of a segment by a list scheduler; rule 1 of C6 asks that two
   operations that touch a common qubit, or a common record with one of them writing, keep
   program order in time: the later starts no earlier than the earlier ends.  Read from the
   allocated program (program order) and the listing (times), scope by scope; the i-th
   occurrence of an operation in one is the i-th occurrence in the other (K6 matched them).

   Addresses are compared through their exact linear forms: two qubits are the same when the
   forms are equal, two record bands overlap when their forms differ by a constant smaller
   than the lengths.  Accesses whose forms differ in their variable part are not compared
   (P6 separates them by facts this check does not repeat), nor are operations against loops
   and calls of the same scope (barriers, or packed by their footprints); both are counted.
   Times are compared where their difference is a literal (the same segment base). *)

type c6_report = { mutable ordered : int; mutable not_compared : int; mutable c6_open : string list }

let c6_durations : (S.op -> idx) option ref = ref None

(* The bits a decode reads: its read bands' widths. *)
let decode_bits (o : S.op) : Gexpr.idx =
  fold (List.fold_left (fun acc (b : S.rec_band) -> Add (acc, b.S.rlen)) (Lit 0) o.S.reads)

(* An operation's duration on the machine, as P6 charges it (the resource VM's model).  A decode's
   latency is the machine's at its width (`decoder_latency_model`): symbolic when the width is, so
   C6 compares the decode's true end (a model with `log2` of a width with no literal bound is
   refused, Sysc_machine.decode_latency_idx).  A symbolic input phase still counts 0 here. *)
let durations_of (m : Sysc_machine.t) (o : S.op) : idx =
  let latency () = Sysc_machine.decode_latency_idx m (decode_bits o) in
  match o.S.kind with
  | S.Gate1q _ -> Lit m.Sysc_machine.gate1q_ns | S.Gate2q _ -> Lit m.Sysc_machine.gate2q_ns
  | S.Measure _ -> Lit m.Sysc_machine.measure_ns | S.Route -> Lit m.Sysc_machine.route_ns
  | S.RequestAncilla _ -> Lit m.Sysc_machine.reset_ns | S.ReleaseAncilla _ -> Lit 0
  | S.PauliFrameUpdate | S.PauliFrameTable | S.ParityRecord _ -> Lit m.Sysc_machine.frame_ns
  | S.RequestMagic k -> Lit (Sysc_machine.magic_hold m k)
  | S.DecodeSyndrome _ -> latency ()
  | S.DecodeSyndromeInput (_, i) -> fold (Add (latency (), Lit (match fold i with Lit n -> n | _ -> 0)))
  | S.DecodeSyndromeStreamed (r, b, w) ->
      (match fold r, fold b, fold w with
       | Lit rounds, Lit bits, Lit window -> Lit (fst (Sysc_machine.streamed_decode m ~rounds ~bits ~window))
       | _ -> latency ())
  | _ -> Lit 0

(* a unit's frame facts as forms under the facts in force (re-derived where more facts hold: a
   truncated subtraction in an extent, `176904 * (n - 1)`, is linear once they show n >= 1) *)
let frame_forms (name : string) : Sysc_lin.form list =
  List.map (fun (inv, qec, ext) -> Sysc_lin.fsub ([ (inv, 1) ], 0) (Sysc_lin.fadd ([ (qec, 1) ], 0) (exact_of ext)))
    (Option.value ~default:[] (Hashtbl.find_opt Sysc_schedule.frame_facts name))

(* A unit's text read under the unit's own facts and no other: its carried preconditions, which
   every call establishes, then its frame facts.  Not the facts of whoever asks: a caller's loop
   range or precondition may name a variable of the callee's text that is another variable there. *)
let under_own_facts (name : string) (k : unit -> 'a) : 'a =
  Sysc_lin.without_facts @@ fun () ->
  let framed () = Sysc_lin.with_facts ~ge:(frame_forms name) k in
  match Hashtbl.find_opt Sysc_expand.unit_requires name with
  | Some r -> let ge, ne = Sysc_lin.facts_of_requires r in Sysc_lin.with_facts ~ge ~ne framed
  | None -> framed ()

(* The listing's gadgets, for the footprint of a call (set by the listing checks). *)
let c6_gadgets : S.gadget list ref = ref []
let c6_footprints : (string, (string * string * int * int) list option) Hashtbl.t = Hashtbl.create 32

(* A callee whose body (as printed) names every qubit and record as `formal + literal`, where a
   loop of literal bounds may add a multiple of its index and a call may pass `formal + literal`
   arguments to a callee of the same kind: per (space, formal), the hull of the offsets it
   touches.  None otherwise. *)
let rec footprint_of (g : S.gadget) : (string * string * int * int) list option =
  match Hashtbl.find_opt c6_footprints g.S.gname with
  | Some r -> r
  | None ->
      Hashtbl.replace c6_footprints g.S.gname None;   (* a recursive callee stays None *)
      let t0 = Unix.gettimeofday () in
      let body = S.gadget_body_for_export ~gadgets:!c6_gadgets g in
      if k6_stats then Printf.eprintf "[c6 footprint] %s: body for export %.1f s\n%!" g.S.gname (Unix.gettimeofday () -. t0);
      let hulls : (string * string, int * int) Hashtbl.t = Hashtbl.create 8 in
      let ok = ref true in
      (* the loops around: index -> (lo, hi) literal *)
      let ranges : (string * (int * int)) list ref = ref [] in
      let note sp e len =
        match exact_of e, len with
        | (terms, c), Some n ->
            (match List.partition (fun (v, _) -> List.mem_assoc v !ranges) terms with
             | loops, [ (f, 1) ] when List.mem f g.S.gformals ->
                 (* the offset's least and greatest value over the loops' ranges *)
                 let lo = List.fold_left (fun a (v, k) -> let (l, h) = List.assoc v !ranges in a + (if k >= 0 then k * l else k * (h - 1))) c loops
                 and hi = List.fold_left (fun a (v, k) -> let (l, h) = List.assoc v !ranges in a + (if k >= 0 then k * (h - 1) else k * l)) c loops in
                 if lo < 0 then ok := false else begin
                   let lo0, hi0 = Option.value ~default:(max_int, min_int) (Hashtbl.find_opt hulls (sp, f)) in
                   Hashtbl.replace hulls (sp, f) (min lo0 lo, max hi0 (hi + n))
                 end
             | _ -> ok := false)
        | _ -> ok := false in
      let rec walk (p : S.prog) = match p with
        | S.Skip -> ()
        | S.Seq (a, b) -> walk a; walk b
        | S.ForRange (v, lo, hi, _, b) ->
            (match fold lo, fold hi with
             | Lit l, Lit h when h > l ->
                 let saved = !ranges in
                 ranges := (v, (l, h)) :: saved; walk b; ranges := saved
             | Lit l, Lit h when h <= l -> ()
             | _ -> ok := false)
        | S.Guard (_, b) | S.GuardNot (_, b) -> walk b
        | S.Case (_, arms) -> List.iter (fun (_, b) -> walk b) arms
        | S.Call (n, args, _) ->
            (match List.find_opt (fun (c : S.gadget) -> c.S.gname = n) !c6_gadgets with
             | Some c when List.length c.S.gformals = List.length args ->
                 (match footprint_of c with
                  | Some fps ->
                      let bind = List.combine c.S.gformals args in
                      List.iter (fun (sp, f, lo, hi) ->
                        note sp (Add (List.assoc f bind, Lit lo)) (Some (hi - lo))) fps
                  | None -> ok := false)
             | _ -> ok := false)
        | S.Op o ->
            List.iter (fun (st : S.site) ->
              let n = match st.S.shi with
                | Some h -> Option.map (fun d -> d + 1) (Sysc_listing.lit_diff h st.S.sidx)
                | None -> Some 1 in
              note (match st.S.sreg with S.RData -> "data" | _ -> "ancilla") st.S.sidx n) (S.held_sites o @ o.S.work);
            List.iter (fun (b : S.rec_band) ->
              let sp = match b.S.rreg with S.CSyn | S.CSeam -> "syndrome" | S.CRec | S.CScratch -> "c"
                                       | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r in
              note sp b.S.rbase (match fold b.S.rlen with Lit n -> Some n | _ -> None)) (o.S.writes @ o.S.reads) in
      let t1 = Unix.gettimeofday () in
      (* under the callee's own facts: the footprint is kept for every caller, so it must not
         depend on the first caller's *)
      under_own_facts g.S.gname (fun () -> walk body);
      if k6_stats then Printf.eprintf "[c6 footprint] %s: walk %.1f s, %s\n%!" g.S.gname (Unix.gettimeofday () -. t1)
          (if !ok then "a footprint" else "none");
      let r = if !ok then Some (Hashtbl.fold (fun (sp, f) (lo, hi) acc -> (sp, f, lo, hi) :: acc) hulls []) else None in
      Hashtbl.replace c6_footprints g.S.gname r; r

(* SYSC_C6_STATS=1: where c6_order's time goes (accumulated over a run, printed every minute
   and at each unit's end): literal differences, prover comparisons (proved / not), cell updates *)
let c6_stats = Sys.getenv_opt "SYSC_C6_STATS" = Some "1"
let c6_st = Array.make 6 0.0 and c6_cnt = Array.make 6 0
let c6_last_print = ref 0.0
let c6_note k t0 =
  if c6_stats then begin
    let now = Unix.gettimeofday () in
    c6_st.(k) <- c6_st.(k) +. (now -. t0); c6_cnt.(k) <- c6_cnt.(k) + 1;
    if now -. !c6_last_print > 60.0 then begin
      c6_last_print := now;
      Printf.eprintf "[c6 stats] lit_diff %d (%.1f s); prover proved %d (%.1f s); prover not %d (%.1f s); record cells %d (%.1f s); add_end %d (%.1f s); check cells %d (%.1f s)\n%!"
        c6_cnt.(0) c6_st.(0) c6_cnt.(1) c6_st.(1) c6_cnt.(2) c6_st.(2) c6_cnt.(3) c6_st.(3) c6_cnt.(4) c6_st.(4) c6_cnt.(5) c6_st.(5)
    end
  end
(* A start proved no earlier than an end proves it for every pair of the same two forms
   (`exact_of`: the same terms) whose literals lie at least as far apart: start - end is the
   forms' difference plus the literals', at every valuation.  [proved]: per pair of forms, the
   least difference of literals proved so far; [prove] is asked only below it.  A pair that is
   not proved is not kept: a smaller difference says nothing of a larger one's proof.
   (GidneyEkera2021's unary lookup: 2,102 comparisons by the prover, 10 ms each, between a
   handful of clocks at many offsets; 44 with this.) *)
let after_by_forms (proved : ((string * int) list * (string * int) list, int) Hashtbl.t)
    (prove : idx -> idx -> bool) (start : idx) (e : idx) : bool =
  let ts, cs = exact_of start and te, ce = exact_of e in
  let k = (List.sort compare ts, List.sort compare te) and d = cs - ce in
  match Hashtbl.find_opt proved k with
  | Some d0 when d >= d0 -> true
  | _ -> prove start e && (Hashtbl.replace proved k d; true)

let c6_order (rep : c6_report) (where : string) (asc : prog) (listing : S.prog) : unit =
  match !c6_durations with
  | None -> failwith "C6 (order of dependent operations): the operations' durations are not set, so the check cannot run"
  | Some dur ->
      (* the pairs of forms proved in order in this unit (`after_by_forms`): the facts a form is
         read under are the unit's *)
      let proved_apart : ((string * int) list * (string * int) list, int) Hashtbl.t = Hashtbl.create 64 in
      let rec scope (asc : prog) (listing : S.prog) =
        (* the listing's operations by key, in occurrence order *)
        let by_key : (string, S.op Queue.t) Hashtbl.t = Hashtbl.create 64 in
        let lcontrols = ref [] in
        List.iter (fun it -> match it with
          | S.Op ({ S.kind = S.RequestAncilla n; S.sites = [ site ]; _ } as o) ->
              let k = "request:ancilla:" ^ ck site.S.sidx ^ ":"
                      ^ (match site.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n in
              let q = match Hashtbl.find_opt by_key k with
                | Some q -> q | None -> let q = Queue.create () in Hashtbl.replace by_key k q; q in
              Queue.add o q
          | S.Op o -> (match (try listing_key o with Changed _ -> None) with
              | Some k ->
                  let q = match Hashtbl.find_opt by_key k with
                    | Some q -> q | None -> let q = Queue.create () in Hashtbl.replace by_key k q; q in
                  Queue.add o q
              | None -> ())
          | (S.ForRange _ | S.Guard _ | S.GuardNot _ | S.Case _) as c -> lcontrols := c :: !lcontrols
          | _ -> ()) (s_items listing);
        (* per cell (signature, offset): the latest ends of earlier writes and of earlier reads,
           kept as the ends no other end provably follows *)
        let cells : (string * int, idx list * idx list) Hashtbl.t = Hashtbl.create 256 in
        (* literal times (every time of a helper's arm) are compared as numbers: a helper has
           millions of operations, and a linear form per comparison would be most of K6's time there *)
        let diff (x : idx) (y : idx) : int option = match x, y with
          | Lit a, Lit b -> Some (a - b)
          | _ -> Sysc_listing.lit_diff x y in
        let add_end (l : idx list) (e : idx) : idx list =
          if List.exists (fun x -> match diff x e with Some d -> d >= 0 | None -> false) l then l
          else e :: List.filter (fun x -> match diff e x with Some d -> d < 0 | None -> true) l in
        let access (o : S.op) : (string * int * int * bool) list =
          (* a formal, or a formal plus a literal, read as written (the same form `exact_of` gives) *)
          let form e = match e with
            | Var x -> ([ (x, 1) ], 0)
            | Add (Var x, Lit c) | Add (Lit c, Var x) -> ([ (x, 1) ], c)
            | e -> exact_of e in
          let key sp (t, c) = sp ^ ":" ^ String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t), c in
          let site (s : S.site) =
            let sp = match s.S.sreg with S.RData -> "data" | _ -> "ancilla" in
            let k, c = key sp (form s.S.sidx) in
            let n = match s.S.shi with
              | Some h -> (match Sysc_listing.lit_diff h s.S.sidx with Some d -> d + 1 | None -> 1)
              | None -> 1 in
            (k, c, c + n, true) in
          let band write (b : S.rec_band) =
            let sp = match b.S.rreg with S.CSyn | S.CSeam -> "syndrome" | S.CRec | S.CScratch -> "c"
                                     | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r in
            let k, c = key sp (form b.S.rbase) in
            match fold b.S.rlen with
            | Lit n -> Some (k, c, c + n, write)
            | _ -> None in
          (* a record parity reads its family's bands, member by member (its `reads` is a hull,
             kept for bounds only) *)
          let reads = match o.S.kind with
            | S.ParityRecord (v, n, _, bd, _) ->
                (match fold n with
                 | Lit k when k <= 64 ->
                     List.concat_map (fun i -> List.map (fun (b : S.rec_band) ->
                       let at e = fold (subst_idx [ (v, Lit i) ] e) in
                       { b with S.rbase = at b.S.rbase; rlen = at b.S.rlen }) bd) (List.init k Fun.id)
                 | _ -> rep.not_compared <- rep.not_compared + 1; [])
            | _ -> o.S.reads in
          List.map site (S.held_sites o @ o.S.work)
          @ List.filter_map (band true) o.S.writes
          @ List.filter_map (band (match o.S.kind with S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ -> true | _ -> false)) reads in
        (* a time no earlier than another: by their literal difference, else by the prover *)
        let after (start : idx) (e : idx) : bool option =
          let t0 = if c6_stats then Unix.gettimeofday () else 0.0 in
          match diff start e with
          | Some d -> c6_note 0 t0; Some (d >= 0)
          | None ->
              let t1 = if c6_stats then Unix.gettimeofday () else 0.0 in
              if after_by_forms proved_apart (fun a b -> Sysc_prove.geq a b) start e then (c6_note 1 t1; Some true)
              else (c6_note 2 t1; None) in
        let skip (why : unit -> string) =
          rep.not_compared <- rep.not_compared + 1;
          if Sys.getenv_opt "SYSC_C6_TRACE" = Some "1" then Printf.eprintf "[c6] %s: not compared: %s\n%!" where (why ()) in
        (* the ends of a call's footprint are approximate (the callee may be done with a cell
           earlier than the call ends), kept apart: a comparison that involves one and fails is
           not a violation *)
        let approx_cells : (string * int, idx list * idx list) Hashtbl.t = Hashtbl.create 64 in
        let check ?(approx = false) (what : string) (starts : idx list) (sig_, lo, hi, write) =
          if hi - lo > 65536 then skip (fun () -> Printf.sprintf "`%s` on a band of %d cells" what (hi - lo)) else
          (* the cells of a band mostly hold the same ends: one comparison per (start, end) *)
          let seen : (idx * idx * bool option) list ref = ref [] in
          let after start e =
            match List.find_opt (fun (s', e', _) -> s' == start && e' == e) !seen with
            | Some (_, _, r) -> r
            | None -> let r = after start e in seen := (start, e, r) :: !seen; r in
          for c = lo to hi - 1 do
            let compare_with exact_end (w, r) =
              List.iter (fun e -> List.iter (fun start ->
                match after start e with
                | Some true -> rep.ordered <- rep.ordered + 1
                | Some false when exact_end && not approx ->
                    rep.c6_open <- Printf.sprintf "%s: `%s` starts before an earlier operation on %s[%d] ends (at %s, end %s)"
                        where what sig_ c (pp (fold start)) (pp (fold e)) :: rep.c6_open
                | Some false -> skip (fun () -> Printf.sprintf "`%s` at %s before an approximate end %s on %s[%d]" what (pp (fold start)) (pp (fold e)) sig_ c)
                | None -> skip (fun () -> Printf.sprintf "`%s` at %s against an end %s on %s[%d]" what (pp (fold start)) (pp (fold e)) sig_ c)) starts) (if write then w @ r else w) in
            compare_with true (Option.value ~default:([], []) (Hashtbl.find_opt cells (sig_, c)));
            compare_with false (Option.value ~default:([], []) (Hashtbl.find_opt approx_cells (sig_, c)))
          done in
        let record ?(approx = false) (ends : idx list) (sig_, lo, hi, write) =
          let tbl = if approx then approx_cells else cells in
          if hi - lo <= 65536 then
            for c = lo to hi - 1 do
              let t0 = if c6_stats then Unix.gettimeofday () else 0.0 in
              Fun.protect ~finally:(fun () -> c6_note 3 t0) @@ fun () ->
              let w, r = Option.value ~default:([], []) (Hashtbl.find_opt tbl (sig_, c)) in
              Hashtbl.replace tbl (sig_, c)
                (if write then (List.fold_left add_end w ends, r) else (w, List.fold_left add_end r ends))
            done in
        (* A control statement of the listing as one item: the qubits and records its body
           names without a binder of its own, from its first start to its last end; None when
           a time inside depends on a binder or a call hides its footprint. *)
        let rec extent (binders : string list) (x : S.prog)
            : (((string * int * int * bool) * idx * idx * bool) list) option =
          let free e = not (List.exists (fun b -> List.mem b binders) (Sysc_ir.expr_vars e)) in
          (* every child is visited (its side effects are kept); one concatenation at the end *)
          let all (parts : 'a list option list) : 'a list option =
            if List.exists (fun p -> p = None) parts then None
            else Some (List.concat_map (function Some l -> l | None -> []) parts) in
          k6_where := (match x with S.Op _ -> "c6 extent op" | S.ForRange _ -> "c6 extent loop"
                                    | S.Case (_, a) -> Printf.sprintf "c6 extent dispatch (%d arms)" (List.length a)
                                    | S.Call (n, _, _) -> "c6 extent call " ^ n | S.Seq _ -> "c6 extent seq" | _ -> "c6 extent");
          match x with
          | S.Skip -> Some []
          | S.Op o ->
              if not (free o.S.at) then None
              else
                let o' = { o with S.sites = List.filter (fun (s : S.site) -> free s.S.sidx) o.S.sites
                                ; work = List.filter (fun (s : S.site) -> free s.S.sidx) o.S.work
                                ; writes = List.filter (fun (b : S.rec_band) -> free b.S.rbase && free b.S.rlen) o.S.writes
                                ; reads = List.filter (fun (b : S.rec_band) -> free b.S.rbase && free b.S.rlen) o.S.reads } in
                let accs = match o.S.kind with
                  | S.ParityRecord _ -> List.filter (fun (_, _, _, w) -> w) (access o')
                  | _ -> access o' in
                let e = fold (Add (o.S.at, dur o)) in
                Some (List.map (fun a -> (a, o.S.at, e, false)) accs)
          | S.Seq _ -> all (List.map (extent binders) (s_items x))
          | S.ForRange (v, lo, hi, per, b) ->
              if S.declared_step v per || not (free per) then None else
              (match extent (v :: binders) b with
               | Some l ->
                   (* an access of trip 0 at its time; of the last trip, a tail of periods later *)
                   let tail = fold (Mul (Sub (Sub (hi, lo), Lit 1), per)) in
                   Some (List.map (fun (a, st, e, ap) -> (a, st, fold (Add (e, tail)), ap)) l)
               | None -> None)
          | S.Guard (_, b) | S.GuardNot (_, b) -> extent binders b
          | S.Case (_, arms) -> all (List.map (fun (_, b) -> extent binders b) arms)
          | S.Call (n, args, at) when free at ->
              (* the callee's footprint (a hull) over the call's whole interval: approximate, so a
                 failed comparison against it is not a violation (counted as not compared) *)
              (match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) !c6_gadgets with
               | Some g when List.length g.S.gformals = List.length args ->
                   (match footprint_of g with
                    | Some fps when List.for_all (fun (_, f, _, _) -> List.mem_assoc f (List.combine g.S.gformals args)) fps ->
                        let bind = List.combine g.S.gformals args in
                        let span = Table_numbers.settle (fold (subst_idx bind g.S.gspan)) in
                        let e = fold (Add (at, span)) in
                        let accs = List.filter_map (fun (sp, f, lo, hi) ->
                          let base = fold (Add (List.assoc f bind, Lit lo)) in
                          if not (free base) then None else
                          let t, c = exact_of base in
                          let k = sp ^ ":" ^ String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t) in
                          Some ((k, c, c + (hi - lo), true), at, e, true)) fps in
                        Some accs
                    | _ -> None)
               | _ -> None)
          | S.Call _ -> None in
        k6_where := "c6 scope setup";
        let lctl = ref (List.rev !lcontrols) in
        (* two exclusive presences `[x >= 1]` and `[x = 0]` of the allocated program that the
           listing merged into one dispatch on `[x >= 1]` (as K6 recognises them): one dispatch
           here too, each arm its loop's body at trip 0 *)
        let merge_pairs (its : prog list) : prog list =
          let listing_dispatch sel = List.exists (function
            | S.Case (sel', arms) -> same sel sel' && List.sort compare (List.map fst arms) = [ 0; 1 ]
            | _ -> false) !lctl in
          let rec go = function
            | (For (v1, l1, p1, b1) as a) :: (For (v2, l2, p2, b2) as b) :: rest
              when fold l1 = Lit 0 && fold l2 = Lit 0 ->
                let at0 v body = Sysc_opt.subst_prog [ (v, Lit 0) ] body in
                (match presence p1, presence p2 with
                 | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) && listing_dispatch p2 ->
                     Cases (p2, [ (1, at0 v2 b2); (0, at0 v1 b1) ]) :: go rest
                 | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) && listing_dispatch p1 ->
                     Cases (p1, [ (1, at0 v1 b1); (0, at0 v2 b2) ]) :: go rest
                 | _ -> a :: go (b :: rest))
            | x :: rest -> x :: go rest
            | [] -> [] in
          go its in
        let its = merge_pairs (items asc) in
        let alone = (match its with [ _ ] -> true | _ -> false) in
        List.iter (fun it -> match it with
          | Op x ->
              (match (match x with
                      | ReqA (b, n, _) -> Some (request_key b n)
                      | _ -> (try asc_key x with Changed _ -> None)) with
               | None -> ()
               | Some k ->
                   match Hashtbl.find_opt by_key k with
                   | Some q when not (Queue.is_empty q) ->
                       let o = Queue.pop q in
                       let start = o.S.at and finish = fold (Add (o.S.at, dur o)) in
                       List.iter (fun acc -> check k [ start ] acc; record [ finish ] acc) (access o)
                   | _ -> ())
          | For _ | Guard _ | GuardNot _ | Cases _ ->
              (* the next control statement of the listing with its shape (P6's own loops, the
                 batches of a request and the 0/1-trip wrappers, are passed over) *)
              let fits (x : S.prog) = match it, x with
                | For (v, lo, hi, _), S.ForRange (v', lo', hi', _, _) -> v = v' && same lo lo' && same hi hi'
                | Guard _, S.Guard _ | GuardNot _, S.GuardNot _ -> true
                | Cases (_, alts), S.Case (_, arms) -> List.length alts = List.length arms
                | _ -> false in
              let rec find = function
                | [] -> None
                | x :: rest -> if fits x then Some (x, rest) else find rest in
              (match find !lctl with
               | Some (x, rest) ->
                   lctl := rest;
                   k6_where := "c6 extent";
                   (* a control statement alone in its scope (a representative helper's dispatch
                      over a thousand arms) has nothing before or after it to be ordered
                      against: its extent, every access of every arm, is not read *)
                   (if alone then () else
                    match extent [] x with
                    | Some l ->
                        (* every access first against what came before, then recorded *)
                        List.iter (fun (acc, st, _, approx) -> check ~approx "an operation of a loop or guard" [ st ] acc) l;
                        List.iter (fun (acc, _, e, approx) -> record ~approx [ e ] acc) l
                    | None ->
                        let rec why (x : S.prog) = match x with
                          | S.Call (n, _, _) -> Some ("a call of " ^ n)
                          | S.Op o when List.exists (fun v -> List.mem v (Sysc_ir.expr_vars o.S.at)) (match x with _ -> []) -> None
                          | S.Seq _ -> List.find_map why (s_items x)
                          | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> why b
                          | S.Case (_, arms) -> List.find_map (fun (_, b) -> why b) arms
                          | _ -> None in
                        skip (fun () -> Printf.sprintf "a loop or guard whose extent is not read (%s)"
                                (match why x with Some w -> w | None -> "a time reads a binder")));
                   (match it, x with
                    | For (_, _, _, b), S.ForRange (_, _, _, _, lb) | Guard (_, b), S.Guard (_, lb)
                    | GuardNot (_, b), S.GuardNot (_, lb) -> scope b lb
                    | Cases (_, alts), S.Case (_, arms) ->
                        (* arms by their label (a merged presence pair lists arm 1 first) *)
                        List.iter (fun (j, b) -> match List.assoc_opt j arms with
                          | Some lb -> scope b lb
                          | None -> skip (fun () -> "a dispatch arm the listing does not have")) alts
                    | _ -> ())
               | None -> skip (fun () -> Printf.sprintf "a control statement of the program that the listing does not have in this scope (%s)"
                                 (match it with
                                  | For (v, lo, hi, _) -> Printf.sprintf "for %s <= %s < %s" (pp lo) v (pp hi)
                                  | Guard _ | GuardNot _ -> "a guard" | Cases _ -> "a dispatch" | _ -> "?")))
          | _ -> ()) its in
      scope asc listing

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
type c6_trips_report = { mutable trip_pairs : int; mutable trip_not_compared : int; mutable trip_open : string list;
                         mutable trip_unverified : string list }
(* an access of a loop's trip: its space and index-free terms (the key, and the terms as a
   form), the index's coefficient (a literal and a symbolic part), the nested indices'
   coefficients, a patch form (block size, injective block index), its constant range, whether
   it writes *)
type trip_acc = { t_sp : string; t_key : string; t_rest : (string * int) list; t_kv : int; t_ks : idx option;
                  t_kin : (string * int) list; t_patch : (int * string) option; t_lo : int; t_hi : int; t_w : bool;
                  t_exact : bool  (* exactly these cells on every trip (not a guarded, dispatched, nested or footprint over-approximation) *) }
(* SYSC_TRIPS_UNCOMPARED=report: a loop whose trips may overlap but that the check cannot compare
   is reported, not refused (development) *)

(* [nondecreasing v e]: at every valuation of the other variables, `e` does not decrease when `v`
   grows.  Values are naturals: sums, products, the left of a truncated subtraction, a numerator,
   a base under a fixed exponent, an exponent over a literal base >= 1, the bound of a prefix
   maximum, and the bound and the terms of a sum all keep the order. *)
(* `empty-ranges` (off unless named; Sysc.compile_shared): C6 reads a loop by its trip count: one
   from a maximum to a minimum that share an arm runs no trip (`never_runs`), and one of one trip at
   most is its body at its only index (C6 spans and C6 trips) *)
let empty_ranges = ref false

let rec nondecreasing (v : string) (e : Gexpr.expr) : bool =
  let open Gexpr in
  not (mentions v e) ||
  match e with
  | Lit _ | Var _ -> true
  | Add (a, b) | Mul (a, b) -> nondecreasing v a && nondecreasing v b
  | Sub (a, b) | Div (a, b) -> nondecreasing v a && not (mentions v b)
  | Pow (a, b) ->
      (not (mentions v b) && nondecreasing v a)
      || (match a with Lit k -> k >= 1 && nondecreasing v b | _ -> false)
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
  let rec go (e : expr) : expr = match Sysc_ir.PhysNode.find_opt memo e with
    | Some r -> r
    | None ->
        let r = match e with
          | Mod (_, Lit k) when k >= 1 -> if not (List.mem k !ks) then ks := k :: !ks; Var (z k)
          | Lit _ | Var _ -> e
          | Add (a, b) -> Add (go a, go b) | Sub (a, b) -> Sub (go a, go b) | Mul (a, b) -> Mul (go a, go b)
          | Div (a, b) -> Div (go a, go b) | Mod (a, b) -> Mod (go a, go b) | Pow (a, b) -> Pow (go a, go b)
          | Arr (t, a) -> Arr (t, go a) | TableMax (t, a) -> TableMax (t, go a)
          | IfLt (a, b, c, d) -> IfLt (go a, go b, go c, go d)
          | RecBand (a, b, c) -> RecBand (go a, go b, go c)
          | Sum (w, n, b) -> Sum (w, go n, go b) in
        Sysc_ir.PhysNode.replace memo e r; r in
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
  let rec go (p : S.prog) = match p with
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
    | S.Seq (a, b) -> go a; go b
    | S.Guard (_, b) | S.GuardNot (_, b) -> go b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> go b) arms
    | S.Skip | S.Op _ | S.Call _ -> () in
  go body;
  h

let rec c6_trips ~(dur : S.op -> idx) (rep : c6_trips_report) (name : string) (body : S.prog) : unit =
  (* the unit's carried preconditions as facts (every call establishes them), then its frame
     facts (P6: its invented frames lie above its `.qec` frames' extents) *)
  let framed pre () = Sysc_lin.with_facts ~ge:(frame_forms name) (fun () -> c6_trips_in ~pre ~dur rep name body) in
  let q0 = !Sysc_lin.quantified in
  Fun.protect ~finally:(fun () -> Sysc_lin.quantified := q0) @@ fun () ->
  match Hashtbl.find_opt Sysc_expand.unit_requires name with
  | Some r ->
      Sysc_lin.quantified := Sysc_lin.quantified_of r;
      let ge, ne = Sysc_lin.facts_of_requires r in Sysc_lin.with_facts ~ge ~ne (framed (Sysc_lin.ge_pairs r))
  | None -> Sysc_lin.quantified := []; framed [] ()
and c6_trips_in ~pre ~(dur : S.op -> idx) (rep : c6_trips_report) (name : string) (body : S.prog) : unit =
  let clocked = lazy (clocked_loops body) in
  (* a >= b: a literal difference, the linear prover under the unit's facts, the polynomial
     prover (with the precondition and `extra`, pairs x >= y, as its context) *)
  (* x + p >= x + q exactly when p >= q (naturals): the summands both sides share are dropped *)
  let strip_common a b =
    let rec summands = function Add (x, y) -> summands x @ summands y | e -> [ e ] in
    let sa = summands (fold a) and sb = summands (fold b) in
    let rec drop x = function [] -> None | y :: r -> if y = x then Some r else Option.map (fun r -> y :: r) (drop x r) in
    let ra, rb = List.fold_left (fun (ra, rb) x -> match drop x rb with
      | Some rb' -> (ra, rb') | None -> (x :: ra, rb)) ([], sb) sa in
    let sum = function [] -> Lit 0 | x :: r -> List.fold_left (fun acc y -> Add (acc, y)) x r in
    (fold (sum (List.rev ra)), fold (sum rb)) in
  (* facts on the powers of a goal: k^x >= 1 for a literal k >= 1, k^x >= k^y where x >= y, and
     k^x >= k k^y where x >= y + 1 *)
  let rec pow_facts ~extra a b =
    let pows = ref [] in
    let rec go e = (match e with
      | Pow (Lit k, x) when k >= 1 -> if not (List.mem (k, x) !pows) then pows := (k, x) :: !pows
      | _ -> ());
      (match e with
       | Add (x, y) | Sub (x, y) | Mul (x, y) | Div (x, y) | Mod (x, y) | Pow (x, y) -> go x; go y
       | _ -> ()) in
    go a; go b;
    let ps = !pows in
    if List.length ps > 6 then [] else
    List.map (fun (k, x) -> (Pow (Lit k, x), Lit 1)) ps
    @ List.concat_map (fun (k, x) -> List.filter_map (fun (k', y) ->
        if k = k' && x <> y && proved_ge_at ~extra x y then
          Some (Pow (Lit k, x), if proved_ge_at ~extra x (Add (y, Lit 1)) then Mul (Lit k, Pow (Lit k, y)) else Pow (Lit k, y))
        else None) ps) ps
  and proved_ge ?(extra = []) a b =
    let a', b' = strip_common a b in
    let at a b = proved_ge_at ~extra a b
      || (let pf = pow_facts ~extra a b in
          pf <> [] &&
          (* the polynomial prover does not read facts on powers: each power becomes a fresh
             variable in the goal and every fact (a goal that holds for all values meeting the
             facts holds for the powers) *)
          (let names = Hashtbl.create 8 in
           let rec sub e = match e with
             | Pow (Lit k, _) when k >= 1 ->
                 (match Hashtbl.find_opt names e with
                  | Some x -> Var x
                  | None -> let x = Printf.sprintf "rv_pow%d" (Hashtbl.length names) in Hashtbl.replace names e x; Var x)
             | Add (x, y) -> Add (sub x, sub y) | Sub (x, y) -> Sub (sub x, sub y)
             | Mul (x, y) -> Mul (sub x, sub y) | Div (x, y) -> Div (sub x, sub y) | Mod (x, y) -> Mod (sub x, sub y)
             | e -> e in
           let pair (x, y) = (sub x, sub y) in
           let a' = sub a and b' = sub b in
           proved_ge_at ~pre_:(List.map pair pre) ~extra:(List.map pair (extra @ pf)) a' b')) in
    ((a', b') <> (fold a, fold b) && (match a', b' with Lit _, Lit _ -> false | _ -> true) && at a' b')
    || at a b
  and proved_ge_at ?(pre_ = pre) ?(extra = []) a b = match Sysc_listing.lit_diff a b with
    | Some k -> k >= 0
    | None ->
        (let ta, ka = exact_of a and tb, kb = exact_of b in
         Sysc_lin.provable_ge (Sysc_lin.fsub (ta, ka) (tb, kb)))
        || (try Sysc_prove.geq a b with _ -> false)
        || ((pre_ <> [] || extra <> []) &&
            (try
               let c0 = Sysc_prove.empty () in
               let ctx = List.fold_left (fun c (x, y) ->
                 Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y))) c0 (pre_ @ extra) in
               Sysc_prove.geq ~ctx a b
             with _ -> false)) in
  (* lo <= u <= hi - 1, as facts (a truncated subtraction the bounds decide is exact) *)
  let range_facts u lo_ hi_ =
    let fv = ([ (u, 1) ], 0) in
    [ Sysc_lin.fsub fv (exact_of lo_); Sysc_lin.fsub (exact_of hi_) (Sysc_lin.fadd fv ([], 1)) ] in
  let rec loops (p : S.prog) = match p with
    | S.Seq _ -> List.iter loops (s_items p)
    (* `empty-ranges`: a loop of one trip at most has no two trips to order; its loops are read at
       its only index, as the span check reads them (their steps are the ones its fits name) *)
    | S.ForRange (v, lo, hi, _, b) when !empty_ranges && Sysc_ir.at_most_one lo hi -> loops (only_trip v lo b)
    | S.ForRange (v, lo, hi, per, b) ->
        one v lo hi per b;
        (* the loops of the body run within one trip of this loop: its range holds for them (an
           address `(k + a - (1 + v)) - 1280` of an inner loop is linear only once v <= k - 1 is
           known, and until then its block is not proved apart from any other) *)
        Sysc_lin.with_facts ~ge:(range_facts v lo hi) (fun () -> loops b)
    | S.Guard (_, b) | S.GuardNot (_, b) -> loops b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> loops b) arms
    | _ -> ()
  (* every start and end of a body, the times of nested loops at their first and last trips; each
     with the facts under which it exists (a nested loop's times exist when it runs a trip:
     hi >= lo + 1), as pairs (x, y) for x >= y *)
  (* a loop of at most one trip (a presence: `< x % 2`, or hi <= lo + 1) *)
  and at_most_one lo2 hi2 =
    (match fold lo2, fold hi2 with
     | Lit 0, Mod (_, Lit (1 | 2)) -> true
     | _ -> (match Sysc_listing.lit_diff hi2 lo2 with Some k -> k <= 1 | None -> false))
  (* its one trip: the body at v2 := lo2 *)
  and only_trip v2 lo2 b2 = S.map_indices (fun e -> fold (subst_idx [ (v2, lo2) ] e)) b2
  and times (p : S.prog) : (idx * (idx * idx) list) list * (idx * (idx * idx) list) list = match p with
    | S.Op o -> ([ (fold o.S.at, []) ], [ (fold (Add (o.S.at, dur o)), []) ])
    | S.Call (n, args, at) ->
        let span = match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) !c6_gadgets with
          | Some g when List.length g.S.gformals = List.length args ->
              Some (Table_numbers.settle (fold (subst_idx (List.combine g.S.gformals args) g.S.gspan)))
          | _ -> None in
        (match span with
         | Some sp -> ([ (fold at, []) ], [ (fold (Add (at, sp)), []) ])
         | None -> raise Exit)
    | S.Seq _ ->
        List.fold_left (fun (a, b) it -> let a', b' = times it in (a @ a', b @ b')) ([], []) (s_items p)
    | S.ForRange (v2, lo2, _, _, b2) when at_most_one lo2 (match p with S.ForRange (_, _, h, _, _) -> h | _ -> lo2) ->
        times (only_trip v2 lo2 b2)
    | S.ForRange (v2, lo2, hi2, per2, b2) ->
        (* trip i runs the body at v2 := i plus (i - lo2) periods; with times that never decrease
           in v2, the first trip holds the earliest start and the last trip the latest end *)
        if S.declared_step v2 per2 then raise Exit;
        let st, en = times b2 in
        if not (List.for_all (fun (e, _) -> nondecreasing v2 e) (st @ en)) then raise Exit;
        let at i e = fold (subst_idx [ (v2, i) ] e) in
        let at_facts i fs = (fold hi2, fold (Add (lo2, Lit 1))) :: List.map (fun (x, y) -> (at i x, at i y)) fs in
        let last = fold (Mul (Sub (Sub (hi2, lo2), Lit 1), per2)) in
        let hl = fold (Sub (hi2, Lit 1)) in
        (List.map (fun (e, fs) -> (at lo2 e, at_facts lo2 fs)) st,
         List.map (fun (e, fs) -> (fold (Add (at hl e, last)), at_facts hl fs)) en)
    | S.Guard (_, b2) | S.GuardNot (_, b2) -> times b2
    | S.Case (_, arms) -> List.fold_left (fun (a, b) (_, b2) -> let a', b' = times b2 in (a @ a', b @ b')) ([], []) arms
    | _ -> ([], [])
  (* the trips of a loop run one after another: the period at least every end over every start
     (the largest end and smallest start of each literal-equivalent class) *)
  and sequential_loop ?(lo = Lit 0) ?hi v per b =
    let extra = (Var v, lo) :: (match hi with Some h -> [ (h, Add (Var v, Lit 2)) ] | None -> []) in
    match (try Some (times b) with Exit -> None) with
    | None -> false
    | Some ([], _) | Some (_, []) -> true
    | Some (starts, ends) ->
        let pick better l =
          let groups = Hashtbl.create 16 in
          List.iter (fun (e, fs) ->
            let terms, c = exact_of e in
            let k = (List.sort compare terms, fs) in
            match Hashtbl.find_opt groups k with
            | Some (c0, _) when not (better c c0) -> ()
            | _ -> Hashtbl.replace groups k (c, (e, fs))) l;
          Hashtbl.fold (fun _ (_, e) acc -> e :: acc) groups [] in
        let ends = pick ( > ) ends and starts = pick ( < ) starts in
        List.for_all (fun (e, efs) -> List.for_all (fun (t, tfs) ->
          let nt = fold (Add (per, subst_idx [ (v, Add (Var v, Lit 1)) ] t)) in
          (* the end of trip v and the start of trip v + 1, each where it exists *)
          let next (x, y) = (fold (subst_idx [ (v, Add (Var v, Lit 1)) ] x), fold (subst_idx [ (v, Add (Var v, Lit 1)) ] y)) in
          let extra = extra @ efs @ List.map next tfs in
          let r = proved_ge ~extra nt e
            (* an end that never decreases in v, against a next start that does not read v:
               v <= hi - 2 where trips v and v + 1 both run, so the end at hi - 2 bounds it *)
            || (match hi with
                | Some h when Gexpr.mentions v e && not (Gexpr.mentions v nt) && nondecreasing v e ->
                    let e2 = fold (subst_idx [ (v, Sub (h, Lit 2)) ] e) in
                    let ok = proved_ge ~extra:[ (h, Add (lo, Lit 2)) ] nt e2 in
                    if not ok && Sys.getenv_opt "SYSC_TRIPS_DEBUG" <> None then
                      Printf.eprintf "[seq-mono] %s >= %s (with %s >= %s + 2; powers %s)%s%!" (pp nt) (pp e2) (pp h) (pp lo)
                        (String.concat ", " (List.map (fun (x, y) -> pp x ^ " >= " ^ pp y) (pow_facts ~extra:[ (h, Add (lo, Lit 2)) ] nt e2)))
                        (String.make 1 (Char.chr 10));
                    ok
                | _ -> false) in
          (* SYSC_TRIPS_DEBUG=1: the comparisons the test could not prove *)
          if not r && Sys.getenv_opt "SYSC_TRIPS_DEBUG" <> None then begin
            let a', b' = strip_common nt e in
            Printf.eprintf "[seq] %s: per %s, start %s, end %s; residual %s >= %s\n%!" name (pp per) (pp t) (pp e) (pp a') (pp b')
          end;
          r) starts) ends
  (* a loop the check does not compare: fine when its trips run one after another; otherwise
     refused (its trips may overlap and nothing checks them) *)
  and uncompared ?lo ?hi v per b why =
    rep.trip_not_compared <- rep.trip_not_compared + 1;
    if not (sequential_loop ?lo ?hi v per b) then
      rep.trip_unverified <- Printf.sprintf "%s: the trips of the loop over `%s` may overlap and are not compared (%s)" name v why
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
      let fits = match Hashtbl.find_opt serial_fits (name, v, step), Hashtbl.find_opt (Lazy.force clocked) (v, step) with
        | Some proofs, Some loops -> proofs >= loops
        | _ -> false in
      if fits || sequential_loop ~lo ~hi v per b then
        rep.trip_pairs <- rep.trip_pairs + 1
      else begin
        rep.trip_not_compared <- rep.trip_not_compared + 1;
        rep.trip_unverified <- Printf.sprintf "%s: the trips of the declared-step loop over `%s` are not proved to run one after another" name v
                               :: rep.trip_unverified
      end
    end
    else begin
      let ok = ref true and why = ref "" in
      let fail w = if !ok then why := w; ok := false in
      (* an address the check cannot read (an index through a quotient, a remainder, a product):
         the access is opaque (never exact), the loop is listed as not compared, and its other
         accesses are still compared for a definite conflict *)
      let opaque = ref None in
      (* an atom's name mentions u as an identifier (an opaque atom, a truncated subtraction or
         any form `exact` keeps whole, is named by its printed expression) *)
      let name_mentions (u : string) (x : string) =
        let n = String.length x and m = String.length u in
        let ident c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\'' in
        let rec from i =
          i + m <= n
          && ((String.sub x i m = u && (i = 0 || not (ident x.[i - 1])) && (i + m = n || not (ident x.[i + m])))
              || from (i + 1)) in
        from 0 in
      (* a term that reads an index of `vs` other than as itself (a product, a quotient) *)
      let rec reads vs (x : string) =
        List.mem x vs
        || List.exists (fun u -> name_mentions u x) vs
        || (match Hashtbl.find_opt Sysc_lin.prod_atoms x with Some (a, b) -> reads vs a || reads vs b | None -> false)
        || (match Hashtbl.find_opt Sysc_lin.div_atoms x with
            | Some (a, b) -> List.exists (fun u -> Gexpr.mentions u a || Gexpr.mentions u b) vs | None -> false)
        || (match Hashtbl.find_opt Sysc_lin.atom_expr x with
            | Some e -> List.exists (fun u -> Gexpr.mentions u e) vs | None -> false) in
      let rec atom_idx x = match Hashtbl.find_opt Sysc_lin.prod_atoms x with
        | Some (a, b) -> Mul (atom_idx a, atom_idx b)
        | None -> (match Hashtbl.find_opt Sysc_lin.atom_expr x with Some e -> e | None -> Var x) in
      let sum = function [] -> Lit 0 | x :: r -> List.fold_left (fun acc y -> Add (acc, y)) x r in
      let rec summands = function Add (x, y) -> summands x @ summands y | e -> [ e ] in
      (* u, an argument that is injective in v: v + c, or W - (v + c) where W >= v + c (the
         subtraction exact on the loop's range) *)
      let injective_arg u = match fold u with
        | Var x when x = v -> true
        | Add (Var x, Lit _) | Add (Lit _, Var x) when x = v -> true
        | Sub (w, (Var x | Add (Var x, Lit _) | Add (Lit _, Var x) as vc)) when x = v && not (Gexpr.mentions v w) ->
            proved_ge w vc
        | _ -> false in
      (* G, injective in v: k^u (k >= 2), or a (u % m) + b (u / m) with a >= 1, m >= 1 and
         b >= a (m - 1) + 1 (two arguments with different quotients differ by at least
         b - a (m - 1); with the same quotient, by a nonzero multiple of a) *)
      let injective g =
        match summands (fold g) with
        | [ Pow (Lit k, u) ] -> k >= 2 && injective_arg u
        | ss ->
            let part = function
              | Mod (u, m) -> Some (`M (Lit 1, u, m))
              | Mul (a, Mod (u, m)) | Mul (Mod (u, m), a) -> Some (`M (a, u, m))
              | Div (u, m) -> Some (`Q (Lit 1, u, m))
              | Mul (b, Div (u, m)) | Mul (Div (u, m), b) -> Some (`Q (b, u, m))
              | _ -> None in
            (match List.map part ss with
             | [ Some (`M (a, u, m)); Some (`Q (b, u', m')) ] | [ Some (`Q (b, u', m')); Some (`M (a, u, m)) ] ->
                 u = u' && m = m' && not (Gexpr.mentions v a) && not (Gexpr.mentions v b) && not (Gexpr.mentions v m)
                 && injective_arg u && proved_ge m (Lit 1) && proved_ge a (Lit 1)
                 && proved_ge b (Add (Mul (a, Sub (m, Lit 1)), Lit 1))
             | _ -> false) in
      (* M F + off with literal M >= off + len and F = R + G, R reading no index and G reading v
         alone and injectively: the cells of trip v lie in block R + G(v) of M cells *)
      let patch_of inner e len =
        let rec peel e off = match e with
          | Add (x, Lit c) | Add (Lit c, x) -> peel x (off + c)
          | _ -> (e, off) in
        let core, off = peel (fold e) 0 in
        (* M F, the literal on either side *)
        let scaled = match core with Mul (Lit m, f) -> Some (m, f) | Mul (f, Lit m) -> Some (m, f) | _ -> None in
        match scaled with
        | Some (m, f) when m > 0 && off >= 0 && off + len <= m ->
            let g, r = List.partition (fun s -> List.exists (fun u -> Gexpr.mentions u s) (v :: inner)) (summands f) in
            if g <> [] && not (List.exists (fun s -> List.exists (fun u -> Gexpr.mentions u s) inner) g) && injective (sum g)
            then Some (m, pp (fold (sum g)), pp (fold (sum r)), off) else None
        | _ -> None in
      (* an access: its space, its index-free terms (the key), v's coefficient (a literal and a
         symbolic part), the nested indices' coefficients, a patch form, its constant range,
         whether it writes *)
      let lin inner sp e len write =
        let terms, c = exact_of e in
        let coef u = Option.value ~default:0 (List.assoc_opt u terms) in
        let vs = v :: inner in
        let rest = List.filter (fun (x, _) -> not (List.mem x vs)) terms in
        (* v times a factor free of every index: a symbolic part of v's coefficient *)
        let sym, rest = List.partition (fun (x, _) -> match Hashtbl.find_opt Sysc_lin.prod_atoms x with
          | Some (a, b) -> (a = v && not (reads vs b)) || (b = v && not (reads vs a))
          | None -> false) rest in
        let ks = match sym with
          | [] -> None
          | _ -> Some (fold (List.fold_left (fun acc (x, k) ->
                   let a, b = Hashtbl.find Sysc_lin.prod_atoms x in
                   Add (acc, Mul (Lit k, atom_idx (if a = v then b else a)))) (Lit 0) sym)) in
        let rest = List.sort compare rest in
        let linear = { t_sp = sp; t_key = sp ^ ":" ^ String.concat "+" (List.map (fun (x, k) -> string_of_int k ^ "*" ^ x) rest);
                       t_rest = rest; t_kv = coef v; t_ks = ks; t_patch = None;
                       t_kin = List.filter (fun (_, k) -> k <> 0) (List.map (fun u -> (u, coef u)) inner);
                       t_lo = c; t_hi = c + len; t_w = write; t_exact = true } in
        if List.exists (fun (x, _) -> reads vs x) rest then
          (match patch_of inner e len with
           | Some (m, g, r, off) ->
               { linear with t_key = sp ^ ":patch " ^ string_of_int m ^ " " ^ r; t_rest = []; t_kv = 0; t_ks = None;
                             t_patch = Some (m, g); t_kin = []; t_lo = off; t_hi = off + len }
           | None ->
               if !opaque = None then opaque := Some (Printf.sprintf "an address `%s` that reads an index other than linearly" (pp e));
               { linear with t_exact = false })
        else linear in
      (* an item: a label, its start and end, its accesses *)
      let of_op inner (o : S.op) =
        let site (st : S.site) =
          let sp = match st.S.sreg with S.RData -> "data" | _ -> "ancilla" in
          let n = match st.S.shi with
            | Some h -> (match Sysc_listing.lit_diff h st.S.sidx with
                         | Some d -> d + 1 | None -> fail (Printf.sprintf "a symbolic length `%s - %s`" (pp h) (pp st.S.sidx)); 1)
            | None -> 1 in
          lin inner sp st.S.sidx n true in
        let band write (bd : S.rec_band) =
          let sp = match bd.S.rreg with S.CSyn | S.CSeam -> "syndrome" | S.CRec | S.CScratch -> "c"
                                       | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r in
          (* a length written hi + 1 - lo: its literal difference *)
          let lit_len = function
            | Lit n -> Some n
            | Sub (a, b2) -> Sysc_listing.lit_diff a b2
            | _ -> None in
          match lit_len (fold bd.S.rlen) with
          | Some n -> lin inner sp bd.S.rbase n write
          | None -> let l = fold bd.S.rlen in fail (Printf.sprintf "a symbolic length `%s`" (pp l)); lin inner sp bd.S.rbase 0 write in
        (S.op_line o, fold o.S.at, fold (Add (o.S.at, dur o)),
         List.map site (S.held_sites o @ o.S.work) @ List.map (band true) o.S.writes
         @ List.map (band (match o.S.kind with S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ -> true | _ -> false)) o.S.reads) in
      (* a call: from its time over the span it charges, on its callee's footprint (every entry
         written: the footprint does not tell reads apart) *)
      let of_call inner n args at =
        match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) !c6_gadgets with
        | Some g when List.length g.S.gformals = List.length args ->
            (match footprint_of g with
             | Some fps ->
                 let bind = List.combine g.S.gformals args in
                 let span = Table_numbers.settle (fold (subst_idx bind g.S.gspan)) in
                 [ ("call " ^ n, fold at, fold (Add (at, span)),
                    List.filter_map (fun (sp, f, l, h) -> match List.assoc_opt f bind with
                      | Some base -> Some { (lin inner sp (fold (Add (base, Lit l))) (h - l) true) with t_exact = false }
                      | None -> fail "a footprint on a formal the call does not bind"; None) fps) ]
             | None -> fail "a callee without a footprint"; [])
        | _ -> fail "a callee without a footprint"; [] in
      (* the items of a body: a guarded body and every arm of a dispatch as if they ran (more
         items only add comparisons); an item of a nested loop as the hull of its trips (from its
         first start to its last end, the times never decreasing in the nested index), over
         literal bounds on its cells over every nested index, over symbolic bounds only where no
         address reads the nested index *)
      let inexact its = List.map (fun (l, t, e, acc) -> (l, t, e, List.map (fun a -> { a with t_exact = false }) acc)) its in
      let rec walk inner (p : S.prog) = match p with
        | S.Skip -> []
        | S.Seq _ -> List.concat_map (walk inner) (s_items p)
        | S.Op o -> [ of_op inner o ]
        | S.Call (n, args, at) -> of_call inner n args at
        | S.Guard (_, b2) | S.GuardNot (_, b2) -> inexact (walk inner b2)
        | S.Case (_, arms) -> inexact (List.concat_map (fun (_, b2) -> walk inner b2) arms)
        | S.ForRange (v2, lo2, hi2, _, b2) when at_most_one lo2 hi2 -> walk inner (only_trip v2 lo2 b2)
        | S.ForRange (v2, lo2, hi2, per2, b2) ->
            if S.declared_step v2 per2 then (fail "a nested loop with a declared step"; [])
            else begin
              let its = Sysc_lin.with_facts ~ge:(range_facts v2 lo2 hi2) (fun () -> walk (v2 :: inner) b2) in
              let at i e = fold (subst_idx [ (v2, i) ] e) in
              let first e = if nondecreasing v2 e then at lo2 e else (fail "a nested time that decreases in its index"; e)
              and last e =
                if nondecreasing v2 e then fold (Add (at (fold (Sub (hi2, Lit 1))) e, Mul (Sub (Sub (hi2, Lit 1), lo2), per2)))
                else (fail "a nested time that decreases in its index"; e) in
              match fold lo2, fold hi2 with
              | Lit l2, Lit h2 when h2 <= l2 -> []
              | Lit l2, Lit h2 ->
                  let widen a = match List.assoc_opt v2 a.t_kin with
                    | Some k2 ->
                        let x = k2 * l2 and y = k2 * (h2 - 1) in
                        { a with t_kin = List.remove_assoc v2 a.t_kin; t_lo = a.t_lo + min x y; t_hi = a.t_hi + max x y }
                    | None -> a in
                  inexact (List.map (fun (l, t, e, acc) -> (l, first t, last e, List.map widen acc)) its)
              | _ ->
                  if List.exists (fun (_, _, _, acc) -> List.exists (fun a -> List.mem_assoc v2 a.t_kin) acc) its
                  then (fail "a nested loop of symbolic bounds whose addresses read its index"; [])
                  else inexact (List.map (fun (l, t, e, acc) -> (l, first t, last e, acc)) its)
            end in
      (* the accesses are read with lo <= v <= hi - 1, and the frame facts re-derived there *)
      Sysc_lin.with_facts ~ge:(range_facts v lo hi) @@ fun () ->
      Sysc_lin.with_facts ~ge:(frame_forms name) @@ fun () ->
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
        let below_minuend = match fold hi with
          | Sub (a, _) -> [ Sysc_lin.fsub (exact_of a) (exact_of hi) ]
          | _ -> [] in
        Sysc_lin.with_facts ~ge:(Sysc_lin.fsub (exact_of hi) ([ (v, 1) ], 2) :: below_minuend) @@ fun () ->
        Sysc_lin.with_facts ~ge:(frame_forms name) @@ fun () ->
      begin
        let arr = Array.of_list parts in
        k6_where := Printf.sprintf "trips %s: loop over %s, %d items: comparing" name v (Array.length arr);
        let t_cmp = Unix.gettimeofday () in
        let lbl i = let (l, _, _, _) = arr.(i) in l and st i = let (_, t, _, _) = arr.(i) in t
        and fin i = let (_, _, e, _) = arr.(i) in e and accs i = let (_, _, _, a) = arr.(i) in a in
        let n = Array.length arr in
        (* times relative to a common symbolic base (None when the starts and ends differ in
           their symbolic terms or read the index) *)
        let base_terms e = List.sort compare (fst (exact_of e)) in
        let rel =
          if n = 0 then None else
          let t0 = base_terms (st 0) in
          if List.for_all (fun i -> base_terms (st i) = t0 && base_terms (fin i) = t0
                                    && not (Gexpr.mentions v (st i)) && not (Gexpr.mentions v (fin i))) (List.init n Fun.id)
          then Some (fun e -> snd (exact_of e)) else None in
        let dists = match fold per, rel with
          | Lit p, Some r when p > 0 -> `Lit (p, r)
          | _ -> `Any in
        let fdiv a b = if a >= 0 then a / b else - ((- a + b - 1) / b) in
        let lo_lit = match fold lo with Lit l -> Some l | _ -> None in
        (* some trip index w with A < D w < B, lo <= w, and w <= hi - 1 - d when the loop's bound
           is a literal (the earlier trip of a pair at distance d; without a literal bound, no
           upper limit: a superset of the trips) *)
        let hi_lit = match fold hi with Lit h -> Some h | _ -> None in
        let some_index ?(d = 1) dd a b =
          let below w = match hi_lit with Some h -> w <= h - 1 - d | None -> true in
          if dd = 0 then a < 0 && 0 < b
          else match lo_lit with
            | None -> true
            | Some l ->
                (* the least w >= l inside the open interval, when there is one *)
                if dd > 0 then let w = max l (fdiv a dd + 1) in dd * w < b && below w
                else let c = - dd in let w = max l (fdiv (- b) c + 1) in - c * w > a && below w in
        let memo = Hashtbl.create 64 in
        let hi_form = exact_of hi in
        let proved_form f = match Hashtbl.find_opt memo (!Sysc_lin.facts_gen, f) with
          | Some r -> r
          | None ->
              (* past two facts: an exact Farkas certificate over the facts that share its atoms *)
              let r = Sysc_lin.provable_ge f
                      || (let fs = Sysc_lin.relevant !Sysc_lin.facts_ge f in fs <> [] && (try Sysc_lin.farkas fs f with _ -> false)) in
              Hashtbl.replace memo (!Sysc_lin.facts_gen, f) r; r in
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
          x.t_patch = None && y.t_patch = None &&
          let rec lit_factor e = match fold e with
            | Lit k -> Some k
            | Mul (Lit k, _) | Mul (_, Lit k) -> Some k
            | Add (a, b2) -> (match lit_factor a, lit_factor b2 with Some p, Some q -> Some (gcd_int p q) | _ -> None)
            | _ -> Some 1 in
          let coefs (a : trip_acc) = List.map snd a.t_rest @ [ a.t_kv ] @ (match a.t_ks with
            | Some e -> [ Option.value ~default:1 (lit_factor e) ] | None -> []) in
          let g = List.fold_left (fun acc k -> gcd_int acc (abs k)) 0 (coefs x @ coefs y) in
          g > 1 &&
          let fdiv a b = if a >= 0 then a / b else - ((- a + b - 1) / b) in
          let block s (a : trip_acc) =
            let q = fdiv (a.t_lo - s) g in
            if a.t_hi - s - q * g <= g then Some q else None in
          let residue lo = lo - g * fdiv lo g in
          let rec div_by e = match fold e with
            | Lit k -> Lit (k / g)
            | Mul (Lit k, a) | Mul (a, Lit k) -> fold (Mul (Lit (k / g), a))
            | Add (a, b2) -> Add (div_by a, div_by b2)
            | e -> e in
          let index (a : trip_acc) at =
            fold (List.fold_left (fun acc (t, k) -> Add (acc, Mul (Lit (k / g), atom_idx t)))
                    (Add (Mul (Lit (a.t_kv / g), at), match a.t_ks with Some e -> Mul (div_by e, at) | None -> Lit 0)) a.t_rest) in
          let later = Add (Var v, Var dvar) in
          let dfacts = [ ([ (dvar, 1) ], -1); Sysc_lin.fsub hi_form ([ (v, 1); (dvar, 1) ], 1) ]
                       @ (match range with `Upto dmax -> [ ([ (dvar, -1) ], dmax) ] | `From1 -> []) in
          Sysc_lin.with_facts ~ge:dfacts (fun () ->
            let qg, qn = if !Sysc_lin.quantified = [] then ([], []) else Sysc_lin.instances [ Var v; later ] in
            Sysc_lin.with_facts ~ge:qg ~ne:qn (fun () ->
              (* any shift at which both ranges fit a block and the indices are known distinct *)
              List.exists (fun s -> match block s x, block s y with
                | Some qx, Some qy ->
                    let ix = fold (Add (index x (Var v), Lit (qx - min qx qy)))
                    and iy = fold (Add (index y later, Lit (qy - min qx qy))) in
                    (try Sysc_lin.known_distinct ix iy with _ -> false)
                | _ -> false)
                (List.sort_uniq compare [ 0; residue x.t_lo; residue y.t_lo ]))) in
        (* the last resort, memoized on what it reads *)
        let blocks_memo = Hashtbl.create 64 in
        let blocks_apart_m (x : trip_acc) (y : trip_acc) range =
          let k = ((x.t_key, x.t_kv, x.t_ks, x.t_lo, x.t_hi), (y.t_key, y.t_kv, y.t_ks, y.t_lo, y.t_hi),
                   (match range with `Upto d -> d | `From1 -> -1)) in
          match Hashtbl.find_opt blocks_memo k with
          | Some r -> r
          | None -> let r = blocks_apart x y range in Hashtbl.replace blocks_memo k r; r in
        (* may x's cells in trip v meet y's in trip v + d, for some d in the range (`Upto dmax,
           or `From1: every d >= 1)?  x: R_x + c_x v + [a_x, b_x), y: R_y + c_y (v + d) + [a_y, b_y) *)
        let cells_meet (x : trip_acc) (y : trip_acc) range =
          x.t_sp = y.t_sp && (x.t_w || y.t_w)
          (* `frame-order` (C4c): a `.qec` record and an invented record of one run share no cell,
             in whatever trips *)
          && not (x.t_patch = None && y.t_patch = None && Sysc_lin.frame_apart_terms x.t_rest y.t_rest)
          && (match x.t_patch, y.t_patch with
              | Some (mx, gx), Some (my, gy) ->
                  (* the same injective block index on both: distinct trips, distinct blocks *)
                  not (mx = my && gx = gy && x.t_key = y.t_key)
              | Some _, _ | _, Some _ -> true
              | None, None ->
                  if x.t_ks <> None || y.t_ks <> None then
                    (* a symbolic coefficient C (the same on both, the same key): trip v + d's
                       cells start C d above trip v's, so C >= b_x - a_y keeps them apart *)
                    let cof (a : trip_acc) = fold (Add (Lit a.t_kv, Option.value ~default:(Lit 0) a.t_ks)) in
                    not (x.t_key = y.t_key && cof x = cof y && apart_by (cof x) (x.t_hi - y.t_lo)) && not (blocks_apart_m x y range)
                  else if x.t_key = y.t_key then begin
                    let cx = x.t_kv and cy = y.t_kv and ax = x.t_lo and bx = x.t_hi and ay = y.t_lo and by = y.t_hi in
                    match range with
                    | `Upto dmax ->
                        if cx = cy then
                          (* c_y d in (a_x - b_y, b_x - a_y) *)
                          let lo_d, hi_d =
                            if cy = 0 then (if ax - by < 0 && 0 < bx - ay then (1, max_int) else (1, 0))
                            else if cy > 0 then (fdiv (ax - by) cy + 1, fdiv (bx - ay - 1) cy)
                            else let c = - cy in (fdiv (ay - bx) c + 1, fdiv (by - ax - 1) c) in
                          max 1 lo_d <= min hi_d dmax
                        else
                          let rec go d = d <= dmax && (some_index ~d (cx - cy) (ay + cy * d - bx) (by + cy * d - ax) || go (d + 1)) in
                          dmax > 4096 || go 1
                    | `From1 ->
                        if cx = cy then
                          (if cy = 0 then ax < by && ay < bx
                           else if cy > 0 then let d = max 1 (fdiv (ax - by) cy + 1) in cy * d < bx - ay
                           else let c = - cy in let d = max 1 (fdiv (ay - bx) c + 1) in c * d < by - ax)
                        else true
                  end else begin
                    (* different symbolic terms: apart when y lies above x, or x above y, at both
                       ends of the distance range (each side is linear in d) *)
                    (* d as a form: a literal, or hi - 1 - v (the last trip) *)
                    let dv = ([ (v, y.t_kv - x.t_kv) ], 0) in
                    let above (d : Sysc_lin.form) = Sysc_lin.fadd (Sysc_lin.fsub (y.t_rest, 0) (x.t_rest, 0))
                                    (Sysc_lin.fadd dv (Sysc_lin.fadd (Sysc_lin.fscale y.t_kv d) ([], y.t_lo - x.t_hi))) in
                    let below (d : Sysc_lin.form) = Sysc_lin.fadd (Sysc_lin.fsub (x.t_rest, 0) (y.t_rest, 0))
                                    (Sysc_lin.fsub ([], x.t_lo - y.t_hi) (Sysc_lin.fadd dv (Sysc_lin.fscale y.t_kv d))) in
                    let lit d = ([], d) in
                    let hi_f = exact_of hi in
                    (* each side is linear in d: it holds on 1 .. min(dmax, hi - 1 - v) when it holds
                       at d = 1 and at that end (d = dmax where v + dmax <= hi - 1, d = hi - 1 - v
                       where v + dmax >= hi); with no literal dmax, at d = 1 and d = hi - 1 - v *)
                    let holds side = match range with
                      | `Upto dmax ->
                          proved_form (side (lit 1))
                          && Sysc_lin.with_facts ~ge:[ Sysc_lin.fsub hi_f ([ (v, 1) ], 1 + dmax) ] (fun () -> proved_form (side (lit dmax)))
                          && Sysc_lin.with_facts ~ge:[ Sysc_lin.fsub ([ (v, 1) ], dmax) hi_f ]
                               (fun () -> proved_form (side (Sysc_lin.fsub hi_f ([ (v, 1) ], 1))))
                      | `From1 ->
                          proved_form (side (lit 1)) && proved_form (side (Sysc_lin.fsub hi_f ([ (v, 1) ], 1))) in
                    let r = not (holds above || holds below || blocks_apart_m x y range) in
                    if r && Sys.getenv_opt "SYSC_TRIPS_DEBUG" = Some name then begin
                      let pf (t, c) = String.concat " + " (List.map (fun (x, k) -> Printf.sprintf "%d*%s" k x) t) ^ Printf.sprintf " + %d" c in
                      Printf.eprintf "[apart] above(1): %s >= 0; below(1): %s >= 0\n  facts: %s\n%!" (pf (above (lit 1))) (pf (below (lit 1)))
                        (String.concat "; " (List.map pf !Sysc_lin.facts_ge))
                    end;
                    r
                  end) in
        let cell (a : trip_acc) =
          Printf.sprintf "%s%s %s" (if a.t_w then "write " else "read ") a.t_key
            (match a.t_patch with
             | Some (m, g) -> Printf.sprintf "block %s of %d + [%d, %d)" g m a.t_lo a.t_hi
             | None -> Printf.sprintf "%d*%s%s + [%d, %d)" a.t_kv v
                         (match a.t_ks with Some e -> " + (" ^ pp e ^ ")*" ^ v | None -> "") a.t_lo a.t_hi) in
        (* the accesses by space *)
        let by_space = Hashtbl.create 16 in
        Array.iteri (fun i _ -> List.iter (fun (a : trip_acc) ->
          Hashtbl.replace by_space a.t_sp ((i, a) :: Option.value ~default:[] (Hashtbl.find_opt by_space a.t_sp))) (accs i)) arr;
        (match dists with
         | `Lit (p, r) ->
             (* literal times and period: for each pair, the distances where the later trip starts
                before the earlier one's item ends (1 .. dmax), and whether the cells meet there.
                Each item's start and end on the common base are read once (`r` folds and looks up
                the time: read per pair, a loop of 2,510 items spends 35 s on it) *)
             let r_fin = Array.init n (fun i -> r (fin i)) and r_st = Array.init n (fun j -> r (st j)) in
             Hashtbl.iter (fun _ l ->
               let seen = Hashtbl.create 16 in
               List.iter (fun (i, a) -> List.iter (fun (j, b) ->
                 if not (Hashtbl.mem seen (i, j)) then begin
                   let gap = r_fin.(i) - r_st.(j) in
                   let dmax = if gap <= 0 then 0 else fdiv (gap - 1) p in
                   (* no further than the loop's trips reach: two trips of a loop of n are at most
                      n - 1 apart, and at a greater distance the cells of two rows may coincide *)
                   let dmax = match fold lo, fold hi with
                     | Lit l, Lit h -> min dmax (h - l - 1)
                     | _ -> dmax in
                   if dmax >= 1 then begin
                     rep.trip_pairs <- rep.trip_pairs + 1;
                     if cells_meet a b (`Upto dmax) then begin
                       Hashtbl.replace seen (i, j) ();
                       (* a definite conflict: the same literal cells at a distance d <= dmax that
                          the loop's literal bounds reach; otherwise not proved apart *)
                       let definite =
                         a.t_exact && b.t_exact && a.t_key = b.t_key && a.t_ks = None && b.t_ks = None && a.t_patch = None && b.t_patch = None
                         && a.t_kv = b.t_kv &&
                         (let cy = b.t_kv in
                          let lo_d = if cy = 0 then 1 else if cy > 0 then fdiv (a.t_lo - b.t_hi) cy + 1
                                     else fdiv (b.t_lo - a.t_hi) (- cy) + 1 in
                          let d = max 1 lo_d in
                          match fold lo, fold hi with
                          | Lit l, Lit h -> d <= dmax && h - l >= d + 1
                          | _ -> false) in
                       if definite then
                         rep.trip_open <-
                           Printf.sprintf "%s: in the loop over `%s`, trip %s+d's `%s` (1 <= d <= %d) starts before trip %s's `%s` ends (by %d ns at d = 1), on a common cell (%s; %s)"
                             name v v (lbl j) dmax v (lbl i) (r_fin.(i) - p - r_st.(j)) (cell a) (cell b) :: rep.trip_open
                       else if not definite_only then
                         rep.trip_unverified <-
                           Printf.sprintf "%s: in the loop over `%s`, trip %s+d's `%s` (1 <= d <= %d) starts before trip %s's `%s` ends (by %d ns at d = 1), on cells not proved apart (%s; %s)"
                             name v v (lbl j) dmax v (lbl i) (r_fin.(i) - p - r_st.(j)) (cell a) (cell b) :: rep.trip_unverified
                     end
                   end
                 end) l) l) by_space
         | `Any when definite_only || not (sequential_loop ~lo ~hi v per b) ->
             (* a definite conflict at d = 1: the same exact cells on every trip (no index in the
                address), trip v + 1's item provably starting before trip v's ends (a literal
                difference), in a loop of at least two trips *)
             let two_trips = match fold lo, fold hi with Lit l, Lit h -> h - l >= 2 | _ -> proved_ge hi (Add (lo, Lit 2)) in
             let found = ref false in
             if two_trips then begin
               (* the candidates by cell key; each item's end and next-trip start as linear forms,
                  read once *)
               let groups = Hashtbl.create 64 in
               Hashtbl.iter (fun _ l -> List.iter (fun (i, (a : trip_acc)) ->
                 if a.t_exact && a.t_kv = 0 && a.t_ks = None && a.t_patch = None && a.t_kin = [] then
                   Hashtbl.replace groups a.t_key ((i, a) :: Option.value ~default:[] (Hashtbl.find_opt groups a.t_key))) l) by_space;
               let form e = let t, c = exact_of e in (List.sort compare t, c) in
               let finf = Hashtbl.create 64 and nstf = Hashtbl.create 64 in
               let fin_f i = match Hashtbl.find_opt finf i with Some f -> f
                 | None -> let f = form (fin i) in Hashtbl.replace finf i f; f in
               let nst_f j = match Hashtbl.find_opt nstf j with Some f -> f
                 | None -> let f = form (fold (Add (per, subst_idx [ (v, Add (Var v, Lit 1)) ] (st j)))) in
                           Hashtbl.replace nstf j f; f in
               Hashtbl.iter (fun _ l ->
                 List.iter (fun (i, a) -> List.iter (fun (j, b) ->
                   if not !found && (a.t_w || b.t_w) && a.t_lo < b.t_hi && b.t_lo < a.t_hi then begin
                     let (tf, cf) = fin_f i and (tn, cn) = nst_f j in
                     if tf = tn && cf - cn > 0 then begin
                       found := true;
                       rep.trip_open <-
                         Printf.sprintf "%s: in the loop over `%s`, trip %s+1's `%s` starts %d ns before trip %s's `%s` ends, on a common cell (%s; %s)"
                           name v v (lbl j) (cf - cn) v (lbl i) (cell a) (cell b) :: rep.trip_open
                     end
                   end) l) l) groups
             end;
             if not definite_only && not !found then begin
             if List.exists (fun i -> Gexpr.mentions v (st i) || Gexpr.mentions v (fin i)) (List.init n Fun.id) then
               rep.trip_unverified <- Printf.sprintf "%s: the trips of the loop over `%s` may overlap and their times read the index" name v
                                      :: rep.trip_unverified
             else
               (* a symbolic period: the later trip at d = 1 (later trips start later still) *)
               Hashtbl.iter (fun _ l ->
                 let seen = Hashtbl.create 16 in
                 List.iter (fun (i, a) -> List.iter (fun (j, b) ->
                   if not (Hashtbl.mem seen (i, j)) && cells_meet a b `From1 then begin
                     rep.trip_pairs <- rep.trip_pairs + 1;
                     let ex = fin i and sy = fold (Add (per, st j)) in
                     if not (proved_ge sy ex) then begin
                       Hashtbl.replace seen (i, j) ();
                       rep.trip_unverified <- Printf.sprintf "%s: in the loop over `%s`, trip %s+1's `%s` starts at %s, not proved after trip %s's `%s` ends (at %s), on cells not proved apart (%s; %s)"
                           name v v (lbl j) (pp sy) v (lbl i) (pp ex) (cell a) (cell b) :: rep.trip_unverified
                     end
                   end) l) l) by_space
             end
         | `Any -> rep.trip_pairs <- rep.trip_pairs + 1);
        if k6_stats then
          Printf.eprintf "[trips] %s %s: %d items, compare %.1f s over %s\n%!" name v n (Unix.gettimeofday () -. t_cmp)
            (match dists with `Lit (p, _) -> Printf.sprintf "period %d" p | `Any -> "any distance")
      end
    end in
  loops body

let c6_report = { ordered = 0; not_compared = 0; c6_open = [] }

let rec k6 ~(recursive : string -> bool) (where : string) (asc : prog) (listing : S.prog) : unit =
  let t0 = Unix.gettimeofday () in
  k6_scope ~recursive where asc listing;
  if k6_stats then k6_note 3 t0;
  let before = List.length c6_report.c6_open in
  let t1 = Unix.gettimeofday () in
  c6_order c6_report where asc listing;
  if k6_stats then begin
    k6_note 5 t1;
    Printf.eprintf "[k6 stats] %s: k6_scope %.1f s, c6_order %.1f s\n%!" where (t1 -. t0) (Unix.gettimeofday () -. t1)
  end;
  match c6_report.c6_open with
  | m :: _ when List.length c6_report.c6_open > before -> changed "%s" m
  | _ -> ()

and k6_scope ~(recursive : string -> bool) (where : string) (asc : prog) (listing : S.prog) : unit =
  let need : (string, int) Hashtbl.t = Hashtbl.create 64 in
  let bump t k d = Hashtbl.replace t k (d + Option.value ~default:0 (Hashtbl.find_opt t k)) in
  (* the ASC's operations and calls, and its control statements in order *)
  let controls = ref [] in
  let requests = ref [] in
  List.iter (fun it -> match it with
    | Skip -> ()
    | Op (ReqA (b, n, _)) -> requests := (b, n) :: !requests
    | Op o -> (match asc_key o with Some k -> bump need k 1 | None -> ())
    | Call (n, args) -> bump need (call_key n args) 1
    | For _ | Guard _ | GuardNot _ | Cases _ -> controls := it :: !controls
    | Seq _ | Def _ | IDef _ -> changed "%s: an unplaced statement reached scheduling" where) (items asc);
  let controls = ref (List.rev !controls) in
  let have : (string, int) Hashtbl.t = Hashtbl.create 64 in
  (* an operation of symbolic width under a 0/1-trip loop: one occurrence, however many
     exclusive forms it is written in *)
  let wrapped : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  let wrapped_op (p : S.prog) : string option = match p with
    | S.ForRange (v, lo, hi, _, S.Op o) when fold lo = Lit 0 && at_most_one lo hi
                                           && not (List.mem v (expr_vars o.S.at)) -> listing_key o
    | _ -> None in
  let plain_requests : (string, int) Hashtbl.t = Hashtbl.create 8 and batches = ref [] in
  let rec take (it : S.prog) =
    k6_where := (match it with S.Op _ -> "k6 take op" | S.ForRange _ -> "k6 take loop" | S.Case _ -> "k6 take dispatch"
                              | S.Guard _ | S.GuardNot _ -> "k6 take guard" | S.Call _ -> "k6 take call" | _ -> "k6 take");
    match it with
    | S.Skip -> ()
    | S.Op { S.kind = S.RequestAncilla n; S.sites = [ site ]; _ } ->
        bump plain_requests ("request:ancilla:" ^ ck site.S.sidx ^ ":"
                             ^ (match site.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n) 1
    | S.Op o -> (match listing_key o with Some k -> bump have k 1 | None -> ())
    | S.Call (n, args, _) ->
        (* a recursive unit is passed its span as a last argument *)
        let args = if recursive n then List.filteri (fun i _ -> i < List.length args - 1) args else args in
        bump have (call_key n args) 1
    | S.Seq _ -> List.iter take (s_items it)
    | S.ForRange (v, lo, hi, _, body) ->
        (match !controls with
         | For (v', lo', hi', b) :: rest when v = v' && same lo lo' && same hi hi' ->
             controls := rest;
             (* a body that runs at most once runs where the count of its trips is 1: the scheduler can have
                read the count so, and a scope that differs is read again with it *)
             (try k6_scope ~recursive where b body
              with Changed _ when fold lo = Lit 0 && expr_vars hi <> [] && at_most_one lo hi ->
                let once = Gexpr.replace ~part:(fold hi) ~by:(Lit 1) in
                k6_scope ~recursive where (Sysc_opt.map_idx_prog (fun e -> once (fold e)) b)
                  (S.map_indices (fun e -> once (fold e)) body))
         | _ when batch it <> None -> batches := Option.get (batch it) :: !batches
         (* an empty presence has no operation to keep in order, and `case-windows` and `frame-layers` place it
            without closing the segment before it *)
         | _ when body = S.Skip
                  && List.exists (function For (v', lo', hi', Skip) -> v = v' && same lo lo' && same hi hi' | _ -> false) !controls ->
             let rec drop = function
               | For (v', lo', hi', Skip) :: rest when v = v' && same lo lo' && same hi hi' -> rest
               | c :: rest -> c :: drop rest
               | [] -> [] in
             controls := drop !controls
         | _ -> match wrapped_op it with
           | Some k -> Hashtbl.replace wrapped k ()
           | None -> changed "%s: the listing has a loop over `%s` where the allocated program has none" where v)
    | S.Guard (bs, body) ->
        (match !controls with
         | Guard (bs', b) :: rest when List.map band_key bs = List.map bkey bs' ->
             controls := rest; k6_scope ~recursive where b body
         | _ -> changed "%s: the listing has a guard the allocated program does not have there" where)
    | S.GuardNot (bs, body) ->
        (match !controls with
         | GuardNot (bs', b) :: rest when List.map band_key bs = List.map bkey bs' ->
             controls := rest; k6_scope ~recursive where b body
         | _ -> changed "%s: the listing has a negated guard the allocated program does not have there" where)
    | S.Case (sel, arms) ->
        (match !controls with
         | Cases (sel', alts) :: rest when same sel sel' && List.map fst arms = List.map fst alts ->
             controls := rest;
             List.iter2 (fun (_, body) (_, b) -> k6_scope ~recursive where b body) arms alts
         | For (v1, l1, p1, b1) :: For (v2, l2, p2, b2) :: rest when fold l1 = Lit 0 && fold l2 = Lit 0 ->
             (* two exclusive presences `[x >= 1]` and `[x = 0]`, as a dispatch on `[x >= 1]` *)
             let pos, zero = match presence p1, presence p2 with
               | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) -> ((v2, p2, b2), (v1, b1))
               | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) -> ((v1, p1, b1), (v2, b2))
               | _ -> changed "%s: the listing has a dispatch where the allocated program has two loops that are not exclusive presences" where in
             let (vp, pp_, bp) = pos and (vz, bz) = zero in
             if not (same sel pp_) then changed "%s: a dispatch does not select on the presence its loops had" where;
             controls := rest;
             List.iter (fun (j, body) ->
               if j = 1 then k6_scope ~recursive where (Sysc_opt.subst_prog [ (vp, Lit 0) ] bp) body
               else if j = 0 then k6_scope ~recursive where (Sysc_opt.subst_prog [ (vz, Lit 0) ] bz) body
               else changed "%s: a presence dispatch has an arm %d" where j) arms
         | _ -> changed "%s: the listing has a dispatch the allocated program does not have there" where) in
  List.iter take (s_items listing);
  k6_where := "k6 after take";
  if !controls <> [] then
    changed "%s: %d loops, guards or dispatches of the allocated program are missing from the listing" where
      (List.length !controls);
  (* every request of the allocated program: as one operation, or as its batches *)
  let t_req = Unix.gettimeofday () in
  k6_where := "k6 requests";
  Fun.protect ~finally:(fun () -> if k6_stats then k6_note 4 t_req) @@ fun () ->
  List.iter (fun (b, n) ->
    let k = request_key b n in
    match Hashtbl.find_opt plain_requests k with
    | Some c when c > 0 -> Hashtbl.replace plain_requests k (c - 1)
    | _ ->
        match List.partition (batch_of b n) !batches with
        | _ :: more, rest -> batches := more @ rest
        | [], _ -> changed "%s: the request of %s ancillas at %s is not in the listing" where (pp (fold n)) (pp (fold b)))
    (List.rev !requests);
  Hashtbl.iter (fun k c -> if c > 0 then changed "%s: the listing has `%s`, the allocated program does not" where k) plain_requests;
  if !batches <> [] then changed "%s: the listing has a batched request the allocated program does not have" where;
  Hashtbl.iter (fun k () ->
    if Hashtbl.mem have k then changed "%s: `%s` is in the listing both plainly and under a presence loop" where k;
    Hashtbl.replace have k 1) wrapped;
  (* A second reading, only where the plain keys disagree: the operations and calls of this scope
     whose keys are counted differently on the two sides are keyed again under the symbolic nest
     identity (`ck_nest`) and counted again.  Equal keys still denote equal naturals, so what
     differs after it is a real difference; a scope whose keys agree is never read twice, and an
     operation under a presence loop keeps its plain key *)
  let count t k = Option.value ~default:0 (Hashtbl.find_opt t k) in
  let odd : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  Hashtbl.iter (fun k n -> if count have k <> n then Hashtbl.replace odd k ()) need;
  Hashtbl.iter (fun k h -> if count need k <> h then Hashtbl.replace odd k ()) have;
  if Hashtbl.length odd > 0 then begin
    k6_where := "k6 nest keys";
    let nest = with_nest_keys in
    let rekey t k k' = if k' <> k then (bump t k (-1); bump t k' 1) in
    List.iter (fun it -> match it with
      | Op (ReqA _) -> ()
      | Op o ->
          (match asc_key o with
           | Some k when Hashtbl.mem odd k -> Option.iter (rekey need k) (nest (fun () -> asc_key o))
           | _ -> ())
      | Call (n, args) ->
          let k = call_key n args in
          if Hashtbl.mem odd k then rekey need k (nest (fun () -> call_key n args))
      | _ -> ()) (items asc);
    List.iter (fun it -> match it with
      | S.Op { S.kind = S.RequestAncilla _; _ } -> ()
      | S.Op o ->
          (match listing_key o with
           | Some k when Hashtbl.mem odd k -> Option.iter (rekey have k) (nest (fun () -> listing_key o))
           | _ -> ())
      | S.Call (n, args, _) ->
          let args = if recursive n then List.filteri (fun i _ -> i < List.length args - 1) args else args in
          let k = call_key n args in
          if Hashtbl.mem odd k then rekey have k (nest (fun () -> call_key n args))
      | _ -> ()) (s_items listing);
    let drop_zero t = Hashtbl.filter_map_inplace (fun _ c -> if c = 0 then None else Some c) t in
    drop_zero need; drop_zero have;
    k6_where := "k6 after nest keys"
  end;
  (* every key counted differently, both sides: a key the listing spells another way shows up as
     one missing and one extra *)
  let diffs = ref [] in
  Hashtbl.iter (fun k n ->
    let h = Option.value ~default:0 (Hashtbl.find_opt have k) in
    if h <> n then diffs := Printf.sprintf "the allocated program has `%s` %d time(s), the listing %d" k n h :: !diffs) need;
  Hashtbl.iter (fun k h ->
    if not (Hashtbl.mem need k) then diffs := Printf.sprintf "the listing has `%s` (%d), the allocated program does not" k h :: !diffs) have;
  match List.sort compare !diffs with
  | [] -> ()
  | ds -> changed "%s: %s" where (String.concat "; " ds)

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

type extent = { starts : (idx * idx) list; ends : (idx * idx) list }   (* (address, presence) *)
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
(* `presence-cap` (off unless named; Sysc.compile_shared): without it every presence is expanded *)
let presence_cap = ref false
let small_presence ?(limit = 2000) (e : idx) : bool =
  not !presence_cap ||
  let n = ref 0 in
  let rec go e = incr n; !n <= limit && (match e with
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> go a && go b
    | Arr (_, a) | TableMax (_, a) -> go a
    | IfLt (a, b, c, d) -> go a && go b && go c && go d
    | _ -> true) in
  go e

(* the product of two presences, read as 1 (present) when either or the product is too large *)
let presence_mul (a : idx) (b : idx) : idx =
  if small_presence a && small_presence b then
    (let r = fold (Mul (a, b)) in if small_presence r then r else Lit 1)
  else Lit 1

(* the point of SYSC_C5_SEARCH: a listing's `witness` line, or a file of `name=value` lines (an
   execution-inputs file); values that do not fit a machine integer are left out *)
let c5_witness_cache : (string * int) list option Lazy.t = lazy (
  match Sys.getenv_opt "SYSC_C5_SEARCH" with
  | None -> None
  | Some path ->
      let lines = String.split_on_char (Char.chr 10) (Artifact_io.read_file path) in
      let items = match List.find_opt (fun l -> String.length l > 8 && String.sub l 0 8 = "witness ") lines with
        | Some l -> String.split_on_char ',' (String.sub l 8 (String.length l - 8))
        | None -> lines in
      Some (List.filter_map (fun it -> match String.split_on_char '=' (String.trim it) with
        | [ k; v ] -> Option.map (fun n -> (String.trim k, n)) (int_of_string_opt (String.trim v))
        | _ -> None) items))
let c5_witness () = Lazy.force c5_witness_cache

(* `point-checks` (off unless named): C5's obligations the symbolic proof
   leaves open are decided at the parameter point.  Sysc.compile_shared sets [point_env] to each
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
  let ranged = List.concat_map (fun (x, (lo, hi)) ->
      if hi = Some lo then []
      else (Var x, Lit lo) :: (match hi with Some h -> [ (Lit h, Var x) ] | None -> [])) env in
  ((fun x -> if one = [] then x else fold (subst_idx one x)), ranged)

(* the prover's context of facts `a >= b` *)
let ctx_of_facts (facts : (idx * idx) list) : Sysc_prove.ctx =
  let c0 = Sysc_prove.empty () in
  List.fold_left (fun c (a, b) ->
    Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 b))) c0 facts

let c5 ~(helper_width : int) ~(width_of : string -> idx option) ~(formals_of : string -> string list)
    ~(framed : string -> bool) ?(requires : Requires.t = []) (rep : c5_report) (u : unit_) : extent =
  let where = u.uname in
  (* the facts at hand: the unit's carried precondition (its unconditional comparisons), then
     the loop ranges around the statement, lo <= v <= hi - 1 for each binder *)
  let c0 = Sysc_prove.empty () in
  let pre = List.fold_left (fun c (cl : Requires.clause) ->
    match cl with
    | { Requires.qvars = []; premise = []; disj = [ a ] } ->
        let x = Sysc_prove.poly c0 a.Requires.lhs and y = Sysc_prove.poly c0 a.Requires.rhs in
        (match a.Requires.rel with
         | Requires.Lt -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.psub y x) (Sysc_prove.pconst 1))
         | Requires.Le -> Sysc_prove.extend c (Sysc_prove.psub y x)
         | Requires.Eq -> Sysc_prove.extend (Sysc_prove.extend c (Sysc_prove.psub y x)) (Sysc_prove.psub x y)
         | Requires.Ne -> c)
    | _ -> c) c0 requires in
  let ctx = ref pre in
  (* the same facts as expressions, `a >= b`, so that a change of variable can be applied to
     them (the presence attempt below) *)
  let pre_src = List.concat_map (fun (cl : Requires.clause) ->
    match cl with
    | { Requires.qvars = []; premise = []; disj = [ a ] } ->
        let x = a.Requires.lhs and y = a.Requires.rhs in
        (match a.Requires.rel with
         | Requires.Lt -> [ (y, Add (x, Lit 1)) ]
         | Requires.Le -> [ (y, x) ]
         | Requires.Eq -> [ (y, x); (x, y) ]
         | Requires.Ne -> [])
    | _ -> []) requires in
  let src = ref pre_src in
  let inside (type a) (v : string) (lo : idx) (hi : idx) (k : unit -> a) : a =
    let saved = !ctx and saved_src = !src in
    let c0 = Sysc_prove.empty () in
    let pv = Sysc_prove.poly c0 (Var v) in
    (* a bound too large to multiply out (a word digit's presence: 300 KB) gives no fact: the
       range is then weaker, never wrong *)
    let lo_ok = small_presence lo and hi_ok = small_presence hi in
    let c = if lo_ok then Sysc_prove.extend saved (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)) else saved in
    ctx := (if hi_ok then Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1)) else c);
    src := (if lo_ok then [ (Var v, lo) ] else []) @ (if hi_ok then [ (hi, Add (Var v, Lit 1)) ] else []) @ saved_src;
    Fun.protect ~finally:(fun () -> ctx := saved; src := saved_src) k in
  (* e <= s, or one of the two candidates is absent *)
  let attempt () =
    fun (e, pe) (s, ps) ->
      (* every truncated subtraction kept as a natural atom first: positivity is then often
         visible monomial by monomial, before exact differences hide it *)
      Sysc_lin.geq s e
      || Sysc_prove.geq ~ctx:!ctx s e
      || (not (fold pe = Lit 1 && fold ps = Lit 1) && small_presence pe && small_presence ps
          && Sysc_prove.equal ~ctx:!ctx (Mul (Mul (pe, ps), Sub (e, s))) (Lit 0)) in
  (* plainly, then with the costly facts (powers of two, products of facts) *)
  (* SYSC_C5_STATS=1: per unit, the comparisons and the time of each attempt *)
  let stats = Sys.getenv_opt "SYSC_C5_STATS" = Some "1" in
  let st_n = Array.make 5 0 and st_t = Array.make 5 0.0 and st_ok = Array.make 5 0 in
  (* the comparisons by where they are asked: loop trips, a block in order, a block pairwise,
     the frame's start, the frame's end *)
  let site = ref 0 and site_n = Array.make 5 0 and site_t = Array.make 5 0.0 in
  let slow = ref [] in
  let timed_try ?(what = fun () -> "") k f =
    if not stats then f () else begin
      let t0 = Unix.gettimeofday () in
      let r = f () in
      let dt = Unix.gettimeofday () -. t0 in
      if dt >= 0.5 then slow := (dt, k, r, what ()) :: !slow;
      st_n.(k) <- st_n.(k) + 1; st_t.(k) <- st_t.(k) +. (Unix.gettimeofday () -. t0);
      site_n.(!site) <- site_n.(!site) + 1; site_t.(!site) <- site_t.(!site) +. (Unix.gettimeofday () -. t0);
      if r then st_ok.(k) <- st_ok.(k) + 1;
      r
    end in
  let le (e : idx * idx) (s : idx * idx) : bool =
    (* a presence too large to multiply out is read as 1: "e <= s" outright is the stronger
       goal, so a proof of it proves the comparison where both are present *)
    let e = if small_presence (snd e) then e else (fst e, Lit 1)
    and s = if small_presence (snd s) then s else (fst s, Lit 1) in
    let what () = String.sub (pp (fold (fst e)) ^ "  <=  " ^ pp (fold (fst s))) 0
        (min 600 (String.length (pp (fold (fst e)) ^ "  <=  " ^ pp (fold (fst s))))) in
    timed_try ~what 0 (fun () -> attempt () e s)
    || timed_try 1 (fun () -> Sys.getenv_opt "SYSC_C5_STRONG" <> Some "off" && (Sysc_prove.strong := true;
        Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> attempt () e s)))
    || timed_try 2 (fun () -> (* only where both allocations are present: the arguments of their presences at least 1
          (a presence `1 - (1 - x)` is x >= 1), as facts *)
       (let (ex, pe) = e and (sx, ps) = s in
        small_presence pe && small_presence ps &&
        let rec args acc p = match fold p with
          | Mul (a, b) -> args (args acc a) b
          | Sub (Lit 1, Sub (Lit 1, x)) -> x :: acc
          | _ -> acc in
        match args (args [] pe) ps with
        | xs ->
            let saved = !ctx in
            let c0 = Sysc_prove.empty () in
            (* a variable y >= 1 is read as y + 1, in the goal and in every fact of the context
               alike (a change of variable over the naturals, so that `y - 1` is exact and
               2^(y - 1) a power the prover relates to 2^y without the strong facts); any other
               argument is added as a fact *)
            let shift = List.sort_uniq compare (List.filter_map (function Var y -> Some y | _ -> None) xs) in
            (* `1 - y >= 1` for a variable y is y = 0 *)
            let zero = List.sort_uniq compare (List.filter_map (fun x -> match fold x with
              | Sub (Lit 1, Var y) when not (List.mem y shift) -> Some y | _ -> None) xs) in
            let sh = List.map (fun y -> (y, Add (Var y, Lit 1))) shift @ List.map (fun y -> (y, Lit 0)) zero in
            let sub e = if sh = [] then e else fold (subst_idx sh e) in
            let ex = sub ex and sx = sub sx in
            let base = if sh = [] then saved else
              List.fold_left (fun c (a, b) ->
                Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 (sub a)) (Sysc_prove.poly c0 (sub b))))
                c0 !src in
            (* every power of two of the goal is at least 1 and at least its exponent plus 1
               (facts the strong section also has, needed here when it is off;
               Lean `ProverFacts.pow_pos'`, `pow_ge_succ`) *)
            let rec pows acc e = match e with
              | Pow (Lit 2, _) -> e :: acc
              | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> pows (pows acc a) b
              | _ -> acc in
            let base = List.fold_left (fun c pw ->
              let c = Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 pw) (Sysc_prove.pconst 1)) in
              match pw with
              | Pow (_, x) ->
                  Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 pw)
                                         (Sysc_prove.padd (Sysc_prove.poly c0 x) (Sysc_prove.pconst 1)))
              | _ -> c)
              base (List.sort_uniq compare (pows (pows [] ex) sx)) in
            ctx := List.fold_left (fun c x -> match fold x with
              | Var y when List.mem y shift -> c
              | Sub (Lit 1, Var y) when List.mem y zero -> c
              | _ -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 (sub x)) (Sysc_prove.pconst 1))) base xs;
            Fun.protect ~finally:(fun () -> ctx := saved) (fun () ->
              Sysc_lin.geq sx ex || Sysc_prove.geq ~ctx:!ctx sx ex
              || (Sys.getenv_opt "SYSC_C5_STRONG" <> Some "off" && (Sysc_prove.strong := true;
                  Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> Sysc_prove.geq ~ctx:!ctx sx ex)))
              (* with the order facts about the goal's quotients by non-literal divisors and its
                 prefix maxima (F64: a callee width n/2^s - 1 against a stride n/2 - 1 needs
                 n/2^s <= n/2 for s >= 1) *)
              || ((* the quotients named alike in the facts and the goal *)
                  let abs = Sysc_prove.quotient_abstract () in
                  (* the context rebuilt from the facts' expressions read through `abs`, like the
                     goal (the carried requires and the loop ranges, the presences >= 1) *)
                  let facts = List.map (fun (a, b) -> (abs (sub a), abs (sub b))) !src
                      @ List.filter_map (fun x -> match fold x with
                          | Var y when List.mem y shift -> None
                          | Sub (Lit 1, Var y) when List.mem y zero -> None
                          | _ -> Some (abs (sub x), Lit 1)) xs in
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
                    let read c l = List.fold_left (fun c (a, b) ->
                        let r = if grow then c else c0 in
                        Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly r a) (Sysc_prove.poly r b))) c l in
                    let base = match base with Some b -> b | None -> read c0 facts in
                    let qf = Sysc_prove.order_facts ~tables:(not third) ~ctx:base ~abs [ sx; ex ] in
                    (* SYSC_C5_ORDER_DEBUG=1: the goal and its order facts *)
                    if Sys.getenv_opt "SYSC_C5_ORDER_DEBUG" = Some "1" then begin
                      Printf.eprintf "[c5 order] %s: goal %s <= %s\n%!" where (pp (abs ex)) (pp (abs sx));
                      List.iter (fun (a, b) -> Printf.eprintf "[c5 order]   %s >= %s\n%!" (pp a) (pp b)) qf
                    end;
                    qf <> [] &&
                    (let c = read base qf in
                     let sx = abs sx and ex = abs ex in
                     (* plainly, then with the strong facts over the goal's atoms only: the strong
                        products' cap is then not spent on unrelated requires, and the attempt
                        stays cheap (the strong facts over the whole context are not tried) *)
                     Sysc_prove.geq ~ctx:c sx ex
                     || (let c = if third then c else Sysc_prove.restrict c [ sx; ex ] in
                         Sysc_prove.geq ~ctx:c sx ex
                         || (Sysc_prove.strong := true;
                             Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> Sysc_prove.geq ~ctx:c sx ex)))) in
                  let rec has_tmax (e : idx) = match e with
                    | TableMax _ -> true
                    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> has_tmax a || has_tmax b
                    | _ -> false in
                  attempt true || attempt false
                  || (not (has_tmax (fold ex) || has_tmax (fold sx)) && attempt ~base:!ctx false)))))
    || timed_try 3 (fun () -> (* the end with its presences at 1 and the start with its presences at 0: a stronger,
          often linear goal when the presences only make the prover split too deep *)
       (let (ex, pe) = e and (sx, ps) = s in
        let ex' = fold (bound_presences ~upper:true ex) and sx' = fold (bound_presences ~upper:false sx) in
        (ex' <> fold ex || sx' <> fold sx)
        && (Sysc_lin.geq sx' ex' || Sysc_prove.geq ~ctx:!ctx sx' ex'
            || (not (fold pe = Lit 1 && fold ps = Lit 1) && small_presence pe && small_presence ps
                && Sysc_prove.equal ~ctx:!ctx (Mul (Mul (pe, ps), Sub (ex', sx'))) (Lit 0))))) in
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
        let r = Fun.protect ~finally:(fun () -> ctx := saved; src := saved_src) (fun () -> f sub) in
        if r then incr c5_point_proved;
        r in
  let sub_extent sub (x : extent) : extent =
    { starts = List.map (fun (a, p) -> (sub a, sub p)) x.starts; ends = List.map (fun (a, p) -> (sub a, sub p)) x.ends } in
  (* SYSC_C5_EXPLAIN=1 (development): an open e <= s with the normal form of s - e in the context,
     its constant and negative monomials and each of their atoms with what it stands for and its
     interval (Sysc_box.eval): what a proof must cancel *)
  let explain (e : idx) (s : idx) : string =
    if Sys.getenv_opt "SYSC_C5_EXPLAIN" <> Some "1" then "" else begin
      let d = Sysc_prove.psub (Sysc_prove.poly !ctx s) (Sysc_prove.poly !ctx e) in
      let mons = Sysc_prove.Mono.bindings d in
      (* every monomial when there are few, else the negative ones *)
      let neg = if List.length mons <= 8 then mons else List.filter (fun (_, c) -> c < 0) mons in
      let atoms = List.sort_uniq compare (List.concat_map fst neg) in
      let cut n s = if String.length s <= n then s else String.sub s 0 n ^ "..." in
      let show_atom k = match Hashtbl.find_opt Sysc_prove.atom_expr k with
        | Some x ->
            let lo, hi = (try Sysc_box.eval [] x with _ -> (0, None)) in
            Printf.sprintf "%s = %s in [%d, %s]" (cut 160 k) (cut 400 (pp x)) lo
              (match hi with Some h -> string_of_int h | None -> "inf")
        | None -> cut 160 k in
      Printf.sprintf "\n  EXPLAIN s - e: %d monomials, constant %d, %d negative: %s\n  atoms:\n    %s"
        (List.length mons) (Option.value ~default:0 (Sysc_prove.Mono.find_opt [] d)) (List.length neg)
        (String.concat " + " (List.map (fun (m, c) -> Printf.sprintf "%d*%s" c (cut 120 (String.concat "*" m)))
           (List.filteri (fun i _ -> i < 16) neg)))
        (String.concat "\n    " (List.map show_atom (List.filteri (fun i _ -> i < 24) atoms)))
    end in
  let before (a : extent) (b : extent) : bool =
    List.for_all (fun e -> List.for_all (fun s -> le e s) b.starts) a.ends in
  (* SYSC_C5_SEARCH=listing.sysprog: for a separation not proved, a search for a valuation that
     breaks it, at the listing's witness: every loop index drawn inside its range (outer loops
     first), the unit's other variables drawn small, and only valuations meeting the carried
     requires and the loop ranges kept; tables read with their listed entries.  A hit is a
     valuation where the two extents (hulls) overlap: a real overlap, or a hull too coarse;
     no hit shows nothing. *)
  let search (holds_at : (string -> int) -> bool option) : string =
    match c5_witness () with
    | None -> ""
    | Some w ->
        let loops = List.rev (List.filter_map (function (Var v, lo) -> Some (v, lo) | _ -> None) !src) in
        let his = List.filter_map (function (hi, Add (Var v, Lit 1)) -> Some (v, hi) | _ -> None) !src in
        let rng = Random.State.make [| Hashtbl.hash where; List.length !src |] in
        let admitted = ref 0 and hit = ref None in
        (* at most 400 valuations and about two seconds per separation *)
        let t0 = Unix.gettimeofday () in
        for trial = 1 to 400 do
          if !hit = None && Unix.gettimeofday () -. t0 < 2.0 then begin
            let memo = Hashtbl.create 16 and visiting = Hashtbl.create 8 in
            let rec env x =
              match Hashtbl.find_opt memo x with
              | Some v -> v
              | None when Hashtbl.mem visiting x ->
                  if Sys.getenv_opt "SYSC_C5_SEARCH_DEBUG" = Some "1" && trial <= 3 then
                    Printf.eprintf "[c5 search] %s: %s's bound reads itself\n%!" where x;
                  raise Exit     (* a bound that reads itself *)
              | None ->
                  Hashtbl.replace visiting x ();
                  let v = match List.assoc_opt x w with
                    | Some v -> v
                    | None ->
                        (match String.index_opt x '[' with
                         | Some i when Hashtbl.mem S.listing_tables (String.sub x 0 i) ->
                             let t = Hashtbl.find S.listing_tables (String.sub x 0 i) in
                             let k = int_of_string (String.sub x (i + 1) (String.length x - i - 2)) in
                             if k < Array.length t then t.(k) else 0
                         | _ ->
                             (match List.assoc_opt x loops, List.assoc_opt x his with
                              | Some lo, Some hi ->
                                  let l = Sysc_prove.eval_bounded env lo and h = Sysc_prove.eval_bounded env hi in
                                  if h <= l then begin
                                    if Sys.getenv_opt "SYSC_C5_SEARCH_DEBUG" = Some "1" && trial <= 3 then
                                      Printf.eprintf "[c5 search] %s: loop %s empty: %s = %d, %s = %d\n%!" where x (pp lo) l (pp hi) h;
                                    raise Exit end
                                  else (match trial mod 4 with
                                        | 0 -> l | 1 -> max l (h - 2) | _ -> l + Random.State.int rng (h - l))
                              | _ ->
                                  (* at least every lower bound a fact gives it, plus a little *)
                                  let lbs = List.filter_map (fun (a, b) -> match a with
                                    | Var y when y = x -> (try Some (Sysc_prove.eval_bounded env b) with _ -> None)
                                    | _ -> None) !src in
                                  List.fold_left max 0 lbs
                                  (* each variable small or large independently: a loop bound
                                     n / 2^s needs n large and s small at once *)
                                  + (match Random.State.int rng 3 with
                                     | 0 -> Random.State.int rng 4
                                     | 1 -> Random.State.int rng 64
                                     | _ -> Random.State.int rng 4096))) in
                  Hashtbl.replace memo x v; v in
            let debug = Sys.getenv_opt "SYSC_C5_SEARCH_DEBUG" = Some "1" && trial <= 3 in
            match (try
                     match List.find_opt (fun (a, b) -> Sysc_prove.eval_bounded env a < Sysc_prove.eval_bounded env b) !src with
                     | None -> Some (holds_at env)
                     | Some (a, b) ->
                         if debug then Printf.eprintf "[c5 search] %s: %s >= %s fails\n%!" where (pp a) (pp b);
                         None
                   with e -> (if debug then Printf.eprintf "[c5 search] %s: %s\n%!" where (Printexc.to_string e)); None) with
            | Some (Some false) ->
                incr admitted;
                hit := Some (String.concat ", " (Hashtbl.fold (fun k v acc ->
                  if List.mem_assoc k w || String.contains k '[' then acc else Printf.sprintf "%s=%d" k v :: acc) memo []))
            | Some (Some true) -> incr admitted
            | _ -> ()
          end
        done;
        (match !hit with
         | Some at -> Printf.sprintf " [SEARCH: violated at the witness with %s]" at
         | None -> Printf.sprintf " [search: not violated in %d admitted valuations at the witness]" !admitted) in
  (* the concrete check of `before`: every present end at most every present start *)
  let before_at (env : string -> int) (a : extent) (b : extent) : bool option =
    let ev = Sysc_prove.eval_bounded env in
    let present l = List.filter_map (fun (x, p) -> if ev p >= 1 then Some (ev x) else None) l in
    let ends = present a.ends and starts = present b.starts in
    if ends = [] || starts = [] then None
    else Some (List.for_all (fun e -> List.for_all (fun s -> e <= s) starts) ends) in
  let sure (x : extent) = List.for_all (fun (_, p) -> fold p = Lit 1) (x.starts @ x.ends) in
  (* the first of each (end, presence) by canonical keys, in order (keys computed once each) *)
  let dedup l =
    let seen = Hashtbl.create 16 in
    List.filter (fun (x, p) ->
      let k = (ck x, ck p) in
      if Hashtbl.mem seen k then false else (Hashtbl.replace seen k (); true)) l in
  let join (a : extent) (b : extent) = { starts = dedup (a.starts @ b.starts); ends = dedup (a.ends @ b.ends) } in
  (* Of the ends that differ by a literal at every valuation and have the same presence, only the
     largest bounds the others (both are present together, the others never later); of such
     starts only the smallest.  A trip comparison of every end with every next start then
     compares the bounding ones only (a loop body of a lookup has hundreds of each). *)
  let prune (x : extent) : extent =
    let pick better l =
      let best = Hashtbl.create 16 and order = ref [] in
      List.iter (fun (e, p) ->
        let terms, c = Sysc_lin.exact (fold e) in
        let k = (ck p, List.sort compare terms) in
        match Hashtbl.find_opt best k with
        | None -> Hashtbl.replace best k (c, (e, p)); order := k :: !order
        | Some (c0, _) -> if better c c0 then Hashtbl.replace best k (c, (e, p))) l;
      List.rev_map (fun k -> snd (Hashtbl.find best k)) !order in
    { starts = pick (fun c c0 -> c < c0) x.starts; ends = pick (fun c c0 -> c > c0) x.ends } in
  let join_all (xs : extent list) =
    { starts = dedup (List.concat_map (fun x -> x.starts) xs); ends = dedup (List.concat_map (fun x -> x.ends) xs) } in
  let band (b : idx) (n : idx) = { starts = [ (fold b, Lit 1) ]; ends = [ (fold (Add (b, n)), Lit 1) ] } in
  let show l = String.concat " | " (List.map (fun (e, _) -> pp (fold e)) l) in
  let rec go (p : prog) : extent = match p with
    | Skip | Def _ | IDef _ -> nothing
    | Op (ReqA (b, n, _)) -> band b n
    | Op (Magic (_, _, (QA first :: _ as work))) -> band first (Lit (List.length work))
    | Op _ -> nothing
    | Call (n, args) ->
        if n = Sysc_expand.round_data || n = Sysc_expand.round_port then
          (match args with
           | [ _; abase; _ ] -> band abase (Lit helper_width)
           | _ -> rep.c5_open <- (where ^ ": a round-helper call without three arguments") :: rep.c5_open; nothing)
        else if framed n then begin
          let k = List.length args in
          match width_of n with
          | Some w when k >= 3 ->
              let frame = List.nth args (k - 3) in
              let fs = formals_of n in
              let w = if List.length fs = k then fold (subst_idx (List.combine fs args) w) else w in
              band frame w
          | _ -> rep.c5_open <- Printf.sprintf "%s: the call of `%s` has no declared ancilla width" where n :: rep.c5_open; nothing
        end else nothing
    | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (sel, alts) ->
        (* an arm allocates only where the dispatch selects it: its extent weighted by that
           condition (a recursion's step and base case are told apart) *)
        let arm_presence j = match fold sel, j with
          | Sub (Lit 1, Sub (Lit 1, x)), 1 -> Sub (Lit 1, Sub (Lit 1, x))
          | Sub (Lit 1, Sub (Lit 1, x)), 0 -> Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x)))
          | _ -> Qec_ast.idx_equal sel (Lit j) in
        (* one join of all arms (the same first occurrences, in order, as joining them one by one) *)
        join_all (List.map (fun (j, b) ->
          let x = go b in
          let w = arm_presence j in
          let weigh l = List.map (fun (e, p) -> (e, presence_mul w p)) l in
          { starts = weigh x.starts; ends = weigh x.ends }) alts)
    | For (v, lo, hi, b) ->
        let x = prune (inside v lo hi (fun () -> go b)) in
        if x.starts = [] then nothing
        else begin
          let at k e = fold (subst_idx [ (v, k) ] e) in
          let pat k p = if small_presence p then at k p else Lit 1 in
          let count = fold (Sub (hi, lo)) in
          if at_most_one lo hi then
            { starts = List.map (fun (s, p) -> (at lo s, presence_mul count (pat lo p))) x.starts
            ; ends = List.map (fun (e, p) -> (at lo e, presence_mul count (pat lo p))) x.ends }
          else begin
            let next = Add (Var v, Lit 1) in
            site := 0;
            let ok = inside v lo hi (fun () ->
              List.for_all (fun (e, pe) -> List.for_all (fun (s, ps) ->
                le (e, pe) (at next s, at next ps)) x.starts) x.ends)
              (* counted from zero: v = v' + lo with 0 <= v' < hi - lo (a change of variable
                 over the naturals), so that `v - lo` and its kin are exact *)
              || (fold lo <> Lit 0 && not (Gexpr.mentions v lo) &&
                  (let sh e = fold (subst_idx [ (v, Add (Var v, lo)) ] e) in
                   inside v (Lit 0) (fold (Sub (hi, lo))) (fun () ->
                     List.for_all (fun (e, pe) -> List.for_all (fun (s, ps) ->
                       le (sh e, sh pe) (sh (at next s), sh (at next ps))) x.starts) x.ends)))
              (* `point-checks`: the same at the parameter point *)
              || with_point (fun sub ->
                   inside v (sub lo) (sub hi) (fun () ->
                     List.for_all (fun (e, pe) -> List.for_all (fun (s, ps) ->
                       le (sub e, sub pe) (sub (at next s), sub (at next ps))) x.starts) x.ends)) in
            if ok then rep.separations <- rep.separations + 1
            else begin
              if Sys.getenv_opt "SYSC_C5_TRACE" = Some "1" then begin
                Sysc_prove.tracing := true;
                ignore (inside v lo hi (fun () ->
                  List.for_all (fun (e, pe) -> List.for_all (fun (s, ps) ->
                    le (e, pe) (at next s, at next ps)) x.starts) x.ends));
                Sysc_prove.tracing := false
              end;
              let found = inside v lo hi (fun () ->
                search (fun env ->
                  if Sysc_prove.eval_bounded env (Var v) + 1 >= Sysc_prove.eval_bounded env hi then None
                  else before_at env { starts = [] ; ends = x.ends }
                      { starts = List.map (fun (s, p) -> (at next s, at next p)) x.starts; ends = [] })) in
              (* SYSC_C5_EXPLAIN=1: the first pair not proved, at the point under `point-checks` *)
              let explained = if Sys.getenv_opt "SYSC_C5_EXPLAIN" <> Some "1" then "" else begin
                let out = ref "" in
                let first sub = List.iter (fun (e, pe) -> List.iter (fun (s, ps) ->
                    if !out = "" && not (le (sub e, sub pe) (sub (at next s), sub (at next ps))) then
                      out := explain (sub e) (sub (at next s))) x.starts) x.ends in
                if at_point = None then inside v lo hi (fun () -> first Fun.id)
                else ignore (with_point (fun sub -> inside v (sub lo) (sub hi) (fun () -> first sub); false));
                !out
              end in
              rep.c5_open <- Printf.sprintf "%s: the trips of the loop over `%s` are not proved separated (ends %s; next starts %s)%s%s"
                  where v (show x.ends) (show (List.map (fun (s, p) -> (at next s, p)) x.starts)) found explained :: rep.c5_open
            end;
            (* present where the loop has a trip *)
            let some = fold (Sub (Lit 1, Sub (Lit 1, count))) in
            let last = fold (Sub (hi, Lit 1)) in
            { starts = List.map (fun (s, p) -> (at lo s, presence_mul some (pat lo p))) x.starts
            ; ends = List.map (fun (e, p) -> (at last e, presence_mul some (pat last p))) x.ends }
          end
        end
    | Seq _ ->
        let xs = List.filter (fun x -> x.starts <> []) (List.map go (items p)) in
        (match xs with
         | [] -> nothing
         | [ x ] -> x
         | first :: _ ->
             let rec chain = function
               | a :: (b :: _ as rest) -> before a b && chain rest
               | _ -> true in
             if (site := 1; List.for_all sure xs && chain xs) then begin
               rep.separations <- rep.separations + List.length xs - 1;
               { starts = first.starts; ends = (List.nth xs (List.length xs - 1)).ends }
             end else begin
               let arr = Array.of_list xs in
               let n = Array.length arr in
               if stats then
                 Printf.eprintf "[c5 block] %s: %d items, %d sure, presences: %s\n%!" where n
                   (List.length (List.filter sure xs))
                   (String.concat " ; " (List.map (fun x -> String.concat "," (List.sort_uniq compare
                      (List.map (fun (_, p) -> pp (fold p)) (x.starts @ x.ends)))) xs));
               if n > 600 then
                 rep.c5_open <- Printf.sprintf "%s: a block of %d allocations is not in increasing order" where n :: rep.c5_open
               else
               begin
                 (* through a hub: an item surely present whose every start is at most its every
                    end.  Item i before hub k and hub k before item j put i before j wherever both
                    are present (E_i <= S_k <= E_k <= S_j); one comparison per neighbour instead of
                    one per pair.  A pair not ordered so is compared directly, both ways. *)
                 let hub = Array.map (fun x -> sure x && List.for_all (fun (s, _) ->
                     List.for_all (fun (e, _) -> le (s, Lit 1) (e, Lit 1)) x.ends) x.starts) arr in
                 let memo = Hashtbl.create 64 in
                 let rec ordered i j =
                   match Hashtbl.find_opt memo (i, j) with
                   | Some r -> r
                   | None ->
                       let rec first_hub k = if k >= j then None else if hub.(k) then Some k else first_hub (k + 1) in
                       let r = match first_hub (i + 1) with
                         | Some k -> (ordered i k && ordered k j) || before arr.(i) arr.(j)
                         | None -> before arr.(i) arr.(j) in
                       Hashtbl.replace memo (i, j) r; r in
                 for i = 0 to n - 1 do for j = i + 1 to n - 1 do
                   if (site := 2; ordered i j || before arr.(j) arr.(i)
                       || with_point (fun sub ->
                            let a = sub_extent sub arr.(i) and b = sub_extent sub arr.(j) in
                            before a b || before b a))
                   then rep.separations <- rep.separations + 1
                   else begin
                     if Sys.getenv_opt "SYSC_C5_TRACE" = Some "1" then begin
                       Sysc_prove.tracing := true;
                       ignore (before arr.(i) arr.(j));
                       Sysc_prove.tracing := false
                     end;
                     let a = arr.(i) and b = arr.(j) in
                     let found = search (fun env ->
                       match before_at env a b, before_at env b a with
                       | Some true, _ | _, Some true -> Some true
                       | None, _ | _, None -> None
                       | _ -> Some false) in
                     rep.c5_open <- Printf.sprintf "%s: two allocations are not proved separated: [%s, %s) and [%s, %s)%s" where
                         (show a.starts) (show a.ends) (show b.starts) (show b.ends) found :: rep.c5_open
                   end
                 done done
               end;
               join_all xs
             end) in
  (* `SYSC_C5=off` (a long paper compile): not run, and said so once *)
  (* SYSC_C5_UNITS=a,b (development): only these units are checked *)
  if (match Sys.getenv_opt "SYSC_C5_UNITS" with
      | Some l -> not (List.mem u.uname (String.split_on_char ',' l)) | None -> false) then nothing else
  if Sys.getenv_opt "SYSC_C5" = Some "off" then begin
    if not (List.mem c5_skipped rep.c5_open) then rep.c5_open <- c5_skipped :: rep.c5_open;
    nothing
  end else
  let x = go u.ubody in
  if stats then
    Printf.eprintf "[c5 stats] %s: plain %d (%d ok, %.1f s); strong %d (%d, %.1f s); presences %d (%d, %.1f s); bounded %d (%d, %.1f s)\n%!" where
      st_n.(0) st_ok.(0) st_t.(0) st_n.(1) st_ok.(1) st_t.(1) st_n.(2) st_ok.(2) st_t.(2) st_n.(3) st_ok.(3) st_t.(3);
  (* inside the frame the unit declares *)
  (match width_of u.uname with
   | Some w when framed u.uname || u.uprogram ->
       let origin = if u.uprogram then Lit 0 else Var Sysc_alloc.frame_anc in
       site := 3;
       List.iter (fun s -> if le (origin, Lit 1) s then rep.separations <- rep.separations + 1 else
         rep.c5_open <- Printf.sprintf "%s: an allocation at %s is not proved at or above the frame of the unit" where
             (pp (fold (fst s))) :: rep.c5_open) x.starts;
       site := 4;
       (* the width's factors (a power of two times a sum of parameters) need a product of a
          fact and an atom: the strong facts, whatever SYSC_C5_STRONG says (few comparisons) *)
       let le_width e s = le e s || (Sysc_prove.strong := true;
         Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) (fun () -> attempt () e s)) in
       List.iter (fun e -> if le_width e (fold (Add (origin, w)), Lit 1)
                              || with_point (fun sub -> le_width (sub (fst e), sub (snd e)) (sub (fold (Add (origin, w))), Lit 1))
                           then rep.separations <- rep.separations + 1 else begin
         let found = search (fun env ->
           let ev = Sysc_prove.eval_bounded env in
           if ev (snd e) >= 1 then Some (ev (fst e) <= ev (fold (Add (origin, w)))) else None) in
         rep.c5_open <- Printf.sprintf "%s: an allocation ending at %s is not proved inside the declared width %s%s%s" where
             (pp (fold (fst e))) (pp (fold w)) found (explain (fst e) (fold (Add (origin, w)))) :: rep.c5_open end) x.ends
   | _ -> ());
  if stats then begin
    let l = List.sort (fun (a, _, _, _) (b, _, _, _) -> compare b a) !slow in
    Printf.eprintf "[c5 slow] %s: %d comparisons over 0.5 s, %.1f s in all\n%!" where (List.length l)
      (List.fold_left (fun a (t, _, _, _) -> a +. t) 0.0 l);
    List.iteri (fun i (t, k, r, w) -> if i < 8 then
      Printf.eprintf "[c5 slow]   %.1f s attempt %d %s: %s\n%!" t k (if r then "proved" else "failed") w) l
  end;
  if stats then
    Printf.eprintf "[c5 sites] %s: loop trips %d (%.1f s); block in order %d (%.1f s); block pairwise %d (%.1f s); frame start %d (%.1f s); frame end %d (%.1f s); unit extent %d starts, %d ends\n%!" where
      site_n.(0) site_t.(0) site_n.(1) site_t.(1) site_n.(2) site_t.(2) site_n.(3) site_t.(3) site_n.(4) site_t.(4)
      (List.length x.starts) (List.length x.ends);
  x

(* C6, spans (item 3 of the plan): a unit's declared span bounds its execution

   Every operation of a unit ends by the unit's declared span: an operation at its time plus
   its duration; a loop's operations in its last trip, the trip-0 end plus (trips - 1) periods;
   a call at its time plus the callee's declared span at the arguments.  Inside an arm `n:` of
   a dispatch `case e:` the fact e = n holds (exactly that arm runs).  Proved for every
   valuation (`Sysc_prove`, the strong attempt second); a loop with a declared step (a trip
   clock) is not compared.

   A self-recursive unit declares its span as a formal its callers pass (`spans rv_span ns`,
   design 4.6).  It is checked by induction on a formal its self calls decrease: a closed form
   S of the formals is read off a self call (its span argument, the decreasing formals shifted
   back), and then
   - every call of the unit, its self calls included, passes S at its arguments;
   - every self call passes a value of the decreasing formal below the unit's own;
   - every end of the body, a self call ending at its time plus S at its arguments, is at most
     S at the formals.
   So at every rank the execution lasts at most S, which is what each caller passes.  S is a
   candidate only: the three checks decide. *)

type span_report = { mutable span_proved : int; mutable span_not_compared : int; mutable span_open : string list }

(* A bound written as a choice: summands weighted by the presence [X >= 1] (sum A) or by its
   complement [1 - X >= 1] (sum B), with X = B - A, is A when B > A and B otherwise: min(A, B).
   (How the .qec writes `min`; Sysc_lin.choice reads two summands, this any number.) *)
(* A sum of terms weighted by the two presences of one x0, [x0 >= 1] and [x0 = 0]: x0 and the
   two weights, a where x0 >= 1 and b where x0 = 0.  [deep]: a term is any product with one
   presence factor (`5*(k*p)`), not only `c*p`. *)
let presence_split ?(deep = false) (e : idx) : (idx * idx * idx) option =
  let rec summands e = match e with Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let classify t =
    let pres = function
      | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) -> Some (x, false)
      | Sub (Lit 1, Sub (Lit 1, x)) -> Some (x, true)
      | _ -> None in
    let rec factors e = match e with Mul (a, b) -> factors a @ factors b | e -> [ e ] in
    if deep then
      (match List.partition (fun f -> pres f <> None) (factors t) with
       | [ p ], rest ->
           Option.map (fun (x, s) -> (x, s, fold (List.fold_left (fun a f -> Mul (a, f)) (Lit 1) rest))) (pres p)
       | _ -> None)
    else
    match t with
    | Mul (c, p) when pres p <> None -> Option.map (fun (x, s) -> (x, s, c)) (pres p)
    | Mul (p, c) when pres p <> None -> Option.map (fun (x, s) -> (x, s, c)) (pres p)
    | p -> Option.map (fun (x, s) -> (x, s, Lit 1)) (pres p) in
  let ts = List.map classify (summands (fold e)) in
  if List.exists Option.is_none ts then None else
  match List.map Option.get ts with
  | [] -> None
  | ((x0, _, _) :: _) as ts ->
      if not (List.for_all (fun (x, _, _) -> ck x = ck x0) ts) then None else
      let sum s = List.fold_left (fun acc (_, s', c) -> if s' = s then fold (Add (acc, c)) else acc) (Lit 0) ts in
      Some (x0, sum true, sum false)

(* A minimum written with presences: a where b - a >= 1, else b. *)
let min_arms ?deep (e : idx) : (idx * idx) option = match presence_split ?deep e with
  | Some (x0, a, b) when Sysc_prove.equal x0 (Sub (b, a)) -> Some (a, b)
  | _ -> None

(* A maximum written with presences: a where a - b >= 1, else b. *)
let max_arms ?deep (e : idx) : (idx * idx) option = match presence_split ?deep e with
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
let rec zero_quotients (a : idx) : idx = match a with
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
  || (let atoms = ref [] in
      let rec go (e : idx) = match e with
        | Mod (_, Lit 2) -> if not (List.mem e !atoms) then atoms := e :: !atoms
        | Add (x, y) | Sub (x, y) | Mul (x, y) | Div (x, y) | Mod (x, y) | Pow (x, y) -> go x; go y
        | _ -> () in
      go a; go b;
      let ms = List.rev !atoms in
      let k = List.length ms in
      k >= 1 && k <= 3 &&
      List.for_all (fun mask ->
        let assign = List.mapi (fun i m -> (m, (mask lsr i) land 1)) ms in
        let put e = fold (Sysc_listing.put_indicators assign e) in
        geq (put a) (put b)) (List.init (1 lsl k) Fun.id))

let template_fit (v : string) (e : idx) (per : idx) (le_ : idx -> idx -> bool) : bool =
  let x = "rv_tmpl" in
  let rec subterms acc a =
    let acc = if Gexpr.mentions v a then a :: acc else acc in
    match a with
    | Add (a1, a2) | Sub (a1, a2) | Mul (a1, a2) | Div (a1, a2) | Mod (a1, a2) | Pow (a1, a2) ->
        subterms (subterms acc a1) a2
    | TableMax (_, a1) -> subterms acc a1
    | Sum (_, n1, b1) -> subterms (subterms acc n1) b1
    | _ -> acc in
  let rec size a = match a with
    | Add (a1, a2) | Sub (a1, a2) | Mul (a1, a2) | Div (a1, a2) | Mod (a1, a2) | Pow (a1, a2) -> 1 + size a1 + size a2
    | TableMax (_, a1) -> 1 + size a1
    | Sum (_, n1, b1) -> 1 + size n1 + size b1
    | _ -> 1 in
  let cands = List.sort_uniq (fun a b -> compare (size b, ck a) (size a, ck b))
      (List.filter (fun a -> not (a == e) && (match a with Var _ -> false | _ -> true)) (subterms [] e)) in
  List.exists (fun j ->
    let rec put a = if Gexpr.equal_shared a j then Var x else match a with
      | Add (a1, a2) -> Add (put a1, put a2) | Sub (a1, a2) -> Sub (put a1, put a2)
      | Mul (a1, a2) -> Mul (put a1, put a2) | Div (a1, a2) -> Div (put a1, put a2)
      | Mod (a1, a2) -> Mod (put a1, put a2) | Pow (a1, a2) -> Pow (put a1, put a2)
      | TableMax (n, a1) -> TableMax (n, put a1)
      | Sum (w, n1, b1) -> Sum (w, put n1, put b1)
      | _ -> a in
    let t = put e in
    let tr = Sys.getenv_opt "SYSC_TEMPLATE_TRACE" = Some "1" in
    if tr then Printf.eprintf "[tmpl] J=%s: T reads v %b, nondecreasing %b\n%!" (pp j) (Gexpr.mentions v t) (nondecreasing x t);
    not (Gexpr.mentions v t) && nondecreasing x t &&
    (* K: what the step has where T has its argument, the same at every place *)
    (let k = ref None and ok = ref true in
     let rec walk a b =
       if !ok then match a, b with
         | Var y, _ when y = x ->
             (match !k with
              | None -> k := Some b
              | Some k0 -> if not (Gexpr.equal_shared k0 b) then ok := false)
         | Add (a1, a2), Add (b1, b2) | Sub (a1, a2), Sub (b1, b2) | Mul (a1, a2), Mul (b1, b2)
         | Div (a1, a2), Div (b1, b2) | Mod (a1, a2), Mod (b1, b2) | Pow (a1, a2), Pow (b1, b2) ->
             walk a1 b1; walk a2 b2
         | TableMax (n, a1), TableMax (m, b1) when n = m -> walk a1 b1
         | Sum (w, n1, b1), Sum (w', n2, b2) when w = w' -> walk n1 n2; walk b1 b2
         | _ -> if not (Gexpr.equal_shared a b) then ok := false in
     walk t per;
     if tr then Printf.eprintf "[tmpl]   step matches %b, K=%s\n%!" !ok (match !k with Some k -> pp k | None -> "-");
     !ok && (match !k with
             | Some k -> not (Gexpr.mentions v k) && (let r = le_ j (zero_quotients k) in if tr then Printf.eprintf "[tmpl]   J <= K %b\n%!" r; r)
             | None -> false))) (List.filteri (fun i _ -> i < 24) cands)

let span_formal = "rv_span"

(* SYSC_SPAN_TRACE=<unit> (or `*`): each obligation of that unit and why a scope is not compared *)
let span_tracing (name : string) =
  match Sys.getenv_opt "SYSC_SPAN_TRACE" with Some u -> u = name || u = "*" | None -> false

(* `point-ends`: C6 compares an end and a span that are closed at --point by their values (sums and the listing's
   tables read).  `closed-spans` does this too, but it also packs every call whose span is closed, which on a Σ-heavy
   program costs gigabytes; this option changes no schedule.  It proves the span at the point alone, as `with_point`
   does for the rest of C6. *)
let point_ends = ref false
let closed_at_point (e : idx) (span : idx) : bool =
  let saved = !Sysc_ir.closed_spans in
  Sysc_ir.closed_spans := true;
  let r = Fun.protect ~finally:(fun () -> Sysc_ir.closed_spans := saved) (fun () ->
      match closed_value e, closed_value span with
      | Some x, Some y -> x <= y
      | _ -> false) in
  r

let c6_span ~(dur : S.op -> idx) ~(span_of : string -> idx list -> idx option)
    ?(at_call : string -> idx list -> Sysc_prove.ctx -> unit = fun _ _ _ -> ())
    ?(check_ends = true) (rep : span_report) (name : string) (span : idx) (body : S.prog) : unit =
  let c0 = Sysc_prove.empty () in
  let ctx = ref c0 in
  (* inside an arm where a variable x >= 1, x is read as x + 1 over the naturals (the same
     valuations), so that `x - 1` is exact and `2^(x - 1)` a power the prover relates to 2^x;
     where x <= 0, x is 0 *)
  let shifted : (string * idx) list ref = ref [] in
  (* the dispatch arms around a statement, innermost first: they fix its context and its shifts *)
  let arms_in : (idx * int) list ref = ref [] in
  (* the arms' facts as expressions `a >= b`, for `point-checks` *)
  let src : (idx * idx) list ref = ref [] in
  let holds (k : unit -> bool) =
    k () || (Sysc_prove.strong := true; Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) k) in
  (* `point-checks`: [f sub c] with the unit's names of one value at the point replaced by [sub] and
     the arms' facts and [extra] rewritten by it in the context [c] (Sysc.compile_shared sets the
     environments, as for C5) *)
  let at_point = !point_env name in
  let with_point (extra : (idx * idx) list) (f : (idx -> idx) -> Sysc_prove.ctx -> bool) : bool =
    match at_point with
    | None -> false
    | Some env ->
        let sub, ranged = point_subst env in
        (* a value that leaves the native integers at the point (a long loop's count times its period) is not
           proved there, not a failed compile *)
        let r = try f sub (ctx_of_facts (List.map (fun (a, b) -> (sub a, sub b)) (extra @ !src) @ ranged))
          with Gexpr.Refused _ -> false in
        if r then incr c6_point_proved;
        r in
  (* the end by its value at every call, where the arms around it are taken *)
  let within_at_every_call (e : idx) (span : idx) : bool =
    let arms = !arms_in and at = Table_numbers.value in
    let r = Point_instances.every name ~reads:(e :: span :: List.map fst arms) (fun values ->
      List.exists (fun (sel, n) -> at values sel <> n) arms || at values e <= at values span) in
    if r then incr c6_point_proved;
    r in
  let with_arm (sel : idx) (n : int) (k : unit -> 'a) : 'a =
    let saved = !ctx and saved_arms = !arms_in and saved_src = !src in
    src := [ (sel, Lit n); (Lit n, sel) ]
           @ (match fold sel, n with
              | Sub (Lit 1, Sub (Lit 1, x)), 1 -> [ (x, Lit 1) ]
              | Sub (Lit 1, Sub (Lit 1, x)), 0 -> [ (Lit 0, x) ]
              | _ -> [])
           @ saved_src;
    let p = Sysc_prove.psub (Sysc_prove.poly c0 sel) (Sysc_prove.pconst n) in
    let c = Sysc_prove.extend (Sysc_prove.extend saved p) (Sysc_prove.pneg p) in
    (* a presence `1 - (1 - x)` (how the `.qec` writes x >= 1): arm 1 gives x >= 1, arm 0 x <= 0 *)
    let c = match fold sel, n with
      | Sub (Lit 1, Sub (Lit 1, x)), 1 ->
          Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.pconst 1))
      | Sub (Lit 1, Sub (Lit 1, x)), 0 -> Sysc_prove.extend c (Sysc_prove.pneg (Sysc_prove.poly c0 x))
      | _ -> c in
    let saved_shift = !shifted in
    (match fold sel, n with
     | Sub (Lit 1, Sub (Lit 1, Var x)), 1 when not (List.mem_assoc x !shifted) ->
         shifted := (x, Add (Var x, Lit 1)) :: !shifted
     | Sub (Lit 1, Sub (Lit 1, Var x)), 0 when not (List.mem_assoc x !shifted) ->
         shifted := (x, Lit 0) :: !shifted
     | _ -> ());
    ctx := c;
    arms_in := (sel, n) :: saved_arms;
    Fun.protect ~finally:(fun () -> ctx := saved; shifted := saved_shift; arms_in := saved_arms; src := saved_src) k in
  (* the survey below reads the ends once more: it says nothing *)
  let surveying = ref false in
  let trace m = if span_tracing name && not !surveying then Printf.eprintf "[span] %s: %s\n%!" name m in
  (* the trip clocks met while the ends of a scope are taken: each trip must fit its step *)
  let fits : (string * idx * idx * idx * idx * S.prog * idx list * string list) list ref = ref [] in
  let rec ends (binders : string list) (p : S.prog) : idx list option =
    let free e = not (List.exists (fun b -> List.mem b binders) (Sysc_ir.expr_vars e)) in
    let join a b = match a, b with Some x, Some y -> Some (x @ y) | _ -> None in
    match p with
    | S.Skip -> Some []
    (* a time that reads an enclosing loop's index (a trip whose statements follow a variable
       length one) is bounded by that loop, over its range, with every other end *)
    | S.Op o -> Some [ fold (Add (o.S.at, dur o)) ]
    | S.Seq _ -> List.fold_left (fun acc it -> join acc (ends binders it)) (Some []) (s_items p)
    (* a loop that never runs ends nothing *)
    | S.ForRange (_, lo, hi, _, _) when !empty_ranges && never_runs lo hi -> Some []
    (* `empty-ranges`: a loop of one trip at most is its body at its only index, each end weighted
       by the trip count (0 or 1); a loop inside it whose period read the index is then compared
       (Beverland2022's tail multiplication, `for t1 < numMults % 2`) *)
    | S.ForRange (v, lo, hi, _, b) when !empty_ranges && Sysc_ir.at_most_one lo hi && free lo ->
        let count = fold (Sub (hi, lo)) in
        Option.map (List.map (fun e -> fold (Mul (count, e))))
          (ends binders (S.map_indices (fun e -> fold (subst_idx [ (v, lo) ] e)) b))
    | S.ForRange (v, lo, hi, per, b) ->
        (* one trip at most: the period plays no part *)
        let per = if Sysc_ir.at_most_one lo hi then Lit 0 else per in
        if S.declared_step v per && free lo && free hi then
          (* a declared trip clock: trip v's times are offset by the sum C(v) of the steps before
             it.  With every trip ending by B + its step, for a base B free of v, trip v ends by
             B + C(v + 1), so the loop ends by B + the sum of all its steps; B is the time its
             body starts at (a loop after other work starts there), any B being sound.  A trip's
             times may depend on v (they follow the trip's own variable-length statements): only
             the fit, which holds lo <= v <= hi - 1, reads them *)
          (match ends binders b with
           | Some l ->
               let rec first_start (p : S.prog) : idx option = match p with
                 | S.Op o -> Some o.S.at
                 | S.Call (_, _, at) -> Some at
                 | S.Seq _ -> (match List.filter (fun x -> x <> S.Skip) (s_items p) with
                     | x :: _ -> first_start x | [] -> None)
                 | S.ForRange (_, _, _, _, x) | S.Guard (_, x) | S.GuardNot (_, x) -> first_start x
                 | _ -> None in
               let base = match first_start b with
                 | Some t when free t && not (List.mem v (Sysc_ir.expr_vars t)) -> fold t
                 | _ -> Lit 0 in
               fits := (v, lo, hi, per, base, b, l, binders) :: !fits;
               let u = Printf.sprintf "rv_spanstep%d" (List.length binders) in
               (* a telescoping step (`dyadic-clocks`), summed over lo <= v < hi (Lean Spans.telescope):
                  - P(v) - P(v + 1), P never increasing in v: P(lo) - P(hi), each difference exact;
                  - F(v) - G(v) with G never decreasing, F(v) = G(v + 1) where a trip follows
                    (lo <= v <= hi - 2) and F >= G on the range: at most F(hi - 1) - G(lo) (equal
                    for a loop with a trip; an empty loop sums to 0);
                  - a part free of v: (hi - lo) times it *)
               let free_v e = not (List.mem v (Sysc_ir.expr_vars e)) in
               let at x e = fold (Gexpr.subst_idx [ (v, x) ] e) in
               let rec telescope (e : idx) : idx option =
                 if free_v e then Some (Mul (Sub (hi, lo), e)) else
                 match e with
                 | Add (a, c) -> (match telescope a, telescope c with Some x, Some y -> Some (Add (x, y)) | _ -> None)
                 | Mul (c, a) when free_v c -> Option.map (fun x -> Mul (c, x)) (telescope a)
                 | Mul (a, c) when free_v c -> Option.map (fun x -> Mul (c, x)) (telescope a)
                 | Sub (p, q) ->
                     let next x = at (Add (Var v, Lit 1)) x in
                     if Sysc_schedule.mono false v p && same (fold q) (next p) then Some (Sub (at lo p, at hi p))
                     else if Sysc_schedule.mono true v q then begin
                       (* the two side conditions, with the dyadic facts, their quotients named *)
                       let pv = Sysc_prove.poly c0 (Var v) in
                       let lower = Sysc_prove.extend !ctx (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)) in
                       let upto k = Sysc_prove.extend lower
                           (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst k)) in
                       let proved c (rel : [ `Eq | `Ge ]) x y =
                         let equal a d = holds (fun () -> Sysc_prove.equal ~ctx:c a d) in
                         let facts = Sysc_schedule.dyadic_facts ~equal [ x; y ] in
                         let abs = Sysc_schedule.dyadic_abstract (x :: y :: List.concat_map (fun (a, d) -> [ a; d ]) facts) in
                         let c = List.fold_left (fun c (a, d) ->
                           Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 (abs a)) (Sysc_prove.poly c0 (abs d)))) c facts in
                         holds (fun () -> match rel with
                           | `Eq -> Sysc_prove.equal ~ctx:c (abs x) (abs y)
                           | `Ge -> Sysc_prove.geq ~ctx:c (abs x) (abs y)) in
                       if proved (upto 2) `Eq (fold p) (next q) && proved (upto 1) `Ge (fold p) (fold q)
                       then Some (Sub (at (Sub (hi, Lit 1)) p, at lo q)) else None
                     end
                     else None
                 | _ -> None in
               (match telescope (fold per) with
                | Some closed -> Some [ fold (Add (base, closed)) ]
                | None ->
               Some [ fold (Add (base, Sum (u, Sub (hi, lo), Gexpr.subst_idx [ (v, Add (lo, Var u)) ] per))) ])
           | None -> None)
        else
        if S.declared_step v per || not (free per) then (trace ("a loop over " ^ v ^ " with a moving period"); None) else
        (match ends (v :: binders) b with
         | Some l ->
             (* the trip count, or an upper bound of it: a minimum in the bound is at most its
                shorter arm (as P6 bounds a period), so a count like min(g, u + 1) stays
                bounded by g when an enclosing loop over u is bounded *)
             let count = match min_arms hi with
               | Some (a, b) ->
                   (* an arm free of the enclosing indices, so that their loops bound it *)
                   let free_of e = not (List.exists (fun x -> List.mem x binders) (Sysc_ir.expr_vars e)) in
                   if free_of a then fold (Sub (a, lo)) else if free_of b then fold (Sub (b, lo))
                   else Sysc_schedule.count_bound lo hi
               | None -> Sysc_schedule.count_bound lo hi in
             let some = Sub (Lit 1, Sub (Lit 1, count)) in
             let tail = Mul (Sub (count, Lit 1), per) in
             (* an end that still depends on the index (an inner loop's trip count) is bounded
                over the range, as P5 bounds a trip's width; an empty loop ends nothing *)
             let bounded e =
               if not (List.mem v (Sysc_ir.expr_vars e)) then Some e
               else
               (* a presence `1 - (1 - x)` or a remainder `x % k` of the index, where a larger
                  value only makes the end later (not under the subtracted side of a truncated
                  subtraction), is at most 1 or k - 1; on the subtracted side, at least 0 *)
               let mentions_v e = List.mem v (Sysc_ir.expr_vars e) in
               let rec up pos e = match e with
                 (* a minimum written with presences is at most an arm free of the index *)
                 | Add _ when pos && mentions_v e
                              && (match min_arms e with Some (a, b) -> not (mentions_v a) || not (mentions_v b) | None -> false) ->
                     (match min_arms e with
                      | Some (a, b) -> if not (mentions_v a) then a else b
                      | None -> e)
                 | Sub (Lit 1, Sub (Lit 1, x)) when List.mem v (Sysc_ir.expr_vars x) ->
                     (* at most the presence of x's largest value over the range (an inner loop
                        empty at every trip stays empty), else 1 *)
                     if not pos then Lit 0
                     else (match Gexpr.bound_over ~v ~lo ~hi x with
                       | Some b when not (List.mem v (Sysc_ir.expr_vars b)) -> Sub (Lit 1, Sub (Lit 1, b))
                       | _ -> Lit 1)
                 | Mod (x, Lit k) when k > 0 && List.mem v (Sysc_ir.expr_vars x) -> Lit (if pos then k - 1 else 0)
                 | Add (a, b) -> Add (up pos a, up pos b)
                 | Mul (a, b) -> Mul (up pos a, up pos b)
                 | Sub (a, b) -> Sub (up pos a, up (not pos) b)
                 | e -> e in
               let e = fold (up true e) in
               if not (List.mem v (Sysc_ir.expr_vars e)) then Some e
               else match Gexpr.bound_over ~v ~lo ~hi e with
                 | Some b when not (List.mem v (Sysc_ir.expr_vars b)) -> Some (fold b)
                 | _ ->
                     if span_tracing name && not !surveying then
                       Printf.eprintf "[span] %s: an end not bounded over %s: %s\n%!" name v (pp e);
                     None in
             let bounded e = match Table_numbers.longest_trip v lo hi e with
               | Some longest -> Some longest
               | None -> Option.map Table_numbers.settle (bounded e) in
             let l = List.map bounded l in
             if List.exists (fun x -> x = None) l then None
             else Some (List.map (fun e -> fold (Mul (some, Add (Option.get e, tail)))) l)
         | None -> None)
    | S.Guard (_, b) | S.GuardNot (_, b) -> ends binders b
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> join acc (ends binders b)) (Some []) arms
    | S.Call (n, args, at) ->
        (match span_of n args with Some s -> Some [ fold (Add (at, s)) ] | None -> trace ("a call of " ^ n ^ " without a span"); None) in
  let rec calls (p : S.prog) = match p with
    | S.Call (n, args, _) -> at_call n args !ctx
    | S.Seq _ -> List.iter calls (s_items p)
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> calls b
    | S.Case (sel, arms) -> List.iter (fun (n, b) -> with_arm sel n (fun () -> calls b)) arms
    | _ -> () in
  calls body;
  if check_ends then begin
  (* The ends of a unit are few forms at many literals: the times of a body are sums over one
     base, and its scopes follow one another (GidneyEkera2021's unary lookup: 2,091 ends, 786
     after the grouping of a scope, 48 forms).  Two ends of one form (`exact_of`: the same terms)
     differ by a literal at every valuation, so the largest of a form within the span puts every
     end of that form within it, whatever scope it is in, when both stand under the same arms
     (the same context and shifts).  [largest]: per arms and form, the largest end of the unit,
     read before any is compared; [within]: whether it was proved within the span, asked once.
     A group takes that verdict only when its own largest literal is at most the surveyed one
     (it is, the survey having read the same ends: the test keeps the rule's soundness here and
     not in that). *)
  let largest : ((idx * int) list * (string * int) list, int * idx) Hashtbl.t = Hashtbl.create 64 in
  let within : ((idx * int) list * (string * int) list, bool) Hashtbl.t = Hashtbl.create 64 in
  let read e = if !shifted = [] then e else fold (Gexpr.subst_idx !shifted e) in
  (* back from `x + 1` to x, for a comparison at the values that the formals have *)
  let unread e = match List.filter_map (function (x, Add _) -> Some (x, Sub (Var x, Lit 1)) | _ -> None) !shifted with
    | [] -> e
    | back -> fold (Gexpr.subst_idx back e) in
  let form e = let terms, c = exact_of e in (List.sort compare terms, c) in
  let rec survey (binders : string list) (p : S.prog) =
    match p with
    | S.Seq _ -> List.iter (survey binders) (s_items p)
    | S.Case (sel, arms) -> List.iter (fun (n, b) -> with_arm sel n (fun () -> survey binders b)) arms
    | _ ->
        match ends binders p with
        | Some l ->
            List.iter (fun e ->
              let e = read e in
              let k, c = form e in
              match Hashtbl.find_opt largest (!arms_in, k) with
              | Some (top, _) when top >= c -> ()
              | _ -> Hashtbl.replace largest (!arms_in, k) (c, e)) l
        | None -> () in
  surveying := true;
  Fun.protect ~finally:(fun () -> surveying := false; fits := []) (fun () -> survey [] body);
  (* scope by scope, so that one loop that is not compared leaves the rest compared; a
     dispatch arm by arm, under its fact *)
  let rec go (binders : string list) (p : S.prog) =
    match p with
    | S.Seq _ -> List.iter (go binders) (s_items p)
    | S.Case (sel, arms) -> List.iter (fun (n, b) -> with_arm sel n (fun () -> go binders b)) arms
    | _ ->
        fits := [];
        match ends binders p with
        | Some l ->
            (* every trip of a clocked loop within its step: by the listing tables when the
               body dispatches on a table read at the step's own position (each arm's end
               literal), else by the prover with lo <= v <= hi - 1 *)
            List.iter (fun (v, lo, hi, per, base, b, l, bs) ->
              let table_rule = match fold per, List.filter (fun x -> x <> S.Skip) (s_items b), fold base with
                | Arr (t, pos), [ S.Case (Arr (c, pos'), arms) ], Lit b0
                  when fold pos = fold pos' && Hashtbl.mem S.listing_tables t && Hashtbl.mem S.listing_tables c ->
                    let arm_end (_, ab) = match ends (v :: bs) ab with
                      | Some es -> List.fold_left (fun acc e -> match acc, fold e with
                          | Some m, Lit k -> Some (max m k) | _ -> None) (Some 0) es
                      | None -> None in
                    let ae = List.map (fun (n, ab) -> (n, arm_end (n, ab))) arms in
                    if List.exists (fun (_, x) -> x = None) ae then None
                    else begin
                      let steps = Hashtbl.find S.listing_tables t and codes = Hashtbl.find S.listing_tables c in
                      let bad = ref None in
                      Array.iteri (fun i code ->
                        let need = match List.assoc_opt code ae with Some (Some k) -> k | _ -> 0 in
                        if !bad = None && (i >= Array.length steps || b0 + steps.(i) < need) then bad := Some i) codes;
                      Some !bad
                    end
                | _ -> None in
              if span_tracing name then
                Printf.eprintf "[span] %s: trip clock over %s: %s\n%!" name v
                  (match table_rule with Some None -> "fits by the tables" | Some (Some i) -> Printf.sprintf "table position %d too short" i
                                       | None -> Printf.sprintf "%d trip ends against the step" (List.length l));
              (* serial by fit (C6 trips reads it): the fit below proved, and every start of the
                 body at or after the base *)
              let open0 = List.length rep.span_open in
              let rec starts (p : S.prog) : idx list = match p with
                | S.Op o -> [ o.S.at ]
                | S.Call (_, _, at) -> [ at ]
                | S.Seq _ -> List.concat_map starts (s_items p)
                | S.ForRange (_, _, _, _, x) | S.Guard (_, x) | S.GuardNot (_, x) -> starts x
                | S.Case (_, arms) -> List.concat_map (fun (_, x) -> starts x) arms
                | S.Skip -> [] in
              let after_base () = match fold base with
                | Lit 0 -> true
                | bs0 -> List.for_all (fun t ->
                    holds (fun () -> Sysc_prove.geq ~ctx:!ctx (fold t) bs0)
                    (* `point-checks`: at the parameter point, over lo <= v <= hi - 1 *)
                    || with_point [ (Var v, lo); (hi, Add (Var v, Lit 1)) ] (fun sub c ->
                         holds (fun () -> Sysc_prove.geq ~ctx:c (sub (fold t)) (sub bs0)))) (starts b) in
              Fun.protect ~finally:(fun () ->
                if span_tracing name then
                  Printf.eprintf "[span] %s: serial by fit, loop over %s every %s: fit %b, starts after the base %b\n%!"
                    name v (pp (fold per)) (List.length rep.span_open = open0) (after_base ());
                if List.length rep.span_open = open0 && after_base () then begin
                  let key = (name, v, pp (fold per)) in
                  Hashtbl.replace serial_fits key (1 + Option.value ~default:0 (Hashtbl.find_opt serial_fits key))
                end) @@ fun () ->
              match table_rule with
              | Some None -> rep.span_proved <- rep.span_proved + 1
              | Some (Some i) ->
                  rep.span_open <- Printf.sprintf "%s: the trip clock of the loop over `%s` is below a trip's end at table position %d"
                      name v i :: rep.span_open
              | None ->
                  let saved = !ctx in
                  let pv = Sysc_prove.poly c0 (Var v) in
                  ctx := Sysc_prove.extend (Sysc_prove.extend saved (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
                      (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1));
                  Fun.protect ~finally:(fun () -> ctx := saved) (fun () ->
                    let per = fold (Add (base, per)) in
                    (* the facts between the dyadic quotients of the step and the ends
                       (`Sysc_schedule.dyadic_facts`), their side conditions decided on the range *)
                    let dy_facts =
                      let equal a c = holds (fun () -> Sysc_prove.equal ~ctx:!ctx a c) in
                      Sysc_schedule.dyadic_facts ~equal (per :: l) in
                    (* the quotients named by fresh variables, in the step, the ends and the facts *)
                    let abs = Sysc_schedule.dyadic_abstract (per :: l @ List.concat_map (fun (x, y) -> [ x; y ]) dy_facts) in
                    List.iter (fun (x, y) ->
                      ctx := Sysc_prove.extend !ctx (Sysc_prove.psub (Sysc_prove.poly c0 (abs x)) (Sysc_prove.poly c0 (abs y))))
                      dy_facts;
                    List.iter (fun e ->
                      k6_where := Printf.sprintf "spans %s: a trip of the loop over %s" name v;
                      let ok = holds (fun () -> Sysc_prove.geq ~ctx:!ctx per e)
                        (* with no context at all: a bound that holds everywhere holds on the
                           range, and the range's facts can make the prover split too deep *)
                        || holds (fun () -> Sysc_prove.geq per e)
                        || (dy_facts <> [] && holds (fun () -> Sysc_prove.geq ~ctx:!ctx (abs per) (abs e)))
                        (* an end that never decreases in the loop index is at most its value at
                           the last trip, `hi - 1` (the context holds `lo <= v < hi`) *)
                        || (nondecreasing v e && not (Gexpr.mentions v hi)
                            && holds (fun () -> Sysc_prove.geq ~ctx:!ctx per
                                         (fold (Gexpr.subst_idx [ (v, Sub (hi, Lit 1)) ] e))))
                        || template_fit v (fold e) per (fun j k -> holds (fun () -> Sysc_prove.geq ~ctx:!ctx k j))
                        || geq_by_bounds (fun x y -> holds (fun () -> Sysc_prove.geq ~ctx:!ctx x y)) per e
                        (* `point-checks`: at the parameter point, over lo <= v <= hi - 1 *)
                        || with_point [ (Var v, lo); (hi, Add (Var v, Lit 1)) ] (fun sub c ->
                             holds (fun () -> Sysc_prove.geq ~ctx:c (sub per) (sub e))
                             || (match remainders_at_most (sub e) with
                                 | Some top -> holds (fun () -> Sysc_prove.geq ~ctx:c (sub per) top)
                                 | None -> false))
                        || Table_numbers.at_every_trip v lo hi (fun at ->
                             holds (fun () -> Sysc_prove.geq ~ctx:!ctx (at per) (at e))) in
                      if span_tracing name then
                        Printf.eprintf "[span] %s: trip of %s: %s <= step %s: %b\n%!" name v (pp (fold e)) (pp (fold per)) ok;
                      (* a goal not proved: a sampled valuation where the end exceeds the step, if any *)
                      if span_tracing name && not ok then
                        Printf.eprintf "[span]   sampled violation: %s\n%!"
                          (match Sysc_prove.sample_violation per e with None -> "none" | Some m -> m);
                      if ok then rep.span_proved <- rep.span_proved + 1
                      else rep.span_open <- Printf.sprintf "%s: a trip of the loop over `%s` ends at %s, not proved within its step %s"
                          name v (pp (fold e)) (pp (fold per)) :: rep.span_open) l)) !fits;
            let span = read span in
            let check_end e =
              let c = if !shifted = [] then !ctx else c0 in
              let attempt c e = (c == c0 && Sysc_lin.geq span e)
                       || (match closed_value e, closed_value span with
                           | Some x, Some y -> x <= y | _ -> false)
                       || holds (fun () -> if c == c0 then Sysc_prove.geq span e else Sysc_prove.geq ~ctx:c span e) in
              (* p * x with p = [y >= 1] is 0 where y = 0 and x elsewhere: x within the span under
                 the fact y >= 1, when the prover splits too deep with the presence inside *)
              let rec strip facts e = match e with
                | Mul (Sub (Lit 1, Sub (Lit 1, y)), x) | Mul (x, Sub (Lit 1, Sub (Lit 1, y))) -> strip (y :: facts) x
                | e -> (facts, e) in
              let ok = attempt c e
                       || (match strip [] (fold e) with
                           | [], _ -> false
                           | ys, x ->
                               attempt c x
                               || (let vars = List.filter_map (function Var y -> Some y | _ -> None) ys in
                                   (* y >= 1 for a variable y: y read as y + 1 (the same valuations) *)
                                   let sh = List.map (fun y -> (y, Add (Var y, Lit 1))) vars in
                                   let x' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sh x))
                                   and span' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sh span)) in
                                   let c' = List.fold_left (fun c y -> match y with
                                     | Var _ -> c
                                     | y -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 y) (Sysc_prove.pconst 1))) c ys in
                                   (c' == c0 && Sysc_lin.geq span' x')
                                   || holds (fun () -> Sysc_prove.geq ~ctx:c' span' x')))
                       || (* a case split on the variables under presences, y = 0 or y >= 1 (read as
                             y + 1): exhaustive over the naturals, and each `y - 1` exact in its case *)
                          (let rec pvars acc e = match e with
                             | Sub (Lit 1, Sub (Lit 1, Var y)) -> if List.mem y acc then acc else y :: acc
                             | Add (a, b) | Mul (a, b) | Sub (a, b) -> pvars (pvars acc a) b
                             | _ -> acc in
                           let ys = List.filteri (fun i _ -> i < 3) (List.rev (pvars [] (fold e))) in
                           ys <> [] &&
                           let rec cases sub = function
                             | [] ->
                                 let e' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sub e))
                                 and span' = Sysc_prove.simp_presence (fold (Gexpr.subst_idx sub span)) in
                                 (c == c0 && Sysc_lin.geq span' e')
                                 || holds (fun () -> if c == c0 then Sysc_prove.geq span' e' else Sysc_prove.geq ~ctx:c span' e')
                             | y :: rest ->
                                 cases ((y, Lit 0) :: sub) rest && cases ((y, Add (Var y, Lit 1)) :: sub) rest in
                           cases [] ys) in
              if span_tracing name then
                Printf.eprintf "[span] %s: %s <= %s: %b\n%!" name (pp (fold e)) (pp (fold span)) ok;
              ok in
            (* ends that differ by a literal at every valuation: the largest within the span puts
               every other within it: the unit's largest of the form (`largest`), else the
               scope's; an end of a group whose largest is not proved is compared on its own, as
               before *)
            let ends = List.map (fun e -> Table_numbers.settle (read e)) l in
            k6_where := Printf.sprintf "spans %s: %d ends against the span" name (List.length ends);
            let groups = Hashtbl.create 16 and order = ref [] in
            List.iter (fun e ->
              let k, c = form e in
              match Hashtbl.find_opt groups k with
              | None -> Hashtbl.replace groups k (c, e, [ e ]); order := k :: !order
              | Some (c0, e0, members) ->
                  Hashtbl.replace groups k (if c > c0 then (c, e, e :: members) else (c0, e0, e :: members))) ends;
            let under_largest k c = match Hashtbl.find_opt largest (!arms_in, k) with
              | Some (most, e) when most >= c ->
                  (match Hashtbl.find_opt within (!arms_in, k) with
                   | Some r -> r
                   | None -> let r = check_end e in Hashtbl.replace within (!arms_in, k) r; r)
              | _ -> false in
            List.iter (fun k ->
              let c, top, members = Hashtbl.find groups k in
              let members = List.rev members in
              if under_largest k c || (List.length members > 1 && check_end top) then
                rep.span_proved <- rep.span_proved + List.length members
              else
                List.iter (fun e ->
                  if check_end e
                     || with_point [] (fun sub c ->
                          let sub e = sub (unread e) in
                          holds (fun () -> Sysc_prove.geq ~ctx:c (sub span) (sub e))
                          || (match remainders_at_most (sub e) with
                              | Some top -> holds (fun () -> Sysc_prove.geq ~ctx:c (sub span) top)
                              | None -> false)
                          || (!point_ends && closed_at_point (sub e) (sub span)))
                     || within_at_every_call (unread e) (unread span)
                  then rep.span_proved <- rep.span_proved + 1
                  else rep.span_open <- Printf.sprintf "%s: an operation ending at %s is not proved within the declared span %s"
                      name (pp (fold e)) (pp (fold span)) :: rep.span_open) members) (List.rev !order)
        | None ->
            if span_tracing name then
              Printf.eprintf "[span] %s: not compared: %s\n%!" name (match p with
                | S.ForRange (v, lo, hi, per, _) -> Printf.sprintf "for %s <= %s < %s every %s" (pp lo) v (pp hi) (pp per)
                | S.Op o -> "operation at " ^ pp o.S.at
                | S.Call (n, _, at) -> Printf.sprintf "call %s at %s" n (pp at)
                | _ -> "a guard or dispatch");
            rep.span_not_compared <- rep.span_not_compared + 1 in
  go [] body
  end

(* Every unit of a listing.  For a self-recursive unit (its last formal its span), the
   closed form of the comment above. *)
let c6_spans ~(dur : S.op -> idx) ?(only : string list option) ?(program : S.prog option)
    (rep : span_report) (gadgets : S.gadget list) : unit =
  let by_name = Hashtbl.create 64 in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace by_name g.S.gname g) gadgets;
  let rec self_calls name (p : S.prog) = match p with
    | S.Call (n, args, _) when n = name -> [ args ]
    | S.Seq _ -> List.concat_map (self_calls name) (s_items p)
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> self_calls name b
    | S.Case (_, arms) -> List.concat_map (fun (_, b) -> self_calls name b) arms
    | _ -> [] in
  let last l = List.nth l (List.length l - 1) in
  (* the closed form and the decreasing formals of a recursive unit; None when no self call
     reads as `f - k` for a formal f, or when the unit declares its span otherwise *)
  let closed : (string, (idx * string list) option) Hashtbl.t = Hashtbl.create 8 in
  List.iter (fun (g : S.gadget) ->
    let fs = g.S.gformals in
    if fs <> [] && last fs = span_formal && g.S.gspan = Var span_formal then
      Hashtbl.replace closed g.S.gname
        (match self_calls g.S.gname g.S.gbody with
         | args :: _ when List.length args = List.length fs ->
             let shifts = List.filter_map (fun (f, a) -> match fold a with
               | Sub (Var f', Lit k) when f' = f && k > 0 -> Some (f, k)
               | _ -> None) (List.combine fs args) in
             if shifts = [] then None
             else
               let back = List.map (fun (f, k) -> (f, Add (Var f, Lit k))) shifts in
               Some (fold (Gexpr.subst_idx back (last args)), List.map fst shifts)
         | _ -> None)) gadgets;
  let s_at name args = match Hashtbl.find_opt closed name, Hashtbl.find_opt by_name name with
    | Some (Some (s, _)), Some g when List.length g.S.gformals = List.length args ->
        Some (fold (Gexpr.subst_idx (List.combine g.S.gformals args) s))
    | _ -> None in
  let holds (k : unit -> bool) =
    k () || (Sysc_prove.strong := true; Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) k) in
  (* the program has no declared span: only the span arguments of its calls are checked *)
  let program_unit = match program with
    | Some body when (match only with None -> true | Some l -> List.mem "program" l) -> [ ("program", body) ]
    | _ -> [] in
  let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1" in
  List.iter (fun (gname, gspan, gbody) ->
    let t0 = Unix.gettimeofday () in
    Fun.protect ~finally:(fun () ->
      let dt = Unix.gettimeofday () -. t0 in
      if profiling && dt >= 1.0 then Printf.eprintf "[sysc]   C6 spans %-22s %8.2f s\n%!" gname dt) @@ fun () ->
    let span_of n args = match Hashtbl.find_opt by_name n with
      | Some c when List.length c.S.gformals = List.length args ->
          Some (Table_numbers.settle (fold (Gexpr.subst_idx (List.combine c.S.gformals args) c.S.gspan)))
      | _ -> None in
    let at_call n args ctx =
      match Hashtbl.find_opt closed n with
      | None -> ()
      | Some None ->
          rep.span_open <- Printf.sprintf "%s: call `%s`: no closed form of its span is read off its self calls" gname n
                           :: rep.span_open
      | Some (Some (_, dec)) ->
          let callee = Hashtbl.find by_name n in
          (match s_at n args with
           | Some s when holds (fun () -> Sysc_prove.equal ~ctx s (last args)) ->
               rep.span_proved <- rep.span_proved + 1
           | _ -> rep.span_open <- Printf.sprintf "%s: call `%s` passes the span %s, not proved equal to the unit's closed form"
                      gname n (pp (fold (last args))) :: rep.span_open);
          if n = gname then
            List.iter (fun (f, a) ->
              if List.mem f dec then
                if holds (fun () -> Sysc_prove.geq ~ctx (Var f) (Add (a, Lit 1))) then rep.span_proved <- rep.span_proved + 1
                else rep.span_open <- Printf.sprintf "%s: a self call does not provably decrease `%s` (passes %s)"
                         gname f (pp (fold a)) :: rep.span_open)
              (List.combine callee.S.gformals args) in
    let span = match Hashtbl.find_opt closed gname with
      | Some (Some (s, _)) -> s
      | _ -> gspan in
    if gname = "program" then
      c6_span ~dur ~span_of ~at_call ~check_ends:false rep gname span gbody
    else if match only with None -> true | Some l -> List.mem gname l then
      c6_span ~dur ~span_of ~at_call rep gname span gbody) (List.map (fun (g : S.gadget) -> (g.S.gname, g.S.gspan, g.S.gbody)) gadgets
     @ List.map (fun (n, b) -> (n, Lit 0, b)) program_unit)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_shared calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  point_ends := false;
  monus_keys := false;
  presence_cap := false;
  empty_ranges := false;
  point_env := (fun _ -> None);
  Point_instances.reset ();
  c5_point_proved := 0;
  c6_point_proved := 0;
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
  k6_last := 0.0;
  c6_durations := None;
  c6_gadgets := [];
  Hashtbl.reset c6_footprints;
  Array.fill c6_st 0 (Array.length c6_st) 0.0;
  Array.fill c6_cnt 0 (Array.length c6_cnt) 0;
  c6_last_print := 0.0;
  Hashtbl.reset serial_fits;
  c6_report.ordered <- 0;
  c6_report.not_compared <- 0;
  c6_report.c6_open <- []
