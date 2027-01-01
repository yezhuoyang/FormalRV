(* Optional program transformations between C2 and P4 (docs/design/QEC_TO_SYS_PASSES.md
   §4.6a).  Each is selected by name and changes only cost, never semantics.

   `unroll-small`: a loop whose trip count is a literal n is replaced by its n bodies with
   the index substituted, when n = 1 (always: one copy, nothing grows), or when 1 < n <= 8,
   the body is at most 64 statements and defines no group (so no group is defined twice).
   A loop of more trips stays a loop even when its copies would be few statements: unrolled,
   its trips join their segment, and a segment over the pipeliner's item limit is not
   pipelined (GE2021's phase-up).  A loop of 0 trips is dropped.  P6 schedules every loop as a barrier; an
   unrolled body joins its segment, where the list scheduler overlaps independent work.
   C2 has already checked the templates; substitution does not change a template. *)

open Gexpr
open Sysc_ir

let unroll_limit = 8
let unroll_body = 64

(* Substitution of index variables in every expression of a program (`Sysc_ir`, shared with
   P2).  A loop binder (or a parity family binder) shadows the substitution of its own name. *)
let map_idx_prog = Sysc_ir.map_idx_prog

(* Optimization `decide-presences` (design 4.6a): a presence `1 - (1 - e)` (the .qec's 0/1
   indicator, e.g. of block aliasing `a - b + (b - a)`) is 1 when the unit's carried
   precondition proves e >= 1.  The precondition holds at every call, so the unit's body is
   the same program there; a loop of one trip then unrolls, a band keeps its width.
   `sums`: also inside the bodies of sums (L2's census entries; the facts name no sum binder). *)
let decide_presences ?(sums = false) (e : idx) : idx =
  let changed = ref false in
  let rec go e = match e with
    | Lit _ | Var _ -> e
    | Sub (Lit 1, Sub (Lit 1, x)) ->
        let x = go x in
        if Sysc_lin.known_positive x then (changed := true; Lit 1) else Sub (Lit 1, Sub (Lit 1, x))
    | Add (a, b) -> Add (go a, go b) | Sub (a, b) -> Sub (go a, go b) | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b) | Mod (a, b) -> Mod (go a, go b) | Pow (a, b) -> Pow (go a, go b)
    | Sum (v, n, b) when sums -> Sum (v, go n, go b)
    | e -> e in
  let r = go e in
  if !changed then fold r else e

(* Optimization `table-slots` (opt-in): a loop of at most one trip whose bound is a bit of a
   table entry, `T[i]/2^k % 2`, or its complement `1 - T[i]/2^k % 2` (R1's if/else on a table
   bit), gets its bound in R1's presence form `1 - (1 - b)`.  For b in {0, 1} both are b, so the
   loop runs the same trips.  The presence form is the one P5 reserves at its bound (1) and P6
   joins with its complementary loop into one `case` lasting the longer arm: the table then
   enters no time and no address, and a table the VM knows only by its bounds selects the
   `case`'s arms as alternatives (an upper bound: the guarded gate's slot is always kept).
   Counted in [table_slots]. *)
let table_slots = ref 0
let table_bit (e : idx) : bool =
  let rec reads = function
    | Arr _ | TableMax _ -> true
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> reads a || reads b
    | _ -> false in
  match e with
  | Mod (x, Lit 2) | Sub (Lit 1, Mod (x, Lit 2)) -> reads x
  | _ -> false
let rec table_presences (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map table_presences (items p)))
  | For (v, lo, hi, body) ->
      let body = table_presences body in
      if fold lo = Lit 0 && table_bit (fold hi) then (incr table_slots; For (v, lo, Sub (Lit 1, Sub (Lit 1, hi)), body))
      else For (v, lo, hi, body)
  | Guard (bs, body) -> Guard (bs, table_presences body)
  | GuardNot (bs, body) -> GuardNot (bs, table_presences body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, table_presences a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

let rec subst_prog (sub : (string * idx) list) (p : prog) : prog =
  if sub = [] then p else
  (* one memo for the whole substitution: a node shared by many indices (a factory's work
     qubits, `base + k` for thousands of k) is substituted once, so the results share it too
     and the physical fold and form caches see it once (P6 read a magic state's 18,099 work
     qubits at a shifted trip, each copy of the base folded and split anew) *)
  let memo = IndexNodes.create 64 in
  let s e = fold (subst_idx ~memo sub e) in
  let q = function
    | QD e -> QD (s e) | QG (g, e) -> QG (g, s e) | QA e -> QA (s e) | QP e -> QP (s e) in
  let b = function
    | BQ (k, lo, n) -> BQ (k, s lo, s n) | BI (g, lo, n) -> BI (g, s lo, s n)
    | BS (r, i) -> BS (r, s i) | BA (k, lo, n) -> BA (k, s lo, s n) in
  let op = function
    | G1 (g, x) -> G1 (g, q x)
    | G2 (g, x, y) -> G2 (g, q x, q y)
    | Meas (bs, x, r) -> Meas (bs, q x, b r)
    | Decode (r, bs, h) -> Decode (s r, List.map b bs, h)
    | Frame (bs, sites) -> Frame (List.map b bs, List.map (fun (x, a) -> (q x, a)) sites)
    | Parity (v, n, mask, bs, d, bits) ->
        let inner = List.filter (fun (k, _) -> k <> v) sub in
        let bi = function
          | BQ (k, lo, len) -> BQ (k, fold (subst_idx inner lo), fold (subst_idx inner len))
          | BI (g, lo, len) -> BI (g, fold (subst_idx inner lo), fold (subst_idx inner len))
          | BS (r, i) -> BS (r, fold (subst_idx inner i))
          | BA (k, lo, len) -> BA (k, fold (subst_idx inner lo), fold (subst_idx inner len)) in
        Parity (v, s n, fold (subst_idx inner mask), List.map bi bs, b d, s bits)
    | Magic (k, out, work) -> Magic (k, List.map q out, List.map q work)
    | Rotate (neg, e, mg, r, bits, sites) ->
        Rotate (neg, s e, s mg, s r, s bits, List.map (fun (x, a) -> (q x, a)) sites)
    | (Req _ | Rel _) as o -> o
    | Route qs -> Route (List.map q qs)
    | Premise (name, qs, bs) -> Premise (name, List.map q qs, List.map b bs)
    | ReqA (x, n, pt) -> ReqA (s x, s n, pt)
    | RelA (x, n, pt) -> RelA (s x, s n, pt) in
  match p with
  | Skip -> Skip
  | Op o -> Op (op o)
  | Seq _ -> seq_all (List.rev (List.rev_map (subst_prog sub) (items p)))
  | For (v, lo, hi, body) ->
      For (v, s lo, s hi, subst_prog (List.filter (fun (k, _) -> k <> v) sub) body)
  | Guard (bs, body) -> Guard (List.map b bs, subst_prog sub body)
  | GuardNot (bs, body) -> GuardNot (List.map b bs, subst_prog sub body)
  | Call (name, args) -> Call (name, List.map s args)
  | Cases (sel, arms) -> Cases (s sel, List.map (fun (j, a) -> (j, subst_prog sub a)) arms)
  | Def (g, w, k) -> Def (g, s w, k)
  | IDef (g, w, k) -> IDef (g, s w, k)

(* Rename quantum and record groups (`Def`/`IDef` names and their uses).  A use is also a
   group's base address `rv_base_g` in any index: a call argument (a round helper's frame, a
   ladder's check qubit), a loop bound, a selector.  Renaming the definitions and qubits
   without the bases leaves a peeled call naming the other copy's group (Gidney2025 with
   `peel-first`, refused by C4; design doc F26).
   A caller's new name is the old one and a suffix that starts with `#`: `Sysc_ir.group_origin`
   reads the old name back from it. *)
let rec rename_groups (f : string -> string) (p : prog) : prog =
  let base (e : idx) : idx =
    let env = List.filter_map (fun v ->
      if Sysc_expand.is_base_var v then
        let g = Sysc_expand.group_of_base_var v in
        let g' = f g in
        if g' <> g then Some (v, Var (Sysc_expand.base_var g')) else None
      else None) (expr_vars e) in
    if env = [] then e else fold (subst_idx env e) in
  let q = function QG (g, e) -> QG (f g, base e) | QD e -> QD (base e) | QA e -> QA (base e) | QP e -> QP (base e) in
  let b = function BI (g, lo, n) -> BI (f g, base lo, base n) | BQ (k, lo, n) -> BQ (k, base lo, base n)
                 | BA (k, lo, n) -> BA (k, base lo, base n) | BS (r, i) -> BS (r, base i) in
  let op = function
    | G1 (g, x) -> G1 (g, q x)
    | G2 (g, x, y) -> G2 (g, q x, q y)
    | Meas (bs, x, r) -> Meas (bs, q x, b r)
    | Decode (r, bs, h) -> Decode (r, List.map b bs, h)
    | Frame (bs, sites) -> Frame (List.map b bs, List.map (fun (x, a) -> (q x, a)) sites)
    | Parity (v, n, mask, bs, d, bits) -> Parity (v, n, mask, List.map b bs, b d, bits)
    | Magic (k, out, work) -> Magic (k, List.map q out, List.map q work)
    | Rotate (neg, e, mg, r, bits, sites) -> Rotate (neg, e, mg, r, bits, List.map (fun (x, a) -> (q x, a)) sites)
    | Req g -> Req (f g) | Rel g -> Rel (f g)
    | Route qs -> Route (List.map q qs)
    | Premise (name, qs, bs) -> Premise (name, List.map q qs, List.map b bs)
    | (ReqA _ | RelA _) as o -> o in
  match p with
  | Skip -> Skip
  | Op o -> Op (op o)
  | Seq _ -> seq_all (List.rev (List.rev_map (rename_groups f) (items p)))
  | For (v, lo, hi, body) -> For (v, base lo, base hi, rename_groups f body)
  | Guard (bs, body) -> Guard (List.map b bs, rename_groups f body)
  | GuardNot (bs, body) -> GuardNot (List.map b bs, rename_groups f body)
  | Call (name, args) -> Call (name, List.map base args)
  | Cases (sel, arms) -> Cases (base sel, List.map (fun (j, a) -> (j, rename_groups f a)) arms)
  | Def (g, w, k) -> Def (f g, base w, k)
  | IDef (g, w, k) -> IDef (f g, base w, k)

let statements (p : prog) : int = fold_prog (fun n _ -> n + 1) 0 p

let defines (p : prog) : bool =
  fold_prog (fun acc -> function Def _ | IDef _ -> true | _ -> acc) false p

let rec unroll_small (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map unroll_small (items p)))
  | For (v, lo, hi, body) ->
      let body = unroll_small body in
      (match fold (Sub (hi, lo)) with
       | Lit 0 -> Skip
       | Lit n when n = 1
                 || (n <= unroll_limit && statements body <= unroll_body && not (defines body)) ->
           seq_all (List.init n (fun i -> subst_prog [ (v, fold (Add (lo, Lit i))) ] body))
       | _ -> For (v, lo, hi, body))
  | Guard (bs, body) -> Guard (bs, unroll_small body)
  | GuardNot (bs, body) -> GuardNot (bs, unroll_small body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, unroll_small a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

(* `empty-ranges`: a loop without a trip on any trip of the loops around it is dropped.  A loop of one trip is its body when it starts
   at an expression (a loop that counts down binds its index so) or when a bound inside reads its
   index, which the start then settles. *)
let bounds_read (v : string) (body : prog) : bool =
  fold_prog (fun found -> function
    | For (_, lo, hi, _) -> found || List.mem v (expr_vars (Sub (hi, lo)))
    | _ -> found) false body

let settled_loops (p : prog) : prog =
  (* [around]: the loops around a statement, the innermost first *)
  let rec go around p = match p with
    | Seq _ -> seq_all (List.rev (List.rev_map (go around) (items p)))
    | For (v, lo, hi, body) ->
        let trips = fold (Sub (hi, lo)) in
        let never_runs () =
          Index_range.on_every_trip (List.rev around) (fun env -> Index_range.value env trips = 0) in
        (match trips with
         | Lit 0 -> Skip
         | Lit 1 when expr_vars lo <> [] || bounds_read v body -> go around (subst_prog [ (v, fold lo) ] body)
         | Lit _ -> For (v, lo, hi, go ((v, lo, hi) :: around) body)
         | _ when never_runs () -> Skip
         | _ -> For (v, lo, hi, go ((v, lo, hi) :: around) body))
    | Guard (bs, body) -> Guard (bs, go around body)
    | GuardNot (bs, body) -> GuardNot (bs, go around body)
    | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, go around a)) arms)
    | Skip | Op _ | Call _ | Def _ | IDef _ -> p in
  go [] p

(* `peel-first`: a loop whose first trip differs from the others only through presences
   (`1 - (1 - (1 - k))`, the first trip; `1 - (1 - k)`, every later one) is replaced by its
   first trip, guarded by the loop being nonempty, and the loop over the rest, its index
   written lo + 1 + v.  Both copies then have literal presences, which fold away: P6 bounds
   a symbolic presence by 1, so the unpeeled loop charged every trip both alternatives.
   The two forms run the same trips in the same order; the peeled copy's groups are renamed
   (a group is defined once per unit).  C2 has already checked the body. *)
let symbolic_loops (p : prog) : int =
  fold_prog (fun n -> function
    | For (_, lo, hi, _) -> (match fold (Sub (hi, lo)) with Lit _ -> n | _ -> n + 1)
    | _ -> n) 0 p

let peel_counter = ref 0

(* `a - b` is 0 wherever b >= a at every natural valuation (Sysc_lin.sub_is_exact b a):
   after the index is written lo + 1 + v, the first trip's presence `1 - (1 - (1 - (v + 1)))`
   folds to 0 and the later trips' `1 - (1 - (v + 1))` to 1. *)
let rec monus (e : idx) : idx =
  match e with
  | Sub (a, b) ->
      let a = monus a and b = monus b in
      if Sysc_lin.sub_is_exact b a then Lit 0 else fold (Sub (a, b))
  | Add (a, b) -> fold (Add (monus a, monus b))
  | Mul (a, b) -> fold (Mul (monus a, monus b))
  | e -> e

(* `a - b - c` is `a - (b + c)` at every natural valuation: a presence's argument with its
   subtracted terms gathered, for `scaled-presences` *)
let rec flat (x : idx) : idx = match x with
  | Sub (Sub (p, q), r) -> flat (Sub (p, fold (Add (q, r))))
  | x -> x

let rec monus_bounds (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.map monus_bounds (items p))
  | For (v, lo, hi, b) ->
      let lo = fold (monus lo) and hi = fold (monus hi) in
      (match fold (Sub (hi, lo)) with
       | Lit 0 -> Skip
       | _ -> For (v, lo, hi, monus_bounds b))
  | Guard (bs, b) -> Guard (bs, monus_bounds b)
  | GuardNot (bs, b) -> GuardNot (bs, monus_bounds b)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, monus_bounds a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

(* Optimization `presence-split` (design 4.6a, S3): a loop whose body holds a presence
   `1 - (1 - x)` with x = a - (v + k) (or (v + k) - a), a and k free of the index v, is cut at
   the presence's breakpoint b:

     for lo <= v < hi: B     becomes     for lo <= v < b: B1 ; for b <= v < hi: B2

   B1 and B2 are B with the truncated subtractions and presences that the piece's range
   decides (lo <= v <= b - 1, or b <= v <= hi - 1) replaced by their values.  The two loops run
   the same trips in the same order when lo <= b <= hi, and each replacement is an equality on
   its piece, so the program is the same.  A loop left with no operation is dropped.  P6
   charges a symbolic presence as taken, so the uncut loop charged every trip the present
   alternative (CainXu's inverse QCLA level loops: the level s = 0, which never runs).

   Checked in the pass: lo <= b <= hi and every replacement are decided by Sysc_lin (Farkas
   certificates) and proved again by Sysc_prove under the same range; the cut is taken only
   when both agree, and counted.  Nothing after P2 re-derives it (C2 ran before; K4-K6 compare
   from this pass's output on). *)
let presence_splits = ref 0
let presence_split_refused = ref 0
(* the unit's carried preconditions, as pairs (x, y) for x >= y: the second prover's context *)
let split_pre : (idx * idx) list ref = ref []

let pre_ctx () : Sysc_prove.ctx =
  let c0 = Sysc_prove.empty () in
  List.fold_left (fun c (x, y) ->
    Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y))) c0 !split_pre

(* `scaled-presences` (with `presence-split`): a presence of a scaled index c*v + k is split too *)
let scaled_presences = ref false

(* The work of a statement, per kind (an operation's name, a call's callee; under a guard
   apart), as a symbolic count: a loop sums its body over its range, a dispatch on a presence
   counts arm 1 by the presence and arm 0 by its complement.  None when a dispatch is on
   anything else.  `presence-split` must keep it: compared before and after at sampled
   valuations (Sysc_prove.sample_violation, both ways), a translation check beside the proofs.
   Literal counts are added as they meet: otherwise a chain of one `+ 1` per operation (a
   whole-block readout, one measurement per qubit of the block) is thousands deep in Gidney2025's
   program unit, and comparing two such chains holds P presence-split for hours. *)
let census (p : prog) : (string * idx) list option =
  let depth = ref 0 in
  let add acc (k, e) = match List.assoc_opt k acc with
    | Some x -> (k, add_normalized x e) :: List.remove_assoc k acc
    | None -> (k, e) :: acc in
  let exception Opaque in
  let rec go (p : prog) : (string * idx) list = match p with
    | Skip | Def _ | IDef _ -> []
    | Op o -> [ ("op:" ^ List.hd (String.split_on_char ' ' (op_pretty o)), Lit 1) ]
    | Call (n, _) -> [ ("call:" ^ n, Lit 1) ]
    | Seq _ -> List.fold_left (fun acc it -> List.fold_left add acc (go it)) [] (items p)
    | For (v, lo, hi, b) ->
        incr depth;
        let w = Printf.sprintf "rv_census%d" !depth in
        let r = List.map (fun (k, e) -> (k, Sum (w, Sub (hi, lo), subst_idx [ (v, Add (lo, Var w)) ] e))) (go b) in
        decr depth; r
    | Guard (_, b) | GuardNot (_, b) -> List.map (fun (k, e) -> (k ^ "@guard", e)) (go b)
    | Cases (sel, arms) ->
        (match fold sel with
         | Lit j -> (match List.assoc_opt j arms with Some a -> go a | None -> [])
         | Sub (Lit 1, Sub (Lit 1, _)) as pr ->
             List.fold_left (fun acc (j, a) ->
               let weight = if j = 1 then pr else if j = 0 then Sub (Lit 1, pr) else Lit 0 in
               List.fold_left add acc (List.map (fun (k, e) -> (k, Mul (weight, e))) (go a))) [] arms
         | _ -> raise Opaque) in
  try Some (go p) with Opaque -> None

let same_census (a : prog) (b : prog) : bool =
  match census a, census b with
  | Some ca, Some cb ->
      let keys = List.sort_uniq compare (List.map fst ca @ List.map fst cb) in
      List.for_all (fun k ->
        let x = Option.value ~default:(Lit 0) (List.assoc_opt k ca)
        and y = Option.value ~default:(Lit 0) (List.assoc_opt k cb) in
        Sysc_prove.sample_violation x y = None && Sysc_prove.sample_violation y x = None) keys
  | _ -> false

(* Presences that read an index: their breakpoints, and what a range of the index decides
   (`presence-split`, and L2's demand, `split_sums`) *)

(* e = c*v + k with c and k free of v, c >= 1 under the unit's preconditions and c not 1 (the
   scaled index of a window loop's partial last window, min(c, a - c*v)) *)
let scaled_index (v : string) (e : idx) : (idx * idx) option =
  let mentions x = List.mem v (expr_vars x) in
  let k = fold (subst_idx [ (v, Lit 0) ] e) in
  let c = fold (Sub (subst_idx [ (v, Lit 1) ] e, k)) in
  if mentions c || mentions k || c = Lit 0 || c = Lit 1 then None
  else if not (Sysc_lin.equal e (Add (Mul (c, Var v), k))) then None
  else if not (try Sysc_prove.geq ~ctx:(pre_ctx ()) c (Lit 1) with _ -> false) then None
  else Some (c, k)

(* The breakpoints of the presences `1 - (1 - x)` that read v in [es], with x = a - (v + k) or
   (v + k) - a (a, k free of v), and, when [scaled], x = a - (c*v + k) or (c*v + k) - a: a
   ceiling ceil((m - k)/c), carried with (m, c, k).  A presence inside a sum is read when its
   breakpoint is free of the sum's binder. *)
let presence_breakpoints ~(scaled : bool) (v : string) (es : idx list) : (idx * (idx * idx * idx) option) list =
  let mentions e = List.mem v (expr_vars e) in
  let cands = ref [] in
  let add bound ?ceil b = let b = fold b in
    if not (mentions b) && not (List.exists (fun w -> List.mem w (expr_vars b)) bound)
       && not (List.mem_assoc b !cands) then cands := (b, ceil) :: !cands in
  let affine e = (* e = v + k, k free of v *)
    match Sysc_lin.form_of e with
    | terms, _ when List.assoc_opt v terms = Some 1 ->
        let k = fold (subst_idx [ (v, Lit 0) ] e) in if mentions k then None else Some k
    | _ -> None
    | exception _ -> None in
  let scaled_of e = if scaled then scaled_index v e else None in
  (* the least v >= 0 with c*v + k >= m: ceil((m - k)/c) = ((m - k) + c - 1)/c, written
     (m - 1)/c when k = c, so that no truncated subtraction stands inside where m >= 1 *)
  let ceiling bound m c k =
    let n = if Sysc_lin.equal k c then fold (Sub (m, Lit 1)) else fold (Add (Sub (m, k), Sub (c, Lit 1))) in
    add bound ~ceil:(m, c, k) (Div (n, c)) in
  let rec breaks bound (x : idx) = match x with
    | Sub (a, e) when not (mentions a) && mentions e ->
        (match affine e with
         | Some k -> add bound (Sub (a, k))
         (* a presence's complement 1 - y reads y's breakpoint (scaled search only, so that the
            plain cuts stay as they were) *)
         | None -> (match scaled_of e with Some (c, k) -> ceiling bound a c k | None -> if scaled then breaks bound e))
    | Sub (e, a) when not (mentions a) && mentions e ->
        (match affine e, (if scaled then flat x else x) with
         | Some k, _ -> add bound (Add (Sub (a, k), Lit 1))
         | None, Sub (a', e') when not (mentions a') && mentions e' && scaled_of e' <> None ->
             let c, k = Option.get (scaled_of e') in ceiling bound a' c k
         | None, _ ->
             (match scaled_of e with Some (c, k) -> ceiling bound (Add (a, Lit 1)) c k | None -> breaks bound e))
    | Add (a, b) | Sub (a, b) | Mul (a, b) -> breaks bound a; breaks bound b
    | _ -> () in
  let rec scan bound (e : idx) = match e with
    | Sub (Lit 1, Sub (Lit 1, x)) when mentions x -> breaks bound x; scan bound x
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> scan bound a; scan bound b
    | Sum (w, n, b) when w <> v -> scan bound n; scan (w :: bound) b
    | _ -> () in
  List.iter (scan []) es;
  List.rev !cands

(* What the piece lo' <= v <= hi' - 1 decides: [apply] given the map that replaces the truncated
   subtractions and presences the piece decides by their values (decided by `Sysc_lin` under the
   piece's range, proved again by `Sysc_prove` with the unit's preconditions), the number decided
   and whether every decision was proved again.  [ceil] (below, (m, c, k)): the ceiling
   breakpoint's fact for the piece. *)
let range_decisions ?ceil (v : string) (lo' : idx) (hi' : idx) (apply : (idx -> idx) -> 'a) : 'a * int * bool =
  let mentions e = List.mem v (expr_vars e) in
  (* a bound that is a truncated subtraction a - k, in linear form: v >= a - k gives
     v + k >= a, and v <= (a - k) - 1 gives v + 1 + k <= a (then a - k >= 1 is exact) *)
  let f = Sysc_lin.form_of in
  (* a ceiling breakpoint b = ceil((m - k)/c) (c >= 1), written without a truncated
     subtraction: v < b gives c*v + k + 1 <= m, v >= b gives c*v + k >= m (where m <= k,
     b = 0 and the piece below is empty); on a piece of a cut clipped to [lo, hi) the fact
     holds wherever the piece has a trip *)
  let ceil_pair = match ceil with
    | Some (true, (m, c, k)) -> [ (m, Add (Add (Mul (c, Var v), k), Lit 1)) ]
    | Some (false, (m, c, k)) -> [ (Add (Mul (c, Var v), k), m) ]
    | None -> [] in
  let facts = [ Sysc_lin.fsub (f (Var v)) (f lo')
              ; Sysc_lin.fadd (Sysc_lin.fsub (Sysc_lin.below_form hi') (f (Var v))) ([], -1) ]
              @ (match lo' with
                 | Sub (a, k) -> [ Sysc_lin.fsub (Sysc_lin.fadd (f (Var v)) (f k)) (f a) ]
                 | _ -> [])
              @ (match hi' with
                 | Sub (a, k) -> [ Sysc_lin.fadd (Sysc_lin.fsub (f a) (Sysc_lin.fadd (f (Var v)) (f k))) ([], -1) ]
                 | _ -> [])
              @ List.map (fun (x, y) -> Sysc_lin.fsub (f x) (f y)) ceil_pair in
  let done_ = ref [] in
  let rec dec (e : idx) : idx = match e with
    (* `scaled-presences`: a nested truncated subtraction read with its terms gathered,
       wherever it stands (inside a presence's complement `1 - (1 - (1 - y))` too) *)
    | Sub (Sub _, _) when ceil <> None && flat e <> e -> dec (flat e)
    | Sub (Lit 1, Sub (Lit 1, x)) ->
        let x' = dec x in
        if (try Sysc_lin.known_positive x' with _ -> false) then (done_ := `Pos x' :: !done_; Lit 1)
        else fold (Sub (Lit 1, Sub (Lit 1, x')))
    | Sub (a, b) ->
        let a' = dec a and b' = dec b in
        if mentions (Sub (a', b'))
           && (try Sysc_lin.provable_ge (Sysc_lin.fsub (Sysc_lin.form_of b') (Sysc_lin.form_of a')) with _ -> false)
        then (done_ := `Zero (a', b') :: !done_; Lit 0)
        else fold (Sub (a', b'))
    | Add (a, b) -> fold (Add (dec a, dec b))
    | Mul (a, b) -> fold (Mul (dec a, dec b))
    | Sum (w, n, b) when w <> v -> Sum (w, dec n, dec b)
    | e -> e in
  let r = Sysc_lin.with_facts ~ge:facts (fun () -> apply (fun e -> if mentions e then dec e else e)) in
  (* the second proof, by Sysc_prove under the same range *)
  let c0 = Sysc_prove.empty () in
  let pv = Sysc_prove.poly c0 (Var v) in
  let ctx = Sysc_prove.extend (Sysc_prove.extend c0 (Sysc_prove.psub pv (Sysc_prove.poly c0 lo')))
      (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi') pv) (Sysc_prove.pconst 1)) in
  (* with the unit's preconditions and the same linear readings of a truncated bound *)
  let more = !split_pre
             @ (match lo' with Sub (a, k) -> [ (Add (Var v, k), a) ] | _ -> [])
             @ (match hi' with Sub (a, k) -> [ (a, Add (Add (Var v, k), Lit 1)) ] | _ -> [])
             @ ceil_pair in
  let ctx = List.fold_left (fun c (x, y) ->
    Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y))) ctx more in
  let agreed = List.for_all (fun d ->
    let ok = match d with
      | `Pos x -> (try Sysc_prove.geq ~ctx x (Lit 1) with _ -> false)
      | `Zero (a, b) -> (try Sysc_prove.geq ~ctx b a with _ -> false) in
    if not ok && Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
      Printf.eprintf "[split]   not proved again: %s\n%!" (match d with
        | `Pos x -> pp x ^ " >= 1"
        | `Zero (a, b) -> pp b ^ " >= " ^ pp a);
    ok) !done_ in
  (r, List.length !done_, agreed)

(* The cut point of a breakpoint: b itself when lo <= b <= hi is proved; a ceiling not proved in
   range (the window count not tied to the loop's bound) at min(hi, max(lo, b)), where every
   trip below is below b, every trip from it on is at least b, and a piece where neither holds
   has no trip; None otherwise. *)
let cut_point (lo : idx) (hi : idx) ((b, ceil) : idx * (idx * idx * idx) option) : idx option =
  if (try Sysc_prove.geq b lo && Sysc_prove.geq hi b with _ -> false) then Some b
  else if ceil <> None then Some (fold (Sub (hi, Sub (hi, Add (lo, Sub (b, lo))))))
  else None

(* L2 (the listing's demand): a sum Σ v < n . B whose body holds a presence of v, written as the
   two sums `presence-split` makes of the loop, Σ v < p . B| + Σ v < n - p . B|(v := p + v), p
   the cut point, when both pieces decide at least one presence and every decision is proved
   again (an identity: the two ranges partition [0, n)).  Sums inside are split first. *)
let rec split_sums (e : idx) : idx =
  match e with
  | Sum (v, n, b) ->
      let b = split_sums b in
      let whole = Sum (v, n, b) in
      let try_at cand =
        match cut_point (Lit 0) n cand with
        | None -> None
        | Some p ->
            let ceil = snd cand in
            let b1, n1, ok1 = range_decisions ?ceil:(Option.map (fun c -> (true, c)) ceil) v (Lit 0) p (fun f -> f b)
            and b2, n2, ok2 = range_decisions ?ceil:(Option.map (fun c -> (false, c)) ceil) v p n (fun f -> f b) in
            if n1 = 0 || n2 = 0 || not (ok1 && ok2) then None
            else Some (fold (Add (Sum (v, p, b1), Sum (v, Sub (n, p), subst_idx [ (v, Add (p, Var v)) ] b2)))) in
      (match List.find_map try_at (presence_breakpoints ~scaled:true v [ b ]) with
       | Some e' -> e'
       | None -> whole)
  | Add (a, b) -> Add (split_sums a, split_sums b)
  | Mul (a, b) -> Mul (split_sums a, split_sums b)
  | Sub (a, b) -> Sub (split_sums a, split_sums b)
  | e -> e

let rec presence_split (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map presence_split (items p)))
  | For (v, lo, hi, body) ->
      let body = presence_split body in
      (match split_at_presence v lo hi body with Some q -> q | None -> For (v, lo, hi, body))
  | Guard (bs, body) -> Guard (bs, presence_split body)
  | GuardNot (bs, body) -> GuardNot (bs, presence_split body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, presence_split a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

and split_at_presence (v : string) (lo : idx) (hi : idx) (body : prog) : prog option =
  let mentions e = List.mem v (expr_vars e) in
  if mentions lo || mentions hi || Sysc_ir.at_most_one lo hi then None else begin
    (* the breakpoints of the presences that read v *)
    let es = ref [] in
    ignore (map_idx_prog (fun e -> es := e :: !es; e) body);
    (* a breakpoint that reads the variable of a loop inside has no value at this loop *)
    let inner = fold_prog (fun inner -> function For (w, _, _, _) -> w :: inner | _ -> inner) [] body in
    let cands = List.filter (fun (b, _) -> not (List.exists (fun w -> List.mem w inner) (expr_vars b)))
      (presence_breakpoints ~scaled:!scaled_presences v (List.rev !es)) in
    (* one piece: the body under lo' <= v <= hi' - 1, every decided subtraction and presence
       replaced *)
    let piece ?ceil lo' hi' = range_decisions ?ceil v lo' hi' (fun f -> map_idx_prog f body) in
    (* a loop that holds no operation, call or definition does nothing *)
    let rec prune (p : prog) : prog = match p with
      | Seq _ -> seq_all (List.map prune (items p))
      | For (w, l, h, b) ->
          (match fold (Sub (h, l)), prune b with
           | Lit 0, _ | _, Skip -> Skip
           | _, b -> For (w, l, h, b))
      | Guard (bs, b) -> (match prune b with Skip -> Skip | b -> Guard (bs, b))
      | GuardNot (bs, b) -> (match prune b with Skip -> Skip | b -> GuardNot (bs, b))
      (* a dispatch on a decided selector is the arm it names, or nothing *)
      | Cases (sel, arms) ->
          (match fold sel with
           | Lit j -> (match List.assoc_opt j arms with Some a -> prune a | None -> Skip)
           | sel -> Cases (sel, List.map (fun (j, a) -> (j, prune a)) arms))
      | p -> p in
    (* SYSC_SPLIT_MUTATE=1 (a control of the census check): the cut one trip late, its presences
       forced present below it and absent from it on, with no proof *)
    let forced value =
      let rec f (e : idx) : idx = match e with
        | Sub (Lit 1, Sub (Lit 1, x)) when mentions x -> Lit value
        | Add (a, b) -> Add (f a, f b) | Sub (a, b) -> Sub (f a, f b) | Mul (a, b) -> Mul (f a, f b)
        | e -> e in
      (map_idx_prog (fun e -> if mentions e then fold (f e) else e) body, 1, true) in
    let mutate = Sys.getenv_opt "SYSC_SPLIT_MUTATE" <> None in
    let try_at ((b, ceil) as cand) =
      (* lo <= b <= hi: by Sysc_prove alone (a breakpoint `a - k` is a truncated subtraction,
         which it splits by cases); a ceiling not proved in range is clipped (`cut_point`) *)
      let point = if mutate then Some (fold (Add (b, Lit 1))) else cut_point lo hi cand in
      if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
        Printf.eprintf "[split] loop %s in [%s, %s): breakpoint %s, in range %b\n%!" v (pp lo) (pp hi)
          (pp (Option.value ~default:b point)) (point <> None);
      match point with
      | None -> None
      | Some b ->
        let b1, n1, ok1 = if mutate then forced 1 else piece ?ceil:(Option.map (fun c -> (true, c)) ceil) lo b
        and b2, n2, ok2 = if mutate then forced 0 else piece ?ceil:(Option.map (fun c -> (false, c)) ceil) b hi in
        if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
          Printf.eprintf "[split]   decided %d (second proof %b) below, %d (%b) from it on\n%!" n1 ok1 n2 ok2;
        if n1 = 0 || n2 = 0 then None
        else if not (ok1 && ok2) then (incr presence_split_refused; None)
        else begin
          let tag = Printf.sprintf "#split%d" (!presence_splits + 1) in
          let p1 = prune (unroll_small (For (v, lo, b, b1))) and p2 = prune (unroll_small (For (v, b, hi, b2))) in
          (* a group is defined once per unit: the second copy's are renamed when both remain *)
          let p2 = if p1 <> Skip && p2 <> Skip && defines body
            then rename_groups (fun g -> if defines_group g body then g ^ tag else g) p2 else p2 in
          let cut = seq_all [ p1; p2 ] in
          (* the translation check: the same work before and after *)
          if same_census (For (v, lo, hi, body)) cut then (incr presence_splits; Some cut)
          else (incr presence_split_refused; None)
        end in
    List.fold_left (fun acc c -> match acc with Some _ -> acc | None -> try_at c) None cands
  end

and defines_group (g : string) (p : prog) : bool =
  fold_prog (fun acc -> function Def (h, _, _) | IDef (h, _, _) when h = g -> true | _ -> acc) false p

(* Optimization `distance-loops` (design 4.6a, S4).  A nest

     for olo <= t < ohi:   ... ; for lo <= v < t + k: B(t, v) ; ...

   whose inner trips call word walks at the distance `t + k - v + c` (a rotation of the inverse
   QFT: its word, hence its time and its ancillas, is a table value read at the distance) is
   rewritten so that the distance is the inner index.  With d the last distance at which a walk
   of B has a word (read from the walks' tables) and cut = max(olo, lo + d - k), the first outer
   index whose inner loop has at least d trips, and T = cut + t:

     for olo <= t < min(ohi, cut):   ... ; for lo <= v < t + k: B(t, v) ; ...        as it was
     for 0 <= t < ohi - cut:         ... ; for lo <= v < T + k - d: B(T, v)          far
                                           for 0 <= v < d: B(T, T + k - d + v) ; ... near

   The two outer loops run the same trips in the same order (olo <= cut, and the first ends
   where the second starts, or at ohi), and so do the far and the near loop (lo <= T + k - d
   where T >= cut): the program is the same for any d, which only decides the cost.  In the near
   loop the distance is `d + c - v`, free of the outer index: the loop's trip count, steps and
   offsets are the same at every outer trip, so a reader of the listing (the resource VM) takes
   the second outer loop as one range instead of one trip at a time.

   In the far loop a call of an empty walk is then written at the walk's first empty index: a
   walk is a unit whose body is one loop of `T[e]` trips; where e >= K at every trip of the far
   loop and every entry of the table T from K on is zero, `walk(e, ...)` and `walk(K, ...)` are
   both the loop of no trips.  The call stays (the listing still runs one walk per rotation of
   the .qec, which L2 counts), but its time and its ancillas no longer read a table at an index
   that changes with the trip.  (Textbook Shor's inverse QFT at n = 4096: 8,264,145 of its
   8,386,560 rotation pairs are such calls.)  K is an index of T; the original index can lie
   beyond T's length, where a reader of the listing refuses the read (the VM: TABLE_BOUNDS).
   The rewritten call does not read there: wherever the original listing is accepted the two
   are the same program, and the rewrite can only remove that refusal.  (In `qftInv` the
   refusal stays in fact: the gadget's header keeps the .qec's `tablemax(synthBits, n - 1 + 3)`,
   which the same reader refuses past the table, so the accepted valuations are the same.)

   Checked in the pass: the near loop's fact (the inner loop has at least d trips in the second
   outer loop) and each rewritten call's `e >= K` are decided by Sysc_lin and proved again by
   Sysc_prove (for a cut that is not a literal, see `cut_by_distance`); the work census of the cut nest equals the original's; the zeros are read from
   the table.  Nothing after P2 re-derives it (C2 ran before; K4-K6 compare from this pass's
   output on). *)
let distance_cuts = ref 0
let distance_refused = ref 0
let distance_empty_calls = ref 0
(* the units in which a nest was cut (the driver records them: a later pass may treat the
   loops that call such a unit) *)
let distance_units : string list ref = ref []

(* SYSC_DISTANCE_KEEP_FAR=1 (a control): the far loops keep their calls as they are, so the
   output is the cut alone *)
let keep_far () = Sys.getenv_opt "SYSC_DISTANCE_KEEP_FAR" = Some "1"

(* A word walk: a unit whose body is one loop of `T[f]` trips, f a formal and T a listing table.
   The position of f among the formals, and K: every entry of T from K on is zero (K is an
   index of T: a table whose last entry is not zero has no empty walk). *)
let walk_of (callee : string -> (string list * prog) option) (g : string) : (int * int) option =
  match callee g with
  | None -> None
  | Some (formals, body) ->
      (match items body with
       | [ For (_, Lit 0, Arr (t, Var f), _) ] ->
           let rec pos i = function [] -> None | x :: r -> if x = f then Some i else pos (i + 1) r in
           (match Hashtbl.find_opt Sys_ast.listing_tables t, pos 0 formals with
            | Some entries, Some k ->
                let last = ref (-1) in
                Array.iteri (fun i x -> if x <> 0 then last := i) entries;
                if !last + 1 < Array.length entries then Some (k, !last + 1) else None
            | _ -> None)
       | _ -> None)

(* The unit's carried preconditions as a context of the second prover. *)
(* An index as the linear expression it equals under the facts in force, when its exact form
   reads variables only: `(30 + t) - (t + v) + 2` is `32 - v` where v <= 29. *)
let linear_opt (e : idx) : idx option =
  let plain a = a <> "" && not (String.contains a '(') in
  match Sysc_lin.form_of e with
  | terms, c when List.for_all (fun (a, _) -> plain a) terms ->
      let side sign =
        let ts = List.filter_map (fun (a, k) ->
          if k * sign > 0 then Some (if abs k = 1 then Var a else Mul (Lit (abs k), Var a)) else None) terms in
        let ts = if c * sign > 0 then ts @ [ Lit (abs c) ] else ts in
        match ts with [] -> None | x :: r -> Some (List.fold_left (fun acc y -> Add (acc, y)) x r) in
      (match side 1, side (-1) with
       | None, None -> Some (Lit 0)
       | Some p, None -> Some (fold p)
       | Some p, Some n -> Some (fold (Sub (p, n)))
       | None, Some _ -> None)
  | _ -> None
  | exception _ -> None

let rec has_sub (e : idx) : bool = match e with
  | Sub _ -> true
  | Add (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> has_sub a || has_sub b
  | Arr (_, a) | TableMax (_, a) -> has_sub a
  | _ -> false

(* Every truncated subtraction that the facts make linear, written so. *)
let rec relinear (e : idx) : idx =
  if not (has_sub e) then e else
  match linear_opt e with
  | Some r -> r
  | None ->
      (match e with
       | Sub (a, b) -> fold (Sub (relinear a, relinear b))
       | Add (a, b) -> fold (Add (relinear a, relinear b))
       | Mul (a, b) -> fold (Mul (relinear a, relinear b))
       | Div (a, b) -> Div (relinear a, relinear b)
       | Mod (a, b) -> Mod (relinear a, relinear b)
       | Pow (a, b) -> Pow (relinear a, relinear b)
       | Arr (t, a) -> Arr (t, relinear a)
       | TableMax (t, a) -> TableMax (t, relinear a)
       | e -> e)

(* lo <= v <= hi - 1 as facts of Sysc_lin and as a context of Sysc_prove *)
let range_facts (v : string) (lo : idx) (hi : idx) : Sysc_lin.form list =
  let f = Sysc_lin.form_of in
  [ Sysc_lin.fsub (f (Var v)) (f lo)
  ; Sysc_lin.fadd (Sysc_lin.fsub (Sysc_lin.below_form hi) (f (Var v))) ([], -1) ]

let range_ctx (v : string) (lo : idx) (hi : idx) : Sysc_prove.ctx =
  let c0 = Sysc_prove.empty () in
  let pv = Sysc_prove.poly c0 (Var v) in
  let ctx = Sysc_prove.extend (Sysc_prove.extend (pre_ctx ()) (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
      (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1)) in
  match hi with
  | Sub (a, k) ->
      Sysc_prove.extend ctx (Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 (Add (Add (Var v, k), Lit 1))))
  | _ -> ctx

(* The last distance hi - v at which a walk called by the body has a word: over the calls of
   word walks whose counted formal is bound to `hi - v + c` (c a literal), the largest K - c - 1.
   None when the body holds no such call. *)
let inner_distance callee (v : string) (lo : idx) (hi : idx) (body : prog) : int option =
  let f = Sysc_lin.form_of in
  Sysc_lin.with_facts ~ge:(range_facts v lo hi) (fun () ->
    fold_prog (fun acc -> function
      | Call (g, args) ->
          (match walk_of callee g with
           | Some (k, zero_from) when k < List.length args ->
               (match (try Some (Sysc_lin.fsub (f (List.nth args k)) (Sysc_lin.fsub (f hi) (f (Var v))))
                       with _ -> None) with
                | Some ([], c) ->
                    let d = zero_from - c - 1 in
                    Some (match acc with Some x -> max x d | None -> d)
                | _ -> acc)
           | _ -> acc)
      | _ -> acc) None body)

(* The body of a loop over [lo, hi) with every call of a walk that is empty at every trip
   written at the walk's first empty index; the calls rewritten. *)
let empty_walks_at_first callee (v : string) (lo : idx) (hi : idx) (body : prog) : prog * int =
  let f = Sysc_lin.form_of in
  let ctx = range_ctx v lo hi in
  let count = ref 0 in
  let rec go (p : prog) : prog = match p with
    | Call (g, args) ->
        (match walk_of callee g with
         | Some (k, zero_from) when k < List.length args ->
             let a = List.nth args k in
             if fold a <> Lit zero_from
                && (try Sysc_lin.provable_ge (Sysc_lin.fsub (f a) ([], zero_from)) with _ -> false)
                && (try Sysc_prove.geq ~ctx a (Lit zero_from) with _ -> false)
             then (incr count; Call (g, List.mapi (fun i x -> if i = k then Lit zero_from else x) args))
             else p
         | _ -> p)
    | Seq _ -> seq_all (List.map go (items p))
    | Guard (bs, b) -> Guard (bs, go b)
    | GuardNot (bs, b) -> GuardNot (bs, go b)
    | p -> p in
  let body = Sysc_lin.with_facts ~ge:(range_facts v lo hi) (fun () -> go body) in
  (body, !count)

(* The inner loop `for lo <= v < hi: body` as its far and its near loop, where hi - lo >= d
   holds (the caller's fact, in force as facts of Sysc_lin): the trips below hi - d as they
   were, then the last d with the index counted from hi - d. *)
let cut_inner ~(tag : string) (v : string) (lo : idx) (hi : idx) (d : int) (body : prog) : prog * prog =
  let mentions e = List.mem v (expr_vars e) in
  let far_hi = match linear_opt (Sub (hi, Lit d)) with Some e -> e | None -> fold (Sub (hi, Lit d)) in
  let near_body = Sysc_lin.with_facts ~ge:[ ([ (v, -1) ], d - 1) ] (fun () ->
    map_idx_prog (fun e -> if mentions e then relinear e else e)
      (subst_prog [ (v, fold (Add (far_hi, Var v))) ] body)) in
  let near_body = if defines body
    then rename_groups (fun g -> if defines_group g body then g ^ tag else g) near_body else near_body in
  (For (v, lo, far_hi, body), For (v, Lit 0, Lit d, near_body))

(* `distance-loops`, the depth form.  A loop whose trips call word walks at its own
   index plus a literal,

     for lo <= v < hi:  B(v)          with a walk called at `v + c`

   (a semi-classical inverse QFT written over the depths of its rotations, `Rz(q, d)` for
   1 <= d < j % n + 1), is cut where every such call is empty.  With b = K - c the least index
   from which the call `v + c` reaches its walk's first empty index K (the largest over the
   calls) and B = max(lo, b), a literal:

     for lo <= v < min(hi, B):  B(v)                                          near, as it was
     for min(hi, B) <= v < hi:  B(v), each walk empty at every trip written at K      far

   The two loops run the same trips in the same order for every hi, and meet at min(hi, B),
   the bound by which the listing's census (L2, `Sysc_listing.range_pair`) joins two ranges of one
   loop.  Every far trip has v >= B (where hi <= B the far loop is empty), so a call is rewritten
   when its index is at least K over [B, hi).  In the far loop the calls no longer read the table
   at an index that moves with the trip: its trips are alike, and its span is its trip count
   times one trip.  Checked: each rewritten call's index (`empty_walks_at_first`: Sysc_lin and
   Sysc_prove), at least one call rewritten, and the work census of the two loops equal to the
   original's.  Counted in [depth_cuts]; a candidate not taken (B not a literal, a proof or the
   census) in [depth_refused]. *)
let depth_cuts = ref 0
let depth_refused = ref 0

(* The least index b from which every walk called at `v + c` is empty (b = K - c), over the
   body's calls; None when it calls none so. *)
let depth_bound callee (v : string) (body : prog) : int option =
  let f = Sysc_lin.form_of in
  fold_prog (fun acc -> function
    | Call (g, args) ->
        (match walk_of callee g with
         | Some (k, zero_from) when k < List.length args ->
             (match (try Some (Sysc_lin.fsub (f (List.nth args k)) (f (Var v))) with _ -> None) with
              | Some ([], c) -> let b = zero_from - c in Some (match acc with Some x -> max x b | None -> b)
              | _ -> acc)
         | _ -> acc)
    | _ -> acc) None body

let cut_by_depth callee (v : string) (lo : idx) (hi : idx) (body : prog) : prog option =
  let mentions e = List.mem v (expr_vars e) in
  if mentions lo || mentions hi then None else
  match depth_bound callee v body with
  | None -> None
  | Some b ->
      let bb = fold (Add (lo, Sub (Lit b, lo))) in          (* max lo b *)
      let near_hi = fold (Sub (hi, Sub (hi, bb))) in      (* min hi bb *)
      (match bb, fold (Sub (hi, bb)) with
       | _, Lit 0 -> None                                   (* the far loop has no trip *)
       | Lit _, _ ->
           let n = !depth_cuts + 1 in
           let far_body = if defines body
             then rename_groups (fun g -> if defines_group g body then Printf.sprintf "%s#depth%d" g n else g) body
             else body in
           let near = For (v, lo, near_hi, body) in
           if not (same_census (For (v, lo, hi, body)) (seq_all [ near; For (v, near_hi, hi, far_body) ])) then
             (incr depth_refused; None)
           else
             let fbody, rewritten = empty_walks_at_first callee v bb hi far_body in
             if rewritten = 0 || keep_far () then (incr depth_refused; None)
             else begin
               incr depth_cuts;
               distance_empty_calls := !distance_empty_calls + rewritten;
               Some (seq_all [ near; For (v, near_hi, hi, fbody) ])
             end
       | _ -> incr depth_refused; None)

let rec distance_loops (callee : string -> (string list * prog) option) (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map (distance_loops callee) (items p)))
  | For (t, olo, ohi, obody) ->
      let obody = distance_loops callee obody in
      (match cut_by_distance callee t olo ohi obody with
       | Some q -> q
       | None -> (match cut_by_depth callee t olo ohi obody with Some q -> q | None -> For (t, olo, ohi, obody)))
  | Guard (bs, body) -> Guard (bs, distance_loops callee body)
  | GuardNot (bs, body) -> GuardNot (bs, distance_loops callee body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, distance_loops callee a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

and cut_by_distance callee (t : string) (olo : idx) (ohi : idx) (obody : prog) : prog option =
  let mentions x e = List.mem x (expr_vars e) in
  let f = Sysc_lin.form_of in
  let its = items obody in
  (* an inner loop over [lo, t + k), lo and k free of both indices, with a distance d >= 1 *)
  let candidate (it : prog) = match it with
    | For (v, lo, hi, body)
      when v <> t && not (mentions v lo) && not (mentions v hi) && not (mentions t lo) && mentions t hi ->
        let k = fold (subst_idx [ (t, Lit 0) ] hi) in
        (match (try Some (Sysc_lin.fsub (f hi) (Sysc_lin.fadd (f (Var t)) (f k))) with _ -> None) with
         | Some ([], 0) ->
             (match inner_distance callee v lo hi body with
              | Some d when d >= 1 -> Some (v, lo, hi, k, body, d)
              | _ -> None)
         | _ -> None)
    | _ -> None in
  match List.filter_map (fun it -> Option.map (fun c -> (it, c)) (candidate it)) its with
  | [ (inner, (v, lo, hi, k, body, d)) ] when not (mentions t olo) && not (mentions t ohi) ->
      let cut = fold (Add (olo, Sub (fold (Sub (Add (lo, Lit d), k)), olo))) in   (* max olo (lo + d - k) *)
      let first_hi = fold (Sub (ohi, Sub (ohi, cut))) in                             (* min ohi cut *)
      let shifted = fold (Add (cut, Var t)) in
      let shift = subst_prog [ (t, shifted) ] in
      let hi' = fold (subst_idx [ (t, shifted) ] hi) in
      (* the inner loop has at least d trips at every trip of the second outer loop: proved by
         Sysc_prove, and decided again by Sysc_lin.  Where the cut is itself a truncated
         subtraction (lo or k not literal: a window `for w*(i0/w) <= v < t + i0`) Sysc_lin reads it
         as an atom and cannot decide; the second look is then that no sampled valuation
         violates the bound (as `presence-split` takes a breakpoint `a - k`), and the proved
         bound is given to Sysc_lin as a fact for the rest, which reads exact forms. *)
      let need = try Some (Sysc_lin.fsub (f hi') (Sysc_lin.fadd (f lo) ([], d))) with _ -> None in
      let by_lin = match need with Some g -> (try Sysc_lin.provable_ge g with _ -> false) | None -> false in
      let enough =
        (try Sysc_prove.geq ~ctx:(pre_ctx ()) hi' (Add (lo, Lit d)) with _ -> false)
        && (by_lin || Sysc_prove.sample_violation hi' (Add (lo, Lit d)) = None) in
      let under_need (k : unit -> prog option) : prog option = match need with
        | Some g when not by_lin -> Sysc_lin.with_facts ~ge:[ g ] k
        | _ -> k () in
      if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
        Printf.eprintf "[distance] loop %s in [%s, %s) over %s in [%s, %s): distance %d, cut at %s, at least %d inner trips after it %b
%!"
          v (pp lo) (pp hi) t (pp olo) (pp ohi) d (pp cut) d enough;
      if not enough then (incr distance_refused; None) else under_need @@ fun () -> begin
        let n = !distance_cuts + 1 in
        let far, near = cut_inner ~tag:(Printf.sprintf "#near%d" n) v lo hi' d (shift body) in
        let second (far : prog) =
          let b = seq_all (List.concat_map (fun it -> if it == inner then [ far; near ] else [ shift it ]) its) in
          let b = if defines obody
            then rename_groups (fun g -> if defines_group g obody then Printf.sprintf "%s#dist%d" g n else g) b
            else b in
          For (t, Lit 0, fold (Sub (ohi, cut)), b) in
        let first = For (t, olo, first_hi, obody) in
        (* the translation check: the same work before and after the cut *)
        if not (same_census (For (t, olo, ohi, obody)) (seq_all [ first; second far ])) then
          (incr distance_refused; None)
        else begin
          incr distance_cuts;
          let far = if keep_far () then far else
            match far with
            | For (_, flo, fhi, fbody) ->
                let b, rewritten = empty_walks_at_first callee v flo fhi fbody in
                distance_empty_calls := !distance_empty_calls + rewritten;
                For (v, flo, fhi, b)
            | _ -> far in
          Some (seq_all [ first; second far ])
        end
      end
  | _ -> None

(* Optimization `call-ranges` (design 4.6a, S5).  A loop whose body is one call

     for lo <= v < hi: call g(args(v))

   with lo the literal 0 is printed as consecutive loops over ranges of its index, at the literals
   0 < b1 < ... < bn:

     for 0 <= v < min(hi, b1) ; for min(hi, b1) <= v < min(hi, b2) ; ... ; for min(hi, bn) <= v < hi

   The ranges are consecutive and end at hi whatever hi is (min(hi, b) is nondecreasing in b and
   at most hi), so the trips and their order are the original's at every valuation: the cut
   points decide only the cost.  They are chosen where the callee changes its form with the
   argument (`distance-loops` gives a callee two outer loops of which one runs, by how far the
   trip is into its window; a wire pair that straddles two code blocks), so that a reader of the
   listing meets, on each printed range, a callee whose loop bounds and block indices have one
   value: the resource VM then walks the callee once per range.  A point chosen badly costs a
   looser bound in that reader, never a different program.

   Checked in the pass: each bound is at most the next (Sysc_prove, a truncated subtraction split
   by cases) and the work census of the ranges equals the loop's. *)
let range_cuts = ref 0
let range_refused = ref 0

let cut_ranges (points : int list) (p : prog) : prog option =
  match p with
  (* a loop from 0: L2 joins the ranges back into the one loop only then
     (`Sysc_listing.range_pair` proves the bounds in order without a context) *)
  | For (v, (Lit 0 as l), hi, (Call _ as body)) when not (List.mem v (expr_vars hi)) ->
      let lo = 0 in
      let points = List.sort_uniq compare (List.filter (fun b -> b > lo) points) in
      if points = [] then None else begin
        let clip b = fold (Sub (hi, Sub (hi, Lit b))) in                 (* min hi b *)
        let bounds = (l :: List.map clip points) @ [ hi ] in
        let rec pairs = function a :: (b :: _ as r) -> (a, b) :: pairs r | _ -> [] in
        (* every bound but the first is min(hi, b) or hi: at most hi; the first is the literal lo *)
        let ordered = List.for_all (fun (a, b) ->
          a == l || (try Sysc_prove.geq b a with _ -> false)) (pairs bounds) in
        let cut = seq_all (List.map (fun (a, b) -> For (v, a, b, body)) (pairs bounds)) in
        if ordered && same_census p cut then (incr range_cuts; Some cut)
        else (incr range_refused; None)
      end
  | _ -> None

(* Where `call-ranges` cuts: the points, found at the parameter point.

   What a reader of the listing needs on one printed range is a callee that does the same thing at
   every trip, up to what is affine in the index: the same loops running, the same words walked,
   the same code blocks touched.  The values that decide this are few kinds of subterm of the
   callee's indices (`regime_terms`): a quotient by a literal (a block index), a table entry or
   prefix maximum (a word's length, its items), and of every loop whether it runs a trip.
   A unit's `regime` is the list of these values over its formals, each with the loops of the
   unit it is read under; a call's is its callee's at the arguments.

   For a loop of one call the values are evaluated at every value of the loop's index (the
   parameter point gives the numbers; a loop a value is read under is enumerated), and the loop
   is cut where one of the callee's own loops starts or stops running, and at the first and the
   last index of every stretch in which the list of values changes at each index.  Only a value that reads the index counts: one
   that reads it directly, or under a loop of a literal number of trips whose range moves with
   the index.  (A loop whose trip count grows with the index, such as the far loop of
   `distance-loops`, touches the same blocks at the same trips whatever the index; it is not a
   change of form.)  A value that cannot be evaluated, or is read at too many trips, is not a
   reason to refuse: the first is left out, the second makes its trip a range of its own.

   None of this is checked, and none needs to be: `cut_ranges` prints the same program for any
   points.  A point missed or one too many costs the listing's reader a looser bound or a few
   more ranges. *)
type regime_atom =
  { binders : (string * idx * idx) list   (* the loops whose index the value reads, outermost first *)
  ; guards : (idx * idx) list             (* the ranges of the other loops it stands in: it is read
                                             only where each of them runs a trip *)
  ; value : idx
  ; count : bool }                        (* a loop's trip count: read as none or some *)

exception Regime_limit
let regime_limit = 20_000        (* values of one unit *)
let regime_enum = 4096           (* evaluations of one value at one trip *)
let regime_budget = 20_000_000   (* evaluations for one loop *)
let regime_spent = ref 0
let regime_counter = ref 0
let regime_memo : (string, regime_atom list option) Hashtbl.t = Hashtbl.create 64

let regime_terms (e : idx) : idx list =
  let seen = PhysNode.create 16 and out = ref [] in
  let rec go (e : idx) = match e with
    | Lit _ | Var _ -> ()
    | _ when PhysNode.mem seen e -> ()
    | _ ->
        PhysNode.replace seen e ();
        (match e with
         | Div (x, Lit g) when g >= 2 -> out := e :: !out; go x
         | Arr (_, j) -> out := e :: !out; go j
         | TableMax (_, b) -> out := e :: !out; go b
         | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> go a; go b
         | IfLt (a, b, c, d) -> go a; go b; go c; go d
         | RecBand (a, b, c) -> go a; go b; go c
         | Sum (_, n, _) -> go n
         | Lit _ | Var _ -> ()) in
  go e; !out

let op_indices (o : op) : idx list =
  let q = function QD e | QG (_, e) | QA e | QP e -> e in
  let b = function BQ (_, lo, n) | BI (_, lo, n) | BA (_, lo, n) -> [ lo; n ] | BS (_, i) -> [ i ] in
  match o with
  | G1 (_, x) -> [ q x ]
  | G2 (_, x, y) -> [ q x; q y ]
  | Meas (_, x, r) -> q x :: b r
  | Decode (r, bs, _) -> r :: List.concat_map b bs
  | Frame (bs, sites) -> List.concat_map b bs @ List.map (fun (x, _) -> q x) sites
  | Parity (_, n, _, _, d, bits) -> n :: bits :: b d
  | Magic (_, out, work) -> List.map q out @ List.map q work
  | Rotate (_, e, mg, r, bits, sites) -> e :: mg :: r :: bits :: List.map (fun (x, _) -> q x) sites
  | Req _ | Rel _ -> []
  | Route qs -> List.map q qs
  | Premise (_, qs, bs) -> List.map q qs @ List.concat_map b bs
  | ReqA (x, n, _) | RelA (x, n, _) -> [ x; n ]

(* the names a value reads that are not its own loops' indices *)
let regime_free (a : regime_atom) : string list =
  let own = List.map (fun (v, _, _) -> v) a.binders in
  List.filter (fun x -> not (List.mem x own))
    (List.concat_map expr_vars
       (a.value :: List.concat_map (fun (_, l, h) -> [ l; h ]) a.binders
        @ List.concat_map (fun (l, h) -> [ l; h ]) a.guards))

let regime_dedupe (atoms : regime_atom list) : regime_atom list =
  let seen = Hashtbl.create 64 in
  let kept = List.filter (fun a ->
    if Hashtbl.mem seen a then false else (Hashtbl.replace seen a (); true)) atoms in
  if List.length kept > regime_limit then raise Regime_limit;
  kept

let rec regime_of_prog (callee : string -> (string list * prog) option) (p : prog) : regime_atom list =
  let plain e = List.map (fun t -> { binders = []; guards = []; value = t; count = false }) (regime_terms e) in
  match p with
  | Skip | Def _ | IDef _ -> []
  | Op o -> List.concat_map plain (op_indices o)
  | Seq _ ->
      (* in constant stack: a sequence can hold hundreds of thousands of statements *)
      regime_dedupe (List.fold_left (fun acc it -> List.rev_append (regime_of_prog callee it) acc) [] (items p))
  | Guard (_, b) | GuardNot (_, b) -> regime_of_prog callee b
  | Cases (sel, arms) ->
      regime_dedupe
        (plain sel
         @ (match sel with
            | Sub (Lit 1, Sub (Lit 1, _)) -> [ { binders = []; guards = []; value = sel; count = false } ]
            | _ -> [])
         @ List.concat_map (fun (_, a) -> regime_of_prog callee a) arms)
  | Call (g, args) ->
      List.concat_map plain args
      @ (match regime_of_unit callee g with
         | Some (formals, atoms) when List.length formals = List.length args ->
             let env = List.combine formals args in
             let s e = fold (subst_idx env e) in
             List.map (fun a ->
               { a with binders = List.map (fun (v, lo, hi) -> (v, s lo, s hi)) a.binders
                      ; guards = List.map (fun (lo, hi) -> (s lo, s hi)) a.guards
                      ; value = s a.value }) atoms
         | _ -> [])
  | For (v, lo, hi, b) ->
      incr regime_counter;
      let v' = Printf.sprintf "rv_rg%d" !regime_counter in
      let s e = if List.mem v (expr_vars e) then fold (subst_idx [ (v, Var v') ] e) else e in
      (* a value inside the loop is read only where the loop runs: under the loop's index when
         it (or a range it stands in) reads the index, else under the loop's range alone *)
      let inner = List.map (fun a ->
        let a = { a with binders = List.map (fun (w, l, h) -> (w, s l, s h)) a.binders
                       ; guards = List.map (fun (l, h) -> (s l, s h)) a.guards; value = s a.value } in
        let reads = List.exists (fun e -> List.mem v' (expr_vars e))
            (a.value :: List.concat_map (fun (_, l, h) -> [ l; h ]) a.binders
             @ List.concat_map (fun (l, h) -> [ l; h ]) a.guards) in
        if reads then { a with binders = (v', lo, hi) :: a.binders }
        else { a with guards = (lo, hi) :: a.guards }) (regime_of_prog callee b) in
      regime_dedupe
        ({ binders = []; guards = []; value = fold (Sub (hi, lo)); count = true } :: (plain lo @ plain hi @ inner))

(* a unit's values that read a formal (any other is the same at every call) *)
and regime_of_unit callee (g : string) : (string list * regime_atom list) option =
  match callee g with
  | None -> None
  | Some (formals, body) ->
      (match Hashtbl.find_opt regime_memo g with
       | Some (Some atoms) -> Some (formals, atoms)
       | Some None -> None     (* a call of the unit inside itself, or a unit over the limit *)
       | None ->
           Hashtbl.replace regime_memo g None;
           (match regime_of_prog callee body with
            | atoms ->
                let atoms = List.filter (fun a ->
                  List.exists (fun x -> List.mem x formals) (regime_free a)) atoms in
                Hashtbl.replace regime_memo g (Some atoms); Some (formals, atoms)
            | exception Regime_limit -> None))

(* The values of one atom at an environment: the loops whose index it reads enumerated, each
   range's trip count first; nothing where a loop it stands in runs no trip (a range is looked at
   as soon as the indices it reads have values, so an empty one costs one evaluation).  None:
   read at more than `regime_enum` trips. *)
let regime_value (env : string -> int) (a : regime_atom) : int list option =
  let out = ref [] and n = ref 0 in
  let exception Many in
  let names = List.map (fun (v, _, _) -> v) a.binders in
  (* a range's level: how many of the leading indices must have a value before it can be read *)
  let level (lo, hi) =
    let vs = expr_vars lo @ expr_vars hi in
    snd (List.fold_left (fun (i, lv) x -> (i + 1, if List.mem x vs then i + 1 else lv)) (0, 0) names) in
  let guards = List.map (fun g -> (level g, g)) a.guards in
  let runs env k = List.for_all (fun (lv, (lo, hi)) ->
    lv <> k || (try idx_eval env hi - idx_eval env lo >= 1 with _ -> true)) guards in
  let rec go env k binders =
    incr regime_spent; if !regime_spent > regime_budget then raise Regime_limit;
    if runs env k then match binders with
    | [] ->
        let x = (try idx_eval env a.value with _ -> -1) in
        out := (if a.count then min x 1 else x) :: !out
    | (v, lo, hi) :: rest ->
        (match (try Some (idx_eval env lo, idx_eval env hi) with _ -> None) with
         | None -> out := -2 :: !out
         | Some (l, h) ->
             out := max 0 (h - l) :: !out;
             if h - l > regime_enum then raise Many;
             for j = l to h - 1 do
               incr n; if !n > regime_enum then raise Many;
               go (fun x -> if x = v then j else env x) (k + 1) rest
             done) in
  try go env 0 a.binders; Some !out with Many -> None

(* The points at which `for lo <= v < hi: body` changes its form, hi and every name read at the
   numbers `env` gives.  [] when the loop is too long, a name has no number, or nothing reads v. *)
let regime_points (callee : string -> (string list * prog) option) (env : string -> int)
    (v : string) (lo : int) (hi : idx) (body : prog) : int list =
  match (try Some (idx_eval env hi) with _ -> None) with
  | Some top when top - lo >= 2 && top - lo <= 200_000 ->
      let reads_index (a : regime_atom) =
        List.mem v (expr_vars a.value)
        || List.exists (fun (w, l, h) ->
             List.mem w (expr_vars a.value)
             && (List.mem v (expr_vars l) || List.mem v (expr_vars h))
             && (match fold (Sub (h, l)) with Lit _ -> true | _ -> false)) a.binders in
      (match List.filter reads_index (regime_of_prog callee body) with
       | exception Regime_limit -> []
       | [] -> []
       | atoms ->
           regime_spent := 0;
           let atoms = Array.of_list atoms in
           let at k = Array.map (regime_value (fun x -> if x = v then k else env x)) atoms in
           (* SYSC_SPLIT_TRACE: how often each value changes or is read at too many trips *)
           let tracing = Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None in
           let changes = Array.make (Array.length atoms) 0 and many = Array.make (Array.length atoms) 0 in
           let report (found : int) =
             if tracing then begin
               Printf.eprintf "[ranges]   %d values read the index, %d points, %d evaluations
" (Array.length atoms) found !regime_spent;
               let order = List.sort (fun a b -> compare (changes.(b) + many.(b)) (changes.(a) + many.(a)))
                   (List.init (Array.length atoms) (fun j -> j)) in
               List.iteri (fun n j ->
                 if n < 24 && changes.(j) + many.(j) > 0 then
                   Printf.eprintf "[ranges]   changes %d, too many trips %d, under %d loops%s: %s
" changes.(j) many.(j)
                     (List.length atoms.(j).binders) (if atoms.(j).count then " (a trip count)" else "")
                     (let t = pp atoms.(j).value in if String.length t > 160 then String.sub t 0 160 ^ "..." else t)) order;
               prerr_string ""; flush stderr
             end in
           (try
              (* at index k: `moved`, some value differs from index k - 1 (one read at too many
                 trips counts as differing); `turned`, one of the callee's own loops starts or
                 stops running (a trip count read under no loop) *)
              let moved = Array.make (top + 1) false and turned = Array.make (top + 1) false in
              let prev = ref (at lo) in
              for k = lo + 1 to top - 1 do
                let cur = at k in
                Array.iteri (fun j c ->
                  match c, !prev.(j) with
                  | None, _ -> many.(j) <- many.(j) + 1; moved.(k) <- true
                  | _, None -> moved.(k) <- true
                  | Some x, Some y ->
                      if x <> y then begin
                        changes.(j) <- changes.(j) + 1; moved.(k) <- true;
                        if atoms.(j).count && atoms.(j).binders = [] then turned.(k) <- true
                      end) cur;
                prev := cur
              done;
              (* A stretch of indices at each of which something moves (the first trips of a
                 window, the trips whose wires straddle two blocks) is one range, from its first
                 index to its last: no two of its trips are alike, so a reader walks them one by
                 one whether they are printed as one range or as many, and every printed range is
                 a pair of address frames more for the allocation check to separate (126 ranges of
                 CainXu2026's transform: that check alone runs for over 12 minutes).  A turn is
                 always a cut: on a range across it a reader would charge both of the callee's
                 loops at every trip. *)
              let points = ref [] in
              for k = lo + 1 to top - 1 do
                if turned.(k) || (moved.(k) && not moved.(k - 1)) || (moved.(k) && not moved.(k + 1))
                then points := k :: !points
              done;
              report (List.length !points);
              if List.length !points > 1024 then [] else List.rev !points
            with Regime_limit -> report (-1); []))
  | _ -> []

(* Every loop among a unit's statements whose body is one call of a unit in `callees` (the units
   `distance-loops` cut: the ranges separate the forms it gave them), cut at the points
   `points_of` gives it. *)
let call_ranges ~(callees : string list) (points_of : string -> int -> idx -> prog -> int list) (p : prog) : prog =
  seq_all (List.map (fun it -> match it with
    | For (v, Lit lo, hi, (Call (g, _) as body)) when List.mem g callees ->
        (match points_of v lo hi body with
         | [] -> it
         | points -> (match cut_ranges points it with Some q -> q | None -> it))
    | _ -> it) (items p))

let rec peel_first (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map peel_first (items p)))
  | For (v, lo, hi, body) ->
      let body = peel_first body in
      let inner = symbolic_loops body in
      let first = monus_bounds (subst_prog [ (v, lo) ] body) in
      let rest = monus_bounds (subst_prog [ (v, fold (Add (Var v, Add (lo, Lit 1)))) ] body) in
      if inner > 0 && symbolic_loops first < inner && symbolic_loops rest < inner then begin
        incr peel_counter;
        let tag = Printf.sprintf "#peel%d" !peel_counter in
        let first = rename_groups (fun g -> if defines_group g body then g ^ tag else g) first in
        let g = Printf.sprintf "rv_peel%d" !peel_counter in
        seq_all
          [ For (g, Lit 0, fold (Sub (Lit 1, Sub (Lit 1, Sub (hi, lo)))), first)
          ; For (v, Lit 0, fold (Sub (hi, Add (lo, Lit 1))), rest) ]
      end else For (v, lo, hi, body)
  | Guard (bs, body) -> Guard (bs, peel_first body)
  | GuardNot (bs, body) -> GuardNot (bs, peel_first body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, peel_first a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p


(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_shared calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  peel_counter := 0;
  table_slots := 0;
  scaled_presences := false;
  presence_splits := 0;
  presence_split_refused := 0;
  distance_cuts := 0;
  distance_refused := 0;
  depth_cuts := 0;
  depth_refused := 0;
  distance_empty_calls := 0;
  distance_units := [];
  range_cuts := 0;
  range_refused := 0;
  regime_counter := 0;
  regime_spent := 0;
  Hashtbl.reset regime_memo;
  split_pre := []
