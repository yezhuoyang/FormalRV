(* Optional program transformations between C2 and P4 (docs/design/QEC_TO_SYS_PASSES.md
   §4.6a).  Each is selected by name and changes only cost, never semantics.

   `unroll-small`: a loop whose trip count is a literal n is replaced by its n bodies with
   the index substituted, when n = 1 (always: one copy, nothing grows), or when 1 < n <= 8,
   the body is at most 64 statements and defines no group (so no group is defined twice).
   A loop of more trips stays a loop even when its copies would be few statements: unrolled,
   its trips join their segment, and a segment over the pipeliner's item limit is no longer
   pipelined (GE2021's phase-up, 2026-10-01).  A loop of 0 trips is dropped.  P6 schedules every loop as a barrier; an
   unrolled body joins its segment, where the list scheduler overlaps independent work.
   C2 has already checked the templates; substitution does not change a template. *)

open Gexpr
open Sysc_ir

let unroll_limit = 8
let unroll_body = 64

(* Substitution of index variables in every expression of a program.  A loop binder
   (or a parity family binder) shadows the substitution of its own name. *)
let rec map_idx_prog (s : idx -> idx) (p : prog) : prog =
  let q = function
    | QD e -> QD (s e) | QG (g, e) -> QG (g, s e) | QA e -> QA (s e) | QP e -> QP (s e) in
  let b = function
    | BQ (k, lo, n) -> BQ (k, s lo, s n) | BI (g, lo, n) -> BI (g, s lo, s n)
    | BS (r, i) -> BS (r, s i) | BA (k, lo, n) -> BA (k, s lo, s n) in
  let op = function
    | G1 (g, x) -> G1 (g, q x)
    | G2 (g, x, y) -> G2 (g, q x, q y)
    | Meas (bs, x, r) -> Meas (bs, q x, b r)
    | Decode (r, bs) -> Decode (s r, List.map b bs)
    | Frame (bs, sites) -> Frame (List.map b bs, List.map (fun (x, a) -> (q x, a)) sites)
    | Parity (v, n, mask, bs, d, bits) -> Parity (v, s n, s mask, List.map b bs, b d, s bits)
    | Magic (k, out, work) -> Magic (k, List.map q out, List.map q work)
    | Rotate (neg, e, mg, r, bits, sites) ->
        Rotate (neg, s e, s mg, s r, s bits, List.map (fun (x, a) -> (q x, a)) sites)
    | (Req _ | Rel _) as o -> o
    | Route qs -> Route (List.map q qs)
    | ReqA (x, n, pt) -> ReqA (s x, s n, pt)
    | RelA (x, n, pt) -> RelA (s x, s n, pt) in
  match p with
  | Skip -> Skip
  | Op o -> Op (op o)
  | Seq _ -> seq_all (List.rev (List.rev_map (map_idx_prog s) (items p)))
  | For (v, lo, hi, body) -> For (v, s lo, s hi, map_idx_prog s body)
  | Guard (bs, body) -> Guard (List.map b bs, map_idx_prog s body)
  | Call (name, args) -> Call (name, List.map s args)
  | Cases (sel, arms) -> Cases (s sel, List.map (fun (j, a) -> (j, map_idx_prog s a)) arms)
  | Def (g, w, k) -> Def (g, s w, k)
  | IDef (g, w, k) -> IDef (g, s w, k)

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

let rec subst_prog (sub : (string * idx) list) (p : prog) : prog =
  if sub = [] then p else
  let s e = fold (subst_idx sub e) in
  let q = function
    | QD e -> QD (s e) | QG (g, e) -> QG (g, s e) | QA e -> QA (s e) | QP e -> QP (s e) in
  let b = function
    | BQ (k, lo, n) -> BQ (k, s lo, s n) | BI (g, lo, n) -> BI (g, s lo, s n)
    | BS (r, i) -> BS (r, s i) | BA (k, lo, n) -> BA (k, s lo, s n) in
  let op = function
    | G1 (g, x) -> G1 (g, q x)
    | G2 (g, x, y) -> G2 (g, q x, q y)
    | Meas (bs, x, r) -> Meas (bs, q x, b r)
    | Decode (r, bs) -> Decode (s r, List.map b bs)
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
    | ReqA (x, n, pt) -> ReqA (s x, s n, pt)
    | RelA (x, n, pt) -> RelA (s x, s n, pt) in
  match p with
  | Skip -> Skip
  | Op o -> Op (op o)
  | Seq _ -> seq_all (List.rev (List.rev_map (subst_prog sub) (items p)))
  | For (v, lo, hi, body) ->
      For (v, s lo, s hi, subst_prog (List.filter (fun (k, _) -> k <> v) sub) body)
  | Guard (bs, body) -> Guard (List.map b bs, subst_prog sub body)
  | Call (name, args) -> Call (name, List.map s args)
  | Cases (sel, arms) -> Cases (s sel, List.map (fun (j, a) -> (j, subst_prog sub a)) arms)
  | Def (g, w, k) -> Def (g, s w, k)
  | IDef (g, w, k) -> IDef (g, s w, k)

(* Rename quantum and record groups (`Def`/`IDef` names and their uses).  A use is also a
   group's base address `rv_base_g` in any index: a call argument (a round helper's frame, a
   ladder's check qubit), a loop bound, a selector.  Renaming the definitions and qubits
   without the bases left a peeled call naming the other copy's group (Gidney2025 with
   `peel-first`, refused by C4; design doc F26). *)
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
    | Decode (r, bs) -> Decode (r, List.map b bs)
    | Frame (bs, sites) -> Frame (List.map b bs, List.map (fun (x, a) -> (q x, a)) sites)
    | Parity (v, n, mask, bs, d, bits) -> Parity (v, n, mask, List.map b bs, b d, bits)
    | Magic (k, out, work) -> Magic (k, List.map q out, List.map q work)
    | Rotate (neg, e, mg, r, bits, sites) -> Rotate (neg, e, mg, r, bits, List.map (fun (x, a) -> (q x, a)) sites)
    | Req g -> Req (f g) | Rel g -> Rel (f g)
    | Route qs -> Route (List.map q qs)
    | (ReqA _ | RelA _) as o -> o in
  match p with
  | Skip -> Skip
  | Op o -> Op (op o)
  | Seq _ -> seq_all (List.rev (List.rev_map (rename_groups f) (items p)))
  | For (v, lo, hi, body) -> For (v, base lo, base hi, rename_groups f body)
  | Guard (bs, body) -> Guard (List.map b bs, rename_groups f body)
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
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, unroll_small a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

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

let rec monus_bounds (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.map monus_bounds (items p))
  | For (v, lo, hi, b) ->
      let lo = fold (monus lo) and hi = fold (monus hi) in
      (match fold (Sub (hi, lo)) with
       | Lit 0 -> Skip
       | _ -> For (v, lo, hi, monus_bounds b))
  | Guard (bs, b) -> Guard (bs, monus_bounds b)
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

(* The work of a statement, per kind (an operation's name, a call's callee; under a guard
   apart), as a symbolic count: a loop sums its body over its range, a dispatch on a presence
   counts arm 1 by the presence and arm 0 by its complement.  None when a dispatch is on
   anything else.  `presence-split` must keep it: compared before and after at sampled
   valuations (Sysc_prove.sample_violation, both ways), a translation check beside the proofs. *)
let census (p : prog) : (string * idx) list option =
  let depth = ref 0 in
  let add acc (k, e) = match List.assoc_opt k acc with
    | Some x -> (k, Add (x, e)) :: List.remove_assoc k acc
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
    | Guard (_, b) -> List.map (fun (k, e) -> (k ^ "@guard", e)) (go b)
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

let rec presence_split (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map presence_split (items p)))
  | For (v, lo, hi, body) ->
      let body = presence_split body in
      (match split_at_presence v lo hi body with Some q -> q | None -> For (v, lo, hi, body))
  | Guard (bs, body) -> Guard (bs, presence_split body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, presence_split a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

and split_at_presence (v : string) (lo : idx) (hi : idx) (body : prog) : prog option =
  let mentions e = List.mem v (expr_vars e) in
  if mentions lo || mentions hi || Sysc_ir.at_most_one lo hi then None else begin
    (* the breakpoints of the presences that read v *)
    let cands = ref [] in
    let add b = let b = fold b in if not (mentions b) && not (List.mem b !cands) then cands := b :: !cands in
    let affine e = (* e = v + k, k free of v *)
      match Sysc_lin.form_of e with
      | terms, _ when List.assoc_opt v terms = Some 1 ->
          let k = fold (subst_idx [ (v, Lit 0) ] e) in if mentions k then None else Some k
      | _ -> None
      | exception _ -> None in
    let rec breaks (x : idx) = match x with
      | Sub (a, e) when not (mentions a) && mentions e ->
          (match affine e with Some k -> add (Sub (a, k)) | None -> ())
      | Sub (e, a) when not (mentions a) && mentions e ->
          (match affine e with Some k -> add (Add (Sub (a, k), Lit 1)) | None -> breaks e)
      | Add (a, b) | Sub (a, b) | Mul (a, b) -> breaks a; breaks b
      | _ -> () in
    let rec scan (e : idx) = match e with
      | Sub (Lit 1, Sub (Lit 1, x)) when mentions x -> breaks x; scan x
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> scan a; scan b
      | _ -> () in
    ignore (map_idx_prog (fun e -> scan e; e) body);
    (* one piece: the body under lo' <= v <= hi' - 1, every decided subtraction and presence
       replaced; the replacements, for the second proof *)
    let piece lo' hi' =
      (* a bound that is a truncated subtraction a - k, in linear form: v >= a - k gives
         v + k >= a, and v <= (a - k) - 1 gives v + 1 + k <= a (then a - k >= 1 is exact) *)
      let f = Sysc_lin.form_of in
      let facts = [ Sysc_lin.fsub (f (Var v)) (f lo')
                  ; Sysc_lin.fadd (Sysc_lin.fsub (Sysc_lin.below_form hi') (f (Var v))) ([], -1) ]
                  @ (match lo' with
                     | Sub (a, k) -> [ Sysc_lin.fsub (Sysc_lin.fadd (f (Var v)) (f k)) (f a) ]
                     | _ -> [])
                  @ (match hi' with
                     | Sub (a, k) -> [ Sysc_lin.fadd (Sysc_lin.fsub (f a) (Sysc_lin.fadd (f (Var v)) (f k))) ([], -1) ]
                     | _ -> []) in
      let done_ = ref [] in
      let rec dec (e : idx) : idx = match e with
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
        | e -> e in
      let b' = Sysc_lin.with_facts ~ge:facts (fun () -> map_idx_prog (fun e -> if mentions e then dec e else e) body) in
      (* the second proof, by Sysc_prove under the same range *)
      let c0 = Sysc_prove.empty () in
      let pv = Sysc_prove.poly c0 (Var v) in
      let ctx = Sysc_prove.extend (Sysc_prove.extend c0 (Sysc_prove.psub pv (Sysc_prove.poly c0 lo')))
          (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi') pv) (Sysc_prove.pconst 1)) in
      (* with the unit's preconditions and the same linear readings of a truncated bound *)
      let more = !split_pre
                 @ (match lo' with Sub (a, k) -> [ (Add (Var v, k), a) ] | _ -> [])
                 @ (match hi' with Sub (a, k) -> [ (a, Add (Add (Var v, k), Lit 1)) ] | _ -> []) in
      let ctx = List.fold_left (fun c (x, y) ->
        Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y))) ctx more in
      let agreed = List.for_all (function
        | `Pos x -> (try Sysc_prove.geq ~ctx x (Lit 1) with _ -> false)
        | `Zero (a, b) -> (try Sysc_prove.geq ~ctx b a with _ -> false)) !done_ in
      (b', List.length !done_, agreed) in
    (* a loop that holds no operation, call or definition does nothing *)
    let rec prune (p : prog) : prog = match p with
      | Seq _ -> seq_all (List.map prune (items p))
      | For (w, l, h, b) ->
          (match fold (Sub (h, l)), prune b with
           | Lit 0, _ | _, Skip -> Skip
           | _, b -> For (w, l, h, b))
      | Guard (bs, b) -> (match prune b with Skip -> Skip | b -> Guard (bs, b))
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
    let try_at b =
      let b = if mutate then fold (Add (b, Lit 1)) else b in
      (* lo <= b <= hi: by Sysc_prove alone (a breakpoint `a - k` is a truncated subtraction,
         which it splits by cases) *)
      let in_range = mutate || (try Sysc_prove.geq b lo && Sysc_prove.geq hi b with _ -> false) in
      if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
        Printf.eprintf "[split] loop %s in [%s, %s): breakpoint %s, in range %b
%!" v (pp lo) (pp hi) (pp b) in_range;
      if not in_range then None else begin
        let b1, n1, ok1 = if mutate then forced 1 else piece lo b
        and b2, n2, ok2 = if mutate then forced 0 else piece b hi in
        if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
          Printf.eprintf "[split]   decided %d (second proof %b) below, %d (%b) from it on
%!" n1 ok1 n2 ok2;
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
        end
      end in
    List.fold_left (fun acc b -> match acc with Some _ -> acc | None -> try_at b) None (List.rev !cands)
  end

and defines_group (g : string) (p : prog) : bool =
  fold_prog (fun acc -> function Def (h, _, _) | IDef (h, _, _) when h = g -> true | _ -> acc) false p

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
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, peel_first a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

