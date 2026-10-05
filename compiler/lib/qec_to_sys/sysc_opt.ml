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

and defines_group (g : string) (p : prog) : bool =
  fold_prog (fun acc -> function Def (h, _, _) | IDef (h, _, _) when h = g -> true | _ -> acc) false p
