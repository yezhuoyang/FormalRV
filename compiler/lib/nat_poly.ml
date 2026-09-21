(* nat_poly.ml — THE OCaml TWIN OF `FormalRV/Core/Symbolic/{NExpr,Poly}.lean`.

   docs/design/SYMBOLIC_ARITHMETIC_PLAN.md §3.6.  One shared index language (`nexpr`, the
   union of `gexpr` minus the record band and `idx`), the same sum-of-products normal form,
   the same total order, the same rules in the same order of application, and the same
   canonical re-spelling.  Nothing here is proved; the Lean side is, and the agreement test
   (`compiler/test/nat_poly_agreement.ml` + `scripts/CheckNatPolyAgreement.lean`) checks on the
   corpus that this file's canonical output has the SAME Lean normal form as its input and
   prints the SAME bytes as the Lean bridges.  A divergence is a bug HERE.

   [!] MIRROR, DO NOT IMPROVE.  Every function below is named after its Lean twin and follows
   its definition clause by clause — including the order of `match` arms, the `if p = q`
   structural-equality tests, and the fold directions — because the CANONICAL TEXT depends on
   all of them.  A rule that is added in Lean is added here with the same shape, never the
   other way round.

   Naturals are OCaml ints, checked: an overflow raises `Gexpr.Refused` where Lean would carry
   on with a bignum; the agreement test reports those rows as refused, never as agreed. *)

open Gexpr

type nexpr =
  | NVar of string
  | NLit of int
  | NAdd of nexpr * nexpr
  | NSub of nexpr * nexpr
  | NMul of nexpr * nexpr
  | NDiv of nexpr * nexpr
  | NPow of nexpr * nexpr
  | NMod of nexpr * nexpr
  | NArr of string * nexpr
  | NIfLt of nexpr * nexpr * nexpr * nexpr
  | NTableMax of string * nexpr
  | NSum of string * nexpr * nexpr

(* ── ℕ arithmetic, Lean's conventions ─────────────────────────────────────── *)

let nat_sub a b = if a >= b then a - b else 0
let nat_div a b = if b = 0 then 0 else a / b
let nat_mod a b = if b = 0 then a else a mod b
let nat n = if n < 0 then raise (Refused "negative natural") else n

(* ── §2 of NExpr.lean: the total structural order ─────────────────────────── *)

let rank = function
  | NVar _ -> 0 | NLit _ -> 1 | NAdd _ -> 2 | NSub _ -> 3 | NMul _ -> 4 | NDiv _ -> 5
  | NPow _ -> 6 | NMod _ -> 7 | NArr _ -> 8 | NIfLt _ -> 9 | NTableMax _ -> 10 | NSum _ -> 11

let then_cmp o next = if o = 0 then next () else o

let rec compare_nexpr (a : nexpr) (b : nexpr) : int =
  match a, b with
  | NVar s, NVar t -> compare s t
  | NLit n, NLit m -> compare n m
  | NAdd (a, b), NAdd (c, d) | NSub (a, b), NSub (c, d) | NMul (a, b), NMul (c, d)
  | NDiv (a, b), NDiv (c, d) | NPow (a, b), NPow (c, d) | NMod (a, b), NMod (c, d) ->
      then_cmp (compare_nexpr a c) (fun () -> compare_nexpr b d)
  | NArr (n, i), NArr (m, j) -> then_cmp (compare n m) (fun () -> compare_nexpr i j)
  | NIfLt (x, y, a, b), NIfLt (x', y', a', b') ->
      then_cmp (compare_nexpr x x') (fun () ->
        then_cmp (compare_nexpr y y') (fun () ->
          then_cmp (compare_nexpr a a') (fun () -> compare_nexpr b b')))
  | NTableMax (n, b), NTableMax (m, c) -> then_cmp (compare n m) (fun () -> compare_nexpr b c)
  | NSum (v, b, e), NSum (w, c, f) ->
      then_cmp (compare v w) (fun () ->
        then_cmp (compare_nexpr b c) (fun () -> compare_nexpr e f))
  | e, f -> compare (rank e) (rank f)

(* ── Poly.lean §1–§2 ──────────────────────────────────────────────────────── *)

type mono = (nexpr * int) list
type poly = (mono * int) list

let rec compare_mono (a : mono) (b : mono) : int =
  match a, b with
  | [], [] -> 0
  | [], _ :: _ -> -1
  | _ :: _, [] -> 1
  | (a, k) :: xs, (b, j) :: ys ->
      then_cmp (compare_nexpr a b) (fun () -> then_cmp (compare k j) (fun () -> compare_mono xs ys))

(* ── §3 monomials ─────────────────────────────────────────────────────────── *)

let rec scale_expr (c : int) : nexpr -> nexpr = function
  | NAdd (x, y) -> NAdd (scale_expr c x, scale_expr c y)
  | NLit n -> NLit (checked_mul c n)
  | NMul (NLit k, m) -> NMul (NLit (checked_mul c k), m)
  | e -> NMul (NLit c, e)

let merged_pow (a : nexpr) (m : int) : nexpr * int =
  match a with
  | NPow (base, ex) -> if m = 1 then (a, 1) else (NPow (base, scale_expr m ex), 1)
  | _ -> (a, m)

let rec insert_atom (a : nexpr) (k : int) : mono -> mono = function
  | [] -> [merged_pow a k]
  | (b, j) :: rest ->
      if a = b then begin
        match merged_pow b (j + k) with
        | (b', 1) -> if b' = b then (b, 1) :: rest else insert_atom b' 1 rest
        | (b', m) -> (b', m) :: rest
      end else if compare_nexpr a b < 0 then merged_pow a k :: (b, j) :: rest
      else (b, j) :: insert_atom a k rest

let mono_mul (m1 : mono) (m2 : mono) : mono =
  List.fold_left (fun acc (a, k) -> insert_atom a k acc) m2 m1

(* ── §4 terms and addition ────────────────────────────────────────────────── *)

let rec insert_term_pos (m : mono) (c : int) : poly -> poly = function
  | [] -> [(m, c)]
  | (m', c') :: rest ->
      if m = m' then (m', checked_add c' c) :: rest
      else if compare_mono m m' < 0 then (m, c) :: (m', c') :: rest
      else (m', c') :: insert_term_pos m c rest

let insert_term (m : mono) (c : int) (p : poly) : poly =
  if c = 0 then p else insert_term_pos m c p

let poly_add (p : poly) (q : poly) : poly =
  List.fold_left (fun acc (m, c) -> insert_term m c acc) q p

(* ── §5 multiplication ────────────────────────────────────────────────────── *)

let scale_mono (m : mono) (c : int) (q : poly) : poly =
  List.fold_left (fun acc (m', c') -> insert_term (mono_mul m m') (checked_mul c c') acc) [] q

let poly_mul (p : poly) (q : poly) : poly =
  List.fold_left (fun acc (m, c) -> poly_add acc (scale_mono m c q)) [] p

(* ── §6 constants, atoms, literal powers ──────────────────────────────────── *)

let poly_const (n : int) : poly = if n = 0 then [] else [([], n)]
let poly_atom (e : nexpr) : poly = [([(e, 1)], 1)]

let rec pow_nat (p : poly) (n : int) : poly =
  if n = 0 then [([], 1)] else poly_mul (pow_nat p (n - 1)) p

let is_const : poly -> int option = function
  | [] -> Some 0
  | [([], c)] -> Some c
  | _ -> None

let rec split_const : poly -> poly * int = function
  | [] -> ([], 0)
  | ([], c) :: rest -> let (r, k) = split_const rest in (r, checked_add c k)
  | t :: rest -> let (r, k) = split_const rest in (t :: r, k)

(* ── §7 back to an expression ─────────────────────────────────────────────── *)

let atom_expr (a : nexpr) (k : int) : nexpr =
  if k = 1 then a
  else match a with
    | NPow (base, ex) -> NPow (base, scale_expr k ex)
    | _ -> NPow (a, NLit k)

let rec mono_to_expr_aux (acc : nexpr) : mono -> nexpr = function
  | [] -> acc
  | (a, k) :: rest -> mono_to_expr_aux (NMul (acc, atom_expr a k)) rest

let mono_to_expr : mono -> nexpr = function
  | [] -> NLit 1
  | (a, k) :: rest -> mono_to_expr_aux (atom_expr a k) rest

let term_expr : mono * int -> nexpr = function
  | ([], c) -> NLit c
  | (m, 1) -> mono_to_expr m
  | (m, c) -> NMul (NLit c, mono_to_expr m)

let rec sum_exprs (acc : nexpr) : nexpr list -> nexpr = function
  | [] -> acc
  | t :: ts -> sum_exprs (NAdd (acc, t)) ts

let to_expr_terms (p : poly) : nexpr list =
  let (rest, c) = split_const p in
  List.map term_expr rest @ (if c = 0 then [] else [NLit c])

let poly_to_expr (p : poly) : nexpr =
  match to_expr_terms p with
  | [] -> NLit 0
  | t :: ts -> sum_exprs t ts

(* ── §8 cancellation ──────────────────────────────────────────────────────── *)

let rec take (m : mono) (c : int) : poly -> int * poly = function
  | [] -> (0, [])
  | (m', c') :: rest ->
      if m = m' then begin
        let k = min c c' in
        (k, if c' - k = 0 then rest else (m', c' - k) :: rest)
      end else begin
        let (k, r) = take m c rest in
        (k, (m', c') :: r)
      end

let rec cancel (p : poly) (q : poly) : poly * poly =
  match p with
  | [] -> ([], q)
  | (m, c) :: rest ->
      let (k, q1) = take m c q in
      let (p', q2) = cancel rest q1 in
      ((if c - k = 0 then p' else (m, c - k) :: p'), q2)

(* ── §9 the conservative order ────────────────────────────────────────────── *)

let poly_le (p : poly) (q : poly) : bool = fst (cancel p q) = []

(* ── §10 monus ────────────────────────────────────────────────────────────── *)

let sub_of (p' : poly) (q' : poly) : poly =
  match q' with
  | [] -> p'
  | _ ->
      match p' with
      | [] -> []
      | _ ->
          match is_const p', is_const q' with
          | Some a, Some b -> poly_const (nat_sub a b)
          | _ -> poly_atom (NSub (poly_to_expr p', poly_to_expr q'))

let sub_core (renorm : nexpr -> poly) (p' : poly) (q' : poly) : poly =
  match p' with
  | [([(NSub (x, y), 1)], 1)] ->
      let (a, b) = cancel (renorm x) (poly_add (renorm y) q') in
      sub_of a b
  | _ -> sub_of p' q'

let poly_sub_with (renorm : nexpr -> poly) (p : poly) (q : poly) : poly =
  let (a, b) = cancel p q in
  sub_core renorm a b

(* ── §11 division and remainder ───────────────────────────────────────────── *)

let div_all (k : int) (p : poly) : poly option =
  if List.for_all (fun (_, c) -> c mod k = 0) p then Some (List.map (fun (m, c) -> (m, c / k)) p)
  else None

let poly_div (p : poly) (q : poly) : poly =
  match is_const q with
  | Some 0 -> []
  | Some k1 ->
      begin match is_const p with
      | Some a -> poly_const (nat_div a k1)
      | None ->
          match div_all k1 p with
          | Some r -> r
          | None -> poly_atom (NDiv (poly_to_expr p, poly_to_expr q))
      end
  | None ->
      match p with
      | [] -> []
      | _ -> poly_atom (NDiv (poly_to_expr p, poly_to_expr q))

let poly_mod (p : poly) (q : poly) : poly =
  match is_const q with
  | Some 0 -> p
  | Some k1 ->
      begin match is_const p with
      | Some a -> poly_const (nat_mod a k1)
      | None ->
          match div_all k1 p with
          | Some _ -> []
          | None -> poly_atom (NMod (poly_to_expr p, poly_to_expr q))
      end
  | None ->
      match p with
      | [] -> []
      | _ -> poly_atom (NMod (poly_to_expr p, poly_to_expr q))

(* ── §12 powers ───────────────────────────────────────────────────────────── *)

let bare_pow : poly -> (nexpr * nexpr) option = function
  | [([(NPow (base, ex), 1)], 1)] -> Some (base, ex)
  | _ -> None

let poly_pow_const (p : poly) (n : int) : poly =
  match is_const p with
  | Some a -> poly_const (checked_pow a n)
  | None ->
      match bare_pow p with
      | Some (base, ex) -> if n = 0 then poly_const 1 else poly_atom (NPow (base, scale_expr n ex))
      | None -> if n <= 8 then pow_nat p n else poly_atom (NPow (poly_to_expr p, NLit n))

let pow_sym (p : poly) (qs : poly) (c : int) : poly =
  match bare_pow p with
  | Some (base, ex) ->
      let e = if c = 0 then NMul (ex, poly_to_expr qs)
              else NAdd (NMul (ex, poly_to_expr qs), scale_expr c ex) in
      poly_atom (NPow (base, e))
  | None ->
      if c = 0 then poly_atom (NPow (poly_to_expr p, poly_to_expr qs))
      else poly_mul (poly_pow_const p c) (poly_atom (NPow (poly_to_expr p, poly_to_expr qs)))

let poly_pow (p : poly) (q : poly) : poly =
  match is_const q with
  | Some n -> poly_pow_const p n
  | None -> let (qs, c) = split_const q in pow_sym p qs c

(* ── §13 the conditional ──────────────────────────────────────────────────── *)

let poly_if_lt (x : poly) (y : poly) (a : poly) (b : poly) : poly =
  if a = b then a
  else match is_const x, is_const y with
    | Some p, Some q -> if p < q then a else b
    | _ ->
        if poly_le y x then b
        else if poly_le (poly_add x (poly_const 1)) y then a
        else poly_atom (NIfLt (poly_to_expr x, poly_to_expr y, poly_to_expr a, poly_to_expr b))

(* ── §14 the normaliser ───────────────────────────────────────────────────── *)

let rec norm_step (renorm : nexpr -> poly) : nexpr -> poly = function
  | NVar s -> poly_atom (NVar s)
  | NLit n -> poly_const n
  | NAdd (a, b) -> poly_add (norm_step renorm a) (norm_step renorm b)
  | NSub (a, b) -> poly_sub_with renorm (norm_step renorm a) (norm_step renorm b)
  | NMul (a, b) -> poly_mul (norm_step renorm a) (norm_step renorm b)
  | NDiv (a, b) -> poly_div (norm_step renorm a) (norm_step renorm b)
  | NPow (a, b) -> poly_pow (norm_step renorm a) (norm_step renorm b)
  | NMod (a, b) -> poly_mod (norm_step renorm a) (norm_step renorm b)
  | NArr (name, i) -> poly_atom (NArr (name, poly_to_expr (norm_step renorm i)))
  | NIfLt (x, y, a, b) ->
      poly_if_lt (norm_step renorm x) (norm_step renorm y) (norm_step renorm a) (norm_step renorm b)
  | NTableMax (name, bound) -> poly_atom (NTableMax (name, poly_to_expr (norm_step renorm bound)))
  | NSum (v, bound, body) ->
      poly_atom (NSum (v, poly_to_expr (norm_step renorm bound), poly_to_expr (norm_step renorm body)))

let rec norm_f (f : int) : nexpr -> poly =
  if f = 0 then (fun e -> poly_atom e) else norm_step (norm_f (f - 1))

let rec size : nexpr -> int = function
  | NVar _ | NLit _ -> 1
  | NAdd (a, b) | NSub (a, b) | NMul (a, b) | NDiv (a, b) | NPow (a, b) | NMod (a, b) ->
      size a + size b + 1
  | NArr (_, i) -> size i + 1
  | NIfLt (x, y, a, b) -> size x + size y + size a + size b + 1
  | NTableMax (_, b) -> size b + 1
  | NSum (_, b, e) -> size b + size e + 1

let norm (e : nexpr) : poly = norm_f (size e) e

(* ── The bridges (plan §3.4), as the Lean modules NExprOfGExpr / NExprOfIdxExpr ── *)

let rec of_idx : idx -> nexpr = function
  | Lit n -> NLit (nat n)
  | Var s -> NVar s
  | Add (a, b) -> NAdd (of_idx a, of_idx b)
  | Sub (a, b) -> NSub (of_idx a, of_idx b)
  | Mul (a, b) -> NMul (of_idx a, of_idx b)
  | Pow (a, b) -> NPow (of_idx a, of_idx b)
  | Arr (n, i) -> NArr (n, of_idx i)
  | Div (a, b) -> NDiv (of_idx a, of_idx b)
  | Mod (a, b) -> NMod (of_idx a, of_idx b)
  | TableMax (n, b) -> NTableMax (n, of_idx b)

let rec to_idx : nexpr -> idx option = function
  | NVar s -> Some (Var s)
  | NLit n -> Some (Lit n)
  | NAdd (a, b) -> (match to_idx a, to_idx b with Some x, Some y -> Some (Add (x, y)) | _ -> None)
  | NSub (a, b) -> (match to_idx a, to_idx b with Some x, Some y -> Some (Sub (x, y)) | _ -> None)
  | NMul (a, b) -> (match to_idx a, to_idx b with Some x, Some y -> Some (Mul (x, y)) | _ -> None)
  | NDiv (a, b) -> (match to_idx a, to_idx b with Some x, Some y -> Some (Div (x, y)) | _ -> None)
  | NPow (a, b) -> (match to_idx a, to_idx b with Some x, Some y -> Some (Pow (x, y)) | _ -> None)
  | NMod (a, b) -> (match to_idx a, to_idx b with Some x, Some y -> Some (Mod (x, y)) | _ -> None)
  | NArr (n, i) -> (match to_idx i with Some x -> Some (Arr (n, x)) | None -> None)
  | NIfLt _ -> None
  | NTableMax (n, b) -> (match to_idx b with Some x -> Some (TableMax (n, x)) | None -> None)
  | NSum _ -> None

let rec of_gexpr : gexpr -> nexpr option = function
  | GVar s -> Some (NVar s)
  | GLit n -> Some (NLit (nat n))
  | GAdd (a, b) -> (match of_gexpr a, of_gexpr b with Some x, Some y -> Some (NAdd (x, y)) | _ -> None)
  | GSub (a, b) -> (match of_gexpr a, of_gexpr b with Some x, Some y -> Some (NSub (x, y)) | _ -> None)
  | GMul (a, b) -> (match of_gexpr a, of_gexpr b with Some x, Some y -> Some (NMul (x, y)) | _ -> None)
  | GDiv (a, b) -> (match of_gexpr a, of_gexpr b with Some x, Some y -> Some (NDiv (x, y)) | _ -> None)
  | GPow (a, b) -> (match of_gexpr a, of_gexpr b with Some x, Some y -> Some (NPow (x, y)) | _ -> None)
  | GMod (a, b) -> (match of_gexpr a, of_gexpr b with Some x, Some y -> Some (NMod (x, y)) | _ -> None)
  | GIdx (n, i) -> (match of_gexpr i with Some x -> Some (NArr (n, x)) | None -> None)
  | GIfLt (x, y, a, b) ->
      (match of_gexpr x, of_gexpr y, of_gexpr a, of_gexpr b with
       | Some x', Some y', Some a', Some b' -> Some (NIfLt (x', y', a', b'))
       | _ -> None)
  | GRecBand _ -> None
  | GSum (v, bd, b) ->
      (match of_gexpr bd, of_gexpr b with Some x, Some y -> Some (NSum (v, x, y)) | _ -> None)

let rec to_gexpr : nexpr -> gexpr option = function
  | NVar s -> Some (GVar s)
  | NLit n -> Some (GLit n)
  | NAdd (a, b) -> (match to_gexpr a, to_gexpr b with Some x, Some y -> Some (GAdd (x, y)) | _ -> None)
  | NSub (a, b) -> (match to_gexpr a, to_gexpr b with Some x, Some y -> Some (GSub (x, y)) | _ -> None)
  | NMul (a, b) -> (match to_gexpr a, to_gexpr b with Some x, Some y -> Some (GMul (x, y)) | _ -> None)
  | NDiv (a, b) -> (match to_gexpr a, to_gexpr b with Some x, Some y -> Some (GDiv (x, y)) | _ -> None)
  | NPow (a, b) -> (match to_gexpr a, to_gexpr b with Some x, Some y -> Some (GPow (x, y)) | _ -> None)
  | NMod (a, b) -> (match to_gexpr a, to_gexpr b with Some x, Some y -> Some (GMod (x, y)) | _ -> None)
  | NArr (n, i) -> (match to_gexpr i with Some x -> Some (GIdx (n, x)) | None -> None)
  | NIfLt (x, y, a, b) ->
      (match to_gexpr x, to_gexpr y, to_gexpr a, to_gexpr b with
       | Some x', Some y', Some a', Some b' -> Some (GIfLt (x', y', a', b'))
       | _ -> None)
  | NTableMax _ -> None
  | NSum (v, bd, b) ->
      (match to_gexpr bd, to_gexpr b with Some x, Some y -> Some (GSum (v, x, y)) | _ -> None)

(** The canonical re-spelling of a `.qec`/`.sysprog` index — `IdxExpr.canon`. *)
let canon_idx (e : idx) : idx option = to_idx (poly_to_expr (norm (of_idx e)))

(** The canonical re-spelling of a `.prog`/`.qppm` expression — `GExpr.canon`.  ⚠ Lean's
    `GExpr.toN` refuses a bounded sum (no `NExpr.sum` image from `GExpr`, which has no sum
    constructor); the OCaml `GSum` IS carried, as an atom, so a resource column normalises. *)
let canon_gexpr (e : gexpr) : gexpr option =
  match of_gexpr e with
  | None -> None
  | Some n -> to_gexpr (poly_to_expr (norm n))

(** The printer hook: the canonical re-spelling, falling back to today's `Gexpr.norm` where an
    index has no image (it always has one — `to_idx` refuses only `ifLt` and `sum`, which
    `of_idx` never builds — but the fallback keeps the hook total). *)
let canon_norm (e : idx) : idx =
  match canon_idx e with Some c -> c | None -> Gexpr.norm e
