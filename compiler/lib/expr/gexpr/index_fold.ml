(* Index expressions, folding: the rules at one node, and the normal form of a sum. *)

open Index_expr
open Index_memo

(* The folds of a pass, kept while it runs. *)
let fold_memo = FoldMemo.create 4096
let active_fold_memo = ref fold_memo
let fold_cache_enabled = ref false

(* A bounded owner retains immutable expression results and equality answers.
   Strong keys and pair comparisons are released on exit. No rewrite rule or
   arithmetic identity depends on these caches. *)
let physical_fold_memo = ref None

(* Occurrence answers depend only on immutable syntax and the variable name.
   Nested owners may share them; the outer owner drops every strong reference. *)
let active_mentions : (string, bool IndexNodes.t) Hashtbl.t option ref = ref None

let with_physical_fold_cache run =
  let previous = !physical_fold_memo
  and equality = !active_equality_memo
  and occurrences = !active_mentions in
  physical_fold_memo := Some (BoundedIndexMemo.create 4096);
  active_equality_memo := Some (IndexPairs.create 256);
  if Option.is_none occurrences then active_mentions := Some (Hashtbl.create 8);
  Fun.protect
    ~finally:(fun () ->
      physical_fold_memo := previous;
      active_equality_memo := equality;
      active_mentions := occurrences)
    run

let with_fold_cache run =
  let previous = !fold_cache_enabled in
  if not previous then FoldMemo.clear fold_memo;
  fold_cache_enabled := true;
  Fun.protect
    ~finally:(fun () ->
      fold_cache_enabled := previous;
      if not previous then FoldMemo.clear fold_memo)
    run

(* Join operands that have already been folded. Keeping this one copy of the Add
   rules lets schedule translation normalize a shared origin once, not per gate. *)
let add_normalized a b =
  match (a, b) with
  | Lit x, Lit y -> Lit (checked_add x y)
  | Lit 0, y | y, Lit 0 -> y
  | Add (x, Lit m), Lit n -> Add (x, Lit (checked_add m n))
  | Lit n, Add (x, Lit m) -> Add (x, Lit (checked_add m n))
  | a, b -> Add (a, b)

(* A natural that is at least 1 for every assignment, read off its syntax. *)
let rec never_zero (e : idx) : bool =
  match e with
  | Lit n -> n > 0
  | Pow (a, _) -> never_zero a
  | Mul (a, b) -> never_zero a && never_zero b
  | Add (a, b) -> never_zero a || never_zero b
  | _ -> false

(* The rules of `fold` at one node, its children folded by [f] (`fold` itself, or
   `fold_shared`, which keeps what is already folded). *)
let fold_node (f : idx -> idx) (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | Add (a, b) -> add_normalized (f a) (f b)
  | Sub (a, b) -> (
      match (f a, f b) with
      | Lit x, Lit y -> Lit (max 0 (x - y))
      | a', Lit 0 -> a'
      (* A trailing literal survives a subtraction: `(x + a) - b` is `x + (a - b)` when
         `a >= b`.  The `Add` branch above re-associates `(x + 7) + 1` into `x + 8` because
         these declarations exist to be read; this is the mirror case.  Without it a
         band index is emitted as `(rec + m + 3 - 2)*24` and stays that shape.

         It is not only cosmetic.  Terms of that form are what a gadget's `t_bits` is built
         from — an unrolled sum over patches, one term per logical qubit — and because
         `rec + m + 3 - 2` and `rec + m + 1` are different syntax, nothing downstream can see
         that two such terms share a monomial.  Folding here is what lets [collect_sum] collect.

         The guard `a >= b` is required, not defensive: subtraction is monus, so for `a < b`
         the value is `max 0 (x + a - b)`, which is not `x + (a - b)` for any natural `a - b`. *)
      | Add (x, Lit m), Lit n when m >= n -> if m = n then x else Add (x, Lit (m - n))
      (* Monus: `0 - x` is `0`, for every `x`.  Of the rules of this function it is
         the one whose absence costs most.

         `lt_i x y = 1 - (1 - (y - x))`, so `lt_i X 0` — "X < 0", legitimately always
         false — emits `1 - (1 - (0 - X))` and stays that size, carrying the whole of
         `X` in a subterm that is identically zero.  `eq_i X 0` is a product of two
         such brackets, which is how `.prog`'s `if C = 0` guards reach the artifact as
         `1 - (1 - (1 - (1 - (0 - X))))` nested six deep.  The encoding is correct (it
         is `PlacementLimit.lean` §1's, not one of the arrangements that only looks
         right); this rule is what simplifies it.

         Without it, `Shor` at d = 3 has 233 of these in the `.sysprog` and a longest
         emitted timestamp of 33 760 characters, which the serial clock then re-embeds
         in every later timestamp. *)
      | Lit 0, _ -> Lit 0
      (* Cancellation.  `(x + c) - x` is `c`, and without this rule a band
         width printed as `count=#ab + 5 - #ab` — arithmetically right and
         unreadable, which for an instruction whose whole job is to state a
         demand explicitly is a defect in the artifact, not in the arithmetic.
         Only syntactic equality: this is a printer-side simplification, not a
         normaliser, and it must never claim two different expressions are one. *)
      | Add (x, c), y when equal_shared x y -> c
      | Add (c, x), y when equal_shared x y -> c
      (* `(x + a) - (x + b)` is `a - b` — the shape a band width takes when both
         ends are offsets from one base.  Without the rule it prints as
         `#ab + 47 - (#ab + 42)`. *)
      | Add (x, a), Add (y, b) when equal_shared x y -> f (Sub (a, b))
      | Add (a, x), Add (b, y) when equal_shared x y -> f (Sub (a, b))
      (* The guard clamp is idempotent, and this rule collapses a nest of them.

         `1 - (1 - x)` is `min x 1` under truncated subtraction (see the `Sub` comment at the
         top of this file: both languages agree it is monus).  `min (min x 1) 1 = min x 1`, so
         the clamp is idempotent and a nest of them is one of them.

         `.prog`'s `if C = 0` guards lower to this shape, and every nesting level roughly
         doubles the subterm.  Without this rule, on `Shor` at d = 3 the idiom occurs
         233 times in the `.sysprog`, nested up to six deep on a single line, and the longest
         emitted timestamp is 33 760 characters.  The serial clock then re-embeds each of those
         trees in every later timestamp, so the cost is quadratic in ops, and a
         d = 27 lowering does not finish in 17 hours.

         It is a simplification, not a normaliser.  Like the cancellation rules above it fires
         on a syntactic shape and never claims two different expressions are one: `min x 1` and
         `min (min x 1) 1` are the same function, which is why this is sound rather than merely
         convenient.

         No `.qppm` of the corpus contains this idiom, so `prog_passes check` is
         unaffected; the rule changes `.qec` and `.sysprog` bytes only. *)
      | Lit 1, Sub (Lit 1, (Sub (Lit 1, Sub (Lit 1, _)) as inner)) -> inner
      | a', b' when equal_shared a' b' -> Lit 0
      | a', b' -> Sub (a', b'))
  | Mul (a, b) -> (
      match (f a, f b) with
      | Lit x, Lit y -> Lit (checked_mul x y)
      | Lit 0, _ | _, Lit 0 -> Lit 0
      | Lit 1, y | y, Lit 1 -> y
      | a', b' -> Mul (a', b'))
  | Pow (a, b) -> (
      match (f a, f b) with
      | Lit x, Lit y when !keep_wide_powers && x >= 2 && y >= 62 -> Pow (Lit x, Lit y)
      | Lit x, Lit y -> Lit (checked_pow x y)
      | a', Lit 1 -> a'
      | _, Lit 0 -> Lit 1
      | a', b' -> Pow (a', b'))
  | Div (a, b) -> (
      match (f a, f b) with
      | Lit x, Lit y when y <> 0 -> Lit (x / y)
      (* `0 / y` is 0 for a y that is never 0 (a nonzero literal, a power of one, a product of
         such, a sum with one): a rotation word 0's digit `0 / 32^k % 32` otherwise kept whole
         case trees alive (Beverland2022).  `0 / n` stays: n may be 0, which the evaluator refuses. *)
      | Lit 0, b' when never_zero b' -> Lit 0
      | a', Lit 1 -> a'
      | Lit x, (Add _ as b') when x >= 0 && x < max_int -> (
          (* A literal below an additive natural lower bound has quotient zero.
             Check every accepted term, including beneath monus: negative literals
             and unsupported constructors must not disappear behind the bound.
             Saturation is only a lower bound, never a wrapped arithmetic value.
             Fuel bounds the scan even when an additive DAG has shared children;
             exhaustion simply leaves the original division in place. *)
          let fuel = ref 128 in
          let rec lower = function
            | _ when !fuel = 0 -> None
            | term -> (
                decr fuel;
                match term with
                | Lit n when n >= 0 -> Some n
                | Var _ -> Some 0
                | Add (a, b) -> (
                    match (lower a, lower b) with
                    | Some m, Some n -> Some (if m > max_int - n then max_int else m + n)
                    | _ -> None)
                | Sub (a, b) -> ( match (lower a, lower b) with Some _, Some _ -> Some 0 | _ -> None)
                | _ -> None)
          in
          match lower b' with Some bound when x < bound -> Lit 0 | _ -> Div (Lit x, b'))
      | a', b' -> Div (a', b'))
  | Mod (a, b) -> (
      match (f a, f b) with
      | Lit x, Lit y when y <> 0 -> Lit (x mod y)
      | Lit 0, b' when never_zero b' -> Lit 0
      | _, Lit 1 -> Lit 0
      | a', b' -> Mod (a', b'))
  | Arr (nm, e) -> Arr (nm, f e)
  | TableMax (nm, e) -> ( match f e with Lit 0 -> Lit 0 | b -> TableMax (nm, b))
  | Sum (w, n, b) -> ( match f n with Lit 0 -> Lit 0 | n' -> Sum (w, n', f b))
  | IfLt _ | RecBand _ -> no_index_image e

let rec fold (e : idx) : idx =
  match !physical_fold_memo with
  | Some memo -> (
      match e with
      | Lit _ | Var _ -> e
      | _ -> (
          match BoundedIndexMemo.find_opt memo e with
          | Some result -> result
          | None ->
              let result = fold_uncached e in
              BoundedIndexMemo.add memo e result;
              BoundedIndexMemo.add memo result result;
              result))
  | None -> (
      if not !fold_cache_enabled then fold_uncached e
      else
        match e with
        | Lit _ | Var _ -> e
        | _ -> (
            match FoldMemo.find_opt !active_fold_memo e with
            | Some result -> result
            | None ->
                let result = fold_uncached e in
                (* Bound collision chains for independently allocated but syntactically identical
           source terms. Normalized outputs are themselves fixed points of these rules. *)
                if FoldMemo.length !active_fold_memo > 8192 then FoldMemo.clear !active_fold_memo;
                FoldMemo.replace !active_fold_memo e result;
                FoldMemo.replace !active_fold_memo result result;
                result))

and fold_uncached (e : idx) : idx = fold_node fold e

(* `fold`, sharing what is already folded.  `fold` builds every node again; this returns a node
   whose children fold to themselves and on which no rule fires as it is.  The result is the same
   expression as `fold`'s (the same rules, node by node), and an address `base + e` keeps its base
   shared with every other address that reads it (IonQ's P5: each placed address otherwise holds its
   own copy of a cursor of up to 128 terms).  A bounded memo of the nodes that fold to themselves, by
   identity, filled under one `wide-powers` setting and used by the main domain only. *)
let same_node (r : idx) (e : idx) : bool =
  match (r, e) with
  | Add (x, y), Add (a, b)
  | Sub (x, y), Sub (a, b)
  | Mul (x, y), Mul (a, b)
  | Pow (x, y), Pow (a, b)
  | Div (x, y), Div (a, b)
  | Mod (x, y), Mod (a, b) ->
      x == a && y == b
  | Arr (n, x), Arr (m, a) | TableMax (n, x), TableMax (m, a) -> String.equal n m && x == a
  | Sum (w, n, b), Sum (w', n', b') -> String.equal w w' && n == n' && b == b'
  | _ -> false

let shared_fold_memo : idx BoundedIndexMemo.t = BoundedIndexMemo.create 4096
let shared_fold_wide = ref false

let fold_shared (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | _ ->
      let main = Domain.is_main_domain () in
      if main && !shared_fold_wide <> !keep_wide_powers then begin
        BoundedIndexMemo.clear shared_fold_memo;
        shared_fold_wide := !keep_wide_powers
      end;
      (* The results of this call that the memo above does not hold, by identity: a node that folds
         to another node, and in a worker domain every node.  They are dropped when the call returns.
         Without them an operand shared by two parents is folded once per parent: a chain of n
         doublings `s = t + t` whose leaves fold takes 2^n steps (`bound_over` on 35 of them, test
         local_index_scaling). *)
      let in_call : idx IndexNodes.t option ref = ref None in
      let found e = match !in_call with None -> None | Some t -> IndexNodes.find_opt t e in
      let remember e r =
        let t =
          match !in_call with
          | Some t -> t
          | None ->
              let t = IndexNodes.create 16 in
              in_call := Some t;
              t
        in
        IndexNodes.replace t e r
      in
      let rec go e =
        match e with
        | Lit _ | Var _ -> e
        | _ -> (
            match if main then BoundedIndexMemo.find_opt shared_fold_memo e else None with
            | Some r -> r
            | None -> (
                match found e with
                | Some r -> r
                | None ->
                    let r = fold_node go e in
                    if not (same_node r e) then begin
                      remember e r;
                      r
                    end
                    else if not main then begin
                      remember e e;
                      e
                    end
                    else begin
                      (* only a node that folds to itself is kept: it is part of the expressions in
                         use, and a temporary node that folds to another is not held by the memo *)
                      if Hashtbl.length shared_fold_memo >= 1 lsl 16 then
                        BoundedIndexMemo.clear shared_fold_memo;
                      BoundedIndexMemo.add shared_fold_memo e e;
                      e
                    end))
      in
      go e

(** {b the add-spine normaliser} - flatten, sum the literals, rebuild.

    Without it the artifacts are unreadable and the reader cannot load them. A declared width prints as `48 +
    (3 + (96 + (6 + (144 + ...` for hundreds of terms; the longest single line in the corpus is then 565,635
    characters, and the whole `.qec` + `.sysprog` set is 152 MB. `QParamQEC/IdxRead.lean`'s `lexAux` recurses
    once per token, so reading one crashes Lean with a native stack overflow (exit 0xC0000409, a build failure
    with no file and no line).

    `fold` cannot do this and must not learn to. Its `Add` arm re-associates only a trailing literal (`(x + 7)
    \+ 1`), so a right-nested chain whose literals are interleaved with symbolic terms never collapses. But
    `Ppmc` prints through `fold`, and `prog_passes check` is 20 of 22 byte-identical against the Lean emitter
    \- a smarter shared `fold` changes all 20. So this lives apart and is used by the `.qec` and `.sysprog`
    printers only, where there is no byte-identity obligation and the artifacts are read by people.

    Only across `Add`. `Sub` here is truncated (`Lit (max 0 (x - y))`), so re-associating one is not sound:
    `(a - b) + c` and `a - (b - c)` differ whenever `b > a`. Every other constructor is walked, never
    reassociated.

    The symbolic terms are left-nested, which is also why the parentheses go: `pp_prec` prints an `Add`'s left
    argument at precedence 0, so `x + y + z` needs none while the right-nested `x + (y + z)` does. *)
let shared_normalizer () =
  (* Each Add node has a summary, rather than an expanded list of leaf occurrences.
     Summaries preserve first occurrence order and keep zero coefficients until the
     final rebuild. Other constructors remain opaque to collection, especially monus. *)
  let normalized = IndexNodes.create 64 and summaries = IndexNodes.create 64 in
  (* Canonical children make exact factor equality constant-time. Comparing
     shared clock factors recursively for every addend makes a modest DAG take
     minutes to normalize. This interns syntax only; no new identity is used. *)
  let module Canonical = Hashtbl.Make (struct
    type t = idx

    let hash = Hashtbl.hash

    let equal a b =
      a == b
      ||
      match (a, b) with
      | Lit x, Lit y -> x = y
      | Var x, Var y -> x = y
      | Add (a, b), Add (c, d)
      | Sub (a, b), Sub (c, d)
      | Mul (a, b), Mul (c, d)
      | Pow (a, b), Pow (c, d)
      | Div (a, b), Div (c, d)
      | Mod (a, b), Mod (c, d) ->
          a == c && b == d
      | Arr (n, a), Arr (m, b) | TableMax (n, a), TableMax (m, b) -> n = m && a == b
      | Sum (w, a, b), Sum (u, c, d) -> w = u && a == c && b == d
      | _ -> false
  end) in
  let canonical = Canonical.create 64 in
  let intern e =
    match Canonical.find_opt canonical e with
    | Some e -> e
    | None ->
        Canonical.add canonical e e;
        e
  in
  let add a b = intern (Add (a, b)) in
  let add_term terms (factor, coefficient) =
    let rec add = function
      | [] -> [ (factor, coefficient) ]
      | (other, k) :: rest when factor == other -> (other, checked_add k coefficient) :: rest
      | item :: rest -> item :: add rest
    in
    add terms
  in
  let rec go term =
    match IndexNodes.find_opt normalized term with
    | Some result -> result
    | None ->
        let result =
          match term with
          | Lit _ | Var _ -> term
          | Add _ -> (
              let literal, terms = summary term in
              let symbolic =
                List.filter_map
                  (fun (factor, k) ->
                    if k = 0 then None
                    else if k = 1 then Some factor
                    else Some (intern (Mul (factor, intern (Lit k)))))
                  terms
              in
              match (symbolic, literal) with
              | [], k -> Lit k
              | first :: rest, 0 -> List.fold_left add first rest
              | first :: rest, k -> add (List.fold_left add first rest) (intern (Lit k)))
          | Sub (a, b) -> Sub (go a, go b)
          | Mul (a, b) -> Mul (go a, go b)
          | Pow (a, b) -> Pow (go a, go b)
          | Div (a, b) -> Div (go a, go b)
          | Mod (a, b) -> Mod (go a, go b)
          | Arr (n, a) -> Arr (n, go a)
          | TableMax (n, a) -> TableMax (n, go a)
          | Sum (w, a, b) -> Sum (w, go a, go b)
          | IfLt _ | RecBand _ -> no_index_image term
        in
        let result = intern result in
        IndexNodes.add normalized term result;
        result
  and summary term =
    match IndexNodes.find_opt summaries term with
    | Some result -> result
    | None ->
        let result =
          match term with
          | Add (a, b) ->
              let left_literal, left_terms = summary a in
              let right_literal, right_terms = summary b in
              (checked_add left_literal right_literal, List.fold_left add_term left_terms right_terms)
          | _ -> (
              match go term with
              | Lit k -> (k, [])
              | Mul (a, Lit k) | Mul (Lit k, a) -> (0, [ (a, k) ])
              | factor -> (0, [ (factor, 1) ]))
        in
        IndexNodes.add summaries term result;
        result
  in
  go

let norm_shared e = (shared_normalizer ()) e

let rec norm_tree (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | Add _ -> (
      let rec spine (x : idx) (acc : idx list) : idx list =
        match x with Add (a, b) -> spine a (spine b acc) | _ -> norm_tree x :: acc
      in
      let ts = spine e [] in
      (* Like terms are collected, which is where the rest of the size is.
         Without collection `Shor.sysprog`'s worst line reads
             `(m - 1)*144 + (m - 1)*9 + (m - 1)*144 + ... + bits*1320 + bits*6504 + ...`
         - 40,303 `+` and 31,441 `*` in one line, over nine distinct names.  Summing
         literals alone leaves it at 449,698 characters because almost every term is a
         `Mul`, not a `Lit`.  `a*p + a*q = a*(p + q)` is distributivity over the
         naturals, so this is exact.
         Terms are grouped by syntactic equality of the symbolic factor, never by anything
           cleverer: `fold`'s own rule for this file is that a printer-side
           simplification "must never claim two different expressions are one".
         First-occurrence order is preserved, so the output is deterministic and a
           re-run of the compiler is byte-stable. *)
      let split (t : idx) : idx option * int =
        match t with
        | Lit k -> (None, k)
        | Mul (a, Lit k) -> (Some a, k)
        | Mul (Lit k, a) -> (Some a, k)
        | t -> (Some t, 1)
      in
      let lit = ref 0 and keys = ref [] in
      List.iter
        (fun t ->
          match split t with
          | None, k -> lit := checked_add !lit k
          | Some a, k -> (
              match List.find_opt (fun (a', _) -> equal_shared a' a) !keys with
              | Some (_, r) -> r := checked_add !r k
              | None -> keys := (a, ref k) :: !keys))
        ts;
      let sym =
        List.filter_map
          (fun (a, r) -> if !r = 0 then None else if !r = 1 then Some a else Some (Mul (a, Lit !r)))
          (List.rev !keys)
      in
      let k = !lit in
      match (sym, k) with
      | [], _ -> Lit k
      | t :: rest, 0 -> List.fold_left (fun a x -> Add (a, x)) t rest
      | t :: rest, _ -> Add (List.fold_left (fun a x -> Add (a, x)) t rest, Lit k))
  | Sub (a, b) -> Sub (norm_tree a, norm_tree b)
  | Mul (a, b) -> Mul (norm_tree a, norm_tree b)
  | Pow (a, b) -> Pow (norm_tree a, norm_tree b)
  | Div (a, b) -> Div (norm_tree a, norm_tree b)
  | Mod (a, b) -> Mod (norm_tree a, norm_tree b)
  | Arr (n, i) -> Arr (n, norm_tree i)
  | TableMax (n, i) -> TableMax (n, norm_tree i)
  | Sum (w, a, b) -> Sum (w, norm_tree a, norm_tree b)
  | IfLt _ | RecBand _ -> no_index_image e

(* Sharing summaries are profitable inside a gadget-lowering cache scope. Keep the
   streaming tree path for small general parsing and release-analysis expressions. *)
let norm e = if !fold_cache_enabled then norm_shared e else norm_tree e

(* Equality of natural sums is cancellative. Remove only syntactically equal
   addends, never subtrahends or multiplication factors (which may be zero).
   Callers fold the original operands first so this does not hide constant overflow. *)
let rec cancel_equal_addends left right =
  if equal_shared left right then (Lit 0, Lit 0)
  else
    match (left, right) with
    | Add (a, b), Add (c, d) when equal_shared a c -> cancel_equal_addends b d
    | Add (a, b), Add (c, d) when equal_shared a d -> cancel_equal_addends b c
    | Add (a, b), Add (c, d) when equal_shared b c -> cancel_equal_addends a d
    | Add (a, b), Add (c, d) when equal_shared b d -> cancel_equal_addends a c
    | Add (a, b), c when equal_shared a c -> cancel_equal_addends b (Lit 0)
    | Add (a, b), c when equal_shared b c -> cancel_equal_addends a (Lit 0)
    | a, Add (b, c) when equal_shared a b -> cancel_equal_addends (Lit 0) c
    | a, Add (b, c) when equal_shared a c -> cancel_equal_addends (Lit 0) b
    | _ -> (left, right)

(** [e] with every occurrence of the subexpression [part] as [by], folded. *)
let replace ~(part : idx) ~(by : idx) (e : idx) : idx =
  let rec go e =
    if equal_shared e part then by
    else
      match e with
      | Lit _ | Var _ | IfLt _ | RecBand _ -> e
      | Add (a, b) -> Add (go a, go b)
      | Sub (a, b) -> Sub (go a, go b)
      | Mul (a, b) -> Mul (go a, go b)
      | Pow (a, b) -> Pow (go a, go b)
      | Div (a, b) -> Div (go a, go b)
      | Mod (a, b) -> Mod (go a, go b)
      | Arr (t, i) -> Arr (t, go i)
      | TableMax (t, i) -> TableMax (t, go i)
      | Sum _ -> e
  in
  fold (go e)
