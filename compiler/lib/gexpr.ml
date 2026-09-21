(* Source and target parameter-index languages.

   The target supports literals, variables, addition, truncated subtraction,
   multiplication, powers, division, remainder, and array reads, matching the
   current Lean IdxExpr. Conditional expressions and all three predicates are
   translated using 0/1 Iverson brackets. Runtime record-band reads and bounded
   resource sums have no target index image and are refused by name.

   idx_eval is a witness/testing helper over OCaml machine integers. It raises on
   division or remainder by zero and refuses overflowing addition, multiplication,
   and powers. Lean's Nat evaluators instead define a / 0 = 0 and a % 0 = a.
   Arithmetic agreement requires natural inputs and nonzero divisors; overflow is
   an explicit refusal. Array elements are supplied through the witness environment.
*)

(* ── §1.  The source index language. ─────────────────────────────────────── *)

type gexpr =
  | GVar  of string
  | GLit  of int
  | GAdd  of gexpr * gexpr
  | GSub  of gexpr * gexpr          (* TRUNCATED (monus), both languages agree *)
  | GMul  of gexpr * gexpr
  | GDiv  of gexpr * gexpr          (* direct target arithmetic *)
  | GMod  of gexpr * gexpr          (* direct target arithmetic *)
  | GPow  of gexpr * gexpr
  | GIdx  of string * gexpr         (* array-valued parameter; translated to Arr *)
  | GIfLt of gexpr * gexpr * gexpr * gexpr   (* derived image, see §4 *)
  (* A RECORD BAND, READ AS A VALUE: `c[lo, hi)` / `c[lo, hi : s)` / `c[e]`, the LSB-first
     decoding of an already-written record (00_GRAMMAR.md §6-§7).  Mirrors the Lean
     `GExpr.recBand`, arm for arm, so the two languages stay one language.
     ⚠ NO IMAGE, and not because nobody got to it: the value is a decoded RUN-TIME REGISTER and
     `idx` is an algebra over PARAMETERS.  Refused by name in §5. *)
  | GRecBand of gexpr * gexpr * gexpr       (* lo, hi, stride — no image *)
  (* ★★★ **A BOUNDED SUM — `Σ v < e . body`, THE BINDER BOUND BY THE NODE.**
     [!!!] IT EXISTS BECAUSE `trips * body` IS NOT A LAW.  A loop's resource
       column is `Σ_{v=lo}^{hi-1} body(v)`, and multiplying is valid only when
       `body` does not mention `v`.  The corpus's columns did mention it:
       `70_Gidney2025`'s `gLoop1` declared `magicT: W1*((w1-1)*((2^i-1)*7)+…)`
       with `i` the INNER power-product binder, and `50_Shor`'s `qftInv` declared
       `magicT: n*(i*(tSynth[i-s+2]+…))` with BOTH `i` and `s` free — names the
       reader's own quantifiers then captured, so the declared count was a
       different number from the one the loop spends.
     ★ WHERE A BINDER-FREE CEILING EXISTS this arm is not used: `bound_over_e`
       closes `2^i` and `n/2^s` at their dominating endpoint and the column stays
       a product.  This is for the residue — an ARRAY-VALUED PARAMETER read at
       the binder (`tSynth[i-s+2]`), which no endpoint bounds and no ceiling this
       language can write dominates.
     ⚠ NO IMAGE IN `IdxExpr`, and deliberately: this arm reaches the `resource`
       and `ensures` COLUMNS only, never a wire index.  Refused by name in §5. *)
  (* ★ THE SPELLING IS THE ONE THE TREE ALREADY HAS.  `QParamSpec/QParamParser.lean`
     reads `Σ v < e . body` into `SExpr.sum` (with capture-aware substitution), the
     GE2021 corpus already writes `3*(Σ i < W . czMasked(…))` in a `resource` line,
     and the range is `[0, e)`.  ⚠ A `sum(v, lo, hi, e)` of my own would have been a
     second syntax for one idea AND would have carried COMMAS into a `.qppm`
     `resource` value, which `QParamPPM/File.lean` splits on without depth — a
     SILENT truncation to `sum(rv_i`.  So the range is normalised to `[0, hi-lo)`
     where the node is BUILT, and the printed form has no comma in it. *)
  | GSum of string * gexpr * gexpr        (* binder, bound, body — no image *)

type gpred =
  | PIsZero  of gexpr
  | PNonzero of gexpr
  | PTestBit of gexpr * gexpr       (* (e / 2^k) mod 2 = 1; translated to a bracket *)

(* The target parameter-index language. *)

(* Div and Mod represent floor division and remainder for natural inputs.
   Arr is a parameter-table read, supplied by the witness environment rather than
   invented by the compiler. Lean has the corresponding div, mod, and arr arms. *)
type idx =
  | Lit of int
  | Var of string
  | Add of idx * idx
  | Sub of idx * idx                (* TRUNCATED, exactly as GSub *)
  | Mul of idx * idx
  | Pow of idx * idx
  | Div of idx * idx                (* FLOOR division *)
  | Mod of idx * idx                (* remainder, `a - b*(a/b)` *)
  (* An array-valued PARAMETER read: `tSynth[j+1]`.  Uninterpreted - it is a name
     the source supplies and the compiler never invents a value for. *)
  | Arr of string * idx
  | TableMax of string * idx

exception Refused of string

(* Index arithmetic denotes naturals. Refuse a compile-time or witness calculation
   that cannot be represented; wrapping would change the circuit being emitted. *)
let checked_add x y =
  if x < 0 || y < 0 || x > max_int - y then
    raise (Refused "natural index addition overflow or negative operand");
  x + y

let checked_mul x y =
  if x < 0 || y < 0 || (y <> 0 && x > max_int / y) then
    raise (Refused "natural index multiplication overflow or negative operand");
  x * y

let checked_pow base exponent =
  if base < 0 || exponent < 0 then raise (Refused "negative natural index power");
  if exponent = 0 then 1 else if base = 0 then 0 else if base = 1 then 1 else
  let rec go acc k = if k = 0 then acc else go (checked_mul acc base) (k - 1) in
  go 1 exponent

(* ── §3.  Evaluation — for the witness points and for testing only. ───────── *)

let rec idx_eval (env : string -> int) : idx -> int = function
  | Lit n -> n
  | Var v -> env v
  | Add (a, b) -> checked_add (idx_eval env a) (idx_eval env b)
  | Sub (a, b) -> max 0 (idx_eval env a - idx_eval env b)   (* MONUS *)
  | Mul (a, b) -> checked_mul (idx_eval env a) (idx_eval env b)
  | Pow (a, b) ->
      checked_pow (idx_eval env a) (idx_eval env b)
  | Div (a, b) ->
      let x = idx_eval env a and y = idx_eval env b in
      if y = 0 then failwith "index division by zero" else x / y
  | Mod (a, b) ->
      let x = idx_eval env a and y = idx_eval env b in
      if y = 0 then failwith "index remainder by zero" else x mod y
  (* ★ KEYED BY THE PRINTED ELEMENT, so a witness can bind `tSynth[2]` and an
     unbound one raises exactly as an unbound scalar does - the checkers already
     report that as an aborted walk rather than collecting fewer sites. *)
  | Arr (nm, e) -> env (Printf.sprintf "%s[%d]" nm (idx_eval env e))
  | TableMax (nm, bound) ->
      let upper = idx_eval env bound in
      let rec go i acc = if i >= upper then acc else
        go (i+1) (max acc (env (Printf.sprintf "%s[%d]" nm i))) in
      go 0 0

(* ── §4.  Iverson brackets, built from lit/add/sub/mul ALONE.

   ltI x y = 1 - (1 - (y - x)).  Under monus `1 - k` is in {0,1} ALWAYS, so
   this is 1 exactly when x < y and 0 otherwise — structurally, for every pair.

   ⚠ THE NAIVE INDICATOR DOES NOT WORK.  `[i >= n] = (i-(n-1)) - (i-n)` is the
     encoding PlacementLimit.lean §1 refutes; it is wrong already at n = 0.
     `ltI` is not one of several arrangements of monus that happen to work.  ── *)

let one = Lit 1

(** `1` iff `x < y`. *)
let lt_i (x : idx) (y : idx) : idx = Sub (one, Sub (one, Sub (y, x)))

(** `1` iff the bracket `b` is `0`. *)
let not_i (b : idx) : idx = Sub (one, b)

(** ★★★ COLLECT LIKE TERMS IN A SUM — `a*X + b*X` is `(a+b)*X`.

    ⚠ THIS IS DELIBERATELY **NOT** PART OF [fold], AND THE SEPARATION IS THE POINT.  [fold]`s own
    docstring says it is "a PRINTER-side simplification, not a normaliser", and every `.qppm` in
    the corpus is byte-compared against `progc --check`; a normaliser wired into [fold] would move
    those bytes.  This is applied ONLY where the R2 band/ancilla cursors advance, so it can reach
    the `.sysprog` and nothing above it.

    WHY IT MATTERS.  `fresh_bits` sets each band base to the accumulated `mr_next`, which grows by
    one term per allocation, so n bands carry O(n) terms each and the emitted file is O(n^2) in
    bytes.  Measured on `50_Shor` at d = 3: the longest operand is 33 033 characters over 83
    top-level terms of which only 38 are DISTINCT — one 60-character subterm appears NINE times.
    At d = 27 the check count is 91x, the quadratic is ~8300x, and a lowering ran 17 hours and
    then died.

    ⚠ SOUND, NOT MERELY CONVENIENT: it rewrites by distributivity over natural numbers and never
    identifies two expressions that differ.  Order of first appearance is preserved so the output
    is deterministic and diffable. *)
let collect_sum (e : idx) : idx =
  let rec terms e acc = match e with Add (a, b) -> terms a (terms b acc) | _ -> e :: acc in
  let split t =
    match t with
    | Mul (m, Lit k) -> (m, k)
    | Mul (Lit k, m) -> (m, k)
    | Lit k -> (Lit 1, k)
    | _ -> (t, 1)
  in
  let ts = terms e [] in
  (* first-appearance order, coefficients summed *)
  let order = ref [] and tbl = Hashtbl.create 16 in
  List.iter
    (fun t ->
      let m, k = split t in
      match Hashtbl.find_opt tbl m with
      | Some c -> Hashtbl.replace tbl m (checked_add c k)
      | None -> Hashtbl.add tbl m k; order := m :: !order)
    ts;
  let rebuild m =
    let k = match Hashtbl.find_opt tbl m with Some c -> c | None -> 0 in
    match (m, k) with
    | _, 0 -> None
    | Lit 1, _ -> Some (Lit k)
    | _, 1 -> Some m
    | _ -> Some (Mul (m, Lit k))
  in
  match List.filter_map rebuild (List.rev !order) with
  | [] -> Lit 0
  | x :: tl -> List.fold_left (fun acc y -> Add (acc, y)) x tl


(** `1` iff `x = y`.  Two-sided: neither is below the other. *)
let eq_i (x : idx) (y : idx) : idx = Mul (not_i (lt_i x y), not_i (lt_i y x))

(* Translation: direct arithmetic/table images and derived conditional brackets. *)


let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

let rec of_gexpr (e : gexpr) : idx =
  match e with
  | GVar v -> Var v
  | GLit n -> Lit n
  | GAdd (a, b) -> Add (of_gexpr a, of_gexpr b)
  | GSub (a, b) -> Sub (of_gexpr a, of_gexpr b)
  | GMul (a, b) -> Mul (of_gexpr a, of_gexpr b)
  | GPow (a, b) -> Pow (of_gexpr a, of_gexpr b)
  (* ifLt x y a b = [x<y]*a + (1-[x<y])*b. The guard appears twice;
     nested guards can therefore grow printed syntax exponentially. *)
  | GIfLt (x, y, a, b) ->
      let x' = of_gexpr x and y' = of_gexpr y in
      let g = lt_i x' y' in
      Add (Mul (g, of_gexpr a), Mul (not_i (lt_i x' y'), of_gexpr b))

  (* Division, remainder, and table reads preserve the expression structure. *)
  | GDiv (a, b) -> Div (of_gexpr a, of_gexpr b)
  | GMod (a, b) -> Mod (of_gexpr a, of_gexpr b)
  | GIdx (name, e) -> Arr (name, of_gexpr e)
  (* Runtime record bands and bounded resource sums have no index image.
     Neither may be replaced by zero or by an unjustified trip-count product. *)
  | GRecBand (_, _, _) ->
      refuse
        "GRecBand REFUSED — a record band read (c[lo,hi : s)) decodes a RUN-TIME REGISTER, and idx is an algebra over PARAMETERS with no register in it.  A Lit 0 here would be the silent wrong index this module exists to prevent"
  | GSum (v, _, _) ->
      refuse
        "GSum REFUSED - a bounded sum `\xce\xa3 %s < ...` is a RESOURCE COLUMN, not a wire index.  A bounded sum has no image in `IdxExpr` (lit|var|add|sub|mul|pow|div|mod|arr), and collapsing one to its body or to `trips * body` is exactly the capture defect the arm exists to retire" v

and of_gpred (p : gpred) : idx =
  match p with
  (* These derived predicates land in {0,1}. A loop bound of 2 would execute
     the selected branch twice, so a raw nonzero value is not a valid guard. *)
  | PIsZero e -> eq_i (of_gexpr e) (Lit 0)
  | PNonzero e -> lt_i (Lit 0) (of_gexpr e)
  (* testBit e k means (e / 2^k) mod 2 = 1. Comparing with one produces
     the 0/1 bracket required when the result is used as a loop bound. *)
  | PTestBit (e, k) ->
      Mod (Div (of_gexpr e, Pow (Lit 2, of_gexpr k)), Lit 2)

(* ── §6.  Printing — the target syntax, as the .qec grammar writes it. ────── *)

(* Precedence: 0 = +/-, 1 = *, 2 = ^, 3 = atom. *)
let rec pp_prec (p : int) (e : idx) : string =
  let paren need s = if need then "(" ^ s ^ ")" else s in
  match e with
  | Lit n -> string_of_int n
  | Var v -> v
  | Add (a, b) -> paren (p > 0) (pp_prec 0 a ^ " + " ^ pp_prec 1 b)
  | Sub (a, b) -> paren (p > 0) (pp_prec 0 a ^ " - " ^ pp_prec 1 b)
  | Mul (a, b) -> paren (p > 1) (pp_prec 1 a ^ "*" ^ pp_prec 2 b)
  | Div (a, b) -> paren (p > 1) (pp_prec 1 a ^ "/" ^ pp_prec 2 b)
  | Mod (a, b) -> paren (p > 1) (pp_prec 1 a ^ "%" ^ pp_prec 2 b)
  | Arr (nm, e) -> nm ^ "[" ^ pp_prec 0 e ^ "]"
  | TableMax (nm, e) -> "tablemax(" ^ nm ^ ", " ^ pp_prec 0 e ^ ")"
  | Pow (a, b) -> paren (p > 2) (pp_prec 3 a ^ "^" ^ pp_prec 3 b)

let pp (e : idx) : string = pp_prec 0 e

(* ── §7.  Constant folding.  ⚠ USED ONLY FOR PRINTING BAND WIDTHS, never for
   rewriting a program's indices: this module never normalises, re-associates or
   cancels anything, so what goes in comes out with the same tree shape. ────── *)

(* Index terms are immutable. Reuse normalization of shared subterms instead of traversing
   the same inherited gadget clocks and register bounds at every instruction. Weak keys keep
   separate compilations from retaining each other's ASTs. Keys use exact syntax equality:
   a miss still runs exactly the original rewrite rules, with all overflow refusals intact. *)
module IndexPairs = Hashtbl.Make (struct
  type t = idx * idx
  let equal (a,b) (c,d) = a == c && b == d
  let hash pair = Hashtbl.hash pair
end)

(* Exact equality over a shared DAG. Polymorphic equality re-visits both occurrences of an
   equal shared child and can expand a compact doubling tree exponentially. *)
let active_equality_memo = ref None
let equal_shared a b =
  if a == b then true else
  if Hashtbl.hash a <> Hashtbl.hash b then false else
  let seen = match !active_equality_memo with
    | None -> IndexPairs.create 16
    | Some seen -> if IndexPairs.length seen>65536 then IndexPairs.clear seen;seen in
  let rec equal a b = if a == b then true else match IndexPairs.find_opt seen (a,b) with
    | Some same -> same
    | None -> let same = match a,b with
      | Lit x,Lit y -> x=y | Var x,Var y -> x=y
      | Add(a,b),Add(c,d) | Sub(a,b),Sub(c,d) | Mul(a,b),Mul(c,d)
      | Pow(a,b),Pow(c,d) | Div(a,b),Div(c,d) | Mod(a,b),Mod(c,d) -> equal a c && equal b d
      | Arr(n,a),Arr(m,b) | TableMax(n,a),TableMax(m,b) -> n=m && equal a b
      | _ -> false in
    IndexPairs.replace seen (a,b) same;
    same
  in equal a b

module FoldMemo = Ephemeron.K1.Make (struct
  type t = idx
  let equal a b = a == b || equal_shared a b
  let hash x = Hashtbl.hash x
end)

module IndexNodes = Hashtbl.Make (struct
  type t = idx
  (* Leaf values are cheap and immutable. Coalesce their independently allocated
     copies without introducing deep structural comparisons on clock-cache hits. *)
  let equal a b = a == b || match a,b with
    | Lit x,Lit y -> x=y | Var x,Var y -> x=y | _ -> false
  let hash = Hashtbl.hash
end)

(* Preserve the ordinary printer's exact spelling and precedence while sharing
   repeated immutable subexpressions. Bound retained strings: printing a large
   artifact must not retain every prefix of every line indefinitely. *)
let shared_printer () =
  let module Printed = Hashtbl.Make(struct
    type t = idx
    let equal a b = a==b || match a,b with
      | Lit x,Lit y->x=y | Var x,Var y->x=y | _->false
    let hash = function
      | Add(a,b)->Hashtbl.hash(0,Hashtbl.hash a,Hashtbl.hash b)
      | Sub(a,b)->Hashtbl.hash(1,Hashtbl.hash a,Hashtbl.hash b)
      | Mul(a,b)->Hashtbl.hash(2,Hashtbl.hash a,Hashtbl.hash b)
      | Pow(a,b)->Hashtbl.hash(3,Hashtbl.hash a,Hashtbl.hash b)
      | Div(a,b)->Hashtbl.hash(4,Hashtbl.hash a,Hashtbl.hash b)
      | Mod(a,b)->Hashtbl.hash(5,Hashtbl.hash a,Hashtbl.hash b)
      | e->Hashtbl.hash e
  end) in
  let caches=Array.init 4(fun _->Printed.create 128) and retained=ref 0 in
  let rec show p e = match Printed.find_opt caches.(p) e with
    | Some text->text
    | None ->
      let paren need s=if need then "(" ^ s ^ ")" else s in
      let text=match e with
        | Lit n->string_of_int n | Var v->v
        | Add(a,b)->paren(p>0)(show 0 a ^ " + " ^ show 1 b)
        | Sub(a,b)->paren(p>0)(show 0 a ^ " - " ^ show 1 b)
        | Mul(a,b)->paren(p>1)(show 1 a ^ "*" ^ show 2 b)
        | Div(a,b)->paren(p>1)(show 1 a ^ "/" ^ show 2 b)
        | Mod(a,b)->paren(p>1)(show 1 a ^ "%" ^ show 2 b)
        | Pow(a,b)->paren(p>2)(show 3 a ^ "^" ^ show 3 b)
        | Arr(name,e)->name ^ "[" ^ show 0 e ^ "]"
        | TableMax(name,e)->"tablemax(" ^ name ^ ", " ^ show 0 e ^ ")" in
      let size=String.length text in
      if size<=65536 then begin
        if !retained+size>16777216 then begin
          Array.iter Printed.clear caches; retained:=0
        end;
        Printed.replace caches.(p) e text; retained:= !retained+size
      end;
      text in
  show 0

let fold_memo = FoldMemo.create 4096
let active_fold_memo = ref fold_memo
let fold_cache_enabled = ref false
(* A bounded owner retains immutable expression results and equality answers.
   Strong keys and pair comparisons are released on exit. No rewrite rule or
   arithmetic identity depends on these caches. *)
let physical_fold_memo = ref None
let with_physical_fold_cache run =
  let previous = !physical_fold_memo and equality = !active_equality_memo in
  physical_fold_memo := Some (IndexNodes.create 4096);
  active_equality_memo := Some (IndexPairs.create 256);
  Fun.protect ~finally:(fun () -> physical_fold_memo := previous; active_equality_memo := equality) run
let with_fold_cache run =
  let previous = !fold_cache_enabled in
  if not previous then FoldMemo.clear fold_memo;
  fold_cache_enabled := true;
  Fun.protect ~finally:(fun () ->
    fold_cache_enabled := previous;
    if not previous then FoldMemo.clear fold_memo) run

(* Join operands that have already been folded. Keeping this one copy of the Add
   rules lets schedule translation normalize a shared origin once, not per gate. *)
let add_normalized a b = match a,b with
  | Lit x, Lit y -> Lit (checked_add x y)
  | Lit 0, y | y, Lit 0 -> y
  | Add (x, Lit m), Lit n -> Add (x, Lit (checked_add m n))
  | Lit n, Add (x, Lit m) -> Add (x, Lit (checked_add m n))
  | a, b -> Add (a,b)

let rec fold (e : idx) : idx =
  match !physical_fold_memo with
  | Some memo -> (match e with
    | Lit _ | Var _ -> e
    | _ -> match IndexNodes.find_opt memo e with
      | Some result -> result
      | None ->
          let result = fold_uncached e in
          IndexNodes.replace memo e result;
          IndexNodes.replace memo result result;
          result)
  | None -> if not !fold_cache_enabled then fold_uncached e else
  match e with
  | Lit _ | Var _ -> e
  | _ -> match FoldMemo.find_opt !active_fold_memo e with
    | Some result -> result
    | None ->
        let result = fold_uncached e in
        (* Bound collision chains for independently allocated but syntactically identical
           source terms. Normalized outputs are themselves fixed points of these rules. *)
        if FoldMemo.length !active_fold_memo > 8192 then FoldMemo.clear !active_fold_memo;
        FoldMemo.replace !active_fold_memo e result;
        FoldMemo.replace !active_fold_memo result result;
        result

and fold_uncached (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | Add (a, b) -> add_normalized (fold a) (fold b)
  | Sub (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y -> Lit (max 0 (x - y))
      | a', Lit 0 -> a'
      (* ★★ A TRAILING LITERAL SURVIVES A SUBTRACTION: `(x + a) - b` is `x + (a - b)` when
         `a >= b`.  The `Add` branch above already re-associates `(x + 7) + 1` into `x + 8` and
         says why — these declarations exist to be READ — but the mirror case was missing, so a
         band index emitted as `(rec + m + 3 - 2)*24` and STAYED that shape.

         ⚠ IT IS NOT ONLY COSMETIC.  Terms of that form are what a gadget's `t_bits` is built
         from — an unrolled sum over patches, one term per logical qubit — and because
         `rec + m + 3 - 2` and `rec + m + 1` are different SYNTAX, nothing downstream can see
         that two such terms share a monomial.  Folding here is what lets [collect_sum] collect.

         ⚠ THE GUARD `a >= b` IS REQUIRED, not defensive: subtraction is MONUS, so for `a < b`
         the value is `max 0 (x + a - b)`, which is NOT `x + (a - b)` for any natural `a - b`. *)
      | Add (x, Lit m), Lit n when m >= n -> if m = n then x else Add (x, Lit (m - n))
      (* ★★★ MONUS: `0 - x` IS `0`, FOR EVERY `x`.  Absent, and it is the single
         most expensive omission in this function.

         `lt_i x y = 1 - (1 - (y - x))`, so `lt_i X 0` — "X < 0", legitimately always
         false — emits `1 - (1 - (0 - X))` and STAYS that size, carrying the whole of
         `X` in a subterm that is identically zero.  `eq_i X 0` is a product of two
         such brackets, which is how `.prog`'s `if C = 0` guards reach the artifact as
         `1 - (1 - (1 - (1 - (0 - X))))` nested six deep.  The encoding is CORRECT (it
         is `PlacementLimit.lean` §1's, not one of the arrangements that only looks
         right); it was simply never simplified.

         Measured on `50_Shor` at d = 3: 233 of these in the `.sysprog` and a longest
         emitted timestamp of 33 760 characters, which the serial clock then re-embeds
         in every later timestamp. *)
      | Lit 0, _ -> Lit 0
      (* ★ CANCELLATION.  `(x + c) - x` is `c`, and without this rule a band
         width printed as `count=#ab + 5 - #ab` — arithmetically right and
         unreadable, which for an instruction whose whole job is to state a
         demand explicitly is a defect in the artifact, not in the arithmetic.
         ⚠ Only syntactic equality: this is a PRINTER-side simplification, not a
         normaliser, and it must never claim two different expressions are one. *)
      | Add (x, c), y when equal_shared x y -> c
      | Add (c, x), y when equal_shared x y -> c
      (* `(x + a) - (x + b)` is `a - b` — the shape a band width takes when both
         ends are offsets from one base.  It printed as
         `#ab + 47 - (#ab + 42)`. *)
      | Add (x, a), Add (y, b) when equal_shared x y -> fold (Sub (a, b))
      | Add (a, x), Add (b, y) when equal_shared x y -> fold (Sub (a, b))
      (* THE GUARD CLAMP IS IDEMPOTENT, AND NOTHING COLLAPSED IT.

         `1 - (1 - x)` is `min x 1` under TRUNCATED subtraction (see the `Sub` comment at the
         top of this file: both languages agree it is monus).  `min (min x 1) 1 = min x 1`, so
         the clamp is IDEMPOTENT and a nest of them is one of them.

         `.prog`'s `if C = 0` guards lower to this shape, and every nesting level roughly
         DOUBLES the subterm.  Measured on `50_Shor` at d = 3 before this rule: the idiom occurs
         233 times in the `.sysprog`, nested up to SIX deep on a single line, and the longest
         emitted timestamp was 33 760 characters.  The serial clock then re-embeds each of those
         trees in every LATER timestamp, so the cost is quadratic in ops and it is what made a
         d = 27 lowering run 17 hours and then die.

         ⚠ IT IS A SIMPLIFICATION, NOT A NORMALISER.  Like the cancellation rules above it fires
         on a SYNTACTIC shape and never claims two different expressions are one: `min x 1` and
         `min (min x 1) 1` ARE the same function, which is why this is sound rather than merely
         convenient.

         ⚠ NO `.qppm` CONTAINS THIS IDIOM (checked corpus-wide), so `progc --check` is
         unaffected; it moves `.qec` and `.sysprog` bytes only. *)
      | Lit 1, Sub (Lit 1, (Sub (Lit 1, Sub (Lit 1, _)) as inner)) -> inner
      | a', b' when equal_shared a' b' -> Lit 0
      | a', b' -> Sub (a', b'))
  | Mul (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y -> Lit (checked_mul x y)
      | Lit 0, _ | _, Lit 0 -> Lit 0
      | Lit 1, y | y, Lit 1 -> y
      | a', b' -> Mul (a', b'))
  | Pow (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y ->
          Lit (checked_pow x y)
      | a', Lit 1 -> a'
      | _, Lit 0 -> Lit 1
      | a', b' -> Pow (a', b'))
  | Div (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y when y <> 0 -> Lit (x / y)
      | a', Lit 1 -> a'
      | a', b' -> Div (a', b'))
  | Mod (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y when y <> 0 -> Lit (x mod y)
      | _, Lit 1 -> Lit 0
      | a', b' -> Mod (a', b'))
  | Arr (nm, e) -> Arr (nm, fold e)
  | TableMax (nm, e) -> (match fold e with Lit 0 -> Lit 0 | b -> TableMax (nm, b))

(* A local owner may retain folded clocks across several address-analysis scopes.
   This uses the same folder, overflow checks and entry bound; it does not retain
   alias-normalization intermediates. Both dynamic settings are restored on failure. *)
let memoized_fold () =
  let memo = FoldMemo.create 4096 in
  fun expression ->
    let previous = !active_fold_memo and enabled = !fold_cache_enabled in
    active_fold_memo := memo;
    fold_cache_enabled := true;
    Fun.protect ~finally:(fun () ->
      active_fold_memo := previous; fold_cache_enabled := enabled)
      (fun () -> fold expression)

(* ── §8.  Simultaneous substitution of index variables. ──────────────────────

   ★ ONE COPY, SHARED BY EVERY RAIL.  `Rules2.subst_idx` and a local `subst` in
   `Sys_ast.totals_env` were the same nine lines twice, and R1 had NONE — so the
   R1 call arm advanced the caller's cursors by the callee's widths IN THE CALLEE'S
   FORMAL NAMES.  `nparH(m, …)` left the program's syndrome cursor at `n*144`,
   which the grounded walk then read at the DEFAULT `n=3` (a witness the artifact
   never declared) and reported an overlap between `/j=0` and `/nparH/i=3` that
   does not exist.  Three copies of a helper is how one rail ends up without it.

   ⚠ SIMULTANEOUS, NOT SEQUENTIAL.  A formal is replaced by its argument as one
   step; the argument itself is NOT re-substituted.  `f(n, base)` called from a
   body whose own formal is `n` must map the callee's `n` to the caller's `n` and
   stop — re-scanning would chase `n ↦ n ↦ …`.  Names absent from `env` stay
   free, which is exactly what a caller's own formals should do. *)
(** {b THE ADD-SPINE NORMALISER} - flatten, sum the literals, rebuild.

    [!!!] THE ARTIFACTS WERE UNREADABLE AND THE READER COULD NOT LOAD THEM.  A
      declared width printed as `48 + (3 + (96 + (6 + (144 + ...` for HUNDREDS of
      terms; the longest single line in the corpus was 565,635 characters, and the
      whole `.qec` + `.sysprog` set was 152 MB.  `QParamQEC/IdxRead.lean`'s `lexAux`
      recurses once per token, so reading one crashed Lean with a NATIVE stack
      overflow (exit 0xC0000409, a build failure with no file and no line).

    [!!] `fold` CANNOT DO THIS AND MUST NOT LEARN TO.  Its `Add` arm re-associates
      only a TRAILING literal (`(x + 7) + 1`), so a right-nested chain whose
      literals are interleaved with symbolic terms never collapses.  But `Ppmc`
      prints through `fold`, and `progc --check` is 20 of 22 BYTE-IDENTICAL against
      the Lean emitter - a smarter shared `fold` changes all 20.  So this lives
      apart and is used by the `.qec` and `.sysprog` PRINTERS only, where there is
      no byte-identity obligation and the artifacts are read by people.

    [!] ONLY ACROSS `Add`.  `Sub` here is TRUNCATED (`Lit (max 0 (x - y))`), so
      re-associating one is NOT sound: `(a - b) + c` and `a - (b - c)` differ
      whenever `b > a`.  Every other constructor is walked, never reassociated.

    [!] THE SYMBOLIC TERMS ARE LEFT-NESTED, which is also why the parentheses go:
      `pp_prec` prints an `Add`'s LEFT argument at precedence 0, so `x + y + z`
      needs none while the right-nested `x + (y + z)` does. *)
let shared_normalizer () =
  (* Each Add node has a summary, rather than an expanded list of leaf occurrences.
     Summaries preserve first occurrence order and keep zero coefficients until the
     final rebuild. Other constructors remain opaque to collection, especially monus. *)
  let normalized = IndexNodes.create 64 and summaries = IndexNodes.create 64 in
  (* Canonical children make exact factor equality constant-time. Comparing
     shared clock factors recursively for every addend made a modest DAG take
     minutes to normalize. This interns syntax only; no new identity is used. *)
  let module Canonical = Hashtbl.Make(struct
    type t = idx
    let hash = Hashtbl.hash
    let equal a b = a == b || match a,b with
      | Lit x,Lit y -> x=y | Var x,Var y -> x=y
      | Add(a,b),Add(c,d) | Sub(a,b),Sub(c,d) | Mul(a,b),Mul(c,d)
      | Pow(a,b),Pow(c,d) | Div(a,b),Div(c,d) | Mod(a,b),Mod(c,d) -> a==c && b==d
      | Arr(n,a),Arr(m,b) | TableMax(n,a),TableMax(m,b) -> n=m && a==b
      | _ -> false
  end) in
  let canonical=Canonical.create 64 in
  let intern e=match Canonical.find_opt canonical e with Some e->e | None->
    Canonical.add canonical e e;e in
  let add a b=intern(Add(a,b)) in
  let add_term terms (factor, coefficient) =
    let rec add = function
      | [] -> [factor,coefficient]
      | (other,k)::rest when factor == other ->
          (other,checked_add k coefficient)::rest
      | item::rest -> item::add rest in
    add terms in
  let rec go term = match IndexNodes.find_opt normalized term with
    | Some result -> result
    | None ->
      let result = match term with
      | Lit _ | Var _ -> term
      | Add _ ->
        let literal, terms = summary term in
        let symbolic = List.filter_map (fun (factor,k) ->
          if k=0 then None else if k=1 then Some factor
          else Some (intern(Mul(factor,intern(Lit k))))) terms in
        (match symbolic,literal with
        | [],k -> Lit k
        | first::rest,0 -> List.fold_left add first rest
        | first::rest,k -> add (List.fold_left add first rest) (intern(Lit k)))
      | Sub(a,b) -> Sub(go a,go b)
      | Mul(a,b) -> Mul(go a,go b)
      | Pow(a,b) -> Pow(go a,go b)
      | Div(a,b) -> Div(go a,go b)
      | Mod(a,b) -> Mod(go a,go b)
      | Arr(n,a) -> Arr(n,go a)
      | TableMax(n,a) -> TableMax(n,go a) in
      let result=intern result in
      IndexNodes.add normalized term result;
      result
  and summary term = match IndexNodes.find_opt summaries term with
    | Some result -> result
    | None ->
      let result = match term with
      | Add(a,b) ->
        let left_literal,left_terms = summary a in
        let right_literal,right_terms = summary b in
        checked_add left_literal right_literal, List.fold_left add_term left_terms right_terms
      | _ -> (match go term with
        | Lit k -> k,[]
        | Mul(a,Lit k) | Mul(Lit k,a) -> 0,[a,k]
        | factor -> 0,[factor,1]) in
      IndexNodes.add summaries term result;
      result in
  go

(* A bounded owner can reuse exact normalization of immutable shared prefixes.
   Restore the previous owner even when an overflow/refusal exits the scope. *)
let active_normalizer = ref None
let with_normalization_cache run =
  let previous = !active_normalizer in
  active_normalizer := Some(shared_normalizer ());
  Fun.protect ~finally:(fun () -> active_normalizer := previous) run
let norm_shared e = match !active_normalizer with
  | Some normalize -> normalize e
  | None -> (shared_normalizer ()) e

let rec norm_tree (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | Add _ ->
      let rec spine (x : idx) (acc : idx list) : idx list =
        match x with Add (a, b) -> spine a (spine b acc) | _ -> norm_tree x :: acc
      in
      let ts = spine e [] in
      (* [!!] AND LIKE TERMS ARE COLLECTED, which is where the rest of the size was.
         `50_Shor.sysprog`'s worst line read
             `(m - 1)*144 + (m - 1)*9 + (m - 1)*144 + ... + bits*1320 + bits*6504 + ...`
         - 40,303 `+` and 31,441 `*` in ONE line, over NINE distinct names.  Summing
         literals alone left it at 449,698 characters because almost every term is a
         `Mul`, not a `Lit`.  `a*p + a*q = a*(p + q)` is distributivity over the
         naturals, so this is exact.
         [!] GROUPED BY SYNTACTIC EQUALITY OF THE SYMBOLIC FACTOR, never by anything
           cleverer: `fold`'s own rule for this file is that a printer-side
           simplification "must never claim two different expressions are one".
         [!] FIRST-OCCURRENCE ORDER IS PRESERVED, so the output is deterministic and a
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
          (fun (a, r) ->
            if !r = 0 then None else if !r = 1 then Some a else Some (Mul (a, Lit !r)))
          (List.rev !keys)
      in
      let k = !lit in
      (match (sym, k) with
       | [], _ -> Lit k
       | t :: rest, 0 -> List.fold_left (fun a x -> Add (a, x)) t rest
       | t :: rest, _ ->
           Add (List.fold_left (fun a x -> Add (a, x)) t rest, Lit k))
  | Sub (a, b) -> Sub (norm_tree a, norm_tree b)
  | Mul (a, b) -> Mul (norm_tree a, norm_tree b)
  | Pow (a, b) -> Pow (norm_tree a, norm_tree b)
  | Div (a, b) -> Div (norm_tree a, norm_tree b)
  | Mod (a, b) -> Mod (norm_tree a, norm_tree b)
  | Arr (n, i) -> Arr (n, norm_tree i)
  | TableMax (n, i) -> TableMax (n, norm_tree i)

(* Sharing summaries are profitable inside a gadget-lowering cache scope. Keep the
   streaming tree path for small general parsing and release-analysis expressions. *)
let norm e = if !fold_cache_enabled then norm_shared e else norm_tree e

(* Equality of natural sums is cancellative. Remove only syntactically equal
   addends, never subtrahends or multiplication factors (which may be zero).
   Callers fold the original operands first so this does not hide constant overflow. *)
let rec cancel_equal_addends left right =
  if equal_shared left right then Lit 0,Lit 0 else
  match left,right with
  | Add(a,b),Add(c,d) when equal_shared a c -> cancel_equal_addends b d
  | Add(a,b),Add(c,d) when equal_shared a d -> cancel_equal_addends b c
  | Add(a,b),Add(c,d) when equal_shared b c -> cancel_equal_addends a d
  | Add(a,b),Add(c,d) when equal_shared b d -> cancel_equal_addends a c
  | Add(a,b),c when equal_shared a c -> cancel_equal_addends b (Lit 0)
  | Add(a,b),c when equal_shared b c -> cancel_equal_addends a (Lit 0)
  | a,Add(b,c) when equal_shared a b -> cancel_equal_addends (Lit 0) c
  | a,Add(b,c) when equal_shared a c -> cancel_equal_addends (Lit 0) b
  | _ -> left,right

(* An explicitly shared memo belongs to one fixed substitution environment. *)
let subst_idx ?(memo=IndexNodes.create 32) (env : (string * idx) list) (x : idx) : idx =
  let rec go x = match IndexNodes.find_opt memo x with
    | Some result -> result
    | None -> let result = step x in IndexNodes.add memo x result; result
  and step x = match x with
  | Var v -> (match List.assoc_opt v env with Some e -> e | None -> Var v)
  | Lit _ -> x
  | Add (a, b) -> Add (go a, go b)
  | Sub (a, b) -> Sub (go a, go b)
  | Mul (a, b) -> Mul (go a, go b)
  | Pow (a, b) -> Pow (go a, go b)
  | Div (a, b) -> Div (go a, go b)
  | Mod (a, b) -> Mod (go a, go b)
  | Arr (nm, e) -> Arr (nm, go e)
  | TableMax (nm, e) -> TableMax (nm, go e)
  in go x

(* Cache negative occurrence answers as well as positive ones: an absent loop
   binder otherwise traverses every represented leaf of a shared clock. *)
let mention_test v =
  let memo = IndexNodes.create 32 in
  let rec go x = match IndexNodes.find_opt memo x with
    | Some answer -> answer
    | None -> let answer = match x with
      | Var u -> String.equal u v
      | Lit _ -> false
      | Add(a,b) | Sub(a,b) | Mul(a,b) | Pow(a,b) | Div(a,b) | Mod(a,b) -> go a || go b
      | Arr(_,e) | TableMax(_,e) -> go e in
      IndexNodes.add memo x answer; answer
  in go

(** Does [v] occur free in [x]?  ★ ONE COPY, next to the one substitution.
    A loop rule that lays trips out as `base + (v - lo) * W` is sound only when
    `W` does not mention `v`; this is the question it asks before it commits. *)
let mentions (v : string) (x : idx) : bool = mention_test v x

(* ── §8b.  ★★ BOUNDING A WIDTH THAT VARIES WITH ITS LOOP BINDER. ─────────────

   Every loop rule in this compiler lays trips out as `base + (v - lo)*W` and
   advances the cursor by `(hi - lo)*W`.  That is sound exactly when no trip is
   wider than `W`.  The corpus has widths that mention the binder, each wrong
   in its own way before this section existed:

     50_Shor   `qftInv`   `for 0 <= s < i`,  W = tSynth[i-s+2]*24  (a TABLE)
     80_CainXu `qclaCarry` `for 1 <= s < lg`, W = (n/2^s - 1)*5904 (SHRINKING)
     70_Gidney `lookup…`   `for 0 <= i < k`,  W = 378+(2^i-1)*2952 (GROWING)
     70_Gidney `gLoop1`    `for 0 <= j < W1`, W = [p]*w1*168 + [¬p]*(m-j*w1)*168
                                                                    (MIXED)

   ⚠⚠ A SHRINKING WIDTH OVERLAPS.  Trip s ends at `(s+1)*W(s)`; trip s+1
     starts at `(s+1)*W(s+1)`, which is EARLIER when W(s+1) < W(s).  The
     CainXu tree reduction's trips were laid on top of each other, and no
     check saw it because the header carried `s` and the grounded walk stopped
     at "parameter `s` has no witness value" before it reached the first band.
     A growing width does not overlap, but its advance `(hi-lo)*W(v)` puts `v`
     into the caller's cursor, where nothing binds it — the same abort, one
     unit later.

   ★ THE PITCH IS THE WIDEST TRIP, FOUND BY POLARITY.  `extremes` walks the
     expression carrying a (low, high) pair over `v ∈ [lo, hi)`: `+` and `*`
     take like from like; monus and floor division take the high of the left
     operand against the LOW of the right; `k^e` for a literal `k >= 1` follows
     the exponent; a remainder is at most its left operand; a table read of the
     binder has NO bound and gets NONE — the caller refuses by name rather than
     guess.  For a width monotone in `v` this is exactly the endpoint trip; for
     the mixed Iverson pair `[p]*A + [¬p]*B` it is `A + B` with each branch at
     its own worst trip — a BOUND, never wrong, and on `gLoop1` a loose one:
     the partial-window branch `(m - j*w1)` is priced at `j = 0`, i.e. `m`.
     Over-declaring is the accepted direction (the `.qec` resource line is a
     worst-case bound); the exact total is a Σ this index language cannot
     write.  ⚠ Every use of a pitch that is not the trip's own width is
     REPORTED (`Rules1.pitched`, R2's guard note), so no header is read as
     tight that is not. *)

(** `Some (l, h)`: binder-free `l`, `h` with `l <= x[v] <= h` for every `v` in
    `[lo, hi)` (over ℕ with monus and floor division); `None`: `x` reads a table
    at the binder, which no endpoint bounds. *)
(* Clock callers may preserve binder-independent subexpressions exactly. Besides
   retaining DAG sharing, this avoids widening an inherited division/modulus.
   The default remains the historical interval construction for R1 plans. *)
let extremes ?(preserve_invariants=false) ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) : (idx * idx) option =
  let memo = IndexNodes.create 32 and contains = mention_test v in
  let rec go x = match IndexNodes.find_opt memo x with
    | Some result -> result
    | None -> let result = step x in IndexNodes.add memo x result; result
  and step x =
  if preserve_invariants && not (contains x) then Some(x,x) else
  let both f a b =
    match (go a, go b) with Some a', Some b' -> Some (f a' b') | _ -> None
  in
  match x with
  | Lit _ -> Some (x, x)
  | Var u -> if String.equal u v then Some (lo, fold (Sub (hi, Lit 1))) else Some (x, x)
  | Add (a, b) -> both (fun (la, ha) (lb, hb) -> (Add (la, lb), Add (ha, hb))) a b
  | Mul (a, b) -> both (fun (la, ha) (lb, hb) -> (Mul (la, lb), Mul (ha, hb))) a b
  | Sub (a, b) -> both (fun (la, ha) (lb, hb) -> (Sub (la, hb), Sub (ha, lb))) a b
  | Div (a, b) ->
      (* Match total natural division in the Lean interpreter, including a/0=0.
         A zero lower denominator cannot be used as an upper-bound divisor. *)
      both (fun (_, ha) (lb, _) ->
        let upper = match fold lb with
          | Lit k when k > 0 -> Div (ha, Lit k)
          | _ -> ha
        in (Lit 0, upper)) a b
  | Pow (a, b) -> (
      if not (contains x) then Some (x, x)
      else if not (contains b) then
        (* x^b is monotone in x for every b >= 0 (x^0 = 1 throughout). *)
        Option.map (fun (la, ha) -> (Pow (la, b), Pow (ha, b))) (go a)
      else
        match a with
        | Lit k when k >= 1 ->
            Option.map (fun (lb, hb) -> (Pow (a, lb), Pow (a, hb))) (go b)
        | _ -> None)
  (* The target Lean interpreter is total: a % 0 = a. A symbolic modulus
     needs both the zero and positive cases. A positive literal needs no
     dividend bound, which retains bounded bit extraction from large powers. *)
  | Mod (a, b) ->
      if not (contains x) then Some (x, x)
      else
        let by_div = Option.map (fun (_, ha) -> ha) (go a) in
        let by_mod = if contains b then None else
          match fold b with
          | Lit k when k > 0 -> Some (Lit (k - 1))
          | _ -> Option.map (fun ha ->
              Add (Mul (eq_i b (Lit 0), ha), Mul (lt_i (Lit 0) b, Sub (b, Lit 1))))
              by_div
        in
        (match by_div, by_mod with
         | _, Some h | Some h, None -> Some (Lit 0, h)
         | None, None -> None)
  | Arr (name, e) ->
      if contains e then Option.map (fun (_, upper) ->
        (Lit 0, TableMax (name, fold (Add (upper, Lit 1))))) (go e)
      else Some (x, x)
  | TableMax (name, bound) ->
      if contains bound then Option.map (fun (_, upper) ->
        (Lit 0, TableMax (name, upper))) (go bound)
      else Some (x, x)
  in go x

(** `Some b`: a binder-free `b` with `x[v] <= b` for every `v` in `[lo, hi)`;
    `None`: no endpoint is known to dominate. *)
let bound_over ?(preserve_invariants=false) ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) : idx option =
  if not (mentions v x) then Some x
  else if mentions v lo || mentions v hi then None
  else Option.map (fun (_, h) -> fold h) (extremes ~preserve_invariants ~v ~lo ~hi x)
