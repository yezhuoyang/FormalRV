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

(* §1.  The source index language. *)

(* One expression type.  The source language (`.prog`/`.qppm`) and the target
   index language (`.qec`/`.sysprog`) share one expression system, with no duplication and no
   translation between two types.  The one
   type is `expr`, the OCaml mirror of the Lean `NExpr` (`FormalRV/Core/Symbolic/NExpr.lean`) plus
   the record band `GExpr.recBand` carries.  `gexpr` and `idx` are aliases of it, kept in
   signatures; `of_gexpr` is the admission into the index sublanguage: the
   identity on the nine index constructors, the Iverson image of a conditional, and a refusal
   of a record band or a bounded sum, exactly the images the Lean bridges have.

   Semantics are ℕ's: `Sub` truncates, `Div` is floor, `Mod` is remainder; `Arr` is a
   parameter-table read supplied by the witness environment; `TableMax` the exact maximum of a
   table's entries below a bound; `IfLt x y a b` is `if x < y then a else b`; `RecBand` the
   LSB-first decoding of an already-written record band (no index image); `Sum v bound body`
   the bounded sum `Σ v < bound . body` of a resource column (no index image). *)
type expr =
  | Lit of int
  | Var of string
  | Add of expr * expr
  | Sub of expr * expr                (* Truncated (monus) *)
  | Mul of expr * expr
  | Pow of expr * expr
  | Div of expr * expr                (* Floor division *)
  | Mod of expr * expr                (* remainder, `a - b*(a/b)` *)
  | Arr of string * expr              (* array-valued parameter read `name[i]` *)
  | TableMax of string * expr
  | IfLt of expr * expr * expr * expr
  | RecBand of expr * expr * expr     (* lo, hi, stride — no index image *)
  | Sum of string * expr * expr       (* binder, bound, body — no index image *)

type gexpr = expr
type idx = expr

type gpred =
  | PIsZero  of gexpr
  | PNonzero of gexpr
  | PTestBit of gexpr * gexpr       (* (e / 2^k) mod 2 = 1; translated to a bracket *)

exception Refused of string

(** The three constructors with no index image, refused by name wherever an index-language
    function meets one.  `of_gexpr` is the admission that keeps them out; a function that
    reaches this arm was handed an unadmitted expression, which is the defect to report. *)
let no_index_image (e : expr) : 'a =
  let what = match e with
    | IfLt _ -> "a conditional (IfLt)"
    | RecBand _ -> "a record band read (RecBand)"
    | Sum _ -> "a bounded sum (Sum)"
    | _ -> "an expression" in
  raise (Refused (what ^ " has no index image and must not reach the index language"))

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

(* `clone-fan-widths`, `seam-layer`: a word of literal width above 61 bits has a mask 2^W no machine integer
   holds (`T % 2^2048`).  Such a power stays a symbolic term; the VM reads it exactly. *)
let keep_wide_powers = ref false

let checked_pow base exponent =
  if base < 0 || exponent < 0 then raise (Refused "negative natural index power");
  if exponent = 0 then 1 else if base = 0 then 0 else if base = 1 then 1 else
  let rec go acc k = if k = 0 then acc else go (checked_mul acc base) (k - 1) in
  go 1 exponent

(* §3.  Evaluation — for the witness points and for testing only. *)

(* One expression traversal, with the arithmetic selected by the consumer.
   Compiler witnesses keep the original checked machine-integer operations;
   concrete requirement checking can retain large input values exactly. *)
type 'a idx_arithmetic =
  { literal : int -> 'a
  ; add : 'a -> 'a -> 'a
  ; sub : 'a -> 'a -> 'a
  ; mul : 'a -> 'a -> 'a
  ; pow : 'a -> 'a -> 'a
  ; div : 'a -> 'a -> 'a
  ; rem : 'a -> 'a -> 'a
  ; maximum : 'a -> 'a -> 'a
  ; index_text : 'a -> string
  ; enumeration_bound : 'a -> int }

let rec idx_eval_with arithmetic env : idx -> 'a = function
  | Lit n -> arithmetic.literal n
  | Var v -> env v
  | Add (a, b) -> arithmetic.add (idx_eval_with arithmetic env a) (idx_eval_with arithmetic env b)
  | Sub (a, b) -> arithmetic.sub (idx_eval_with arithmetic env a) (idx_eval_with arithmetic env b)
  | Mul (a, b) -> arithmetic.mul (idx_eval_with arithmetic env a) (idx_eval_with arithmetic env b)
  | Pow (a, b) -> arithmetic.pow (idx_eval_with arithmetic env a) (idx_eval_with arithmetic env b)
  | Div (a, b) -> arithmetic.div (idx_eval_with arithmetic env a) (idx_eval_with arithmetic env b)
  | Mod (a, b) -> arithmetic.rem (idx_eval_with arithmetic env a) (idx_eval_with arithmetic env b)
  (* Keyed by the printed element, so a witness can bind `tSynth[2]` and an
     unbound one raises exactly as an unbound scalar does - the checkers already
     report that as an aborted walk rather than collecting fewer sites. *)
  | Arr (nm, e) -> env (nm ^ "[" ^ arithmetic.index_text (idx_eval_with arithmetic env e) ^ "]")
  | TableMax (nm, bound) ->
      let upper = arithmetic.enumeration_bound (idx_eval_with arithmetic env bound) in
      let rec go i acc = if i >= upper then acc else
        go (i+1) (arithmetic.maximum acc (env (Printf.sprintf "%s[%d]" nm i))) in
      go 0 (arithmetic.literal 0)
  | Sum (w, n, b) ->
      let upper = arithmetic.enumeration_bound (idx_eval_with arithmetic env n) in
      let rec go i acc = if i >= upper then acc else
        go (i+1) (arithmetic.add acc (idx_eval_with arithmetic
          (fun x -> if x = w then arithmetic.literal i else env x) b)) in
      go 0 (arithmetic.literal 0)
  | IfLt _ | RecBand _ -> failwith "index evaluation: no index image"

let native_idx_arithmetic =
  { literal = Fun.id
  ; add = checked_add
  ; sub = (fun x y -> max 0 (x - y))
  ; mul = checked_mul
  ; pow = checked_pow
  ; div = (fun x y -> if y = 0 then failwith "index division by zero" else x / y)
  ; rem = (fun x y -> if y = 0 then failwith "index remainder by zero" else x mod y)
  ; maximum = max
  ; index_text = string_of_int
  ; enumeration_bound = Fun.id }

let idx_eval env e = idx_eval_with native_idx_arithmetic env e

(* Resource ceilings are refusals, never approximate values. In particular,
   reject a power before allocating an oversized result. The lower bit bound
   permits at most a factor of two in the temporary result's bit size. *)
let idx_eval_z ?(max_bits = 1_000_000) ?(limit = 1_000_000) env e =
  if max_bits < 1 || limit < 0 then invalid_arg "idx_eval_z: invalid resource limit";
  let checked z =
    if Z.sign z < 0 then raise (Refused "negative natural index value");
    if Z.numbits z > max_bits then
      raise (Refused (Printf.sprintf "natural index exceeds the %d-bit evaluator limit" max_bits));
    z in
  let binary op x y = checked (op x y) in
  let power x y =
    if Z.equal y Z.zero then Z.one else
    if Z.equal x Z.zero || Z.equal x Z.one then x else begin
      let lower_bits = Z.mul (Z.of_int (Z.numbits x - 1)) y in
      if Z.geq lower_bits (Z.of_int max_bits) then
        raise (Refused (Printf.sprintf "natural index power exceeds the %d-bit evaluator limit" max_bits));
      checked (Z.pow x (Z.to_int y))
    end in
  let enumeration_bound z =
    if Z.gt z (Z.of_int limit) then
      raise (Refused (Printf.sprintf "index enumeration bound %s exceeds the limit %d" (Z.to_string z) limit));
    Z.to_int z in
  let arithmetic =
    { literal = (fun n -> checked (Z.of_int n))
    ; add = binary Z.add
    ; sub = (fun x y -> Z.max Z.zero (Z.sub x y))
    ; mul = (fun x y ->
        if not (Z.equal x Z.zero || Z.equal y Z.zero)
           && Z.numbits x > max_bits - Z.numbits y + 1 then
          raise (Refused (Printf.sprintf "natural index multiplication exceeds the %d-bit evaluator limit" max_bits));
        binary Z.mul x y)
    ; pow = power
    ; div = (fun x y -> if Z.equal y Z.zero then failwith "index division by zero" else Z.div x y)
    ; rem = (fun x y -> if Z.equal y Z.zero then failwith "index remainder by zero" else Z.rem x y)
    ; maximum = Z.max
    ; index_text = Z.to_string
    ; enumeration_bound } in
  idx_eval_with arithmetic (fun name -> checked (env name)) e

(* §4.  Iverson brackets, built from lit/add/sub/mul alone.

   ltI x y = 1 - (1 - (y - x)).  Under monus `1 - k` is in {0,1} always, so
   this is 1 exactly when x < y and 0 otherwise — structurally, for every pair.

   The naive indicator does not work.  `[i >= n] = (i-(n-1)) - (i-n)` is the
     encoding PlacementLimit.lean §1 refutes; it is wrong already at n = 0.
     `ltI` is not one of several arrangements of monus that happen to work. *)

let one = Lit 1

(** `1` iff `x < y`. *)
let lt_i (x : idx) (y : idx) : idx = Sub (one, Sub (one, Sub (y, x)))

(** `1` iff the bracket `b` is `0`. *)
let not_i (b : idx) : idx = Sub (one, b)

(** Collect like terms in a sum — `a*X + b*X` is `(a+b)*X`.

    This is deliberately **not** part of [fold], and the separation is the point.  [fold]`s own
    docstring says it is "a printer-side simplification, not a normaliser", and every `.qppm` in
    the corpus is byte-compared against `progc --check`; a normaliser wired into [fold] would move
    those bytes.  This is applied only where the R2 band/ancilla cursors advance, so it can reach
    the `.sysprog` and nothing above it.

    Why it matters.  `fresh_bits` sets each band base to the accumulated `mr_next`, which grows by
    one term per allocation, so n bands carry O(n) terms each and the emitted file is O(n^2) in
    bytes.  On `Shor` at d = 3 the longest operand is 33 033 characters over 83
    top-level terms of which only 38 are distinct — one 60-character subterm appears nine times.
    At d = 27 the check count is 91x, the quadratic is ~8300x, and a lowering does not finish
    in 17 hours.

    Sound, not merely convenient: it rewrites by distributivity over natural numbers and never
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
  | Var v -> Var v
  | Lit n -> Lit n
  | Add (a, b) -> Add (of_gexpr a, of_gexpr b)
  | Sub (a, b) -> Sub (of_gexpr a, of_gexpr b)
  | Mul (a, b) -> Mul (of_gexpr a, of_gexpr b)
  | Pow (a, b) -> Pow (of_gexpr a, of_gexpr b)
  (* ifLt x y a b = [x<y]*a + (1-[x<y])*b. The guard appears twice;
     nested guards can therefore grow printed syntax exponentially. *)
  | IfLt (x, y, a, b) ->
      let x' = of_gexpr x and y' = of_gexpr y in
      let g = lt_i x' y' in
      Add (Mul (g, of_gexpr a), Mul (not_i (lt_i x' y'), of_gexpr b))

  (* Division, remainder, and table reads preserve the expression structure. *)
  | Div (a, b) -> Div (of_gexpr a, of_gexpr b)
  | Mod (a, b) -> Mod (of_gexpr a, of_gexpr b)
  | Arr (name, e) -> Arr (name, of_gexpr e)
  | TableMax (name, e) -> TableMax (name, of_gexpr e)
  (* Runtime record bands and bounded resource sums have no index image.
     Neither may be replaced by zero or by an unjustified trip-count product. *)
  | RecBand (_, _, _) ->
      refuse
        "RecBand REFUSED — a record band read (c[lo,hi : s)) decodes a RUN-TIME REGISTER, and idx is an algebra over PARAMETERS with no register in it.  A Lit 0 here would be the silent wrong index this module exists to prevent"
  | Sum (v, _, _) ->
      refuse
        "Sum REFUSED - a bounded sum `\xce\xa3 %s < ...` is a RESOURCE COLUMN, not a wire index.  A bounded sum has no image in `IdxExpr` (lit|var|add|sub|mul|pow|div|mod|arr), and collapsing one to its body or to `trips * body` is exactly the capture defect the arm exists to retire" v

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

(* §6.  Printing — the target syntax, as the .qec grammar writes it. *)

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
  | Sum (w, n, b) -> "(\xce\xa3 " ^ w ^ " < " ^ pp_prec 0 n ^ " . " ^ pp_prec 0 b ^ ")"
  | IfLt _ | RecBand _ -> no_index_image e

let pp (e : idx) : string = pp_prec 0 e

(* §7.  Constant folding.  Used only for printing band widths, never for
   rewriting a program's indices: this module never normalises, re-associates or
   cancels anything, so what goes in comes out with the same tree shape. *)

(* Index terms are immutable. Reuse normalization of shared subterms instead of traversing
   the same inherited gadget clocks and register bounds at every instruction. Weak keys keep
   separate compilations from retaining each other's ASTs. Keys use exact syntax equality:
   a miss still runs exactly the original rewrite rules, with all overflow refusals intact. *)
(* Give each immediate child its own bounded hash budget. A single polymorphic
   hash can consume its budget inside a shared clock prefix and fail to inspect
   the distinguishing offset. Equality is unchanged; collisions never identify
   expressions. No heap addresses are used, so collection/compaction is safe. *)
let index_node_hash = function
  | Add(a,b)->Hashtbl.hash(0,Hashtbl.hash a,Hashtbl.hash b)
  | Sub(a,b)->Hashtbl.hash(1,Hashtbl.hash a,Hashtbl.hash b)
  | Mul(a,b)->Hashtbl.hash(2,Hashtbl.hash a,Hashtbl.hash b)
  | Pow(a,b)->Hashtbl.hash(3,Hashtbl.hash a,Hashtbl.hash b)
  | Div(a,b)->Hashtbl.hash(4,Hashtbl.hash a,Hashtbl.hash b)
  | Mod(a,b)->Hashtbl.hash(5,Hashtbl.hash a,Hashtbl.hash b)
  | Arr(n,a)->Hashtbl.hash(6,n,Hashtbl.hash a)
  | TableMax(n,a)->Hashtbl.hash(7,n,Hashtbl.hash a)
  | e->Hashtbl.hash e


let index_pair_hash (a,b) = Hashtbl.hash(index_node_hash a,index_node_hash b)

module IndexPairs = Hashtbl.Make (struct
  type t = idx * idx
  let equal (a,b) (c,d) = a == c && b == d
  let hash = index_pair_hash
end)

(* Exact equality over a shared DAG. Polymorphic equality re-visits both occurrences of an
   equal shared child and can expand a compact doubling tree exponentially. *)
let active_equality_memo = ref None
exception Equality_budget_exhausted
let bounded_direct_equality a b =
  let remaining=ref 32 in
  let rec equal a b =
    if a==b then true else begin
      if !remaining=0 then raise Equality_budget_exhausted;
      decr remaining;
      match a,b with
      | Lit x,Lit y->x=y | Var x,Var y->x=y
      | Add(a,b),Add(c,d) | Sub(a,b),Sub(c,d) | Mul(a,b),Mul(c,d)
      | Pow(a,b),Pow(c,d) | Div(a,b),Div(c,d) | Mod(a,b),Mod(c,d)->equal a c && equal b d
      | Arr(n,a),Arr(m,b) | TableMax(n,a),TableMax(m,b)->n=m && equal a b
      | Sum(w,a,b),Sum(u,c,d)->w=u && equal a c && equal b d
      | _->false
    end in
  try Some(equal a b) with Equality_budget_exhausted->None
let equal_shared a b =
  if a == b then true else
  if Hashtbl.hash a <> Hashtbl.hash b then false else
  let seen = match !active_equality_memo with
    | None -> IndexPairs.create 16
    | Some seen -> if IndexPairs.length seen>65536 then IndexPairs.clear seen;seen in
  let rec equal a b = if a == b then true else
  match bounded_direct_equality a b with
  | Some same->same
  | None->match IndexPairs.find_opt seen (a,b) with
    | Some same -> same
    | None -> let same = match a,b with
      | Lit x,Lit y -> x=y | Var x,Var y -> x=y
      | Add(a,b),Add(c,d) | Sub(a,b),Sub(c,d) | Mul(a,b),Mul(c,d)
      | Pow(a,b),Pow(c,d) | Div(a,b),Div(c,d) | Mod(a,b),Mod(c,d) -> equal a c && equal b d
      | Arr(n,a),Arr(m,b) | TableMax(n,a),TableMax(m,b) -> n=m && equal a b
      | Sum(w,a,b),Sum(u,c,d) -> w=u && equal a c && equal b d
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
  let hash = index_node_hash
end)

let dag_stats e =
  let seen = IndexNodes.create 1024 in
  let tree = IndexNodes.create 1024 in
  let rec go e = match IndexNodes.find_opt tree e with
    | Some n -> n
    | None ->
      IndexNodes.replace seen e ();
      let n = match e with
        | Lit _ | Var _ -> 1
        | Add(a,b)|Sub(a,b)|Mul(a,b)|Pow(a,b)|Div(a,b)|Mod(a,b) -> min (max_int/4) (1 + go a + go b)
        | Arr(_,x)|TableMax(_,x) -> min (max_int/4) (1 + go x)
        | Sum(_,a,b) -> min (max_int/4) (1 + go a + go b)
        | _ -> 1 in
      IndexNodes.replace tree e n; n in
  let t = go e in
  IndexNodes.length seen, t

(* Evicting memo for pure immutable-expression results only. Hash collisions
   never identify nodes; bounded chains avoid quadratic identity scans. Missing
   entries must always be recomputed, so this is not a general mutable table. *)
module BoundedIndexMemo = struct
  (* Per hash value, the 32 most recent (expression, value) pairs, searched newest first.  They
     are kept in a ring, written in place: structurally equal but unshared expressions share a
     hash, so a bucket is often full, and a list rebuilt on every insert copies 31 cells (a
     fifth of a large unit's allocation in P6). *)
  type 'a ring = { entries : (idx * 'a) array; mutable next : int; mutable count : int }
  type 'a t = (int,'a ring) Hashtbl.t
  let capacity = 32
  let create n = Hashtbl.create n
  let clear = Hashtbl.clear
  let same a b = a==b || match a,b with
    | Lit x,Lit y->x=y | Var x,Var y->x=y | _->false
  let find_opt table expression =
    match Hashtbl.find_opt table (index_node_hash expression) with
    | None->None
    | Some r->
      let rec look k=if k>=r.count then None else
        let (key,value)=r.entries.((r.next-1-k+capacity) mod capacity) in
        if same key expression then Some value else look(k+1) in
      look 0
  let mem table expression = Option.is_some(find_opt table expression)
  (* At most [buckets] hash values.  A compile whose queries keep naming fresh variables (the
     layout's trip facts rename each binder `rv_pfN` per query) folds expressions that never
     recur; the memo is emptied when full instead of keeping each one (IonQ: 18 GB in one unit). *)
  let buckets = 1 lsl 20
  let add table expression value =
    if Hashtbl.length table >= buckets then Hashtbl.reset table;
    let key=index_node_hash expression in
    match Hashtbl.find_opt table key with
    | None->Hashtbl.replace table key {entries=Array.make capacity (expression,value);next=1 mod capacity;count=1}
    | Some r->
      r.entries.(r.next)<-(expression,value);
      r.next<-(r.next+1) mod capacity;
      if r.count<capacity then r.count<-r.count+1
end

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
        | TableMax(name,e)->"tablemax(" ^ name ^ ", " ^ show 0 e ^ ")"
        | Sum(w,n,b)->"(\xce\xa3 " ^ w ^ " < " ^ show 0 n ^ " . " ^ show 0 b ^ ")"
        | IfLt _ | RecBand _ -> no_index_image e in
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
(* Occurrence answers depend only on immutable syntax and the variable name.
   Nested owners may share them; the outer owner drops every strong reference. *)
let active_mentions : (string, bool IndexNodes.t) Hashtbl.t option ref = ref None
let with_physical_fold_cache run =
  let previous = !physical_fold_memo and equality = !active_equality_memo
  and occurrences = !active_mentions in
  physical_fold_memo := Some (BoundedIndexMemo.create 4096);
  active_equality_memo := Some (IndexPairs.create 256);
  if Option.is_none occurrences then active_mentions := Some (Hashtbl.create 8);
  Fun.protect ~finally:(fun () -> physical_fold_memo := previous;
    active_equality_memo := equality; active_mentions := occurrences) run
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

(* A natural that is at least 1 for every assignment, read off its syntax. *)
let rec never_zero (e : idx) : bool = match e with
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

         No `.qppm` of the corpus contains this idiom, so `progc --check` is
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
      | Lit x, Lit y ->
          Lit (checked_pow x y)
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
      | Lit x, (Add _ as b') when x >= 0 && x < max_int ->
          (* A literal below an additive natural lower bound has quotient zero.
             Check every accepted term, including beneath monus: negative literals
             and unsupported constructors must not disappear behind the bound.
             Saturation is only a lower bound, never a wrapped arithmetic value.
             Fuel bounds the scan even when an additive DAG has shared children;
             exhaustion simply leaves the original division in place. *)
          let fuel = ref 128 in
          let rec lower = function
            | _ when !fuel = 0 -> None
            | term ->
                decr fuel;
                match term with
                | Lit n when n >= 0 -> Some n
                | Var _ -> Some 0
                | Add (a, b) -> (match lower a, lower b with
                    | Some m, Some n ->
                        Some (if m > max_int - n then max_int else m + n)
                    | _ -> None)
                | Sub (a, b) -> (match lower a, lower b with
                    | Some _, Some _ -> Some 0
                    | _ -> None)
                | _ -> None
          in
          (match lower b' with
           | Some bound when x < bound -> Lit 0
           | _ -> Div (Lit x, b'))
      | a', b' -> Div (a', b'))
  | Mod (a, b) -> (
      match (f a, f b) with
      | Lit x, Lit y when y <> 0 -> Lit (x mod y)
      | Lit 0, b' when never_zero b' -> Lit 0
      | _, Lit 1 -> Lit 0
      | a', b' -> Mod (a', b'))
  | Arr (nm, e) -> Arr (nm, f e)
  | TableMax (nm, e) -> (match f e with Lit 0 -> Lit 0 | b -> TableMax (nm, b))
  | Sum (w, n, b) -> (match f n with Lit 0 -> Lit 0 | n' -> Sum (w, n', f b))
  | IfLt _ | RecBand _ -> no_index_image e

let rec fold (e : idx) : idx =
  match !physical_fold_memo with
  | Some memo -> (match e with
    | Lit _ | Var _ -> e
    | _ -> match BoundedIndexMemo.find_opt memo e with
      | Some result -> result
      | None ->
          let result = fold_uncached e in
          BoundedIndexMemo.add memo e result;
          BoundedIndexMemo.add memo result result;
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

and fold_uncached (e : idx) : idx = fold_node fold e

(* `fold`, sharing what is already folded.  `fold` builds every node again; this returns a node
   whose children fold to themselves and on which no rule fires as it is.  The result is the same
   expression as `fold`'s (the same rules, node by node), and an address `base + e` keeps its base
   shared with every other address that reads it (IonQ's P5: each placed address otherwise holds its
   own copy of a cursor of up to 128 terms).  A bounded memo of the nodes that fold to themselves, by
   identity, filled under one `wide-powers` setting and used by the main domain only. *)
let same_node (r : idx) (e : idx) : bool = match r, e with
  | Add (x, y), Add (a, b) | Sub (x, y), Sub (a, b) | Mul (x, y), Mul (a, b)
  | Pow (x, y), Pow (a, b) | Div (x, y), Div (a, b) | Mod (x, y), Mod (a, b) -> x == a && y == b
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
        BoundedIndexMemo.clear shared_fold_memo; shared_fold_wide := !keep_wide_powers end;
      (* The results of this call that the memo above does not hold, by identity: a node that folds
         to another node, and in a worker domain every node.  They are dropped when the call returns.
         Without them an operand shared by two parents is folded once per parent: a chain of n
         doublings `s = t + t` whose leaves fold takes 2^n steps (`bound_over` on 35 of them, test
         local_index_scaling). *)
      let in_call : idx IndexNodes.t option ref = ref None in
      let found e = match !in_call with None -> None | Some t -> IndexNodes.find_opt t e in
      let remember e r =
        let t = match !in_call with
          | Some t -> t
          | None -> let t = IndexNodes.create 16 in in_call := Some t; t in
        IndexNodes.replace t e r in
      let rec go e =
        match e with
        | Lit _ | Var _ -> e
        | _ ->
            match (if main then BoundedIndexMemo.find_opt shared_fold_memo e else None) with
            | Some r -> r
            | None ->
                match found e with
                | Some r -> r
                | None ->
                    let r = fold_node go e in
                    if not (same_node r e) then begin remember e r; r end
                    else if not main then begin remember e e; e end
                    else begin
                      (* only a node that folds to itself is kept: it is part of the expressions in
                         use, and a temporary node that folds to another is not held by the memo *)
                      if Hashtbl.length shared_fold_memo >= 1 lsl 16 then
                        BoundedIndexMemo.clear shared_fold_memo;
                      BoundedIndexMemo.add shared_fold_memo e e;
                      e
                    end in
      go e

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

(* §8.  Simultaneous substitution of index variables.

   One copy, shared by every rail, so that no rail is without it.  Without the
   substitution the R1 call arm advances the caller's cursors by the callee's widths
   in the callee's formal names: `nparH(m, …)` leaves the program's syndrome cursor
   at `n*144`, which the grounded walk then reads at the default `n=3` (a witness the
   artifact never declares) and reports an overlap between `/j=0` and `/nparH/i=3`
   that does not exist.

   Simultaneous, not sequential.  A formal is replaced by its argument as one
   step; the argument itself is not re-substituted.  `f(n, base)` called from a
   body whose own formal is `n` must map the callee's `n` to the caller's `n` and
   stop — re-scanning would chase `n ↦ n ↦ …`.  Names absent from `env` stay
   free, which is exactly what a caller's own formals should do. *)
(** {b the add-spine normaliser} - flatten, sum the literals, rebuild.

    Without it the artifacts are unreadable and the reader cannot load them.  A
      declared width prints as `48 + (3 + (96 + (6 + (144 + ...` for hundreds of
      terms; the longest single line in the corpus is then 565,635 characters, and the
      whole `.qec` + `.sysprog` set is 152 MB.  `QParamQEC/IdxRead.lean`'s `lexAux`
      recurses once per token, so reading one crashes Lean with a native stack
      overflow (exit 0xC0000409, a build failure with no file and no line).

    `fold` cannot do this and must not learn to.  Its `Add` arm re-associates
      only a trailing literal (`(x + 7) + 1`), so a right-nested chain whose
      literals are interleaved with symbolic terms never collapses.  But `Ppmc`
      prints through `fold`, and `progc --check` is 20 of 22 byte-identical against
      the Lean emitter - a smarter shared `fold` changes all 20.  So this lives
      apart and is used by the `.qec` and `.sysprog` printers only, where there is
      no byte-identity obligation and the artifacts are read by people.

    Only across `Add`.  `Sub` here is truncated (`Lit (max 0 (x - y))`), so
      re-associating one is not sound: `(a - b) + c` and `a - (b - c)` differ
      whenever `b > a`.  Every other constructor is walked, never reassociated.

    The symbolic terms are left-nested, which is also why the parentheses go:
      `pp_prec` prints an `Add`'s left argument at precedence 0, so `x + y + z`
      needs none while the right-nested `x + (y + z)` does. *)
let shared_normalizer () =
  (* Each Add node has a summary, rather than an expanded list of leaf occurrences.
     Summaries preserve first occurrence order and keep zero coefficients until the
     final rebuild. Other constructors remain opaque to collection, especially monus. *)
  let normalized = IndexNodes.create 64 and summaries = IndexNodes.create 64 in
  (* Canonical children make exact factor equality constant-time. Comparing
     shared clock factors recursively for every addend makes a modest DAG take
     minutes to normalize. This interns syntax only; no new identity is used. *)
  let module Canonical = Hashtbl.Make(struct
    type t = idx
    let hash = Hashtbl.hash
    let equal a b = a == b || match a,b with
      | Lit x,Lit y -> x=y | Var x,Var y -> x=y
      | Add(a,b),Add(c,d) | Sub(a,b),Sub(c,d) | Mul(a,b),Mul(c,d)
      | Pow(a,b),Pow(c,d) | Div(a,b),Div(c,d) | Mod(a,b),Mod(c,d) -> a==c && b==d
      | Arr(n,a),Arr(m,b) | TableMax(n,a),TableMax(m,b) -> n=m && a==b
      | Sum(w,a,b),Sum(u,c,d) -> w=u && a==c && b==d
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
      | TableMax(n,a) -> TableMax(n,go a)
      | Sum(w,a,b) -> Sum(w,go a,go b)
      | IfLt _ | RecBand _ -> no_index_image term in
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
  | Sum (w, a, b) -> Sum (w, norm_tree a, norm_tree b)
  | IfLt _ | RecBand _ -> no_index_image e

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

(** [e] with every occurrence of the subexpression [part] as [by], folded. *)
let replace ~(part : idx) ~(by : idx) (e : idx) : idx =
  let rec go e =
    if equal_shared e part then by else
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
    | Sum _ -> e in
  fold (go e)

module SubstitutionSyntax = Hashtbl.Make(struct
  type t = idx
  let equal = equal_shared
  let hash = index_node_hash
end)

(* An explicitly shared memo belongs to one fixed substitution environment. *)
let rec subst_env (env : (string * idx) list) (x : idx) : idx = subst_idx env x
and subst_idx ?(memo=IndexNodes.create 32) (env : (string * idx) list) (x : idx) : idx =
  (* This memo is local to this exact environment. Equal syntax has equal
     substituted syntax even when lowering constructed independent copies. *)
  let syntax=SubstitutionSyntax.create 32 in
  let rec go x = match SubstitutionSyntax.find_opt syntax x with
    | Some result->result
    | None->
        let result=match IndexNodes.find_opt memo x with
          | Some result->result
          | None->let result=step x in IndexNodes.add memo x result;result in
        SubstitutionSyntax.add syntax x result;result
  and step x =
    let binary make a b = let left=go a and right=go b in
      if left==a && right==b then x else make left right in
    let unary make a = let child=go a in if child==a then x else make child in
    match x with
    | Var v -> (match List.assoc_opt v env with Some e -> e | None -> x)
    | Lit _ -> x
    | Add(a,b)->binary (fun a b->Add(a,b)) a b
    | Sub(a,b)->binary (fun a b->Sub(a,b)) a b
    | Mul(a,b)->binary (fun a b->Mul(a,b)) a b
    | Pow(a,b)->binary (fun a b->Pow(a,b)) a b
    | Div(a,b)->binary (fun a b->Div(a,b)) a b
    | Mod(a,b)->binary (fun a b->Mod(a,b)) a b
    | Arr(n,a)->unary (fun a->Arr(n,a)) a
    | TableMax(n,a)->unary (fun a->TableMax(n,a)) a
    (* The binder shadows: substitute in its body with the binder's own entry removed. *)
    | Sum(w,n,b)->
        let bound=go n and body=if List.mem_assoc w env
          then subst_env (List.remove_assoc w env) b else go b in
        if bound==n && body==b then x else Sum(w,bound,body)
    | IfLt _ | RecBand _ -> no_index_image x
  in go x

(* Cache negative occurrence answers as well as positive ones: an absent loop
   binder otherwise traverses every represented leaf of a shared clock. *)
let mention_test v =
  let memo = match !active_mentions with
    | None -> IndexNodes.create 32
    | Some by_variable ->
        (match Hashtbl.find_opt by_variable v with
        | Some memo ->
            (* Clear between queries, never inside a single DAG traversal. *)
            if IndexNodes.length memo>262144 then IndexNodes.clear memo;memo
        | None ->
            if Hashtbl.length by_variable>=32 then Hashtbl.clear by_variable;
            let memo=IndexNodes.create 32 in Hashtbl.add by_variable v memo;memo) in
  let rec go x = match IndexNodes.find_opt memo x with
    | Some answer -> answer
    | None -> let answer = match x with
      | Var u -> String.equal u v
      | Lit _ -> false
      | Add(a,b) | Sub(a,b) | Mul(a,b) | Pow(a,b) | Div(a,b) | Mod(a,b) -> go a || go b
      | Arr(_,e) | TableMax(_,e) -> go e
      | Sum(w,n,b) -> go n || (not (String.equal w v) && go b)
      | IfLt _ | RecBand _ -> no_index_image x in
      IndexNodes.add memo x answer; answer
  in go

(** Does [v] occur free in [x]?  One copy, next to the one substitution.
    A loop rule that lays trips out as `base + (v - lo) * W` is sound only when
    `W` does not mention `v`; this is the question it asks before it commits. *)
let mentions (v : string) (x : idx) : bool = mention_test v x

(* §8b.  Bounding a width that varies with its loop binder.

   Every loop rule in this compiler lays trips out as `base + (v - lo)*W` and
   advances the cursor by `(hi - lo)*W`.  That is sound exactly when no trip is
   wider than `W`.  The corpus has widths that mention the binder, each unsound
   under that layout in its own way:

     Shor   `qftInv`   `for 0 <= s < i`,  W = tSynth[i-s+2]*24  (a table)
     80_CainXu `qclaCarry` `for 1 <= s < lg`, W = (n/2^s - 1)*5904 (shrinking)
     70_Gidney `lookup…`   `for 0 <= i < k`,  W = 378+(2^i-1)*2952 (growing)
     70_Gidney `gLoop1`    `for 0 <= j < W1`, W = [p]*w1*168 + [¬p]*(m-j*w1)*168
                                                                    (mixed)

   A shrinking width overlaps.  Trip s ends at `(s+1)*W(s)`; trip s+1
     starts at `(s+1)*W(s+1)`, which is earlier when W(s+1) < W(s).  The
     CainXu tree reduction's trips then lie on top of each other, and no
     check sees it because the header carries `s` and the grounded walk stops
     at "parameter `s` has no witness value" before it reaches the first band.
     A growing width does not overlap, but its advance `(hi-lo)*W(v)` puts `v`
     into the caller's cursor, where nothing binds it — the same abort, one
     unit later.

   The pitch is the widest trip, found by polarity.  `extremes` walks the
     expression carrying a (low, high) pair over `v ∈ [lo, hi)`: `+` and `*`
     take like from like; monus and floor division take the high of the left
     operand against the low of the right; `k^e` for a literal `k >= 1` follows
     the exponent; a remainder is at most its left operand; a table read of the
     binder has no bound and gets none — the caller refuses by name rather than
     guess.  For a width monotone in `v` this is exactly the endpoint trip; for
     the mixed Iverson pair `[p]*A + [¬p]*B` it is `A + B` with each branch at
     its own worst trip — a bound, never wrong, and on `gLoop1` a loose one:
     the partial-window branch `(m - j*w1)` is priced at `j = 0`, i.e. `m`.
     Over-declaring is the accepted direction (the `.qec` resource line is a
     worst-case bound); the exact total is a Σ this index language cannot
     write.  Every use of a pitch that is not the trip's own width is
     reported (`Rules1.pitched`, R2's guard note), so no header is read as
     tight that is not. *)

(** `Some (l, h)`: binder-free `l`, `h` with `l <= x[v] <= h` for every `v` in
    `[lo, hi)` (over ℕ with monus and floor division); `None`: `x` reads a table
    at the binder, which no endpoint bounds. *)
(* Clock callers may preserve binder-independent subexpressions exactly. Besides
   retaining DAG sharing, this avoids widening an inherited division/modulus.
   The default remains the historical interval construction for R1 plans. *)
(* Opt-in tight division (`qec_sys --tight-division`).  By default a quotient
   whose divisor is a symbolic parameter is bounded by its dividend alone, so a
   piece count such as `(bits + gSep - 1)/gSep` is charged as `bits + gSep - 1`
   in every loop pitch and width.  With this switch a binder-free divisor divides
   the dividend's bounds.  Off by default: existing listings keep their bounds. *)
let tight_division = ref false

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
  (* a sum, product or difference whose operands bound to themselves bounds to itself: the same
     pair as `both` builds, the node kept instead of two copies (IonQ's P6 held 1.5 GB of bounds,
     each a copy of its expression) *)
  let kept f a b =
    match (go a, go b) with
    | Some ((la, ha) as a'), Some ((lb, hb) as b') ->
        if la == a && ha == a && lb == b && hb == b then Some (x, x) else Some (f a' b')
    | _ -> None
  in
  match x with
  | Lit _ -> Some (x, x)
  | Var u -> if String.equal u v then Some (lo, fold (Sub (hi, Lit 1))) else Some (x, x)
  | Add (a, b) -> kept (fun (la, ha) (lb, hb) -> (Add (la, lb), Add (ha, hb))) a b
  | Mul (a, b) -> kept (fun (la, ha) (lb, hb) -> (Mul (la, lb), Mul (ha, hb))) a b
  | Sub (a, b) -> kept (fun (la, ha) (lb, hb) -> (Sub (la, hb), Sub (ha, lb))) a b
  | Div (a, b) when !tight_division && not (contains b) ->
      (* A divisor that does not mention the binder has one value over the whole
         range, and natural division is monotone in its dividend for every
         divisor, including a/0 = 0 on both sides. *)
      Option.map (fun (la, ha) -> (Div (la, b), Div (ha, b))) (go a)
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
  | Sum (w, n, b) ->
      if not (contains x) then Some (x, x)
      else if String.equal w v then None
      else both (fun (ln, hn) (lb, hb) -> (Sum (w, ln, lb), Sum (w, hn, hb))) n b
  | IfLt _ | RecBand _ -> no_index_image x
  in go x

(** `Some b`: a binder-free `b` with `x[v] <= b` for every `v` in `[lo, hi)`;
    `None`: no endpoint is known to dominate. *)
let bound_over ?(preserve_invariants=false) ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) : idx option =
  if not (mentions v x) then Some x
  else if mentions v lo || mentions v hi then None
  else Option.map (fun (_, h) -> fold_shared h) (extremes ~preserve_invariants ~v ~lo ~hi x)

(* Under FORMALRV_CASE_BOUND=1: a case-split bound of a per-trip width.

   `extremes` bounds each operand of a monus independently, so a difference of two
   terms that grow together with the binder -- `min(g, (k+1)w) - k*w`, a window's
   trip count -- is priced at the first term's last trip minus the second term's
   first trip.  This bound instead
     1. splits the width into its summands (a sum is bounded by the sum of bounds);
     2. in a summand, finds the primitive threshold atoms: monus nodes `X - Y` whose
        sides are polynomials and whose difference is affine in the binder with a
        slope of one sign;
     3. for every truth assignment of those atoms, computes the exact binder range
        on which it holds (a threshold per atom, widened to the whole range when the
        slope may be zero), substitutes the atoms' brackets `1 - X` by their values,
        cancels monus nodes whose polynomial difference has one sign, and bounds the
        rest with `extremes` over that range;
     4. takes the maximum over assignments, each weighted by its range being
        nonempty.
   Every binder value lies in the range of its own assignment, where the rewritten
   summand equals the original, so the result is an upper bound.  A summand with no
   atom, or more than [case_atom_limit], keeps `extremes`. *)

module StructNodes = Hashtbl.Make (struct
  type t = idx
  let equal a b = a == b || equal_shared a b
  let hash x = Hashtbl.hash x
end)

module Mono = Map.Make (struct type t = int list let compare = compare end)

let case_atom_limit = 6

(* Expansion of products of sums grows combinatorially; a polynomial past this
   many monomials is treated as non-polynomial, and a case bound that runs past
   [case_time_budget] CPU seconds falls back to `extremes`. *)
let poly_monomial_limit = 48
let case_time_budget = 2.0

exception Poly_overflow
exception Case_budget

let signed_mul x y =
  if x = 0 || y = 0 then 0 else
  let p = x * y in
  if p / y <> x || (x = -1 && y = min_int) || (y = -1 && x = min_int) then raise Poly_overflow;
  p

let signed_add x y =
  let s = x + y in
  if (x >= 0 && y >= 0 && s < 0) || (x < 0 && y < 0 && s >= 0) then raise Poly_overflow;
  s

type poly_ctx = { ids : int StructNodes.t; terms : (int, idx) Hashtbl.t; mutable next : int;
                  polys : int Mono.t option IndexNodes.t }

let new_poly_ctx () =
  { ids = StructNodes.create 64; terms = Hashtbl.create 64; next = 0; polys = IndexNodes.create 256 }

let atom_id ctx x =
  match StructNodes.find_opt ctx.ids x with
  | Some i -> i
  | None -> let i = ctx.next in ctx.next <- i + 1;
      StructNodes.replace ctx.ids x i; Hashtbl.replace ctx.terms i x; i

let poly_capped p = if Mono.cardinal p > poly_monomial_limit then raise Poly_overflow else p

let poly_add p q =
  poly_capped (Mono.union (fun _ a b -> let s = signed_add a b in if s = 0 then None else Some s) p q)

let poly_mul p q =
  Mono.fold (fun ma ca acc -> Mono.fold (fun mb cb acc ->
    poly_add acc (Mono.singleton (List.sort compare (ma @ mb)) (signed_mul ca cb))) q acc) p Mono.empty

let poly_neg p = Mono.map (fun c -> -c) p

(* The polynomial of [x] over its variables and binder-free opaque subterms, or
   None when [x] applies a non-polynomial operation to the binder. *)
let poly_of ctx contains x =
  let memo = ctx.polys in
  let rec go x = match IndexNodes.find_opt memo x with
    | Some r -> r
    | None -> let r = step x in IndexNodes.add memo x r; r
  and step x = match x with
    | Lit 0 -> Some Mono.empty
    | Lit n -> Some (Mono.singleton [] n)
    | Var _ -> Some (Mono.singleton [ atom_id ctx x ] 1)
    | Add (a, b) -> (match go a, go b with Some p, Some q -> Some (poly_add p q) | _ -> None)
    | Mul (a, b) -> (match go a, go b with Some p, Some q -> Some (poly_mul p q) | _ -> None)
    | _ when not (contains x) -> Some (Mono.singleton [ atom_id ctx x ] 1)
    | _ -> None in
  try go x with Poly_overflow -> IndexNodes.replace memo x None; None

let idx_of_poly ctx p =
  Mono.fold (fun m c acc ->
    let term = List.fold_left (fun t i -> Mul (t, Hashtbl.find ctx.terms i)) (Lit c) m in
    match acc with Lit 0 -> fold term | _ -> fold (Add (acc, term))) p (Lit 0)

let uniform_sign p =
  if Mono.for_all (fun _ c -> c >= 0) p then Some true
  else if Mono.for_all (fun _ c -> c <= 0) p then Some false else None

(* Cancel every monus whose two sides are polynomials with a difference of one
   sign: nonnegative gives the difference, nonpositive gives 0.  Exact for all
   natural values of the variables and opaque subterms. *)
let simplify_monus ctx contains x =
  let memo = IndexNodes.create 256 in
  let rec go x = match IndexNodes.find_opt memo x with
    | Some r -> r
    | None -> let r = step x in IndexNodes.add memo x r; r
  and step x = match x with
    | Lit _ | Var _ -> x
    | Sub (a, b) ->
        let a' = go a and b' = go b in
        (match poly_of ctx contains a', poly_of ctx contains b' with
         | Some p, Some q ->
             (match (try let d = poly_add p (poly_neg q) in Some (d, uniform_sign d)
                     with Poly_overflow -> None) with
              | Some (d, Some true) -> idx_of_poly ctx d
              | Some (_, Some false) -> Lit 0
              | _ -> fold (Sub (a', b')))
         | _ -> fold (Sub (a', b')))
    | Add (a, b) -> fold (Add (go a, go b))
    | Mul (a, b) -> fold (Mul (go a, go b))
    | Div (a, b) -> fold (Div (go a, go b))
    | Mod (a, b) -> fold (Mod (go a, go b))
    | Pow (a, b) -> fold (Pow (go a, go b))
    | _ -> x in
  go x

type threshold_atom = { node : idx; lo_true : idx; hi_true : idx; lo_false : idx; hi_false : idx;
                        slope : int Mono.t; intercept : int Mono.t; increasing : bool }

let max_i a b = fold (Add (a, Sub (b, a)))
let min_i a b = fold (Sub (a, Sub (a, b)))

(* The binder ranges on which a primitive atom `X - Y` is at least 1 (true) and 0
   (false), within [lo, hi). *)
let threshold_of ctx vid ~lo ~hi node d =
  let slope = Mono.filter_map (fun m c ->
    if List.mem vid m then Some c else None) d in
  let slope_mono = Mono.fold (fun m c acc ->
    poly_add acc (Mono.singleton (List.filter (fun i -> i <> vid) m) c)) slope Mono.empty in
  let constant = Mono.filter (fun m _ -> not (List.mem vid m)) d in
  let pos = Mono.filter (fun _ c -> c > 0) constant
  and neg = poly_neg (Mono.filter (fun _ c -> c < 0) constant) in
  let p = idx_of_poly ctx pos and n = idx_of_poly ctx neg in
  let zero_slope a = fold (Sub (Lit 1, a)) in
  (* With a zero slope the atom is the constant [p >= 1 + n]. *)
  let constant_true = fold (Sub (Lit 1, Sub (Add (Lit 1, n), p))) in
  match uniform_sign slope_mono with
  | Some true ->
      let a = idx_of_poly ctx slope_mono in
      (* True exactly from the cut on: for a >= 1 the least v with a*v + p - n >= 1
         (division by zero is 0); for a = 0, 0 when the constant is true, else hi. *)
      let t = fold (Div (Sub (Add (Sub (Add (Lit 1, n), p), a), Lit 1), a)) in
      let cut = fold (Add (t, Mul (zero_slope a, Mul (Sub (Lit 1, constant_true), hi)))) in
      Some { node; lo_true = max_i lo cut; hi_true = hi; lo_false = lo; hi_false = min_i hi cut;
             slope = slope_mono; intercept = constant; increasing = true }
  | Some false ->
      let a = idx_of_poly ctx (poly_neg slope_mono) in
      (* True exactly before the cut: p - n - a*v >= 1 iff v <= (p - (1 + n)) / a,
         feasible when p >= 1 + n; for a = 0, past hi when the constant is true. *)
      let first_false = fold (Mul (constant_true, Add (Div (Sub (p, Add (Lit 1, n)), a), Lit 1))) in
      let cut = fold (Add (first_false, Mul (zero_slope a, Mul (constant_true, hi)))) in
      Some { node; lo_true = lo; hi_true = min_i hi cut; lo_false = max_i lo cut; hi_false = hi;
             slope = slope_mono; intercept = constant; increasing = false }
  | None -> None

let primitive_atoms ctx contains vid ~lo ~hi x =
  let found = StructNodes.create 8 and order = ref [] and seen = IndexNodes.create 256 in
  let rec walk x =
    if IndexNodes.mem seen x then () else begin
      IndexNodes.add seen x ();
      (match x with
       | Sub (a, b) when contains x && not (StructNodes.mem found x) ->
           (match poly_of ctx contains a, poly_of ctx contains b with
            | Some p, Some q ->
                (match (try Some (poly_add p (poly_neg q)) with Poly_overflow -> None) with
                 | Some d when Mono.exists (fun m _ -> List.mem vid m) d
                             && Mono.for_all (fun m _ ->
                                  List.length (List.filter (( = ) vid) m) <= 1) d ->
                     (match threshold_of ctx vid ~lo ~hi x d with
                      | Some atom -> StructNodes.replace found x (); order := atom :: !order
                      | None -> ())
                 | _ -> ())
            | _ -> ())
       | _ -> ());
      match x with
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> walk a; walk b
      | _ -> ()
    end in
  walk x;
  List.rev !order

(* Replace every bracket `1 - X` of an atom X by its value under [truth]. *)
let substitute_brackets atoms truth x =
  let table = StructNodes.create 8 in
  List.iter2 (fun a t -> StructNodes.replace table a.node t) atoms truth;
  let memo = IndexNodes.create 256 in
  let rec go x = match IndexNodes.find_opt memo x with
    | Some r -> r
    | None -> let r = step x in IndexNodes.add memo x r; r
  and step x = match x with
    | Sub (Lit 1, e) when StructNodes.mem table e ->
        if StructNodes.find table e then Lit 0 else Lit 1
    | Add (a, b) -> fold (Add (go a, go b))
    | Sub (a, b) -> fold (Sub (go a, go b))
    | Mul (a, b) -> fold (Mul (go a, go b))
    | Div (a, b) -> fold (Div (go a, go b))
    | Mod (a, b) -> fold (Mod (go a, go b))
    | Pow (a, b) -> fold (Pow (go a, go b))
    | _ -> x in
  go x

(* The maximum of a list as a balanced tree: a monus maximum names one operand
   twice, so a chain would double the tree at every step. *)
let rec max_list = function
  | [] -> Lit 0
  | [ x ] -> x
  | xs ->
      let rec split k acc = function
        | x :: rest when k > 0 -> split (k - 1) (x :: acc) rest
        | rest -> List.rev acc, rest in
      let left, right = split (List.length xs / 2) [] xs in
      max_i (max_list left) (max_list right)

let rec min_list = function
  | [] -> Lit 0
  | [ x ] -> x
  | xs ->
      let rec split k acc = function
        | x :: rest when k > 0 -> split (k - 1) (x :: acc) rest
        | rest -> List.rev acc, rest in
      let left, right = split (List.length xs / 2) [] xs in
      min_i (min_list left) (min_list right)

let dedupe xs = List.fold_left (fun acc x ->
  if List.exists (fun y -> equal_shared x y) acc then acc else acc @ [ x ]) [] xs

(* [implies.(i).(j)]: atom i is true whenever atom j is -- the same slope and
   direction, and an intercept difference of one sign.  Only assignments closed
   under these implications hold for some binder value, and within one an implied
   atom's constraint is redundant (its truth set contains the implying one's). *)
let implication_matrix (arr : threshold_atom array) =
  let n = Array.length arr in
  Array.init n (fun i -> Array.init n (fun j ->
    i <> j && arr.(i).increasing = arr.(j).increasing
    && Mono.equal ( = ) arr.(i).slope arr.(j).slope
    && (try uniform_sign (poly_add arr.(i).intercept (poly_neg arr.(j).intercept)) = Some true
        with Poly_overflow -> false)))

let case_summands_split = ref 0
let case_summands_plain = ref 0

(* The summands of [x], distributing binder-free factors over sums:
   a*(x + y) = a*x + a*y over the naturals, so the bound of the whole is at most
   the sum of the summands' bounds. *)
let rec summands_of ?(contains = fun _ -> true) x = match x with
  | Add (a, b) -> summands_of ~contains a @ summands_of ~contains b
  | Mul (a, (Add _ as b)) when not (contains a) ->
      List.map (fun s -> Mul (a, s)) (summands_of ~contains b)
  | Mul ((Add _ as a), b) when not (contains b) ->
      List.map (fun s -> Mul (s, b)) (summands_of ~contains a)
  | _ -> [ x ]

let case_bound ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) : idx option =
  let contains = mention_test v in
  if not (contains x) then Some x
  else if contains lo || contains hi then None
  else
    let ctx = new_poly_ctx () in
    let vid = atom_id ctx (Var v) in
    let started = Sys.time () in
    let plain s = Option.map snd (extremes ~v ~lo ~hi s) in
    let one s =
      if Sys.time () -. started > case_time_budget then raise Case_budget;
      if not (contains s) then Some s else
      let atoms = primitive_atoms ctx contains vid ~lo ~hi s in
      let count = List.length atoms in
      if count = 0 || count > case_atom_limit then plain s else
      (* Assignments closed under the implications; each range keeps only the
         constraints that no other atom of the same assignment implies. *)
      let arr = Array.of_list atoms in
      let implies = implication_matrix arr in
      let rec all k = if k = 0 then [ [] ] else
        List.concat_map (fun rest -> [ true :: rest; false :: rest ]) (all (k - 1)) in
      let closed truth =
        let t = Array.of_list truth in
        let ok = ref true in
        Array.iteri (fun i row -> Array.iteri (fun j imp ->
          if imp && t.(j) && not t.(i) then ok := false) row) implies;
        !ok in
      let assignments = List.filter closed (all count) in
      let range truth =
        let t = Array.of_list truth in
        let redundant i =
          let found = ref false in
          Array.iteri (fun j _ ->
            if j <> i && t.(j) = t.(i) then
              (* true i is implied by true j when i is true whenever j is; false i
                 is implied by false j when j is true whenever i is. *)
              let stronger = if t.(i) then implies.(i).(j) else implies.(j).(i) in
              let equivalent = implies.(i).(j) && implies.(j).(i) in
              if stronger && (not equivalent || j < i) then found := true) arr;
          !found in
        let lows = ref [ lo ] and highs = ref [ hi ] in
        Array.iteri (fun i a ->
          if not (redundant i) then begin
            lows := (if t.(i) then a.lo_true else a.lo_false) :: !lows;
            highs := (if t.(i) then a.hi_true else a.hi_false) :: !highs
          end) arr;
        max_list (dedupe (List.rev !lows)), min_list (dedupe (List.rev !highs)) in
      let cases = List.map (fun truth ->
        if Sys.time () -. started > case_time_budget then raise Case_budget;
        let lo_c, hi_c = range truth in
        let body = simplify_monus ctx contains (substitute_brackets atoms truth s) in
        match extremes ~v ~lo:lo_c ~hi:hi_c body with
        | None -> None
        | Some (_, h) ->
            let nonempty = fold (Sub (Lit 1, Sub (Lit 1, Sub (hi_c, lo_c)))) in
            Some (fold (Mul (nonempty, h)))) assignments in
      if List.exists Option.is_none cases then plain s else
      let distinct = List.fold_left (fun acc c ->
        if List.exists (fun d -> equal_shared c d) acc then acc else acc @ [ c ]) []
        (List.filter (fun c -> c <> Lit 0) (List.filter_map Fun.id cases)) in
      let split = max_list distinct in
      (* Keep the split bound only when its tree stays small beside the interval
         bound of the same summand: later passes walk expressions as trees. *)
      match plain s with
      | Some p when snd (dag_stats split) > 64 * snd (dag_stats p) + 16384 ->
          if Sys.getenv_opt "FORMALRV_BOUND_LOG" = Some "1" then
            Printf.eprintf "CASEKEPT binder %s atoms %d assignments %d cases %d split-tree %d plain-tree %d summand-tree %d
%!"
              v count (List.length assignments) (List.length distinct)
              (snd (dag_stats split)) (snd (dag_stats p)) (snd (dag_stats s));
          incr case_summands_plain; Some p
      | _ -> incr case_summands_split; Some split in
    match List.map one (summands_of ~contains x) with
    | exception Case_budget ->
        if Sys.getenv_opt "FORMALRV_BOUND_LOG" = Some "1" then
          Printf.eprintf "CASEBOUND budget exceeded for binder %s; interval bound kept
%!" v;
        None
    | parts ->
    if List.exists Option.is_none parts then None
    else Some (fold (List.fold_left (fun acc p -> Add (acc, p)) (Lit 0) (List.filter_map Fun.id parts)))
