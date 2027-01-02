(* Index expressions: the type, natural arithmetic that refuses to overflow, evaluation, brackets and printing. *)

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
  | Sub of expr * expr (* Truncated (monus) *)
  | Mul of expr * expr
  | Pow of expr * expr
  | Div of expr * expr (* Floor division *)
  | Mod of expr * expr (* remainder, `a - b*(a/b)` *)
  | Arr of string * expr (* array-valued parameter read `name[i]` *)
  | TableMax of string * expr
  | IfLt of expr * expr * expr * expr
  | RecBand of expr * expr * expr (* lo, hi, stride — no index image *)
  | Sum of string * expr * expr (* binder, bound, body — no index image *)

type gexpr = expr
type idx = expr

type gpred =
  | PIsZero of gexpr
  | PNonzero of gexpr
  | PTestBit of gexpr * gexpr (* (e / 2^k) mod 2 = 1; translated to a bracket *)

exception Refused of string

(** The three constructors with no index image, refused by name wherever an index-language function meets one.
    `of_gexpr` is the admission that keeps them out; a function that reaches this arm was handed an unadmitted
    expression, which is the defect to report. *)
let no_index_image (e : expr) : 'a =
  let what =
    match e with
    | IfLt _ -> "a conditional (IfLt)"
    | RecBand _ -> "a record band read (RecBand)"
    | Sum _ -> "a bounded sum (Sum)"
    | _ -> "an expression"
  in
  raise (Refused (what ^ " has no index image and must not reach the index language"))

(** The direct subexpressions of an index expression; none under a binder or a record band. *)
let children : expr -> expr list = function
  | Lit _ | Var _ | Sum _ | IfLt _ | RecBand _ -> []
  | Arr (_, a) | TableMax (_, a) -> [ a ]
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> [ a; b ]

(** [e] with [f] applied to each of its direct subexpressions. A bounded sum is returned as it is: its body is
    under a binder, so a caller that enters it says so. *)
let map_children (f : expr -> expr) (e : expr) : expr =
  match e with
  | Lit _ | Var _ | Sum _ -> e
  | Arr (t, a) -> Arr (t, f a)
  | TableMax (t, a) -> TableMax (t, f a)
  | Add (a, b) -> Add (f a, f b)
  | Sub (a, b) -> Sub (f a, f b)
  | Mul (a, b) -> Mul (f a, f b)
  | Pow (a, b) -> Pow (f a, f b)
  | Div (a, b) -> Div (f a, f b)
  | Mod (a, b) -> Mod (f a, f b)
  | IfLt (x, y, a, b) -> IfLt (f x, f y, f a, f b)
  | RecBand (lo, hi, stride) -> RecBand (f lo, f hi, f stride)

(** [p] with [f] applied to each of its expressions. *)
let map_pred (f : expr -> expr) : gpred -> gpred = function
  | PIsZero e -> PIsZero (f e)
  | PNonzero e -> PNonzero (f e)
  | PTestBit (e, k) -> PTestBit (f e, f k)

(* Index arithmetic denotes naturals. Refuse a compile-time or witness calculation
   that cannot be represented; wrapping would change the circuit being emitted. *)
let refuse_result x op y =
  let why =
    if x < 0 || y < 0 then "has a negative operand"
    else Printf.sprintf "overflows: the largest number the compiler computes with is %d" max_int
  in
  raise (Refused (Printf.sprintf "%d %s %d %s" x op y why))

let checked_add x y =
  if x < 0 || y < 0 || x > max_int - y then refuse_result x "+" y;
  x + y

let checked_mul x y =
  if x < 0 || y < 0 || (y <> 0 && x > max_int / y) then refuse_result x "*" y;
  x * y

(* `clone-fan-widths`, `seam-layer`: a word of literal width above 61 bits has a mask 2^W no machine integer
   holds (`T % 2^2048`).  Such a power stays a symbolic term; the VM reads it exactly. *)
let keep_wide_powers = ref false

let checked_pow base exponent =
  if base < 0 || exponent < 0 then raise (Refused "negative natural index power");
  if exponent = 0 then 1
  else if base = 0 then 0
  else if base = 1 then 1
  else
    let rec go acc k = if k = 0 then acc else go (checked_mul acc base) (k - 1) in
    go 1 exponent

(* Evaluation — for the witness points and for testing only. *)

(* One expression traversal, with the arithmetic selected by the consumer.
   Compiler witnesses keep the original checked machine-integer operations;
   concrete requirement checking can retain large input values exactly. *)
type 'a idx_arithmetic = {
  literal : int -> 'a;
  add : 'a -> 'a -> 'a;
  sub : 'a -> 'a -> 'a;
  mul : 'a -> 'a -> 'a;
  pow : 'a -> 'a -> 'a;
  div : 'a -> 'a -> 'a;
  rem : 'a -> 'a -> 'a;
  maximum : 'a -> 'a -> 'a;
  index_text : 'a -> string;
  enumeration_bound : 'a -> int;
}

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
      let rec go i acc =
        if i >= upper then acc else go (i + 1) (arithmetic.maximum acc (env (Printf.sprintf "%s[%d]" nm i)))
      in
      go 0 (arithmetic.literal 0)
  | Sum (w, n, b) ->
      let upper = arithmetic.enumeration_bound (idx_eval_with arithmetic env n) in
      let rec go i acc =
        if i >= upper then acc
        else
          go (i + 1)
            (arithmetic.add acc
               (idx_eval_with arithmetic (fun x -> if x = w then arithmetic.literal i else env x) b))
      in
      go 0 (arithmetic.literal 0)
  | IfLt _ | RecBand _ -> failwith "index evaluation: no index image"

let native_idx_arithmetic =
  {
    literal = Fun.id;
    add = checked_add;
    sub = (fun x y -> max 0 (x - y));
    mul = checked_mul;
    pow = checked_pow;
    div = (fun x y -> if y = 0 then failwith "index division by zero" else x / y);
    rem = (fun x y -> if y = 0 then failwith "index remainder by zero" else x mod y);
    maximum = max;
    index_text = string_of_int;
    enumeration_bound = Fun.id;
  }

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
    z
  in
  let binary op x y = checked (op x y) in
  let power x y =
    if Z.equal y Z.zero then Z.one
    else if Z.equal x Z.zero || Z.equal x Z.one then x
    else begin
      let lower_bits = Z.mul (Z.of_int (Z.numbits x - 1)) y in
      if Z.geq lower_bits (Z.of_int max_bits) then
        raise (Refused (Printf.sprintf "natural index power exceeds the %d-bit evaluator limit" max_bits));
      checked (Z.pow x (Z.to_int y))
    end
  in
  let enumeration_bound z =
    if Z.gt z (Z.of_int limit) then
      raise (Refused (Printf.sprintf "index enumeration bound %s exceeds the limit %d" (Z.to_string z) limit));
    Z.to_int z
  in
  let arithmetic =
    {
      literal = (fun n -> checked (Z.of_int n));
      add = binary Z.add;
      sub = (fun x y -> Z.max Z.zero (Z.sub x y));
      mul =
        (fun x y ->
          if (not (Z.equal x Z.zero || Z.equal y Z.zero)) && Z.numbits x > max_bits - Z.numbits y + 1 then
            raise
              (Refused
                 (Printf.sprintf "natural index multiplication exceeds the %d-bit evaluator limit" max_bits));
          binary Z.mul x y);
      pow = power;
      div = (fun x y -> if Z.equal y Z.zero then failwith "index division by zero" else Z.div x y);
      rem = (fun x y -> if Z.equal y Z.zero then failwith "index remainder by zero" else Z.rem x y);
      maximum = Z.max;
      index_text = Z.to_string;
      enumeration_bound;
    }
  in
  idx_eval_with arithmetic (fun name -> checked (env name)) e

(* The terms of a sum, and the sum of terms. *)

let rec summands : idx -> idx list = function Add (a, b) -> summands a @ summands b | e -> [ e ]

let add_all : idx list -> idx = function
  | [] -> Lit 0
  | e :: es -> List.fold_left (fun sum e -> Add (sum, e)) e es

(* Iverson brackets, built from lit/add/sub/mul alone.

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

(** `1` iff `x = y`. Two-sided: neither is below the other. *)
let eq_i (x : idx) (y : idx) : idx = Mul (not_i (lt_i x y), not_i (lt_i y x))

(* Translation: direct arithmetic/table images and derived conditional brackets. *)

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

let rec of_gexpr (e : gexpr) : idx =
  match e with
  (* ifLt x y a b = [x<y]*a + (1-[x<y])*b. The guard appears twice;
     nested guards can therefore grow printed syntax exponentially. *)
  | IfLt (x, y, a, b) ->
      let x' = of_gexpr x and y' = of_gexpr y in
      let g = lt_i x' y' in
      Add (Mul (g, of_gexpr a), Mul (not_i (lt_i x' y'), of_gexpr b))
  (* Runtime record bands and bounded resource sums have no index image.
     Neither may be replaced by zero or by an unjustified trip-count product. *)
  | RecBand (_, _, _) ->
      refuse
        "RecBand REFUSED — a record band read (c[lo,hi : s)) decodes a RUN-TIME REGISTER, and idx is an \
         algebra over PARAMETERS with no register in it.  A Lit 0 here would be the silent wrong index this \
         module exists to prevent"
  | Sum (v, _, _) ->
      refuse
        "Sum REFUSED - a bounded sum `\xce\xa3 %s < ...` is a RESOURCE COLUMN, not a wire index.  A bounded \
         sum has no image in `IdxExpr` (lit|var|add|sub|mul|pow|div|mod|arr), and collapsing one to its body \
         or to `trips * body` is exactly the capture defect the arm exists to retire"
        v
  (* Arithmetic and table reads keep their structure. *)
  | _ -> map_children of_gexpr e

and of_gpred (p : gpred) : idx =
  match p with
  (* These derived predicates land in {0,1}. A loop bound of 2 would execute
     the selected branch twice, so a raw nonzero value is not a valid guard. *)
  | PIsZero e -> eq_i (of_gexpr e) (Lit 0)
  | PNonzero e -> lt_i (Lit 0) (of_gexpr e)
  (* testBit e k means (e / 2^k) mod 2 = 1. Comparing with one produces
     the 0/1 bracket required when the result is used as a loop bound. *)
  | PTestBit (e, k) -> Mod (Div (of_gexpr e, Pow (Lit 2, of_gexpr k)), Lit 2)

(* Printing — the target syntax, as the .qec grammar writes it. *)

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
