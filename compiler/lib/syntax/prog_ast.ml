(* prog_ast.ml — the syntax of `.prog` in memory: index expressions, circuits, units and files.

   It mirrors `FormalRV/QParam/GateLang.lean` (GExpr, GPred, Circ, MapExpr).  The `.qppm` artifacts are inputs of
   proofs, so the text that `progc` writes must be the text that the Lean side expects, byte for byte: `pretty` folds
   nothing, reassociates nothing, and puts the right operand of `+` and `-` in brackets exactly when it is a sum or a
   difference itself. *)

open Gexpr

exception Perr of string

let err fmt = Printf.ksprintf (fun s -> raise (Perr s)) fmt

(* String helpers, matching Lean's `String` API where it matters. *)

let is_space c = c = ' ' || c = '\t' || c = '\n' || c = '\r'

let trim (s : string) : string =
  let n = String.length s in
  let i = ref 0 and j = ref n in
  while !i < n && is_space s.[!i] do
    incr i
  done;
  while !j > !i && is_space s.[!j - 1] do
    decr j
  done;
  String.sub s !i (!j - !i)

let starts_with p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p

let ends_with p s =
  let ls = String.length s and lp = String.length p in
  ls >= lp && String.sub s (ls - lp) lp = p

(** Drop `n` bytes from the front / back. Lean's `drop`/`dropRight` count codepoints; every call site here
    drops an ASCII keyword or bracket, so the two agree. A call that dropped past a multi-byte character would
    be a bug and there is none. *)
let drp n s = String.sub s n (String.length s - n)

let drp_r n s = String.sub s 0 (String.length s - n)

(** All occurrences, like Lean's `String.splitOn`. *)
let split_on (sep : string) (s : string) : string list =
  let ls = String.length s and lp = String.length sep in
  if lp = 0 then [ s ]
  else begin
    let out = ref [] and start = ref 0 and i = ref 0 in
    while !i <= ls - lp do
      if String.sub s !i lp = sep then begin
        out := String.sub s !start (!i - !start) :: !out;
        i := !i + lp;
        start := !i
      end
      else incr i
    done;
    List.rev (String.sub s !start (ls - !start) :: !out)
  end

let replace (a : string) (b : string) (s : string) : string = String.concat b (split_on a s)
let contains_sub (sub : string) (s : string) : bool = List.length (split_on sub s) > 1

(* `GExpr` printing — `GExpr.prettyP`, arm for arm. *)

let is_add_sub = function Add _ | Sub _ -> true | _ -> false

let rec pretty_p (paren : bool) (e : gexpr) : string =
  let wrap s = if paren then "(" ^ s ^ ")" else s in
  match e with
  | Var s -> s
  | Lit n -> string_of_int n
  (* No `+ 0` simplification — the Lean printer's own note: a printer that
     hides structure misleads its reader, and `encodeAdapter`'s index really is
     `… + 0`. *)
  | Add (a, b) -> wrap (pretty_p false a ^ "+" ^ pretty_p (is_add_sub b) b)
  | Sub (a, b) -> wrap (pretty_p false a ^ "-" ^ pretty_p (is_add_sub b) b)
  | IfLt (x, y, a, b) ->
      "(if " ^ pretty_p false x ^ " < " ^ pretty_p false y ^ " then " ^ pretty_p false a ^ " else "
      ^ pretty_p false b ^ ")"
  | Mul (a, b) -> wrap (pretty_p true a ^ "\xc2\xb7" ^ pretty_p true b)
  | Div (a, b) -> wrap (pretty_p true a ^ "/" ^ pretty_p true b)
  | Pow (a, b) -> pretty_p true a ^ "^(" ^ pretty_p false b ^ ")"
  | Mod (a, b) -> wrap (pretty_p true a ^ " mod " ^ pretty_p true b)
  | Arr (n, i) -> n ^ "[" ^ pretty_p false i ^ "]"
  | TableMax (n, i) -> "tablemax(" ^ n ^ ", " ^ pretty_p false i ^ ")"
  (* A record band, in the surface spelling GRAMMAR.md §6 gives it, and the same
     one the Lean printer writes: a `Lit 1` stride prints as the contiguous form,
     so what the reader built is what comes back. *)
  | RecBand (lo, hi, st) ->
      "c[" ^ pretty_p false lo ^ ", " ^ pretty_p false hi
      ^ (match st with Lit 1 -> "" | _ -> " : " ^ pretty_p false st)
      ^ ")"
  (* The binder is part of the text, which is the whole point: `(\xce\xa3 rv_s < i .
     tSynth[i-rv_s+2])` says which name is bound here, so no reader's quantifier can
     capture it.  A column that writes the body alone leaves `s` loose.
     Always parenthesised: a binder's body "extends maximally right" in the spec
       grammar, so an unbracketed sum inside a product would swallow the rest of
       the column.  The corpus's own `3*(\xce\xa3 i < W . czMasked(…))` is bracketed for
       the same reason. *)
  | Sum (v, bd, b) -> "(\xce\xa3 " ^ v ^ " < " ^ pretty_p false bd ^ " . " ^ pretty_p false b ^ ")"

let pretty (e : gexpr) : string = pretty_p false e

(** `GExpr.pred`'s surface, as `Render.predOf` spells it — not `GPred.pretty`, which prints a retired form the
    reader refuses. *)
let pred_of = function
  | PTestBit (c, n) -> "(" ^ pretty c ^ " >> " ^ pretty n ^ ") % 2 = 1"
  | PIsZero e -> pretty e ^ " = 0"
  | PNonzero e -> pretty e ^ " != 0"

(* `GExpr` evaluation and the closedness test. *)

(** Closed **under the binders in scope**. A `sum(v, lo, hi, e)` binds `v`, so an occurrence of `v` inside `e`
    is not an open name and does not make the expression unevaluable — every other name still does. *)
let rec closed_under (bv : string list) = function
  | Var v -> List.mem v bv
  | Arr _ | TableMax _ -> false
  | Lit _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Pow (a, b) | Mod (a, b) ->
      closed_under bv a && closed_under bv b
  | IfLt (x, y, a, b) -> closed_under bv x && closed_under bv y && closed_under bv a && closed_under bv b
  (* Never closed, for the reason `Arr` is not: its value is read out of an
     environment this layer does not carry. *)
  | RecBand (_, _, _) -> false
  | Sum (v, bd, b) -> closed_under bv bd && closed_under (v :: bv) b

let closed_e (e : gexpr) : bool = closed_under [] e

(** `Nat` semantics throughout: subtraction is monus, division and mod are `Nat`'s (and `x / 0 = 0`, `x % 0 =
    x`). An OCaml `/` would raise. *)
let rec eval_e (env : (string * int) list) (e : gexpr) : int =
  match e with
  | Var s -> ( match List.assoc_opt s env with Some v -> v | None -> 0)
  | Lit n -> n
  | Add (a, b) -> eval_e env a + eval_e env b
  | Sub (a, b) -> max 0 (eval_e env a - eval_e env b)
  | Mul (a, b) -> eval_e env a * eval_e env b
  | Div (a, b) ->
      let d = eval_e env b in
      if d = 0 then 0 else eval_e env a / d
  | Mod (a, b) ->
      let d = eval_e env b in
      if d = 0 then eval_e env a else eval_e env a mod d
  | Pow (a, b) ->
      let base = eval_e env a and k = eval_e env b in
      let rec go acc i = if i <= 0 then acc else go (acc * base) (i - 1) in
      go 1 k
  | Arr _ | TableMax _ -> 0
  | IfLt (x, y, a, b) -> if eval_e env x < eval_e env y then eval_e env a else eval_e env b
  (* Same convention as `Arr` above, and unreachable in practice: a `RecBand` is
     built only by the spec dialect's `requires` reader, which lives on the Lean side;
     `progc` never puts one in a wire index.  `closed_e` says `false` for it, so no
     caller in this compiler asks for its value. *)
  | RecBand (_, _, _) -> 0
  (* Evaluated as the sum it is, with the binder bound in the local env. *)
  | Sum (v, bd, b) ->
      let z = eval_e env bd in
      let acc = ref 0 in
      for k = 0 to z - 1 do
        acc := !acc + eval_e ((v, k) :: env) b
      done;
      !acc

let eval0 (e : gexpr) : int = eval_e [] e

(** Does [v] occur free in [e]? *)
let rec mentions_e (v : string) (e : gexpr) : bool =
  match e with
  | Var u -> String.equal u v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Pow (a, b) | Mod (a, b) ->
      mentions_e v a || mentions_e v b
  | Arr (_, i) | TableMax (_, i) -> mentions_e v i
  | IfLt (x, y, a, b) -> mentions_e v x || mentions_e v y || mentions_e v a || mentions_e v b
  | RecBand (lo, hi, st) -> mentions_e v lo || mentions_e v hi || mentions_e v st
  (* the node's own binder is not free below it *)
  | Sum (u, bd, b) -> mentions_e v bd || ((not (String.equal u v)) && mentions_e v b)

(** A substitution that captures nothing. A sum binds its variable: no value replaces that one, and where a
    value that enters the body reads a variable of the same name, the sum takes another name. `rv_` begins the
    names that no source may use. *)
let rec subst_e (s : (string * gexpr) list) (e : gexpr) : gexpr =
  match e with
  | Var v -> ( match List.assoc_opt v s with Some x -> x | None -> e)
  | Lit _ -> e
  | Add (a, b) -> Add (subst_e s a, subst_e s b)
  | Sub (a, b) -> Sub (subst_e s a, subst_e s b)
  | Mul (a, b) -> Mul (subst_e s a, subst_e s b)
  | Div (a, b) -> Div (subst_e s a, subst_e s b)
  | Pow (a, b) -> Pow (subst_e s a, subst_e s b)
  | Mod (a, b) -> Mod (subst_e s a, subst_e s b)
  | Arr (n, i) -> Arr (n, subst_e s i)
  | TableMax (n, i) -> TableMax (n, subst_e s i)
  | IfLt (x, y, a, b) -> IfLt (subst_e s x, subst_e s y, subst_e s a, subst_e s b)
  | RecBand (lo, hi, st) -> RecBand (subst_e s lo, subst_e s hi, subst_e s st)
  | Sum (v, bd, b) ->
      let inner = List.filter (fun (x, _) -> (not (String.equal x v)) && mentions_e x b) s in
      let read w = List.exists (fun (_, value) -> mentions_e w value) inner in
      let rec fresh w = if read w || mentions_e w b then fresh ("rv_" ^ w) else w in
      if read v then
        let w = fresh ("rv_" ^ v) in
        Sum (w, subst_e s bd, subst_e ((v, Var w) :: inner) b)
      else Sum (v, subst_e s bd, subst_e inner b)

(* Preserve unchanged immutable nodes: every P6 record address can then share
   its existing symbolic prefix. The rules and printed constructors are the
   same; no cache or alternative arithmetic normalizer is involved. *)

(** `foldE` — only for derived counts, never for a program term. The Lean file states the reason: folding a
    program index breaks round-tripping, while an unfolded resource count reads `0+(0+(0+(1+…)))`. *)
let rec fold_e (e : gexpr) : gexpr =
  match e with
  | Add (a, b) -> (
      match (fold_e a, fold_e b) with
      | Lit 0, y -> y
      | x, Lit 0 -> x
      | Lit m, Lit n -> Lit (m + n)
      | x, y -> if x == a && y == b then e else Add (x, y))
  | Sub (a, b) -> (
      match (fold_e a, fold_e b) with
      | x, Lit 0 -> x
      | Lit m, Lit n -> Lit (max 0 (m - n))
      | x, y -> if x == a && y == b then e else Sub (x, y))
  | Mul (a, b) -> (
      match (fold_e a, fold_e b) with
      | Lit 0, _ | _, Lit 0 -> Lit 0
      | Lit 1, y -> y
      | x, Lit 1 -> x
      | Lit m, Lit n -> Lit (m * n)
      | x, y -> if x == a && y == b then e else Mul (x, y))
  | e -> e

(** The Lean reader's `normE` (`FormalRV/QParamSpec/Core/Normalise.lean`): constant folding and the unit and
    zero laws that hold in the naturals, in that definition's order of rules. [fold_e] has only some of the
    `+`, `-` and `·` rules: it leaves `2^0` unfolded, and the first slot of a doubling ladder, `cb + (2^0 \-
    1)·2^k`, is `cb` only after that fold. A literal result an OCaml integer cannot hold is left unfolded,
    which can only refuse. *)
let rec reader_norm_e (e : gexpr) : gexpr =
  let lit f m n unfolded = match f m n with v -> Lit v | exception Refused _ -> unfolded in
  match e with
  | Var _ | Lit _ | Sum _ -> e
  | Add (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | Lit 0, y -> y
      | x, Lit 0 -> x
      | Lit m, Lit n -> lit checked_add m n (Add (Lit m, Lit n))
      | x, y -> Add (x, y))
  | Sub (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | Lit 0, _ -> Lit 0
      | x, Lit 0 -> x
      | Lit m, Lit n -> Lit (max 0 (m - n))
      | x, y -> Sub (x, y))
  | Mul (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | Lit 0, _ | _, Lit 0 -> Lit 0
      | Lit 1, y -> y
      | x, Lit 1 -> x
      | Lit m, Lit n -> lit checked_mul m n (Mul (Lit m, Lit n))
      | x, y -> Mul (x, y))
  | Div (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | x, Lit 1 -> x
      | Lit m, Lit n -> Lit (if n = 0 then 0 else m / n)
      | x, y -> Div (x, y))
  | Pow (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | _, Lit 0 -> Lit 1
      | x, Lit 1 -> x
      | Lit m, Lit n -> lit checked_pow m n (Pow (Lit m, Lit n))
      | x, y -> Pow (x, y))
  | Mod (a, b) -> (
      match (reader_norm_e a, reader_norm_e b) with
      | Lit m, Lit n -> Lit (if n = 0 then m else m mod n)
      | x, y -> Mod (x, y))
  | Arr (n, i) -> Arr (n, reader_norm_e i)
  | TableMax (n, b) -> TableMax (n, reader_norm_e b)
  | IfLt (x, y, a, b) -> (
      match (reader_norm_e x, reader_norm_e y) with
      | Lit p, Lit q -> if p < q then reader_norm_e a else reader_norm_e b
      | x', y' -> IfLt (x', y', reader_norm_e a, reader_norm_e b))
  | RecBand (lo, hi, st) -> RecBand (reader_norm_e lo, reader_norm_e hi, reader_norm_e st)

(* Bounding a `GExpr` over its loop binder.

   The mirror of `Gexpr.extremes`/`Gexpr.bound_over` for the index expressions of `.prog`.  A loop rule needs
   the largest footprint of its body over the trips: the footprint at trip zero can be nothing where the inner
   loop's limits depend on the outer loop, and then two trips would prepare the same ancilla.

   The answer is a bound, never a guess: a width that it cannot dominate comes back `None`, and the caller
   refuses it by name. *)

(* `Some (l, h)`: binder-free `l`, `h` with `l <= e[v] <= h` for every `v` in
    `[lo, hi)` over ℕ (monus, floor division).  `None`: a table read or a record
    band at the binder, which no endpoint bounds. *)
let rec extremes_e ~(v : string) ~(lo : gexpr) ~(hi : gexpr) (e : gexpr) : (gexpr * gexpr) option =
  let go = extremes_e ~v ~lo ~hi in
  let both f a b = match (go a, go b) with Some a', Some b' -> Some (f a' b') | _ -> None in
  match e with
  | Lit _ -> Some (e, e)
  | Var u -> if String.equal u v then Some (lo, fold_e (Sub (hi, Lit 1))) else Some (e, e)
  | Add (a, b) -> both (fun (la, ha) (lb, hb) -> (Add (la, lb), Add (ha, hb))) a b
  | Mul (a, b) -> both (fun (la, ha) (lb, hb) -> (Mul (la, lb), Mul (ha, hb))) a b
  | Sub (a, b) -> both (fun (la, ha) (lb, hb) -> (Sub (la, hb), Sub (ha, lb))) a b
  | Div (a, b) ->
      (* Natural division is total: a/0 = 0. Dividing by a denominator's lower
         endpoint is not an upper bound when that endpoint is zero (1/i on
         [0,2) is the smallest counterexample). Its lower bound must also be
         zero, since the zero-denominator trip may occur. The numerator always
         bounds the quotient; retain tighter division only for a positive
         literal lower bound. This matches the proved numerator bound in
         QParam.ExprBounds and keeps all symbolic parameters intact. *)
      both
        (fun (_, ha) (lb, _) ->
          let upper = match fold_e lb with Lit k when k > 0 -> Div (ha, Lit k) | _ -> ha in
          (Lit 0, upper))
        a b
  | Pow (a, b) -> (
      if not (mentions_e v e) then Some (e, e)
      else if not (mentions_e v b) then Option.map (fun (la, ha) -> (Pow (la, b), Pow (ha, b))) (go a)
      else
        match a with
        | Lit k when k >= 1 -> Option.map (fun (lb, hb) -> (Pow (a, lb), Pow (a, hb))) (go b)
        | _ -> None)
  (* A remainder is bounded by its modulus, not only by its dividend.  `x % 2`
     is at most 1 however large `x` is — and the dividend bound alone makes a
     PauliCond loop period read `cst*25 ns` where the truth is `25`. *)
  | Mod (a, b) ->
      if not (mentions_e v e) then Some (e, e)
      else
        Option.map
          (fun (_, ha) ->
            match b with
            | Lit k when k >= 1 ->
                if closed_e ha && eval0 ha < k - 1 then (Lit 0, ha) else (Lit 0, Lit (k - 1))
            | _ -> (Lit 0, ha))
          (go a)
  (* Only one branch is taken, so their sum dominates — `GExpr` has no `max`. *)
  | IfLt (x, y, a, b) -> (
      if not (mentions_e v e) then Some (e, e)
      else
        match (go x, go y, go a, go b) with
        | Some _, Some _, Some (_, ha), Some (_, hb) -> Some (Lit 0, Add (ha, hb))
        | _ -> None)
  | Arr (_, i) | TableMax (_, i) -> if mentions_e v i then None else Some (e, e)
  | RecBand (_, _, _) -> if mentions_e v e then None else Some (e, e)
  (* A sum whose range or body still varies with an outer binder has no endpoint
     bound this walk can produce; the outer loop wraps it in a `Sum` of its own
     instead of pricing it at a pitch. *)
  | Sum (_, _, _) -> if mentions_e v e then None else Some (e, e)

(* `Some b`: a binder-free `b` with `e[v] <= b` for every `v` in `[lo, hi)`. *)
let bound_over_e ~(v : string) ~(lo : gexpr) ~(hi : gexpr) (e : gexpr) : gexpr option =
  if not (mentions_e v e) then Some e
  else if mentions_e v lo || mentions_e v hi then None
  else Option.map (fun (_, h) -> fold_e h) (extremes_e ~v ~lo ~hi e)

(* The circuit.  `GateLang.Circ`, arm for arm. *)

(** The reserved local index of a wire map — `GateLang.idxVar`. *)
let idx_var = "#i"

type mapx = MGen of gexpr | MTable of gexpr list

let map_id = MGen (Var idx_var)

type circ =
  | CSkip
  | CX_ of gexpr
  | CCXg of gexpr * gexpr
  | CCCX of gexpr * gexpr * gexpr
  | CH of gexpr
  | CRz of gexpr * gexpr
  | CCtrl of gexpr * circ
  | CSeq of circ * circ
  | CMeasure of gexpr * gexpr
  | CCif of gexpr * circ
  (* Record-parity guard: the body runs iff the XOR over binder < count of
     (record at the slot AND the classical mask) is 1.  Slot and mask may mention
     the binder; the mask reads no record. *)
  | CCifPar of string * gexpr * gexpr * gpred * circ
  | CEmbed of gexpr * circ
  | CForRange of string * gexpr * gexpr * circ
  | CForRangeH of string * gexpr * gexpr * circ
  | CForRangeDown of string * gexpr * circ
  | CIte of gpred * circ * circ
  | CCall of string * gexpr list * mapx

(** There is no `callRev` constructor, and that is the design: a reversed call is a call to `!rev!g`, so the
    direction rides on the name and survives substitution, placement, `peval` and fuel exhaustion — the four
    places an `inv` node could be separated from the body it was meant to reverse. *)
let rev_prefix = "!rev!"

(** **The direction rides on the name, so every by-name lookup must strip it.**

    This pair is defined here and not in `Qec_ast`, one layer up, so that `ppmc` can reach it: `.qppm` is
    below `.qec`, so the resource counter cannot depend on `Qec_ast` without inverting the layering. With a
    gadget memo keyed on the raw name, `!rev!andChain` is in no memo, the miss arm is `zero_counts`, and the
    uncompute half of every compute/uncompute pair is declared free: `GroverLegacy`'s `mcz` would claim 7
    magic states for a body that spends 14. `Qec_ast` delegates to it, so the rule stated there — every
    by-name lookup must go through `callee_of` — has one implementation. *)
let is_reversed (nm : string) : bool =
  String.length nm > String.length rev_prefix && String.sub nm 0 (String.length rev_prefix) = rev_prefix

(** The gadget a call names, with the direction marker stripped. *)
let callee_of (nm : string) : string =
  if is_reversed nm then String.sub nm (String.length rev_prefix) (String.length nm - String.length rev_prefix)
  else nm

let call_rev (n : string) (args : gexpr list) (m : mapx) : circ = CCall (rev_prefix ^ n, args, m)

(* The file. *)

type mapdef = { mname : string; mparams : string list; mbody : mapx }
type gadget_decl = { dname : string; dparams : string list; dwidth : gexpr; dcwidth : gexpr; dbody : circ }
type prog_decl = { pname : string; pqubits : gexpr; precords : gexpr; pbody : circ }

(** A line of the source: its file, and its number there from 1 on. *)
type line = { file : string; number : int; text : string }

type prog_file = {
  fpreamble : string list;
      (* The declarations that lead the artifact.  A `.qppm` that opens with
       `code surface d=3` when no `.prog` declares it cannot be the compilation of
       its source.  The rule is that the source's own declaration
       wins: `code surface d=3` in the `.qppm` is a property of the program,
       declared by the source, not by the invocation.  The source is where
       it is declared, and this field carries it through verbatim -- comment lines
       included, because the `witness` block's prose cites the file and line that
       justifies the setting and no compiler could re-derive that. *)
  fparams : string list;
  famps : string list (* text, header order *);
  fdefines : string list (* text, with continuations *);
  fmaps : mapdef list;
  fgadgets : gadget_decl list;
  fprograms : prog_decl list;
  fsites : (circ * line) list;
      (** each statement that was read, the same value and not a copy, with its line *)
}

let empty_prog_file =
  {
    fpreamble = [];
    fparams = [];
    famps = [];
    fdefines = [];
    fmaps = [];
    fgadgets = [];
    fprograms = [];
    fsites = [];
  }

(** The base of a unit's record slots: slot `k` is `rec_base_var + k` until `Progc` resolves it. *)
let rec_base_var = "#recBase"

(** The circuit with `f` applied to the arguments of every call. *)
let rec circ_map_call (fn : string -> gexpr list -> gexpr list) (c : circ) : circ =
  match c with
  | CCall (nm, args, m) -> CCall (nm, fn nm args, m)
  | CSeq (a, b) -> CSeq (circ_map_call fn a, circ_map_call fn b)
  | CCif (g, b) -> CCif (g, circ_map_call fn b)
  | CCifPar (v, n, s, p, b) -> CCifPar (v, n, s, p, circ_map_call fn b)
  | CCtrl (g, b) -> CCtrl (g, circ_map_call fn b)
  | CEmbed (o, b) -> CEmbed (o, circ_map_call fn b)
  | CForRange (v, lo, hi, b) -> CForRange (v, lo, hi, circ_map_call fn b)
  | CForRangeH (v, lo, hi, b) -> CForRangeH (v, lo, hi, circ_map_call fn b)
  | CForRangeDown (v, hi, b) -> CForRangeDown (v, hi, circ_map_call fn b)
  | CIte (p, x, y) -> CIte (p, circ_map_call fn x, circ_map_call fn y)
  | _ -> c
