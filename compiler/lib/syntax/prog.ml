(* ────────────────────────────────────────────────────────────────────────────
   prog.ml — **THE `.prog` SURFACE, IN OCaml.**

   Mirrors  FormalRV/QParam/GateLang.lean        (GExpr, GPred, Circ, MapExpr)
        and FormalRV/QParamSpec/Parser.lean      (the reader)

   ★★★ THE ACCEPTANCE TEST IS BYTE IDENTITY, NOT PLAUSIBILITY.  This module and
   `ppmc.ml` exist to reproduce, exactly, the text `scripts/emitters/EmitQppmExamples.lean`
   writes.  A port that is "morally the same compiler" is worth nothing: the
   `.qppm` artifacts are inputs to proofs, and a one-character difference is a
   different program.  `qppmc progc --check` diffs against the shipped artifact
   and reports the FIRST divergent line.

   ⚠⚠ SO EVERY SIMPLIFICATION IS A BUG.  `GExpr.prettyP` deliberately does not
   fold `x+0`, does not reassociate, and parenthesises the right operand of
   `+`/`-` only when it is itself `+`/`-`.  All three are reproduced here for
   the reasons the Lean file gives, not because they look right.

   ⚠ BYTE SCANNING IS SOUND FOR THIS GRAMMAR.  Lean's parser walks CODEPOINTS;
   this one walks BYTES.  Every operator and bracket the scanner looks for is
   ASCII, and a UTF-8 continuation byte is always >= 0x80, so a byte match can
   never land inside a multi-byte character.  The one non-ASCII operator, `·`
   (U+00B7 = C2 B7), is matched as its two-byte sequence and its lead byte sits
   at the true position.  Recorded because "it happened to work on the corpus"
   is not the same claim.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr

exception Perr of string

let err fmt = Printf.ksprintf (fun s -> raise (Perr s)) fmt

(* ── §0.  String helpers, matching Lean's `String` API where it matters. ──── *)

let is_space c = c = ' ' || c = '\t' || c = '\n' || c = '\r'

let trim (s : string) : string =
  let n = String.length s in
  let i = ref 0 and j = ref n in
  while !i < n && is_space s.[!i] do incr i done;
  while !j > !i && is_space s.[!j - 1] do decr j done;
  String.sub s !i (!j - !i)

let starts_with p s =
  String.length s >= String.length p && String.sub s 0 (String.length p) = p

let ends_with p s =
  let ls = String.length s and lp = String.length p in
  ls >= lp && String.sub s (ls - lp) lp = p

(** Drop `n` BYTES from the front / back.  ⚠ Lean's `drop`/`dropRight` count
    codepoints; every call site here drops an ASCII keyword or bracket, so the
    two agree.  A call that dropped past a multi-byte character would be a bug
    and there is none. *)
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
      end else incr i
    done;
    List.rev (String.sub s !start (ls - !start) :: !out)
  end

let replace (a : string) (b : string) (s : string) : string =
  String.concat b (split_on a s)

let contains_sub (sub : string) (s : string) : bool =
  List.length (split_on sub s) > 1

(* ── §1.  `GExpr` printing — `GExpr.prettyP`, arm for arm. ────────────────── *)

let is_add_sub = function Add _ | Sub _ -> true | _ -> false

let rec pretty_p (paren : bool) (e : gexpr) : string =
  let wrap s = if paren then "(" ^ s ^ ")" else s in
  match e with
  | Var s -> s
  | Lit n -> string_of_int n
  (* ⚠ NO `+ 0` SIMPLIFICATION — the Lean printer's own note: a printer that
     hides structure misleads its reader, and `encodeAdapter`'s index really is
     `… + 0`. *)
  | Add (a, b) -> wrap (pretty_p false a ^ "+" ^ pretty_p (is_add_sub b) b)
  | Sub (a, b) -> wrap (pretty_p false a ^ "-" ^ pretty_p (is_add_sub b) b)
  | IfLt (x, y, a, b) ->
      "(if " ^ pretty_p false x ^ " < " ^ pretty_p false y ^ " then "
      ^ pretty_p false a ^ " else " ^ pretty_p false b ^ ")"
  | Mul (a, b) -> wrap (pretty_p true a ^ "\xc2\xb7" ^ pretty_p true b)
  | Div (a, b) -> wrap (pretty_p true a ^ "/" ^ pretty_p true b)
  | Pow (a, b) -> pretty_p true a ^ "^(" ^ pretty_p false b ^ ")"
  | Mod (a, b) -> wrap (pretty_p true a ^ " mod " ^ pretty_p true b)
  | Arr (n, i) -> n ^ "[" ^ pretty_p false i ^ "]"
  (* A RECORD BAND, in the surface spelling GRAMMAR.md §6 gives it, and the same
     one the Lean printer writes: a `Lit 1` stride prints as the CONTIGUOUS form,
     so what the reader built is what comes back. *)
  | RecBand (lo, hi, st) ->
      "c[" ^ pretty_p false lo ^ ", " ^ pretty_p false hi
      ^ (match st with Lit 1 -> "" | _ -> " : " ^ pretty_p false st)
      ^ ")"
  (* ★ THE BINDER IS PART OF THE TEXT, which is the whole point: `(\xce\xa3 rv_s < i .
     tSynth[i-rv_s+2])` says which name is bound HERE, so no reader's quantifier can
     capture it.  The shipped columns wrote the body alone and left `s` loose.
     ⚠ ALWAYS PARENTHESISED: a binder's body "extends maximally right" in the spec
       grammar, so an unbracketed sum inside a product would swallow the rest of
       the column.  The corpus's own `3*(\xce\xa3 i < W . czMasked(…))` is bracketed for
       the same reason. *)
  | Sum (v, bd, b) ->
      "(\xce\xa3 " ^ v ^ " < " ^ pretty_p false bd ^ " . " ^ pretty_p false b ^ ")"

let pretty (e : gexpr) : string = pretty_p false e

(** `GExpr.pred`'s surface, as `Render.predOf` spells it — NOT `GPred.pretty`,
    which prints a retired form the reader refuses. *)
let pred_of = function
  | PTestBit (c, n) -> "(" ^ pretty c ^ " >> " ^ pretty n ^ ") % 2 = 1"
  | PIsZero e -> pretty e ^ " = 0"
  | PNonzero e -> pretty e ^ " != 0"

(* ── §2.  `GExpr` evaluation and the closedness test. ─────────────────────── *)

(** ⚠ CLOSED **UNDER THE BINDERS IN SCOPE**.  A `sum(v, lo, hi, e)` binds `v`, so
    an occurrence of `v` inside `e` is not an open name and does not make the
    expression unevaluable — every other name still does. *)
let rec closed_under (bv : string list) = function
  | Var v -> List.mem v bv
  | Arr _ -> false
  | Lit _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Pow (a, b) | Mod (a, b) ->
      closed_under bv a && closed_under bv b
  | IfLt (x, y, a, b) ->
      closed_under bv x && closed_under bv y && closed_under bv a && closed_under bv b
  (* NEVER CLOSED, for the reason `Arr` is not: its value is read out of an
     environment this layer does not carry. *)
  | RecBand (_, _, _) -> false
  | Sum (v, bd, b) -> closed_under bv bd && closed_under (v :: bv) b

let closed_e (e : gexpr) : bool = closed_under [] e

(** ⚠ `Nat` SEMANTICS THROUGHOUT: subtraction is MONUS, division and mod are
    `Nat`'s (and `x / 0 = 0`, `x % 0 = x`).  An OCaml `/` would raise. *)
let rec eval_e (env : (string * int) list) (e : gexpr) : int =
  match e with
  | Var s -> ( match List.assoc_opt s env with Some v -> v | None -> 0)
  | Lit n -> n
  | Add (a, b) -> eval_e env a + eval_e env b
  | Sub (a, b) -> max 0 (eval_e env a - eval_e env b)
  | Mul (a, b) -> eval_e env a * eval_e env b
  | Div (a, b) -> let d = eval_e env b in if d = 0 then 0 else eval_e env a / d
  | Mod (a, b) -> let d = eval_e env b in if d = 0 then eval_e env a else eval_e env a mod d
  | Pow (a, b) ->
      let base = eval_e env a and k = eval_e env b in
      let rec go acc i = if i <= 0 then acc else go (acc * base) (i - 1) in
      go 1 k
  | Arr _ -> 0
  | IfLt (x, y, a, b) -> if eval_e env x < eval_e env y then eval_e env a else eval_e env b
  (* ⚠ SAME CONVENTION AS `Arr` ABOVE, AND UNREACHABLE IN PRACTICE: a `RecBand` is
     built only by the SPEC dialect's `requires` reader, which lives on the Lean side;
     `progc` never puts one in a wire index.  `closed_e` says `false` for it, so no
     caller in this compiler asks for its value. *)
  | RecBand (_, _, _) -> 0
  (* ★ EVALUATED AS THE SUM IT IS, with the binder bound in the local env. *)
  | Sum (v, bd, b) ->
      let z = eval_e env bd in
      let acc = ref 0 in
      for k = 0 to z - 1 do
        acc := !acc + eval_e ((v, k) :: env) b
      done;
      !acc

let eval0 (e : gexpr) : int = eval_e [] e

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
  | IfLt (x, y, a, b) -> IfLt (subst_e s x, subst_e s y, subst_e s a, subst_e s b)
  | RecBand (lo, hi, st) -> RecBand (subst_e s lo, subst_e s hi, subst_e s st)
  (* ⚠ THE BINDER SHADOWS.  A substitution reaching a `sum(v, …)` must not rewrite
     the `v` the node itself binds — that is what "capture-free" means, and it is
     the whole reason the arm carries its binder. *)
  | Sum (v, bd, b) ->
      let s' = List.filter (fun (x, _) -> not (String.equal x v)) s in
      Sum (v, subst_e s bd, subst_e s' b)

(** `foldE` — ⚠ ONLY for DERIVED counts, never for a program term.  The Lean
    file states the reason: folding a program index broke round-tripping, while
    an unfolded resource count reads `0+(0+(0+(1+…)))`. *)
(* Preserve unchanged immutable nodes: every P6 record address can then share
   its existing symbolic prefix. The rules and printed constructors are the
   same; no cache or alternative arithmetic normalizer is involved. *)
let rec fold_e (e : gexpr) : gexpr =
  match e with
  | Add (a, b) -> (
      match (fold_e a, fold_e b) with
      | Lit 0, y -> y
      | x, Lit 0 -> x
      | Lit m, Lit n -> Lit (m + n)
      | x, y -> if x==a && y==b then e else Add (x, y))
  | Sub (a, b) -> (
      match (fold_e a, fold_e b) with
      | x, Lit 0 -> x
      | Lit m, Lit n -> Lit (max 0 (m - n))
      | x, y -> if x==a && y==b then e else Sub (x, y))
  | Mul (a, b) -> (
      match (fold_e a, fold_e b) with
      | Lit 0, _ | _, Lit 0 -> Lit 0
      | Lit 1, y -> y
      | x, Lit 1 -> x
      | Lit m, Lit n -> Lit (m * n)
      | x, y -> if x==a && y==b then e else Mul (x, y))
  | e -> e

(* ── §2b.  ★★ BOUNDING A `GExpr` OVER ITS LOOP BINDER. ────────────────────

   The MIRROR of `Gexpr.extremes`/`Gexpr.bound_over`, one index language up.  R2
   already had this for `IdxExpr`; the `.qppm` producer did not, and that is
   exactly what let the old loop rule price a body footprint with `eval0` — grounding the
   binder at ZERO and collapsing a parameter-dependent nested loop's footprint to
   nothing, so two trips of an outer loop prepared the SAME ancilla.

   ⚠ THE ANSWER IS A BOUND, NEVER A GUESS.  A width this cannot dominate comes
     back `None` and the caller REFUSES by name — a footprint laid out at a pitch
     nobody proved is how trips come to overlap in silence. *)

(** Does [v] occur free in [e]? *)
let rec mentions_e (v : string) (e : gexpr) : bool =
  match e with
  | Var u -> String.equal u v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Pow (a, b) | Mod (a, b) ->
      mentions_e v a || mentions_e v b
  | Arr (_, i) -> mentions_e v i
  | IfLt (x, y, a, b) ->
      mentions_e v x || mentions_e v y || mentions_e v a || mentions_e v b
  | RecBand (lo, hi, st) -> mentions_e v lo || mentions_e v hi || mentions_e v st
  (* the node's own binder is not free below it *)
  | Sum (u, bd, b) ->
      mentions_e v bd || ((not (String.equal u v)) && mentions_e v b)

(** `Some (l, h)`: binder-free `l`, `h` with `l <= e[v] <= h` for every `v` in
    `[lo, hi)` over ℕ (monus, floor division).  `None`: a table read or a record
    band at the binder, which no endpoint bounds. *)
let rec extremes_e ~(v : string) ~(lo : gexpr) ~(hi : gexpr) (e : gexpr) :
    (gexpr * gexpr) option =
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
      both (fun (_, ha) (lb, _) ->
        let upper = match fold_e lb with
          | Lit k when k > 0 -> Div (ha, Lit k)
          | _ -> ha
        in (Lit 0, upper)) a b
  | Pow (a, b) ->
      if not (mentions_e v e) then Some (e, e)
      else if not (mentions_e v b) then
        Option.map (fun (la, ha) -> (Pow (la, b), Pow (ha, b))) (go a)
      else (
        match a with
        | Lit k when k >= 1 -> Option.map (fun (lb, hb) -> (Pow (a, lb), Pow (a, hb))) (go b)
        | _ -> None)
  (* ★ A REMAINDER IS BOUNDED BY ITS MODULUS, NOT ONLY BY ITS DIVIDEND.  `x % 2`
     is at most 1 however large `x` is — and the dividend bound is what made a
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
  (* Only one branch is taken, so their SUM dominates — `GExpr` has no `max`. *)
  | IfLt (x, y, a, b) ->
      if not (mentions_e v e) then Some (e, e)
      else (
        match (go x, go y, go a, go b) with
        | Some _, Some _, Some (_, ha), Some (_, hb) -> Some (Lit 0, Add (ha, hb))
        | _ -> None)
  | Arr (_, i) -> if mentions_e v i then None else Some (e, e)
  | RecBand (_, _, _) -> if mentions_e v e then None else Some (e, e)
  (* A sum whose range or body still varies with an OUTER binder has no endpoint
     bound this walk can produce; the outer loop wraps it in a `Sum` of its own
     instead of pricing it at a pitch. *)
  | Sum (_, _, _) -> if mentions_e v e then None else Some (e, e)

(** `Some b`: a binder-free `b` with `e[v] <= b` for every `v` in `[lo, hi)`. *)
let bound_over_e ~(v : string) ~(lo : gexpr) ~(hi : gexpr) (e : gexpr) : gexpr option =
  if not (mentions_e v e) then Some e
  else if mentions_e v lo || mentions_e v hi then None
  else Option.map (fun (_, h) -> fold_e h) (extremes_e ~v ~lo ~hi e)


(* ── §3.  ★ THE CIRCUIT.  `GateLang.Circ`, arm for arm. ──────────────────── *)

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

(** ★★ THERE IS NO `callRev` CONSTRUCTOR, and that is the design: a reversed call
    is a call to `!rev!g`, so the DIRECTION rides on the NAME and survives
    substitution, placement, `peval` and fuel exhaustion — the four places an
    `inv` NODE could be separated from the body it was meant to reverse. *)
let rev_prefix = "!rev!"

(** ★★ **THE DIRECTION RIDES ON THE NAME, SO EVERY BY-NAME LOOKUP MUST STRIP IT.**

    ⚠⚠⚠ THIS PAIR LIVED ONLY IN `Qec_ast`, ONE LAYER UP, AND `ppmc` COULD NOT
      REACH IT.  `.qppm` is BELOW `.qec`, so the resource counter could not depend
      on `Qec_ast` without inverting the layering — and it therefore keyed its
      gadget memo on the RAW name.  `!rev!andChain` is in no memo, the miss arm is
      `zero_counts`, and the uncompute half of every compute/uncompute pair was
      declared FREE: `GroverLegacy`'s `mcz` claimed 7 magic states for a body that
      spends 14.
    ★ DEFINED HERE AND DELEGATED TO from `Qec_ast`, so the standing rule quoted
      there — "EVERY BY-NAME LOOKUP MUST GO THROUGH `callee_of`" — has ONE
      implementation instead of three. *)
let is_reversed (nm : string) : bool =
  String.length nm > String.length rev_prefix
  && String.sub nm 0 (String.length rev_prefix) = rev_prefix

(** The gadget a call names, with the direction marker stripped. *)
let callee_of (nm : string) : string =
  if is_reversed nm then
    String.sub nm (String.length rev_prefix) (String.length nm - String.length rev_prefix)
  else nm

let call_rev (n : string) (args : gexpr list) (m : mapx) : circ =
  CCall (rev_prefix ^ n, args, m)

(* ── §4.  The file. ───────────────────────────────────────────────────────── *)

type mapdef = { mname : string; mparams : string list; mbody : mapx }

type gadget_decl =
  { dname : string
  ; dparams : string list
  ; dwidth : gexpr
  ; dcwidth : gexpr
  ; dbody : circ }

type prog_decl =
  { pname : string; pqubits : gexpr; precords : gexpr; pbody : circ }

type prog_file =
  { fpreamble : string list
    (* [!!!] THE ARTIFACT CARRIED A DECLARATION ITS SOURCE DID NOT.  16 of the 22
       shipped `.qppm` open with a three-line comment and `code surface d=3`, and
       NO `.prog` declares it -- so the artifact could not be the compilation of
       its source, and `progc --check` reported 16 DIFFERS whose whole divergence
       was that five-line prologue.  `main.ml` states the rule the other way
       round: "THE SOURCE'S OWN DECLARATION WINS ... `code surface d=3` in the
       `.qppm` is a property of the program", and the artifact's own comment says
       "Declared by the SOURCE, not by the invocation".  The source is now where
       it is declared, and this field carries it through VERBATIM -- comment lines
       included, because the `witness` block's prose cites the file and line that
       justifies the setting and no compiler could re-derive that. *)
  ; fparams : string list
  ; famps : string list          (* text, header order *)
  ; fdefines : string list       (* text, with continuations *)
  ; fmaps : mapdef list
  ; fgadgets : gadget_decl list
  ; fprograms : prog_decl list }

let empty_prog_file =
  { fpreamble = []; fparams = []; famps = []; fdefines = []; fmaps = []; fgadgets = []
  ; fprograms = [] }

(* ── §5.  THE READER. ─────────────────────────────────────────────────────── *)

let strip_comment (l : string) : string = List.hd (split_on "#" l)

(** Indentation in units of TWO spaces, exactly as `Parser.indentOf`. *)
let indent_of (l : string) : int =
  let n = String.length l in
  let i = ref 0 in
  while !i < n && l.[!i] = ' ' do incr i done;
  !i / 2

let split_commas (s : string) : string list =
  let out = ref [] and cur = Buffer.create 32 and depth = ref 0 in
  String.iter
    (fun ch ->
      if ch = '(' || ch = '[' then (incr depth; Buffer.add_char cur ch)
      else if ch = ')' || ch = ']' then (decr depth; Buffer.add_char cur ch)
      else if ch = ',' && !depth = 0 then (out := Buffer.contents cur :: !out; Buffer.clear cur)
      else Buffer.add_char cur ch)
    s;
  out := Buffer.contents cur :: !out;
  List.filter (fun x -> x <> "") (List.map trim (List.rev !out))

(** Net bracket depth of a line — `Parser.netOpen`. *)
let net_open (s : string) : int =
  let d = ref 0 in
  String.iter (fun c -> if c = '(' || c = '[' then incr d else if c = ')' || c = ']' then decr d) s;
  !d

(* ── §5a.  Expressions. ───────────────────────────────────────────────────── *)

(** Split on the LAST top-level occurrence of any operator (left-assoc).
    ⚠ `//` MUST BE TRIED BEFORE `/`, and a `/` whose predecessor is `/` is
    skipped — otherwise `a // b` splits as `a /` `/ b`. *)
let split_top (s : string) (ops : string list) : (string * string * string) option =
  let n = String.length s in
  let depth = ref 0 and res = ref None and i = ref n in
  while !res = None && !i > 0 do
    decr i;
    let c = s.[!i] in
    if c = ')' || c = ']' then incr depth
    else if c = '(' || c = '[' then decr depth
    else if !depth = 0 then
      List.iter
        (fun op ->
          if !res = None then begin
            let ol = String.length op in
            if !i + ol <= n && String.sub s !i ol = op then begin
              let second_slash = op = "/" && !i > 0 && s.[!i - 1] = '/' in
              if !i > 0 && not second_slash then
                res := Some (String.sub s 0 !i, op, String.sub s (!i + ol) (n - !i - ol))
            end
          end)
        ops
  done;
  !res

(** `nm(a, b, …)` with the closing paren at the very end — `Parser.asCall`. *)
let as_call (s : string) : (string * string list) option =
  if not (ends_with ")" s) then None
  else
    match String.index_opt s '(' with
    | None -> None
    | Some i ->
        let nm = trim (String.sub s 0 i) in
        if nm = "" then None
        else begin
          let depth = ref 0 and close = ref (-1) in
          String.iteri
            (fun j c ->
              if j >= i then
                if c = '(' then incr depth
                else if c = ')' then begin
                  decr depth;
                  if !depth = 0 && !close < 0 then close := j
                end)
            s;
          if !close <> String.length s - 1 then None
          else Some (nm, split_commas (String.sub s (i + 1) (String.length s - i - 2)))
        end

let is_all_digit s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s

let is_ident_char c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_'

let rec add_level (s : string) : gexpr =
  let s = trim s in
  if starts_with "if " s then pow_level s
  else
    match split_top s [ "+"; "-" ] with
    | Some (l, "+", r) -> Add (add_level (trim l), mul_level (trim r))
    | Some (l, "-", r) -> Sub (add_level (trim l), mul_level (trim r))
    | _ -> mul_level s

and mul_level (s : string) : gexpr =
  match split_top s [ "\xc2\xb7"; "*"; " mod "; "%"; "//"; "/" ] with
  | Some (l, "\xc2\xb7", r) | Some (l, "*", r) -> Mul (mul_level (trim l), pow_level (trim r))
  | Some (l, "%", r) | Some (l, " mod ", r) -> Mod (mul_level (trim l), pow_level (trim r))
  | Some (l, "//", r) | Some (l, "/", r) -> Div (mul_level (trim l), pow_level (trim r))
  | _ -> pow_level s

and pow_level (s : string) : gexpr =
  match split_top s [ "^" ] with
  | Some (l, _, r) ->
      let r = trim r in
      let inner = if starts_with "(" r && ends_with ")" r then drp_r 1 (drp 1 r) else r in
      Pow (atom (trim l), add_level (trim inner))
  | _ -> atom s

and atom (s : string) : gexpr =
  let s = trim s in
  if s = "" then err "empty index expression";
  if starts_with "if " s then begin
    match split_on " then " (drp 3 s) with
    | [ cond; rest ] -> (
        match split_on " < " cond with
        | [ x; y ] -> (
            match split_on " else " rest with
            | [ a; b ] ->
                IfLt (add_level (trim x), add_level (trim y), add_level (trim a), add_level (trim b))
            | _ -> err "conditional has no `else`: %s" s)
        | _ -> err "a conditional's test must be `x < y`: %s" cond)
    | _ -> err "malformed conditional: %s" s
  end
  else if starts_with "(" s && ends_with ")" s then add_level (drp_r 1 (drp 1 s))
  else
    match as_call s with
    | Some (nm, [ x; y ]) when nm = "max" || nm = "min" ->
        let a = add_level (trim x) and b = add_level (trim y) in
        (* ★ DESUGARED, not new constructors: `ifLt` already exists. *)
        if nm = "max" then IfLt (a, b, b, a) else IfLt (a, b, a, b)
    | Some (nm, _) when nm = "max" || nm = "min" -> err "`%s` takes exactly two arguments: %s" nm s
    | Some (nm, _) ->
        (* ⚠ THE PROGRAM DIALECT REFUSES A `define` CALL — §9.3.  Refusing by name
           is the point; "unparseable index expression" named nothing. *)
        err "`%s(…)`: a `define` is a SPEC function and may not appear in a program body \
             or a wire index (GRAMMAR.md §9.3)" nm
    | None ->
        if ends_with "]" s then
          match split_on "[" s with
          | [ nm; rest ] -> Arr (trim nm, add_level (drp_r 1 rest))
          | _ -> err "malformed array index: %s" s
        else if is_all_digit s then Lit (int_of_string s)
        else if String.for_all is_ident_char s && s <> "" then Var s
        else err "unparseable index expression: %s" s

let parse_expr (s : string) : gexpr = add_level s

let args_of (inside : string) : gexpr list = List.map parse_expr (split_commas inside)

(** `recBaseVar` — a record slot is resolved against the unit's record base. *)
let rec_base_var = "#recBase"

let parse_slot (s : string) : gexpr =
  let t = trim s in
  if not (starts_with "c[" t && ends_with "]" t) then
    err "expected a classical register slot `c[k]`, got `%s`" t;
  Add (Var rec_base_var, parse_expr (drp_r 1 (drp 2 t)))

(* ── §5b.  Predicates. ────────────────────────────────────────────────────── *)

let rec parse_pred (s : string) : gpred * bool =
  (* ~ ASCII ESCAPES, NOT LITERAL UTF-8.  A previous edit round-tripped these
     three characters through latin-1 and DOUBLE-ENCODED them, so the replace
     never fired and every `if i != 0:` in the corpus was refused. *)
  let s = replace "≥" ">=" (replace "≤" "<=" (replace "≠" "!=" (trim s))) in
  if starts_with "not " s then
    let p, n = parse_pred (drp 4 s) in
    (p, not n)
  else
    (* ★★★ `(e >> k) % 2 = 1` — THE BIT TEST, WRITTEN AS ARITHMETIC.  `bit k of e`
       was retired because it did not say which end `k` counts from.
       ⚠ THE `= 0` FORM IS THE SAME PREDICATE WITH THE POLARITY BIT SET, not a
       different one — `GPred` has no negation, so `not` is realised by SWAPPING
       the branches of the `ite` it guards. *)
    let bit_test (body : string) (neg : bool) : gpred * bool =
      let inner =
        if starts_with "(" body && ends_with ")" body then drp_r 1 (drp 1 body) else body
      in
      match split_on ">>" inner with
      | [ e; k ] -> (PTestBit (parse_expr (trim e), parse_expr (trim k)), neg)
      | _ -> err "a bit test is `(e >> k) %% 2 = %d`; got `%s`" (if neg then 0 else 1) s
    in
    if ends_with "% 2 = 1" s then bit_test (trim (drp_r 7 s)) false
    else if ends_with "% 2 = 0" s then bit_test (trim (drp_r 7 s)) true
    else if ends_with "!= 0" s then (PNonzero (parse_expr (drp_r 4 s)), false)
    else if ends_with "= 0" s then (PIsZero (parse_expr (drp_r 3 s)), false)
    else if starts_with "bit " s then
      err "`bit k of e` is gone — write `(e >> k) %% 2 = 1`, where `>>` is a RIGHT shift"
    else err "unparseable predicate: %s" s

(* `when ⊕ i < n . (c[e] ∧ P):` -- the record-parity guard (scratch). *)
let parse_parity_guard (s : string) (body : circ) : circ =
  let s = trim s in
  match split_on " . " s with
  | [ range; term ] ->
      let binder, count = match split_on "<" range with
        | [ v; n ] -> (trim v, parse_expr (trim n))
        | _ -> err "a record-parity guard binds `i < n`; got `%s`" range in
      let term = trim term in
      let term = if starts_with "(" term && ends_with ")" term
        then trim (drp_r 1 (drp 1 term)) else term in
      (match split_on "\xe2\x88\xa7" term with
       | [ slot; mask ] ->
           let pred, neg = parse_pred (trim mask) in
           if neg then err "a record-parity mask must be a positive predicate; got `%s`" mask;
           CCifPar (binder, count, parse_slot (trim slot), pred, body)
       | _ -> err "a record-parity term is `(c[e] \xe2\x88\xa7 P)`; got `%s`" term)
  | _ -> err "a record-parity guard is `\xe2\x8a\x95 i < n . (c[e] \xe2\x88\xa7 P)`; got `%s`" s

(* ── §5c.  Maps. ──────────────────────────────────────────────────────────── *)

let parse_map_def (t : string) : mapdef =
  match split_on "=" (drp 4 t) with
  | [ lhs; rhs ] ->
      let lhs = trim lhs and rhs = trim rhs in
      let head_part, binder =
        if ends_with ")" lhs then
          match split_on "(" lhs with
          | parts when List.length parts >= 3 ->
              let last = List.nth parts (List.length parts - 1) in
              ( String.concat "(" (List.filteri (fun i _ -> i < List.length parts - 1) parts)
              , Some (trim (drp_r 1 last)) )
          | _ -> (lhs, None)
        else (lhs, None)
      in
      let nm, ps =
        match as_call (trim head_part) with
        | Some (nm, ps) -> (nm, ps)
        | None -> (trim head_part, [])
      in
      let body =
        if starts_with "[" rhs && ends_with "]" rhs then
          MTable (List.map parse_expr (split_commas (drp_r 1 (drp 1 rhs))))
        else
          let e = parse_expr rhs in
          match binder with
          | Some v when v <> "" -> MGen (subst_e [ (v, Var idx_var) ] e)
          | _ -> MGen e
      in
      { mname = nm; mparams = ps; mbody = body }
  | _ -> err "malformed map definition: %s" t

let use_map (maps : mapdef list) (t : string) : mapx =
  let t = trim t in
  if not (ends_with ")" t) then err "malformed placement: %s  (expected `name(args)`)" t;
  match as_call t with
  | None -> err "malformed placement: %s" t
  | Some (nm, argss) -> (
      let args = List.map parse_expr argss in
      match List.find_opt (fun m -> m.mname = nm) maps with
      | None -> err "unknown map `%s` — declare it with `map %s(...)(i) = ...`" nm nm
      | Some m ->
          if List.length m.mparams <> List.length args then
            err "map `%s` expects %d argument(s), got %d" nm (List.length m.mparams)
              (List.length args);
          (* ⚠ `#i` is FILTERED OUT of the substitution — the local index survives. *)
          let s = List.combine m.mparams args in
          let s = List.filter (fun (v, _) -> v <> idx_var) s in
          ( match m.mbody with
          | MGen e -> MGen (subst_e s e)
          | MTable es -> MTable (List.map (subst_e s) es) ))

(* ── §5d.  Blocks. ────────────────────────────────────────────────────────── *)

(* ⚠ `spec {` IS *NOT* A UNIT HEAD.  It is the authored OBLIGATION block
   (`Spec_decl`), a single-line header declaration like `machine `; only the
   multi-line semantic `spec <name>:` opens a unit.  One character separates
   them, and `spec {` starts with `spec ` too, so the brace must be tested
   FIRST — otherwise `join_header_line` would swallow the lines below it
   looking for a `:` that never comes. *)
let opens_unit t =
  starts_with "gadget " t || starts_with "program" t
  || (starts_with "spec " t && not (Spec_decl.is_spec_block t))

let rec join_open_brackets (t : string) (rest : string list) : string * string list =
  if net_open t <= 0 then (t, rest)
  else match rest with
    | [] -> (t, [])
    | l :: ls -> join_open_brackets (t ^ " " ^ trim (strip_comment l)) ls

let rec join_header_line (t : string) (rest : string list) : string * string list =
  if net_open t <= 0 && ends_with ":" t then (t, rest)
  else
    match rest with
    | [] -> (t, [])
    | l :: ls ->
        let nxt = trim (strip_comment l) in
        if nxt = "" then join_header_line t ls
        else if opens_unit nxt then (t, l :: ls)
        else join_header_line (t ^ " " ^ nxt) ls

let rec parse_block (maps : mapdef list) (ind : int) (ls : string list) : circ * string list =
  match ls with
  | [] -> (CSkip, [])
  | l :: rest ->
      let body = strip_comment l in
      if trim body = "" then parse_block maps ind rest
      else if indent_of body < ind then (CSkip, ls)
      else begin
        let t, rest = join_open_brackets (trim body) rest in
        let stmt, rem = parse_one maps ind t rest in
        let more, rem' = parse_block maps ind rem in
        ((if more = CSkip then stmt else CSeq (stmt, more)), rem')
      end

and parse_one (maps : mapdef list) (ind : int) (t : string) (rest : string list) :
    circ * string list =
  if ends_with ":" t then begin
    let head = trim (drp_r 1 t) in
    let inner, rem = parse_block maps (ind + 1) rest in
    if starts_with "when " head then begin
      let guard = trim (drp 5 head) in
      if starts_with "\xe2\x8a\x95" guard then (parse_parity_guard (drp 3 guard) inner, rem)
      else (CCif (parse_slot guard, inner), rem)
    end
    else if starts_with "ctrl " head then (CCtrl (parse_expr (drp 5 head), inner), rem)
    else if starts_with "@ " head then
      err "a placed BLOCK is not syntax: `@ map` is a POSTFIX on a gadget call.  Got: %s" head
    else if starts_with "for " head then begin
      let d = trim (drp 4 head) in
      let d = replace "\xe2\x89\xa5" ">=" (replace "\xe2\x89\xa4" "<=" d) in
      if ends_with ">= 0" d then
        match split_on ">" (drp_r 4 d) with
        | [ hi; vn ] -> (CForRangeDown (trim vn, parse_expr hi, inner), rem)
        | _ -> err "malformed descending loop: %s" head
      else begin
        let d, head_first =
          if ends_with " headfirst" d then (trim (drp_r 10 d), true) else (d, false)
        in
        match split_on "<" d with
        | [ lo; mid; hi ] ->
            let m = trim mid in
            let lo_raw = parse_expr lo in
            let lo_e, vn =
              if starts_with "=" m then (lo_raw, trim (drp 1 m))
              else (Add (lo_raw, Lit 1), m)
            in
            let hi_e = parse_expr hi in
            ( (if head_first then CForRangeH (vn, lo_e, hi_e, inner)
               else CForRange (vn, lo_e, hi_e, inner))
            , rem )
        | _ -> err "malformed loop: %s  (expected `for lo <= v < hi:`)" head
      end
    end
    else if starts_with "if " head then begin
      let p, neg = parse_pred (drp 3 head) in
      let mk a b = if neg then CIte (p, b, a) else CIte (p, a, b) in
      match rem with
      | e :: rest' ->
          let eb = strip_comment e in
          if indent_of eb = ind && trim eb = "else:" then
            let else_c, rem' = parse_block maps (ind + 1) rest' in
            (mk inner else_c, rem')
          else (mk inner CSkip, rem)
      | [] -> (mk inner CSkip, rem)
    end
    else err "unknown block header: %s" head
  end
  else if starts_with "measure " t then begin
    let body = trim (drp 8 t) in
    match split_on "->" (replace "\xe2\x86\xa6" "->" body) with
    | [ qs; cs ] -> (CMeasure (parse_expr (trim qs), parse_slot (trim cs)), rest)
    | _ -> err "`measure` must say where the outcome goes — write `measure %s -> c[k]`" body
  end
  else
    match split_on " @ " t with
    | call_part :: (_ :: _ as tl) ->
        let k = String.concat " @ " tl in
        let call_part = trim call_part in
        let m = use_map maps k in
        let call_part, rev =
          if starts_with "uncompute " call_part then (trim (drp 10 call_part), true)
          else (call_part, false)
        in
        ( match split_on "(" call_part with
        | nm :: (_ :: _ as parts) ->
            let inside = drp_r 1 (String.concat "(" parts) in
            let nm = trim nm in
            let args = args_of inside in
            if rev then (call_rev nm args m, rest)
            else
              (* ★ `@ shift(a)` on a call IS the call's placement and stays on the call.  The
                 Lean reader refuses a placed BLOCK (`Parser.lean`: "a placed BLOCK is not
                 syntax: `@ map` is a POSTFIX on a gadget call"), and so does the owner
                 (2026-09-21); this arm used to desugar it into `CEmbed`, which the `.qppm`
                 emitter then printed back as the illegal block form. *)
              (CCall (nm, args, m), rest)
        | _ -> err "malformed placed call: %s" t )
    | _ ->
        if starts_with "uncompute " t then
          err "`uncompute` needs a placement too — write `uncompute g(…) @ <map>(…)`: %s" t
        else if ends_with ")" t then
          match split_on "(" t with
          | nm :: (_ :: _ as parts) -> (
              let inside = drp_r 1 (String.concat "(" parts) in
              let nm = trim nm in
              match (nm, args_of inside) with
              | "X", [ q ] -> (CX_ q, rest)
              | "H", [ q ] -> (CH q, rest)
              | "Z", [ q ] -> (CRz (q, Lit 0), rest)
              | "CX", [ a; b ] -> (CCXg (a, b), rest)
              | "CCX", [ a; b; c ] -> (CCCX (a, b, c), rest)
              | "CZ", [ a; b ] -> (CCtrl (a, CRz (b, Lit 0)), rest)
              | "Rz", [ q; k ] -> (CRz (q, k), rest)
              | ("X" | "H" | "Z"), _ -> err "%s needs 1 argument: %s" nm t
              | ("CX" | "CZ"), _ -> err "%s needs 2 arguments: %s" nm t
              | "CCX", _ -> err "CCX needs 3 arguments: %s" t
              | "Rz", _ -> err "Rz needs 2 arguments: %s" t
              | _ ->
                  err
                    "a gadget call needs a PLACEMENT — write `%s(…) @ id()`.  `@ map` is \
                     mandatory (GRAMMAR.md §9.2).  Got: %s"
                    nm t)
          | _ -> err "malformed invocation: %s" t
        else err "unparseable statement: %s" t

(* ── §5e.  Headers and the file. ──────────────────────────────────────────── *)

let last_index_of (c : char) (s : string) : int option =
  let r = ref None in
  String.iteri (fun i ch -> if ch = c then r := Some i) s;
  !r

let parse_gadget_head (t : string) : string * string list * gexpr * gexpr =
  let t = trim (drp_r 1 (trim (drp 7 t))) in
  let close = last_index_of ']' t in
  let cut =
    let lo = match close with Some i -> i | None -> -1 in
    let r = ref None in
    String.iteri (fun i ch -> if !r = None && ch = '(' && i > lo then r := Some i) t;
    !r
  in
  match cut with
  | None -> err "malformed gadget header: %s" t
  | Some i ->
      let decl = String.sub t 0 i in
      let ps = drp (i + 1) t in
      let params = split_commas (trim (drp_r 1 (trim ps))) in
      let nm, widths =
        match String.index_opt decl '[' with
        | None -> (trim decl, "")
        | Some j -> (trim (String.sub decl 0 j), drp_r 1 (trim (drp (j + 1) (trim decl))))
      in
      let w = ref (Lit 0) and cw = ref (Lit 0) in
      List.iter
        (fun part ->
          let part = trim part in
          if starts_with "q:" part then w := parse_expr (drp 2 part)
          (* ★ `c: K` IS BASED THE SAME WAY THE SLOTS ARE, so a range check compares
             like with like.  The author writes the LOCAL count `K`; the term
             carries `#rec + K`, which `dropRecBaseE` strips for a gadget and the
             program's own `q:` width replaces for a program. *)
          else if starts_with "c:" part then cw := Add (Var rec_base_var, parse_expr (drp 2 part))
          else if part <> "" then err "unknown width declaration `%s` in `%s`" part t)
        (split_commas widths);
      (nm, params, !w, !cw)

(** ★ The `amps` line and the `define` table, AS TEXT.  Mirrors
    `SourceSpecs.headerTablesOf`: a `define` body may WRAP, and taking only the
    `define` line would truncate it into a DIFFERENT well-formed expression. *)
let header_tables (lines : string list) : string list * string list =
  let amps = ref [] and defs = ref [] and in_def = ref false in
  List.iter
    (fun l ->
      let noc = List.hd (split_on "#" l) in
      let tl = trim noc in
      if starts_with "amps" noc then begin
        in_def := false;
        List.iter
          (fun x -> if x <> "" && not (List.mem x !amps) then amps := !amps @ [ x ])
          (List.map trim (split_on "," (drp 4 noc)))
      end
      else if starts_with "define" noc then (in_def := true; defs := !defs @ [ tl ])
      else if !in_def && starts_with " " noc && tl <> "" then defs := !defs @ [ "  " ^ tl ]
      else if tl <> "" then in_def := false)
    lines;
  (!amps, !defs)

(** ★★ THE SOURCE `.prog`'s SPEC BLOCKS, BY UNIT, AS TEXT — `specBlocksOf`.
    ⚠ FOUR SKIP RULES, and each one can silently eat a clause: the `resource`
    line and its continuations, blank lines, `#` comments, re-indent to two. *)
let spec_blocks (lines : string list) : (string * string list) list =
  let out = ref [] and cur = ref None and acc = ref [] and in_res = ref false in
  let flush () = match !cur with Some u -> out := !out @ [ (u, !acc) ] | None -> () in
  List.iter
    (fun l ->
      let tl = trim l in
      (* Blank/comment-only lines do not end an active spec or resource block. *)
      if tl = "" || starts_with "#" tl then ()
      else if starts_with "spec " l && ends_with ":" tl then begin
        flush ();
        cur := Some (trim (drp_r 1 (drp 5 tl)));
        acc := [];
        in_res := false
      end
      else if starts_with " " l then begin
        if !cur <> None then
          if starts_with "resource" tl then in_res := not (ends_with "}" tl)
          else if !in_res then (if ends_with "}" tl then in_res := false)
          else if tl <> "" && not (starts_with "#" tl) then acc := !acc @ [ "  " ^ tl ]
      end
      else begin
        flush ();
        cur := None;
        acc := [];
        in_res := false
      end)
    lines;
  flush ();
  !out

let take_indented (ind : int) (ls : string list) : string list * string list =
  let rec go acc = function
    | [] -> (List.rev acc, [])
    | l :: rest ->
        let b = strip_comment l in
        if trim b = "" then go acc rest
        else if indent_of b >= ind then go (l :: acc) rest
        else (List.rev acc, l :: rest)
  in
  go [] ls

(** ★★★ THE FILE READER.  ⚠ `spec` blocks are SKIPPED here and re-read as TEXT
    by `spec_blocks`: the emitter transfers them verbatim, so parsing them into
    an `Assertion` only to print them back would need a printer agreeing with
    the reader exactly — the round-trip this corpus has been bitten by nine
    times. *)
(** {b THE `code` / `witness` PREAMBLE} - the declaration PLUS the comment block
    written directly above it, verbatim and in source order, each block followed
    by one blank line.  That is exactly the shape the shipped artifacts have.

    [!!] TAKEN FROM THE ROOT `.prog` ONLY, NEVER FROM THE `use`-EXPANDED TEXT.
      `expand_uses` splices a used file's header above the using file's, so a
      library's declaration would otherwise LEAK into its caller: `DJ.prog`
      uses `primer.prog` and `DJ.qppm` must NOT carry a `code` line, while
      `modmult.prog` uses `cuccaro.prog` and would have collected TWO.  The
      declaration is a property of the program being compiled, so the root file
      is the only one that may state it. *)
let header_preamble (lines : string list) : string list =
  let out = ref [] and pending = ref [] and stop = ref false in
  List.iter
    (fun l ->
      if not !stop then begin
        let t = trim l in
        if starts_with "program[" t || starts_with "program " t || starts_with "gadget " t
           || (starts_with "spec " t && not (Spec_decl.is_spec_block t))
        then stop := true
        else if starts_with "#" t then pending := !pending @ [ t ]
        else if t = "" then pending := []
        else if starts_with "code " t || starts_with "witness " t
                || starts_with "machine " t || Spec_decl.is_spec_block t then begin
          (* THE MACHINE IS AUTHORED DATA, LIKE `code` AND `witness`.  The owner's
             rule for this layer is "you fill in the Machine and spec; the
             compiler doesn't know" - so the latencies a `.sysprog` header
             declares must be READ from the source and CARRIED, never invented by
             the emitter.  `Rules2` used to type "# cycle = 1000 ns" and
             "factories=1" in as literals; carrying this line is what lets it
             print the source's numbers instead.  Same treatment, same reason,
             same root-file-only rule as the other two. *)
          out := !out @ !pending @ [ t ] @ [ "" ];
          pending := []
        end
        else pending := []
      end)
    lines;
  !out

let parse_file (src : string) : prog_file =
  let lines = List.map (fun l -> replace "\r" "" l) (split_on "\n" src) in
  let amps, defs = header_tables lines in
  let preamble = header_preamble lines in
  (* ★ THE OBLIGATION BLOCK IS VALIDATED AT THE FIRST LAYER THAT SEES IT.
     `Spec_decl.of_lines` refuses a malformed `spec { … }` line AND a second one;
     without this the line would be carried into the `.qppm` unread and only
     refused two layers down, so the diagnostic would name the DERIVED file
     rather than the file the author is editing.  A claim that cannot be read
     must fail where it was written. *)
  (match Spec_decl.of_lines lines with
   | exception Spec_decl.Bad e -> err "%s" e
   | _ -> ());
  let f = ref { empty_prog_file with fpreamble = preamble; famps = amps; fdefines = defs } in
  (* header *)
  let n_hdr = ref 0 and stop = ref false in
  List.iter
    (fun l ->
      if not !stop then begin
        let t = trim (strip_comment l) in
        if starts_with "program[" t || starts_with "program " t || starts_with "gadget " t then
          stop := true
        else begin
          if starts_with "params " t then
            f :=
              { !f with
                fparams =
                  !f.fparams
                  @ List.filter (fun x -> not (List.mem x !f.fparams)) (split_commas (drp 7 t)) }
          else if starts_with "map " t then f := { !f with fmaps = !f.fmaps @ [ parse_map_def t ] }
          else if starts_with "code " t || starts_with "witness " t
                  || starts_with "machine " t || Spec_decl.is_spec_block t then ()
          else if starts_with "arrays " t || starts_with "define " t || starts_with "amps " t then ()
          else if t <> "" && indent_of l = 0 then err "unknown header line: %s" t;
          incr n_hdr
        end
      end)
    lines;
  let rec drop_n n l = if n <= 0 then l else match l with [] -> [] | _ :: t -> drop_n (n - 1) t in
  let ls = ref (drop_n !n_hdr lines) in
  while !ls <> [] do
    match !ls with
    | [] -> ()
    | l :: rest ->
        let t0 = trim (strip_comment l) in
        let t, rest = if opens_unit t0 then join_header_line t0 rest else join_open_brackets t0 rest in
        if t = "" then ls := rest
        else if starts_with "program " t then begin
          let after = trim (drp 8 t) in
          match String.index_opt after '[' with
          | None -> err "a named `program` needs a width bracket; got: %s" t
          | Some i_open ->
              let nm = trim (String.sub after 0 i_open) in
              let brackets = drp_r 1 (drp i_open after) in
              let _, _, w, cw = parse_gadget_head ("gadget " ^ nm ^ brackets ^ "():") in
              let c, rem = parse_block !f.fmaps 1 rest in
              if c = CSkip then err "the `program %s[…]:` block is empty" nm;
              f :=
                { !f with
                  fprograms = !f.fprograms @ [ { pname = nm; pqubits = w; precords = cw; pbody = c } ] };
              ls := rem
        end
        else if starts_with "program[" t then begin
          let _, _, w, cw = parse_gadget_head ("gadget program" ^ drp_r 1 (drp 7 t) ^ "():") in
          let c, rem = parse_block !f.fmaps 1 rest in
          if c = CSkip then err "the `program[…]:` block is empty";
          f :=
            { !f with
              fprograms =
                !f.fprograms @ [ { pname = "program"; pqubits = w; precords = cw; pbody = c } ] };
          ls := rem
        end
        else if starts_with "gadget " t then begin
          let nm, ps, w, cw = parse_gadget_head t in
          let body, rem = parse_block !f.fmaps 1 rest in
          if body = CSkip then err "gadget `%s` has an empty body" nm;
          f :=
            { !f with
              fgadgets =
                !f.fgadgets
                @ [ { dname = nm; dparams = ps; dwidth = w; dcwidth = cw; dbody = body } ] };
          ls := rem
        end
        else if Spec_decl.is_spec_block t then
          (* ⚠ NOT A UNIT.  The authored obligation block belongs to the header;
             reaching it here means it was written BELOW the first `gadget`, where
             `header_preamble` has already stopped looking and would silently drop
             it.  Refuse rather than lose the author's claim. *)
          err "a `spec { … }` obligation block must sit in the header, above the first `gadget`/`program`: %s" t
        else if starts_with "spec " t then begin
          (* ⚠ SKIPPED — re-read as TEXT by `spec_blocks`.  See the docstring. *)
          let _, rem = take_indented 1 rest in
          ls := rem
        end
        else if t = "" then ls := rest
        else err "unparseable top-level line: %s" t
  done;
  !f

(* ── §6.  `resolveRecArgs` — §9.6 SURFACE → PHYSICAL.

   ⚠⚠ NOT OPTIONAL AND NOT IDEMPOTENT.  A top-level call passing a RECORD BASE
   compiles a DIFFERENT circuit without it:
       MeasAdder  `gidneyAddMeasured` arg `cb`:  0  should be  3*n
       Lookup     `unaryQROMCoh`      arg `cb`:  0  should be  ctlW + 1
   Exactly one application per pipeline. ─────────────────────────────────── *)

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
