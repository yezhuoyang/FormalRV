(* ────────────────────────────────────────────────────────────────────────────
   THE .qppm READER.  Text in, `Qppm_ast.ast` out.

   Mirrors FormalRV/QParamPPM/{Parser,File}.lean.  The layout rule, the operator
   spellings and every statement keyword are that reader's, so a file that parses
   there parses here.

   ⚠ FOUR TRAPS THE LEAN READER PAID FOR, INHERITED DELIBERATELY:
     1. `frame(pi/2^(0+2)) Z q[0]` — the ANGLE'S OWN PARENTHESES must be MATCHED,
        never `split_on ")"`, which cuts at the INNER one.
     2. `ppmrot(...)` — same.
     3. A call splits on the FIRST `(` only; `split_on "("` cuts at every one.
     4. The sign is a PREFIX test, NEVER a search: 14 of the corpus's 19 ppmrot
        exponents contain their own `-` (`pi/2^(g-i-1+1)`), and anything looking
        for `-` ANYWHERE reads a subtraction as the rotation's direction.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Qppm_ast

exception Parse_error of string

let fail fmt = Printf.ksprintf (fun s -> raise (Parse_error s)) fmt

(* ── §0.  Small string helpers. ───────────────────────────────────────────── *)

let is_space c = c = ' ' || c = '\t' || c = '\r'

let trim s =
  let n = String.length s in
  let i = ref 0 and j = ref n in
  while !i < !j && is_space s.[!i] do incr i done;
  while !j > !i && is_space s.[!j - 1] do decr j done;
  String.sub s !i (!j - !i)

let starts_with p s =
  String.length s >= String.length p && String.sub s 0 (String.length p) = p

let ends_with p s =
  let ls = String.length s and lp = String.length p in
  ls >= lp && String.sub s (ls - lp) lp = p

let drop n s = if String.length s <= n then "" else String.sub s n (String.length s - n)
let drop_r n s = if String.length s <= n then "" else String.sub s 0 (String.length s - n)

(** Split on every top-level (bracket-depth 0) occurrence of [sep]. *)
let split_top (sep : char) (s : string) : string list =
  let out = ref [] and buf = Buffer.create 32 and depth = ref 0 in
  String.iter
    (fun c ->
      if c = '(' || c = '[' then (incr depth; Buffer.add_char buf c)
      else if c = ')' || c = ']' then (decr depth; Buffer.add_char buf c)
      else if c = sep && !depth = 0 then (out := Buffer.contents buf :: !out; Buffer.clear buf)
      else Buffer.add_char buf c)
    s;
  List.rev (Buffer.contents buf :: !out)

(** Index of the `)` matching an already-opened `(`.  ⚠ Trap 1/2 above. *)
let match_close (s : string) : int option =
  let n = String.length s in
  let rec go i depth =
    if i >= n then None
    else if s.[i] = '(' then go (i + 1) (depth + 1)
    else if s.[i] = ')' then if depth = 0 then Some i else go (i + 1) (depth - 1)
    else go (i + 1) depth
  in
  go 0 0

(** Find the LAST top-level occurrence of any of [ops] (left-associative). *)
let split_last_top (ops : string list) (s : string) : (string * string * string) option =
  let n = String.length s in
  let best = ref None in
  let depth = ref 0 in
  for i = 0 to n - 1 do
    let c = s.[i] in
    if c = '(' || c = '[' then incr depth
    else if c = ')' || c = ']' then decr depth
    else if !depth = 0 then
      List.iter
        (fun op ->
          let lo = String.length op in
          if i + lo <= n && String.sub s i lo = op then
            (* ⚠ `//` must not be split as a bare `/`. *)
            let second_slash = op = "/" && i > 0 && s.[i - 1] = '/' in
            let first_of_dslash = op = "/" && i + 1 < n && s.[i + 1] = '/' in
            if i > 0 && not second_slash && not first_of_dslash then
              best := Some (String.sub s 0 i, op, String.sub s (i + lo) (n - i - lo)))
        ops
  done;
  !best

(* ── §1.  The arithmetic.  `·`/`*` mul, `//` div, ` mod ` mod, `^` pow,
   `name[e]` array read, `if x < y then a else b` conditional. ──────────────── *)

let rec parse_expr (s : string) : gexpr =
  let s = trim s in
  if s = "" then fail "empty index expression";
  (* The conditional is checked BEFORE the +/- split: once the bracket rule has
     stripped an `(if ...)` the body is bare and a `-` in either arm is then a
     top-level operator.  `if w1 < m-j·w1 then w1 else m-j·w1` split at `m-j`. *)
  if starts_with "if " s then parse_ifexpr s
  else
    match split_last_top [ "+"; "-" ] s with
    | Some (l, op, r) ->
        let a = parse_expr l and b = parse_expr r in
        if op = "+" then Add (a, b) else Sub (a, b)
    | None -> parse_mul s

and parse_mul (s : string) : gexpr =
  match split_last_top [ "*"; "\xc2\xb7"; " mod "; "//"; "/" ] s with
  | Some (l, op, r) ->
      let a = parse_expr l and b = parse_expr r in
      if op = " mod " then Mod (a, b)
      else if op = "//" || op = "/" then Div (a, b)
      else Mul (a, b)
  | None -> parse_pow s

and parse_pow (s : string) : gexpr =
  (* Power associates to the right: splitting at the last caret changes the
     actual circuit, e.g. a 2^3^2 loop becomes 64 iterations instead of 512. *)
  match split_top_str "^" s with
  | [ l; r ] -> Pow (parse_expr l, parse_expr r)
  | _ -> parse_atom s

and parse_ifexpr (s : string) : gexpr =
  (* `if x < y then a else b` *)
  let body = trim (drop 3 s) in
  match split_top_str " then " body with
  | [ cond; rest ] -> (
      match split_top_str " else " rest with
      | [ a; b ] -> (
          match split_top_str " < " cond with
          | [ x; y ] -> IfLt (parse_expr x, parse_expr y, parse_expr a, parse_expr b)
          | _ -> fail "a conditional index is `if x < y then a else b`; got `%s`" s)
      | _ -> fail "malformed conditional (no `else`): `%s`" s)
  | _ -> fail "malformed conditional (no `then`): `%s`" s

(** Split on the first top-level occurrence of a multi-char separator. *)
and split_top_str (sep : string) (s : string) : string list =
  let n = String.length s and ls = String.length sep in
  let depth = ref 0 and cut = ref None in
  let i = ref 0 in
  while !cut = None && !i <= n - ls do
    let c = s.[!i] in
    if c = '(' || c = '[' then incr depth
    else if c = ')' || c = ']' then decr depth
    else if !depth = 0 && String.sub s !i ls = sep then cut := Some !i;
    incr i
  done;
  match !cut with
  | None -> [ s ]
  | Some k -> [ String.sub s 0 k; String.sub s (k + ls) (n - k - ls) ]

and parse_atom (s : string) : gexpr =
  let s = trim s in
  if s = "" then fail "empty index atom";
  if s.[0] = '(' && ends_with ")" s then parse_expr (drop_r 1 (drop 1 s))
  else if ends_with "]" s && String.contains s '[' then (
    (* `name[e]` — an ARRAY-VALUED PARAMETER. *)
    let k = String.index s '[' in
    let nm = trim (String.sub s 0 k) in
    let inner = String.sub s (k + 1) (String.length s - k - 2) in
    if nm = "" then fail "array read with no name: `%s`" s else Arr (nm, parse_expr inner))
  else
    match int_of_string_opt s with
    | Some n -> Lit n
    | None ->
        let ok = ref true in
        String.iter
          (fun c ->
            if not ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
                    || (c >= '0' && c <= '9') || c = '_' || c = '\'')
            then ok := false)
          s;
        if not !ok then fail "unparseable index expression: `%s`" s
    else if String.length s >= 3 && String.sub s 0 3 = "rv_" then
      (* ★★ UNFORGEABILITY, ENFORCED RATHER THAN LEXICAL.               [owner]
         The compiler names its own binders and base formals `rv_…`
         (`rv_ancbase`, `rv_synbase`, `rv_recbase`, `rv_pabase`, `rv_s`, `rv_r`,
         `rv_d0`, …), and a source identifier must not be able to collide with
         one — otherwise a user variable could CAPTURE a generated base and
         silently redirect a whole gadget's bands.

         ⚠ The previous scheme used `#` for this, which is unforgeable because
           `#` is the COMMENT CHARACTER — and therefore also truncated every
           emitted line that mentioned one.  Refusing the prefix here buys the
           same guarantee with an ordinary identifier. *)
      fail
        "identifier `%s` uses the reserved prefix `rv_`, which names the          compiler's own binders and base formals.  A source name that could          collide with one could CAPTURE a generated base and redirect a          gadget's ancilla or syndrome bands with no error anywhere.  Rename it."
        s
    else Var s

(* ── §2.  Predicates.  `e = 0`, `e != 0`, `(e >> k) %% 2 = 1`. ────────────── *)

let rec parse_pred (s : string) : gpred * bool =
  let s = trim s in
  (* Unicode aliases, exactly as the Lean reader normalises them. *)
  let s =
    let b = Buffer.create (String.length s) in
    let i = ref 0 in
    let n = String.length s in
    while !i < n do
      if !i + 2 < n && String.sub s !i 3 = "\xe2\x89\xa0" then (Buffer.add_string b "!="; i := !i + 3)
      else (Buffer.add_char b s.[!i]; incr i)
    done;
    Buffer.contents b
  in
  if starts_with "not " s then
    let p, n = parse_pred (drop 4 s) in
    (p, not n)
  else if ends_with "% 2 = 1" s || ends_with "% 2 = 0" s then (
    let neg = ends_with "% 2 = 0" s in
    let body = trim (drop_r 7 s) in
    let inner =
      if starts_with "(" body && ends_with ")" body then drop_r 1 (drop 1 body) else body
    in
    match split_top_str ">>" inner with
    | [ e; k ] -> (PTestBit (parse_expr (trim e), parse_expr (trim k)), neg)
    | _ -> fail "a bit test is `(e >> k) %% 2 = 1`; got `%s`" s)
  else if ends_with "!= 0" s then (PNonzero (parse_expr (drop_r 4 s)), false)
  else if ends_with "= 0" s then (PIsZero (parse_expr (drop_r 3 s)), false)
  else fail "unparseable predicate `%s`" s

(* ── §3.  Pauli products.  `Z q[0] X anc[1]` — juxtaposed factors. ────────── *)

(** Cut before each Pauli letter.  ⚠ The register is REQUIRED: the bare `Z[0]`
    spelling is REFUSED, not accepted alongside — one concept, one spelling. *)
let split_factors (s : string) : string list =
  let s = trim s in
  let out = ref [] and buf = Buffer.create 16 in
  let brackets = ref 0 and parens = ref 0 in
  String.iter
    (fun c ->
      (* Axis letters inside an index belong to parameter/array names. *)
      if (c = 'X' || c = 'Y' || c = 'Z') && !brackets = 0 && !parens = 0
         && Buffer.length buf > 0 then (
        out := Buffer.contents buf :: !out;
        Buffer.clear buf;
        Buffer.add_char buf c)
      else Buffer.add_char buf c;
      if c = '[' then incr brackets else if c = ']' then decr brackets;
      if c = '(' then incr parens else if c = ')' then decr parens)
    s;
  let out = if Buffer.length buf > 0 then Buffer.contents buf :: !out else !out in
  List.rev_map trim out |> List.filter (fun x -> x <> "")

let parse_slot (s : string) : csite =
  let t = trim s in
  if starts_with "c[" t && ends_with "]" t then
    { cidx = parse_expr (drop_r 1 (drop 2 t)); creg = C }
  else if starts_with "m[" t && ends_with "]" t then
    { cidx = parse_expr (drop_r 1 (drop 2 t)); creg = M }
  else fail "expected `c[e]` or `m[e]`, got `%s`" t


let rec parse_factor (s : string) : pfactor =
  (* Scratch: a top-level `^m[e]` / `^c[e]` suffix selects the factor by that record
     (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A). *)
  let t0 = trim s in
  let depth = ref 0 and cut = ref (-1) in
  String.iteri (fun i ch ->
    if ch = '[' || ch = '(' then incr depth
    else if ch = ']' || ch = ')' then decr depth
    else if ch = '^' && !depth = 0 && !cut < 0 then cut := i) t0;
  if !cut >= 0 then
    let f = parse_factor (String.sub t0 0 !cut) in
    { f with sel = Some (parse_slot (String.sub t0 (!cut + 1) (String.length t0 - !cut - 1))) }
  else
  let t = t0 in
  if t = "" then fail "empty Pauli factor";
  let kind =
    match t.[0] with
    | 'X' -> X
    | 'Y' -> Y
    | 'Z' -> Z
    | _ -> fail "expected a Pauli factor X/Y/Z in `%s`" s
  in
  let body = trim (drop 1 t) in
  (* `data[e]` IS THE SPELLING; `q[e]` is accepted so the shipped `.qppm` corpus
     keeps parsing.  Same treatment `ancilla[e]`/`anc[e]` gets below: the standard
     name is available to new sources, and the user's own programs are not rewritten. *)
  if starts_with "data[" body && ends_with "]" body then
    { qubit = parse_expr (drop_r 1 (drop 5 body)); kind; reg = Q; sel = None }
  else if starts_with "q[" body && ends_with "]" body then
    { qubit = parse_expr (drop_r 1 (drop 2 body)); kind; reg = Q; sel = None }
  (* ★ `ancilla[e]` IS THE SPELLING; `anc[e]` is accepted so the shipped `.qppm`
     corpus keeps parsing.  Owner: *"Please use ancilla directly, not anc!"* - the
     rule reaches the source layer too, and the way to apply it to files the USER
     owns is to accept the preferred spelling, not to rewrite their programs.
     ⚠ LONGEST FIRST: `"ancilla["` also starts with `"anc"`. *)
  else if starts_with "ancilla[" body && ends_with "]" body then
    { qubit = parse_expr (drop_r 1 (drop 8 body)); kind; reg = Anc; sel = None }
  else if starts_with "anc[" body && ends_with "]" body then
    { qubit = parse_expr (drop_r 1 (drop 4 body)); kind; reg = Anc; sel = None }
  else
    fail
      "expected `%s data[index]` or `%s ancilla[index]` in `%s` (the bare `%s[index]` \
       form is gone)"
      (pkind_pretty kind) (pkind_pretty kind) s (pkind_pretty kind)

let parse_pauli (s : string) : pfactor list = List.map parse_factor (split_factors s)

(* ── §4.  Classical slots. ────────────────────────────────────────────────── *)

(* ── §5.  Layout.  `#` to end of line is a comment; indent is significant. ── *)

let clean (l : string) : string =
  match String.index_opt l '#' with
  | Some k -> trim (String.sub l 0 k)
  | None -> trim l

let indent_of (l : string) : int =
  let n = String.length l in
  let rec go i = if i < n && (l.[i] = ' ' || l.[i] = '\t') then go (i + 1) else i in
  go 0

type line = { ln : int; ind : int; txt : string }

let layout (src : string) : line list =
  String.split_on_char '\n' src
  |> List.mapi (fun i raw -> (i + 1, raw))
  |> List.filter_map (fun (i, raw) ->
         let c = clean raw in
         if c = "" then None else Some { ln = i; ind = indent_of raw; txt = c })

(* ── §6.  ★ THE STATEMENT READER. ────────────────────────────────────────── *)

let rec parse_stmt (l : line) (rest : line list) : ast * line list =
  let t = l.txt in
  let ln = l.ln in
  if starts_with "measure " t then (
    match split_top_str "->" (drop 8 t) with
    | [ p; dst ] ->
        let pp = parse_pauli p in
        if pp = [] then fail "line %d: `measure` needs at least one Pauli factor" ln;
        (MeasP (pp, parse_slot dst), rest)
    | _ -> fail "line %d: expected `measure <P> -> c[e]` or `-> m[e]`" ln)
  (* ★ Tested BEFORE `frame `: `frame(` does not start with `frame ` but a
     careless reorder would still shadow it. *)
  else if starts_with "frame(" t then (
    fail "line %d: signed-angle frame(...) is unsupported: the OCaml FrameC representation has no angle; use an explicit supported measurement-based Clifford gadget" ln)
  else if starts_with "frame " t then (
    let pf = parse_pauli (drop 6 t) in
    if pf = [] then fail "line %d: `frame` needs at least one Pauli factor" ln;
    (FrameP pf, rest))
  else if starts_with "gate " t then (
    let parts = String.split_on_char ' ' (trim (drop 5 t)) |> List.filter (fun x -> x <> "") in
    match parts with
    | nm :: ops ->
        let ops = String.concat " " ops |> String.split_on_char ',' |> List.map trim in
        let es =
          List.filter (fun x -> x <> "") ops
          |> List.map (fun o ->
                 if starts_with "q[" o && ends_with "]" o then parse_expr (drop_r 1 (drop 2 o))
                 else fail "line %d: gate operand must be `q[index]`, got `%s`" ln o)
        in
        let g =
          match (nm, es) with
          | "X", [ q ] -> GateX q
          | "CX", [ a; b ] -> GateCX (a, b)
          | "CCX", [ a; b; c ] -> GateCCX (a, b, c)
          | "X", _ -> fail "line %d: `gate X` takes one wire" ln
          | "CX", _ -> fail "line %d: `gate CX` takes two wires" ln
          | "CCX", _ -> fail "line %d: `gate CCX` takes three wires" ln
          | n, _ -> fail "line %d: unknown gate `%s` (X, CX, CCX)" ln n
        in
        (Gate g, rest)
    | [] -> fail "line %d: expected `gate X data[i]`" ln)
  (* ★ Tested BEFORE `rot `, which is a prefix of it. *)
  else if starts_with "ppmrot(" t then parse_ppmrot ln t rest
  else if starts_with "rot " t then (
    match split_top_str " by " (drop 4 t) with
    | [ pauli; ang ] ->
        let a = trim ang in
        let neg, a = if starts_with "-" a then (true, trim (drop 1 a)) else (false, a) in
        if not (starts_with "pi/2^" a) then
          fail "line %d: expected `rot <P> by [-]pi/2^e`, got angle `%s`" ln a;
        let e = parse_expr (drop 5 a) in
        let pf = parse_pauli pauli in
        if pf = [] then fail "line %d: `rot` needs at least one Pauli factor" ln;
        (Rot { rneg = neg; rexp = e; raxis = pf }, rest)
    | _ -> fail "line %d: expected `rot <P> by [-]pi/2^e`" ln)
  else if starts_with "prepare " t then (
    match split_top_str "->" (drop 8 t) with
    | [ sp; dst ] ->
        let species =
          match trim sp with
          | "|T>" -> TState
          | "|CCZ>" -> CczState
          | "|Y+>" -> YPlus
          | "|AutoCCZ>" -> AutoCczState
          | x -> fail "line %d: unknown resource species `%s` (|T>, |CCZ>, |AutoCCZ> or |Y+>)" ln x
        in
        let d = trim dst in
        (* ★ `anc[e]`, NOT `q[e]`: a magic state is factory-supplied resource,
           never one of the program's own qubits, and only an `anc` site
           survives a call's `@ shift` unmoved. *)
        if not (ends_with "]" d) then
          fail "line %d: expected `prepare |T> -> ancilla[e]`" ln;
        let e =
          if starts_with "ancilla[" d then parse_expr (drop_r 1 (drop 8 d))
          else if starts_with "anc[" d then parse_expr (drop_r 1 (drop 4 d))
          else fail "line %d: expected `prepare |T> -> ancilla[e]`" ln
        in
        (PrepMagic (species, e), rest)
    | _ -> fail "line %d: expected `prepare |T> -> ancilla[e]`" ln)
  (* Record parity: `parity m[d] <- ⊕ i < n . (c[e] ∧ P)`. *)
  else if starts_with "parity " t then (
    let bad why = fail "line %d: expected `parity m[d] <- XOR i < n . (c[e] AND P)` (%s), got `%s`" ln why t in
    match split_top_str "<-" (drop 7 t) with
    | [ dst; rhs ] ->
        let rhs = trim rhs in
        if not (starts_with "⊕" rhs) then bad "no XOR";
        (match split_top_str " . " (drop 3 rhs) with
         | [ range; term ] ->
             let v, n = match split_top_str "<" range with
               | [ v; n ] -> (trim v, parse_expr (trim n))
               | _ -> bad "bad range" in
             let term = trim term in
             let term = if starts_with "(" term && ends_with ")" term
               then trim (drop_r 1 (drop 1 term)) else term in
             (match split_top_str "∧" term with
              | [ src; mask ] ->
                  let pred, neg = parse_pred (trim mask) in
                  if neg then fail "line %d: a record-parity mask must be a positive predicate" ln;
                  (ParityC (v, n, parse_slot (trim src), pred, parse_slot (trim dst)), rest)
              | _ -> bad "no AND")
         | _ -> bad "no dot")
    | _ -> bad "no arrow")
  else if starts_with "when !" t && ends_with ":" t then (
    let sel = parse_slot (drop_r 1 (drop 6 t)) in
    let body, rest' = parse_block l.ind rest in
    if body = [] then fail "line %d: `when !` has an empty body" ln;
    (CondNot (sel, seq_all body), rest'))
  else if starts_with "when " t && ends_with ":" t then (
    let sel = parse_slot (drop_r 1 (drop 5 t)) in
    let body, rest' = parse_block l.ind rest in
    if body = [] then fail "line %d: `when` has an empty body" ln;
    (Cond (sel, seq_all body), rest'))
  else if starts_with "for " t && ends_with ":" t then parse_for ln l.ind t rest
  else if starts_with "if " t && ends_with ":" t then (
    let p, neg = parse_pred (drop_r 1 (drop 3 t)) in
    let then_b, rest' = parse_block l.ind rest in
    if then_b = [] then fail "line %d: `if` has an empty body" ln;
    match rest' with
    | l2 :: more when l2.ind = l.ind && trim l2.txt = "else:" ->
        let else_b, rest'' = parse_block l.ind more in
        if else_b = [] then fail "line %d: `else` has an empty body" l2.ln;
        ( (if neg then Ite (p, seq_all else_b, seq_all then_b)
           else Ite (p, seq_all then_b, seq_all else_b))
        , rest'' )
    | _ ->
        ( (if neg then Ite (p, Nop, seq_all then_b) else Ite (p, seq_all then_b, Nop))
        , rest' ))
  else if starts_with "@ shift(" t && ends_with "):" t then (
    let off = parse_expr (drop_r 2 (drop 8 t)) in
    let body, rest' = parse_block l.ind rest in
    if body = [] then fail "line %d: `@ shift` has an empty body" ln;
    (Embed (off, seq_all body), rest'))
  else if ends_with ")" t && String.contains t '(' then (
    (* ★ A GADGET CALL: `name(a, b) @ id()` or bare `name(a, b)`. *)
    match split_top '@' t with
    | [ call_part ] -> (parse_call ln call_part MapId, rest)
    | [ call_part; map_part ] ->
        let m = trim map_part in
        let mp =
          if m = "id()" then MapId
          else if starts_with "shift(" m then MapShift (parse_expr (drop_r 1 (drop 6 m)))
          else fail "line %d: unsupported call placement `%s`; expected id() or shift(expression)" ln m
        in
        (parse_call ln call_part mp, rest)
    | _ -> fail "line %d: expected `name(args)` or `name(args) @ map`" ln)
  else fail "line %d: unknown statement `%s`" ln t

and parse_ppmrot (ln : int) (t : string) (rest : line list) : ast * line list =
  let after = drop 7 t in
  match match_close after with
  | None -> fail "line %d: `ppmrot(` has no matching `)`" ln
  | Some ci ->
      let ang = trim (String.sub after 0 ci) in
      let tail = drop (ci + 1) after in
      (* ⚠ Trap 4: PREFIX test, never a search. *)
      let neg, body = if starts_with "-" ang then (true, trim (drop 1 ang)) else (false, ang) in
      if not (starts_with "pi/2^" body) then
        fail
          "line %d: expected `ppmrot([-]pi/2^e) <P> with <m> magic states ancilla[lo,hi) c[lo,hi)`, \
           got angle `%s`"
          ln ang;
      let e = parse_expr (drop 5 body) in
      (* ⚠ EITHER SPELLING, LONGEST FIRST.  Changing the tag to `ancilla` outright
         would have REJECTED every `ppmrot … anc[lo,hi)` in the shipped corpus; the
         standard name is offered and the old one still parses, as everywhere else at
         the source layer. *)
      let range (s : string) (tags : string list) : gexpr * gexpr =
        let x = trim s in
        let tag =
          match List.find_opt (fun t -> starts_with (t ^ "[") x) tags with
          | Some t when ends_with ")" x -> t
          | _ ->
              fail "line %d: expected `%s[lo,hi)`, got `%s`" ln (List.hd tags) x
        in
        match split_top ',' (drop_r 1 (drop (String.length tag + 1) x)) with
        | [ lo; hi ] -> (parse_expr lo, parse_expr hi)
        | _ -> fail "line %d: `%s[lo,hi)` needs two bounds, got `%s`" ln tag x
      in
      (match split_top_str " with " tail with
      | [ pauli; res ] -> (
          match split_top_str " magic states " (trim res) with
          | [ m_s; sites ] -> (
              let m = parse_expr m_s in
              let parts =
                (* Spaces inside a band belong to its index expressions. *)
                split_top ' ' (trim sites)
                |> List.map trim
                |> List.filter (fun x -> x <> "")
              in
              match parts with
              | [ anc_s; c_s ] ->
                  let al, ah = range anc_s [ "ancilla"; "anc" ] in
                  let cl, ch = range c_s [ "c" ] in
                  let pf = parse_pauli pauli in
                  if pf = [] then fail "line %d: `ppmrot` needs at least one Pauli factor" ln;
                  ( PpmRot
                      { pneg = neg; paxis = pf; pexp = e; pmagic = m
                      ; anc_lo = al; anc_hi = ah; c_lo = cl; c_hi = ch }
                  , rest )
              | _ -> fail "line %d: expected `ancilla[lo,hi) c[lo,hi)` after `magic states`" ln)
          | _ ->
              fail "line %d: expected `<m> magic states ancilla[lo,hi) c[lo,hi)` after `with`" ln)
      | _ ->
          fail "line %d: a `ppmrot` must say `with <m> magic states ancilla[lo,hi) c[lo,hi)`" ln)

and parse_for (ln : int) (ind : int) (t : string) (rest : line list) : ast * line list =
  (* ALL THREE LOOP FORMS:
       for lo <= v < hi:            ascending            (ForRange)
       for lo <= v < hi headfirst:  ascending, other seq (ForRangeH)
       for hi > v >= 0:             DESCENDING           (ForRangeDown)  *)
  let d = trim (drop_r 1 (drop 4 t)) in
  if ends_with ">= 0" d then (
    let d' = drop_r 4 d in
    match split_top_str ">" d' with
    | [ hi; v ] ->
        let hi_e = parse_expr hi in
        let body, rest' = parse_block ind rest in
        if body = [] then fail "line %d: `for` has an empty body" ln;
        (ForRangeDown (trim v, hi_e, seq_all body), rest')
    | _ -> fail "line %d: expected `for hi > v >= 0:`" ln)
  else
    let head_first = ends_with " headfirst" d in
    let d = if head_first then drop_r 10 d else d in
    (* `lo <= v < hi` *)
    match split_top_str "<=" d with
    | [ lo; vh ] -> (
        match split_top_str "<" vh with
        | [ v; hi ] ->
            let lo_e = parse_expr lo and hi_e = parse_expr hi in
            let body, rest' = parse_block ind rest in
            if body = [] then fail "line %d: `for` has an empty body" ln;
            ( (if head_first then ForRangeH (trim v, lo_e, hi_e, seq_all body)
               else ForRange (trim v, lo_e, hi_e, seq_all body))
            , rest' )
        | _ -> fail "line %d: expected `for lo <= v < hi:`" ln)
    | _ -> fail "line %d: expected `for lo <= v < hi:`" ln

(* [!] `uncompute g(args)` READS BACK AS THE `!rev!g` CALL IT WAS PRINTED FROM.
   The reader and the printer must be inverse or the artifact is one nobody can
   round-trip - and the write gate in `progc` refuses to ship a file its own
   reader rejects, so a missing arm here would surface as "NOT WRITTEN". *)
and parse_call (ln : int) (s : string) (m : map_expr) : ast =
  let s = trim s in
  let s =
    if starts_with "uncompute " s then "!rev!" ^ trim (drop 10 s) else s
  in
  (* ⚠ Trap 3: split on the FIRST `(` ONLY. *)
  let s = trim s in
  if not (ends_with ")" s) then fail "line %d: expected `name(args)`, got `%s`" ln s;
  match String.index_opt s '(' with
  | None -> fail "line %d: expected `name(args)`, got `%s`" ln s
  | Some k ->
      let nm = trim (String.sub s 0 k) in
      let inner = String.sub s (k + 1) (String.length s - k - 2) in
      let args =
        if trim inner = "" then []
        else List.map parse_expr (split_top ',' inner)
      in
      Call (nm, args, m)

(** A block is every line strictly deeper than [ind]. *)
and parse_block (ind : int) (ls : line list) : ast list * line list =
  match ls with
  | [] -> ([], [])
  | l :: _ when l.ind <= ind -> ([], ls)
  | l :: tl ->
      let s, rest = parse_stmt l tl in
      let more, rest' = parse_block ind rest in
      (s :: more, rest')

(* ── §7.  The file. ───────────────────────────────────────────────────────── *)

(** A `codes:` block in a SOURCE: the user's own code declarations, in exactly
        the `.qec` `codes:` grammar â€” `<Name> [[n,k,d]]:` then `stab <row>`,
        `logX[i] <row>`, `logZ[i] <row>` with `Code.oper_parse` reading each row â€”
        so a code the registry does not build becomes usable the moment the file
        says what it IS, signs and mixed letters included.  Rows are NOT checked
        here; `Code.check_wf` is the gate, and the driver runs it on the resolved
        code exactly as it does for a registry code. *)
    let parse_codes_block (ls : line list) : Code.block list =
      let blocks = ref [] in
      let cur = ref None in
      let flush () = match !cur with Some b -> blocks := b :: !blocks; cur := None | None -> () in
      List.iter
        (fun l ->
          let t = trim l.txt in
          if ends_with "]]:" t then begin
            flush ();
            match String.index_opt t '[' with
            | Some i when i >= 1 && i + 1 < String.length t && t.[i + 1] = '[' ->
                let name = trim (String.sub t 0 i) in
                let inner = String.sub t (i + 2) (String.length t - i - 5) in
                (match List.map (fun x -> int_of_string_opt (trim x)) (String.split_on_char ',' inner) with
                 | [ Some n; Some k; Some d ] when name <> "" ->
                     cur := Some { Code.name; n; k; d; stabs = []; log_x = []; log_z = []; phases = []; tgates = [] }
                 | _ -> fail "line %d: expected `<Name> [[n,k,d]]:`" l.ln)
            | _ -> fail "line %d: expected `<Name> [[n,k,d]]:`" l.ln
          end
          else begin
            let b =
              match !cur with
              | Some b -> b
              | None -> fail "line %d: a code row before any `<Name> [[n,k,d]]:` header" l.ln
            in
            let row str =
              match Code.oper_parse str with Ok r -> r | Error e -> fail "line %d: %s" l.ln e
            in
            if starts_with "stab " t then cur := Some { b with Code.stabs = b.Code.stabs @ [ row (drop 5 t) ] }
            (* `phase <name> every <period> checks [lo,hi)`: a named check phase
               (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md, P1).  The period is a resource
               expression over the program's parameters; the ranges are checked by
               `Code.check_wf`, which requires them to tile the checks in order. *)
            else if starts_with "phase " t then begin
              let rest = trim (drop 6 t) in
              match split_top_str " every " rest with
              | [ pname; rest ] -> (
                  match split_top_str " checks " rest with
                  | [ period; range ] ->
                      let pname = trim pname and range = trim range in
                      if pname = "" || String.contains pname ' ' then
                        fail "line %d: expected `phase <name> every <period> checks [lo,hi)`" l.ln;
                      let lo, hi =
                        if String.length range >= 2 && range.[0] = '['
                           && range.[String.length range - 1] = ')' then
                          match String.split_on_char ',' (String.sub range 1 (String.length range - 2)) with
                          | [ a; b ] -> (
                              match int_of_string_opt (trim a), int_of_string_opt (trim b) with
                              | Some a, Some b -> (a, b)
                              | _ -> fail "line %d: a check phase range is `[lo,hi)` of integer literals" l.ln)
                          | _ -> fail "line %d: a check phase range is `[lo,hi)` of integer literals" l.ln
                        else fail "line %d: a check phase range is `[lo,hi)` of integer literals" l.ln in
                      let ph = { Code.pname; period = parse_expr period; lo; hi } in
                      cur := Some { b with Code.phases = b.Code.phases @ [ ph ] }
                  | _ -> fail "line %d: expected `phase <name> every <period> checks [lo,hi)`" l.ln)
              | _ -> fail "line %d: expected `phase <name> every <period> checks [lo,hi)`" l.ln
            end
            (* `gate <name> layer <op> <op> ... [relabel <i>,<j>,...]`: a declared transversal gate of
               one block (docs/design/TRANSVERSAL_GATES.md); an op is `G[q]` or `G[q,r]` *)
            else if starts_with "gate " t then begin
              let bad () = fail "line %d: expected `gate <name> layer <op> ... [relabel <i>,...]`, an op `G[q]` or `G[q,r]`" l.ln in
              let ints s = List.map (fun x -> match int_of_string_opt (trim x) with Some i -> i | None -> bad ())
                  (String.split_on_char ',' s) in
              let rest, trelabel = match split_top_str " relabel " (trim (drop 5 t)) with
                | [ r ] -> r, None
                | [ r; m ] -> r, Some (Array.of_list (ints (trim m)))
                | _ -> bad () in
              match split_top_str " layer " rest with
              | [ name; ops ] ->
                  let op w = match String.index_opt w '[' with
                    | Some i when ends_with "]" w && i > 0 ->
                        (String.sub w 0 i, ints (String.sub w (i + 1) (String.length w - i - 2)))
                    | _ -> bad () in
                  let tops = List.map op (List.filter (fun w -> w <> "") (String.split_on_char ' ' (trim ops))) in
                  let tname = trim name in
                  if tname = "" || String.contains tname ' ' || tops = [] then bad ();
                  List.iter (fun (g, qs) ->
                    let arity = match g with
                      | "H" | "S" | "Sdg" | "X" | "Z" -> 1 | "CZ" | "CNOT" -> 2
                      | _ -> fail "line %d: gate `%s`: an op is H, S, Sdg, X, Z, CZ or CNOT" l.ln tname in
                    if List.length qs <> arity || List.exists (fun q -> q < 0 || q >= b.Code.n) qs then
                      fail "line %d: gate `%s`: op %s on qubits outside the block or of the wrong arity" l.ln tname g) tops;
                  (match trelabel with
                   | Some r when Array.length r <> b.Code.n
                                 || List.sort compare (Array.to_list r) <> List.init b.Code.n (fun i -> i) ->
                       fail "line %d: gate `%s`: a relabelling is a permutation of the block's %d qubits" l.ln tname b.Code.n
                   | _ -> ());
                  if List.exists (fun (g : Code.tgate) -> g.Code.tname = tname) b.Code.tgates then
                    fail "line %d: gate `%s` declared twice" l.ln tname;
                  cur := Some { b with Code.tgates = b.Code.tgates @ [ { Code.tname; tops; trelabel } ] }
              | _ -> bad ()
            end
            else if starts_with "logX[" t || starts_with "logZ[" t then begin
              let is_x = starts_with "logX[" t in
              match String.index_opt t ']' with
              | Some j ->
                  let idx = int_of_string_opt (trim (String.sub t 5 (j - 5))) in
                  let expected = List.length (if is_x then b.Code.log_x else b.Code.log_z) in
                  if idx <> Some expected then
                    fail "line %d: logical representatives must be numbered consecutively from 0" l.ln;
                  let r = row (drop (j + 1) t) in
                  cur :=
                    Some
                      (if is_x then { b with Code.log_x = b.Code.log_x @ [ r ] }
                       else { b with Code.log_z = b.Code.log_z @ [ r ] })
              | None -> fail "line %d: expected `logX[i] <row>`" l.ln
            end
            else fail "line %d: unknown code row `%s`" l.ln t
          end)
        ls;
      flush ();
      List.rev !blocks

    (** Drop every line strictly deeper than [ind], WITHOUT parsing it.  Used for
    the `spec` block, whose body is propositions rather than statements. *)
let rec skip_block (ind : int) (ls : line list) : line list =
  match ls with l :: tl when l.ind > ind -> skip_block ind tl | _ -> ls

let parse_file (src : string) : qppm_file =
  let ls = ref (layout src) in
  let f = ref empty_file in
  let continue_ = ref true in
  (* [!] A HEADER LINE MAY WRAP, AND THE WRAP IS INDENTED.  `Grover.qppm:18`
     continues a `define` with `  * (grvCos(n))^...`, and `Shor.qppm:28` continues
     one with a leading conjunction.  `prog.ml`'s `header_tables` tracks exactly this
     with an `in_def` flag; without it the strict arm at the bottom of this loop
     refuses 5 shipped artifacts.  Set by every header form, cleared by every block. *)
  let in_hdr = ref false in
  while !continue_ do
    match !ls with
    | [] -> continue_ := false
    | l :: tl ->
        let t = l.txt in
        (* `code surface d=3` / `code steane` — the source names its own code. *)
        if starts_with "code " t then (
          if (!f).code_decl <> None then
            fail "line %d: duplicate code selection; exactly one code header is allowed" l.ln;
          let rest = trim (drop 5 t) in
          let nm, d =
            match String.split_on_char ' ' rest |> List.filter (fun x -> x <> "") with
            | [ n ] -> (n, 3)
            | [n; dtok] when starts_with "d=" dtok ->
                (match int_of_string_opt (drop 2 dtok) with
                 | Some d when d>0 -> (n,d)
                 | _ -> fail "line %d: code distance must be a positive integer" l.ln)
            | _ -> fail "line %d: expected exactly `code <name> [d=<positive integer>]`" l.ln
          in
          f := { !f with code_decl = Some (nm, d) };
          in_hdr := true;
          ls := tl)
        else if trim t = "codes:" then (
              let rec take ind acc = function
                | l :: tl when l.ind > ind -> take ind (l :: acc) tl
                | rest -> (List.rev acc, rest)
              in
              let body, rest = take l.ind [] tl in
              f := { !f with codes_decl = !f.codes_decl @ parse_codes_block body };
              in_hdr := false;
              ls := rest)
            else if starts_with "witness " t then (
          (* `witness m=4, bits=3, N=3, a=2, ainv=2, rec=19` - the source's own
             legal parameter setting for the grounding checks. *)
          let binds =
            String.split_on_char ',' (drop 8 t)
            |> List.map trim |> List.filter (fun x -> x <> "")
            |> List.map (fun kv ->
                 match String.index_opt kv '=' with
                 | Some i ->
                     (trim (String.sub kv 0 i),
                      int_of_string (trim (String.sub kv (i + 1) (String.length kv - i - 1))))
                 | None -> fail "line %d: expected `witness <name>=<int>, ...`" l.ln)
          in
          f := { !f with witness_decl = Some binds };
          in_hdr := true;
          ls := tl)
        (* `machine cycle=1000 react=10000 factories=28 ...` - THE MACHINE THE
           SOURCE DECLARES, carried down from the root `.prog` by
           `Prog.header_preamble`.

           [!!] VALIDATED HERE, CONSUMED ELSEWHERE, AND NEVER DROPPED.  This
             reader builds a `Qppm_ast.qppm_file`, and a machine is not a term of
             the PPM language - it is a parameter of the LOWERING, read straight
             off the text by `Machine_decl.of_text` in the driver and handed to
             `Rules2.compile`.  Adding a field to `Qppm_ast` for it would put a
             hardware latency inside the program algebra, which is the one thing
             the four-language split exists to prevent.

           [!!!] SO THE LINE IS PARSED RIGHT HERE ANYWAY, FOR ITS ERRORS.  The
             strict arm at the bottom of this loop exists because an unrecognised
             top-level line USED to be dropped in silence; `machine mesure=550`
             skipped without a word would ship a listing at the default 550 while
             its source says otherwise.  `Machine_decl.parse_line` refuses an
             unknown key, a missing `=`, a non-integer and a repeat - so a typo
             is a PARSE ERROR on the line that has it, exactly like every other
             malformed header. *)
        else if starts_with "machine " t then (
          (match Machine_decl.parse_line t with
           | exception Machine_decl.Bad e -> fail "line %d: %s" l.ln e
           | _ -> ());
          in_hdr := true;
          ls := tl)
        (* `spec { runtime_ns_min: 135000, peak_qubits_max: 44 }` — THE OBLIGATIONS
           THE SOURCE DECLARES, carried down from the root `.prog` by
           `Prog.header_preamble`, exactly like `machine ` above and for exactly
           the same reason: a compiler that COMPUTES the bound it is then checked
           against has proved nothing.

           [!] VALIDATED HERE, CONSUMED ELSEWHERE.  A proof obligation is not a
             term of the PPM language, so it travels beside the AST (read off the
             text by `Spec_decl.of_text` in the driver) rather than inside it.
             It is parsed here anyway FOR ITS ERRORS — without this arm the
             strict bottom arm would refuse the line outright, and a malformed
             one must fail on the line that has it.

           ⚠ THE BRACE IS THE DISCRIMINATOR, and this arm must precede the
             `spec <name>:` arm below: `spec {` starts with `spec ` too. *)
        else if Spec_decl.is_spec_block t then (
          (match Spec_decl.parse_line t with
           | exception Spec_decl.Bad e -> fail "line %d: %s" l.ln e
           | _ -> ());
          in_hdr := true;
          ls := tl)
        else if starts_with "params" t then (
          let names =
            String.split_on_char ',' (drop 6 t) |> List.map trim |> List.filter (fun x -> x <> "")
          in
          f := { !f with params = !f.params @ names };
          in_hdr := true;
          ls := tl)
        else if starts_with "amps" t || starts_with "define" t then
          (* `define` is the SOURCE's arithmetic dictionary; the .qec layer has no
             image for a user-defined function, so it is read and not carried.
             ⚠ Recorded rather than silently skipped: a define whose body a wire
               index MENTIONS becomes a refusal at `of_gexpr`, by name. *)

          (in_hdr := true; ls := tl)
        else if starts_with "gadget " t && ends_with ":" t then (
          let head = trim (drop_r 1 (drop 7 t)) in
          let nm, ps =
            match String.index_opt head '(' with
            | None -> (head, [])
            | Some k ->
                let nm = trim (String.sub head 0 k) in
                let inner = String.sub head (k + 1) (String.length head - k - 2) in
                let ps =
                  if trim inner = "" then []
                  else List.map trim (split_top ',' inner) |> List.filter (fun x -> x <> "")
                in
                (nm, ps)
          in
          if List.exists (fun (g : gadget) -> g.gname = nm) (!f).gadgets then
            fail "line %d: duplicate gadget declaration `%s`" l.ln nm;
          let body, rest = parse_block l.ind tl in
          in_hdr := false;
          f := { !f with gadgets = !f.gadgets @ [ { gname = nm; gparams = ps; gbody = seq_all body } ] };
          ls := rest)
        else if starts_with "program[" t && ends_with "]:" t then (
          if Option.is_some (!f).prog_body then
            fail "line %d: duplicate program declaration; refusing to overwrite the earlier program" l.ln;
          (* ⚠ THE HEADER FIELDS ARE LABELLED: `program[q: n + 2, c: n*216]:`.
             Passing `c: n` to parse_expr reported "unparseable index expression
             `c: n`" — an error naming a string the author never wrote as an
             index.  Each field is `label: expr` and the label is what says
             WHICH register the width is about. *)
          let inner = drop_r 2 (drop 8 t) in
          let field (lbl : string) : gexpr option =
            List.fold_left
              (fun acc part ->
                match acc with
                | Some _ -> acc
                | None -> (
                    match split_top_str ":" (trim part) with
                    | [ k; v ] when trim k = lbl -> Some (parse_expr v)
                    | _ -> None))
              None (split_top ',' inner)
          in
          (* `data:` names the register it counts; `q:` is `.prog`'s spelling and the
             shipped corpus's, so both are read. *)
          let nq = (match field "data" with Some e -> Some e | None -> field "q")
          and nc = field "c" in
          let body, rest = parse_block l.ind tl in
          in_hdr := false;
          f := { !f with prog_qubits = nq; prog_bits = nc; prog_body = Some (seq_all body) };
          ls := rest)
        else if starts_with "spec " t && ends_with ":" t then (
          (* ★ THE SPEC BLOCK IS NOT THE COMPILER'S BUSINESS.  Owner's rule 1:
             the compiler handles compilation after the code is fixed; a semantic
             spec is read by the VERIFIER, not by this pass.

             ⚠ SKIPPED BY INDENT, NOT BY `parse_block`.  A spec body is
               PROPOSITIONS (`forall u < 2 . forall v < 2 . ...`), not
               statements, so parsing it reported "unknown statement" on
               perfectly good spec text — 4 of the 19 artifacts died there. *)
          in_hdr := false;
          ls := skip_block l.ind tl)
        (* `arrays` is a header table like `amps`/`define`: read and not carried,
           because the .qec layer has no image for a source-level array. *)
        else if starts_with "arrays" t then (in_hdr := true; ls := tl)
        (* `noise …` — THE GLOBAL NOISE SPECIFICATION of a paper artifact: the logical-error
           rates and the program's step counts (`noise_count.ml`).  Read by the VERIFIER
           (`QParamSpecPPM/NoiseSurface.lean`), not by this pass; its indented lines are the
           header continuation the arm below skips. *)
        else if starts_with "noise" t then (in_hdr := true; ls := tl)
        (* an INDENTED line reaching the top level while a header is open is that
           header's continuation; every block form consumes its own body. *)
        else if l.ind > 0 && !in_hdr then ls := tl
        else
          (* [!!!] THIS ARM WAS `ls := tl` - AN UNRECOGNISED TOP-LEVEL LINE WAS
             SILENTLY DROPPED, AND THAT IS THE WORST FAILURE THIS READER CAN HAVE.
             A `.qppm` is an INPUT TO PROOFS.  Mistype `program[` as `progam[` and
             the file still parses: `prog_body` stays `None`, the artifact compiles
             to `skip`, and all seven SSA/bounds/schedule checks report OK on a
             program with no statements.  Green, fast, and about nothing.
             [!] SAFE TO REFUSE: the whole shipped corpus (29 `Examples/` + 3
               `Audit/` + 4 `compiler/examples/` artifacts) uses exactly seven
               top-level forms - `define spec gadget params program code amps
               witness` - all handled above.  `layout` has already dropped blank
               and comment lines, so nothing reaching here is incidental. *)
          fail
            "line %d: unknown top-level line `%s`.  A `.qppm` header is one of `code` \
             `witness` `machine` `params` `amps` `arrays` `noise` `define` `gadget` `program[` `spec`; anything \
             else was previously DROPPED IN SILENCE, which compiles the file to a program \
             that is missing whatever this line said."
            l.ln t
  done;
  !f

let parse_path (path : string) : qppm_file =
  if Program_source.is_folder path then parse_file (Program_source.join path) else
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  parse_file s
