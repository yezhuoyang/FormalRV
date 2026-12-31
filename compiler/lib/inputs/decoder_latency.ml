(* The decoder's latency as a function of a decode job's input.

   The machine may declare `decoder_latency_model: F ns`, F an expression in `n`, the number of
   syndrome and record bits one decoding job reads.  A job then takes F(n) after its input has
   arrived, where without the field it takes the constant `decoder_latency_ns` whatever it reads.
   The user states the decoder's complexity with its constants: `10000 + 2*n` (linear),
   `5000 + n*log2(n)/4` (n log n), `10000 + n^2/1000000`.

   The grammar is the resource-expression grammar (Resource_expr, which the VM reads too), over
   naturals: decimal integers, `n`, `+`, `*`, `/` (floor, by a positive constant), `^` (by a
   constant), parentheses, and `log2(x)`, which is ceil(log2 x) for x >= 1 and 0 for x = 0
   (written `log2[x]` in the listing, the grammar's table form).  `-` and `%` are refused, and so
   is a divisor or exponent that reads `n`: F is then nondecreasing in n, so a job whose width is
   only bounded is charged F at the bound.  The VM (ftq_vm/ocaml/resource_vm.ml,
   `decoder_latency_model`) evaluates the same text with the same rules. *)

open Gexpr

exception Bad of string

let bad fmt = Printf.ksprintf (fun s -> raise (Bad s)) fmt

type t = { text : string; expr : idx } (* text: canonical, `log2[x]` *)

(* `log2(x)` -> `log2[x]`, the grammar's table form, at every depth *)
let normalize (s : string) : string =
  let n = String.length s and b = Buffer.create (String.length s) in
  let closers = Stack.create () in
  let i = ref 0 and depth = ref 0 in
  while !i < n do
    if !i + 5 <= n && String.sub s !i 5 = "log2(" then begin
      Buffer.add_string b "log2[";
      incr depth;
      Stack.push !depth closers;
      i := !i + 5
    end
    else begin
      let c = s.[!i] in
      (match c with
      | '(' ->
          incr depth;
          Buffer.add_char b c
      | ')' ->
          if (not (Stack.is_empty closers)) && Stack.top closers = !depth then (
            ignore (Stack.pop closers);
            Buffer.add_char b ']')
          else Buffer.add_char b c;
          decr depth
      | _ -> Buffer.add_char b c);
      incr i
    end
  done;
  if not (Stack.is_empty closers) then bad "decoder_latency_model: unclosed log2(";
  String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (Buffer.contents b)))

let rec mentions_n = function
  | Var "n" -> true
  | Lit _ | Var _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
      mentions_n a || mentions_n b
  | Arr (_, e) | TableMax (_, e) -> mentions_n e
  | _ -> true

let rec check = function
  | Lit _ -> ()
  | Var "n" -> ()
  | Var v -> bad "decoder_latency_model: unknown name `%s` (only `n`)" v
  | Add (a, b) | Mul (a, b) ->
      check a;
      check b
  | Div (a, b) -> (
      check a;
      check b;
      match b with
      | Lit d when d > 0 -> ()
      | _ -> bad "decoder_latency_model: a divisor must be a positive constant")
  | Pow (a, b) ->
      check a;
      check b;
      if mentions_n b then bad "decoder_latency_model: an exponent must not read `n`"
  | Arr ("log2", e) -> check e
  | Sub _ -> bad "decoder_latency_model: `-` is refused (the latency must not decrease as the input grows)"
  | Mod _ -> bad "decoder_latency_model: `%%` is refused (the latency must not decrease as the input grows)"
  | _ -> bad "decoder_latency_model: unsupported term (constants, `n`, `+`, `*`, `/`, `^`, `log2(...)`)"

let parse (text : string) : t =
  let text = normalize (String.trim text) in
  if text = "" then bad "decoder_latency_model: empty expression";
  let expr =
    try Resource_expr.parse ~tables:true text
    with Machine_decl.Bad _ -> bad "decoder_latency_model: cannot read `%s`" text
  in
  check expr;
  { text; expr }

let ceil_log2 (x : int) : int =
  if x <= 1 then 0
  else
    let rec go k p = if p >= x then k else go (k + 1) (2 * p) in
    go 0 1

(* F(n), in ns; refused past the integer range *)
let eval (m : t) (n : int) : int =
  if n < 0 then bad "decoder_latency_model: negative input";
  let rec ev = function
    | Lit c -> c
    | Var _ -> n
    | Add (a, b) -> checked_add (ev a) (ev b)
    | Mul (a, b) -> checked_mul (ev a) (ev b)
    | Div (a, b) -> ev a / ev b
    | Pow (a, b) -> checked_pow (ev a) (ev b)
    | Arr (_, e) -> ceil_log2 (ev e)
    | _ -> bad "decoder_latency_model: unsupported term"
  in
  try ev m.expr with Refused _ -> bad "decoder_latency_model: F(%d) exceeds the integer range" n
