(* The reader of an index expression in a listing, the grammar that `Gexpr.pp_prec` prints. One pass over the text:
   a listing has expressions of 70,000 characters. *)

open Gexpr

exception Refused of string

let refuse fmt = Printf.ksprintf (fun why -> raise (Refused why)) fmt

let is_name_char c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\''

let is_digit c = c >= '0' && c <= '9'
let sigma = "\xce\xa3 "

type cursor = { text : string; mutable at : int }

let rec skip c =
  if c.at < String.length c.text && c.text.[c.at] = ' ' then (
    c.at <- c.at + 1;
    skip c)

(* The next character past the spaces; a null one at the end. *)
let next c =
  skip c;
  if c.at < String.length c.text then c.text.[c.at] else '\000'

let take c mark =
  let found = next c = mark in
  if found then c.at <- c.at + 1;
  found

let expect c mark = if not (take c mark) then refuse "`%c` expected at character %d" mark (c.at + 1)

let while_ c accepts =
  let first = c.at in
  while c.at < String.length c.text && accepts c.text.[c.at] do
    c.at <- c.at + 1
  done;
  String.sub c.text first (c.at - first)

let name c =
  skip c;
  match while_ c is_name_char with
  | "" -> refuse "a name or a number expected at character %d" (c.at + 1)
  | s -> s

let literal digits =
  match int_of_string_opt digits with Some n -> Lit n | None -> refuse "literal out of range: `%s`" digits

let starts_with c word =
  let n = String.length word in
  c.at + n <= String.length c.text && String.sub c.text c.at n = word

(* `a - b + c` is `(a - b) + c`, as it is printed. *)
let rec sum c =
  let rec go a =
    if take c '+' then go (Add (a, product c)) else if take c '-' then go (Sub (a, product c)) else a
  in
  go (product c)

and product c =
  let rec go a =
    if take c '*' then go (Mul (a, power c))
    else if take c '/' then go (Div (a, power c))
    else if take c '%' then go (Mod (a, power c))
    else a
  in
  go (power c)

and power c =
  let a = atom c in
  if take c '^' then Pow (a, power c) else a

and atom c =
  match next c with
  | '(' ->
      c.at <- c.at + 1;
      skip c;
      let e = if starts_with c sigma then bounded_sum c else sum c in
      expect c ')';
      e
  | '-' ->
      c.at <- c.at + 1;
      let digits = while_ c is_digit in
      if digits = "" then refuse "a number expected after `-` at character %d" c.at else literal ("-" ^ digits)
  | _ -> (
      let word = name c in
      match next c with
      | '(' when word = "tablemax" ->
          c.at <- c.at + 1;
          let table = name c in
          expect c ',';
          let count = sum c in
          expect c ')';
          TableMax (table, count)
      | '[' ->
          c.at <- c.at + 1;
          let cell = sum c in
          expect c ']';
          Arr (word, cell)
      | _ -> if String.for_all is_digit word then literal word else Var word)

(* `Σ v < n . body` *)
and bounded_sum c =
  c.at <- c.at + String.length sigma;
  let v = name c in
  expect c '<';
  let bound = sum c in
  expect c '.';
  Sum (v, bound, sum c)

let read (text : string) : idx =
  let c = { text; at = 0 } in
  let e = sum c in
  if next c <> '\000' then refuse "unexpected `%c` at character %d" c.text.[c.at] (c.at + 1);
  e
