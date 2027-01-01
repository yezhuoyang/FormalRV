(* `table-numbers`: a clock that reads only the listing's tables becomes the number it has. *)
open Formalrv_expr
open Formalrv_syntax
open Formalrv_qec_to_sys
open Gexpr

let expect name got wanted =
  if got <> wanted then failwith (Printf.sprintf "%s: %s, not %s" name (pp got) (pp wanted))

let () =
  Hashtbl.replace Sys_ast.listing_tables "steps" [| 25; 400; 1300; 400 |];
  Hashtbl.replace Sys_ast.listing_tables "lengths" [| 0; 2; 1 |];
  let steps i = Arr ("steps", i) and lengths i = Arr ("lengths", i) and i = Var "i" and v = Var "v" in
  let word n = Sum ("v", lengths n, steps (Add (v, n))) in
  expect "without the option" (Table_numbers.settle (steps (Lit 1))) (steps (Lit 1));
  Table_numbers.enabled := true;
  expect "an entry" (Table_numbers.settle (steps (Lit 2))) (Lit 1300);
  expect "the largest of the first three" (Table_numbers.settle (TableMax ("steps", Lit 3))) (Lit 1300);
  expect "a sum" (Table_numbers.settle (word (Lit 1))) (Lit 1700);
  expect "a part of an expression"
    (Table_numbers.settle (Add (Mul (i, Lit 10), word (Lit 1))))
    (Add (Mul (i, Lit 10), Lit 1700));
  expect "a variable's entry" (Table_numbers.settle (steps i)) (steps i);
  expect "an entry past the end" (Table_numbers.settle (steps (Lit 4))) (steps (Lit 4));
  (match Table_numbers.longest_trip "i" (Lit 0) (Lit 3) (word i) with
  | Some longest -> expect "the longest trip" longest (Lit 1700)
  | None -> failwith "the longest trip is a number");
  assert (Table_numbers.longest_trip "i" (Lit 0) (Var "n") (word i) = None);
  let other_part = Add (Mul (Lit 50, Sub (Lit 1, i)), Mul (Lit 50, i)) in
  expect "trips of one length" (Table_numbers.common_trip "i" (Lit 0) (Lit 2) other_part) (Lit 50);
  expect "trips of two lengths" (Table_numbers.common_trip "i" (Lit 0) (Lit 3) other_part) other_part;
  assert (Table_numbers.at_every_trip "i" (Lit 0) (Lit 3) (fun at -> at (word i) <> Lit 25));
  assert (not (Table_numbers.at_every_trip "i" (Lit 0) (Lit 3) (fun at -> at (word i) <> Lit 1700)));
  print_endline "table numbers: ok"
