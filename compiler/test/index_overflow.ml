open Formalrv_compile
open Gexpr

let refused name action =
  match action () with
  | _ -> failwith ("index overflow was silently accepted: " ^ name)
  | exception Gexpr.Refused _ -> ()
  | exception Rules1.Refuse1 _ -> ()

let () =
  let huge = Pow (Lit 2, Lit Sys.int_size) in
  refused "literal addition" (fun () -> fold (Add (Lit max_int, Lit 1)));
  refused "trailing literal" (fun () -> fold (Add (Add (Var "n", Lit max_int), Lit 1)));
  refused "literal multiplication" (fun () -> fold (Mul (Lit max_int, Lit 2)));
  refused "literal power" (fun () -> fold huge);
  refused "normalizer literals" (fun () -> norm (Add (Lit max_int, Lit 1)));
  refused "normalizer coefficients" (fun () -> norm (Add (Mul (Var "n", Lit max_int), Var "n")));
  refused "collector coefficients" (fun () -> collect_sum
    (Add (Mul (Var "n", Lit max_int), Var "n")));
  refused "witness addition" (fun () -> idx_eval (fun _ -> 0) (Add (Lit max_int, Lit 1)));
  refused "witness multiplication" (fun () -> idx_eval (fun _ -> 0) (Mul (Lit max_int, Lit 2)));
  refused "witness power" (fun () -> idx_eval (fun _ -> 0) huge);
  let source = Qppm_parse.parse_file
    (Printf.sprintf "program[q: 1, c: 1]:\n  for 0 <= i < 2^%d:\n    measure Z data[0] -> c[0]\n"
      Sys.int_size) in
  refused "actual parsed measurement loop" (fun () -> Rules1.compile (Code.of_name "surface" 3) source);
  assert (fold (Add (Lit (max_int - 1), Lit 1)) = Lit max_int);
  assert (fold (Pow (Lit 1, Lit max_int)) = Lit 1);
  assert (fold (Pow (Lit 0, Lit max_int)) = Lit 0);
  assert (fold (Pow (Lit 0, Lit 0)) = Lit 1);
  assert (fold (Mul (Lit max_int, Lit 0)) = Lit 0);
  Printf.printf "index overflow: 11 arithmetic/compiler refusals and 5 boundary controls passed\n"
