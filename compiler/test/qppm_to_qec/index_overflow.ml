open Formalrv_compile
open Gexpr

let refused name action =
  match action () with
  | _ -> failwith ("index overflow was silently accepted: " ^ name)
  | exception Gexpr.Refused _ -> ()
  | exception Lowering_context.Refuse1 _ -> ()

let () =
  let message action = match action () with _ -> "" | exception Gexpr.Refused said -> said in
  assert (
    message (fun () -> checked_mul 2 max_int)
    = Printf.sprintf "2 * %d overflows: the largest number the compiler computes with is %d" max_int max_int);
  assert (message (fun () -> checked_add (-1) 2) = "-1 + 2 has a negative operand");
  let huge = Pow (Lit 2, Lit Sys.int_size) in
  refused "literal addition" (fun () -> fold (Add (Lit max_int, Lit 1)));
  refused "trailing literal" (fun () -> fold (Add (Add (Var "n", Lit max_int), Lit 1)));
  refused "literal multiplication" (fun () -> fold (Mul (Lit max_int, Lit 2)));
  refused "literal power" (fun () -> fold huge);
  refused "normalizer literals" (fun () -> norm (Add (Lit max_int, Lit 1)));
  refused "normalizer coefficients" (fun () -> norm (Add (Mul (Var "n", Lit max_int), Var "n")));
  refused "witness addition" (fun () -> idx_eval (fun _ -> 0) (Add (Lit max_int, Lit 1)));
  refused "witness multiplication" (fun () -> idx_eval (fun _ -> 0) (Mul (Lit max_int, Lit 2)));
  refused "witness power" (fun () -> idx_eval (fun _ -> 0) huge);
  let source =
    Qppm_parse.parse_file
      (Printf.sprintf "program[q: 1, c: 1]:\n  for 0 <= i < 2^%d:\n    measure Z data[0] -> c[0]\n"
         Sys.int_size)
  in
  refused "actual parsed measurement loop" (fun () -> Rules1.compile (Code.of_name "surface" 3) source);
  assert (fold (Add (Lit (max_int - 1), Lit 1)) = Lit max_int);
  assert (fold (Pow (Lit 1, Lit max_int)) = Lit 1);
  assert (fold (Pow (Lit 0, Lit max_int)) = Lit 0);
  assert (fold (Pow (Lit 0, Lit 0)) = Lit 1);
  assert (fold (Mul (Lit max_int, Lit 0)) = Lit 0);
  let remainder = Sub (Sub (Var "D", Lit 1), Var "i") in
  let denominator = Add (Add (Lit 13, remainder), Lit 1) in
  let low = Div (Lit 7, denominator) and high = Div (Lit 13, denominator) in
  assert (fold low = Lit 0 && fold high = Lit 0);
  assert (fold (Div (Lit 13, Add (Lit 1, Add (remainder, Lit 13)))) = Lit 0);
  (* The source's arithmetic selector must collapse to its surviving address. *)
  let one_minus x = Sub (Lit 1, x) in
  let offset = Add (Lit 13, remainder) in
  let address =
    Add
      ( Add
          ( Mul (one_minus (one_minus low), Add (Var "pnR", offset)),
            Mul (Sub (one_minus low, one_minus high), Sub (Add (Var "pnB", offset), Lit 7)) ),
        Mul (one_minus high, Add (Var "pnA", remainder)) )
  in
  assert (fold address = Add (Var "pnA", remainder));
  List.iter
    (fun d ->
      List.iter
        (fun i ->
          let env = function "D" -> d | "i" -> i | "pnR" -> 100 | "pnB" -> 200 | "pnA" -> 300 | _ -> 0 in
          List.iter
            (fun expression -> assert (idx_eval env expression = idx_eval env (fold expression)))
            [ low; high; address ])
        [ 0; 1; d; d + 1 ])
    [ 0; 1; 5; 100 ];
  (* Equality is insufficient, and unknown or invalid terms do not prove a bound. *)
  List.iter
    (fun expression -> assert (fold expression = expression))
    [
      Div (Lit 14, denominator);
      Div (Var "n", denominator);
      Div (Lit 0, Var "n");
      Div (Lit 1, Lit 0);
      Div (Lit (-1), denominator);
      Div (Lit 7, Add (Lit 14, Sub (Var "n", Lit (-1))));
      Div (Lit 7, Add (Lit 14, Mul (Var "n", Lit (-1))));
      Div (Lit 7, Add (Lit 14, Div (Lit 1, Lit 0)));
    ];
  refused "division denominator overflow" (fun () -> fold (Div (Lit 7, Add (Lit max_int, Lit 1))));
  assert (fold (Div (Lit (max_int - 1), Add (Lit max_int, Var "n"))) = Lit 0);
  let saturated = Div (Lit max_int, Add (Add (Lit max_int, Var "n"), Lit 1)) in
  assert (fold saturated = saturated);
  refused "unreduced denominator witness overflow" (fun () -> idx_eval (fun _ -> 0) (fold saturated));
  with_physical_fold_cache (fun () ->
      let rec shared depth =
        if depth = 0 then Var "n"
        else
          let child = shared (depth - 1) in
          Add (child, child)
      in
      match fold (Div (Lit 7, Add (Lit 14, shared 20))) with
      | Div _ -> ()
      | _ -> failwith "division scan did not retain its bounded unknown result");
  (* `0 / y` and `0 % y` are 0 for a y never 0: a rotation word 0's digit
     `0 / 32^(q % 6) % 32` folds away (Beverland2022); `0 / y`, a nonzero numerator stay *)
  assert (fold (Mod (Div (Lit 0, Pow (Lit 32, Mod (Var "q", Lit 6))), Lit 32)) = Lit 0);
  assert (fold (Mod (Lit 0, Add (Var "y", Lit 1))) = Lit 0);
  assert (
    fold (Div (Lit 0, Var "y")) = Div (Lit 0, Var "y") && fold (Mod (Lit 0, Var "y")) = Mod (Lit 0, Var "y"));
  assert (fold (Div (Lit 7, Var "y")) = Div (Lit 7, Var "y"));
  Printf.printf
    "index overflow: arithmetic/compiler refusals, additive division, zero numerators, source selector, and \
     bounded-scan controls passed\n"
