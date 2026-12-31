(* `level-clocks` (Loop_clocks.dyadic_clock): a trip span (a - v) c 2^v, a copy tree's level v, gets a step that
   telescopes; checked by value: every step covers its trip, the steps sum to the closed total, and without the
   option the span gets no clock. *)
open Formalrv_compile
open Gexpr

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let value v k e =
  match fold (subst_idx [ (v, Lit k) ] e) with Lit n -> n | e -> failwith ("level_clocks: " ^ pp e)

let () =
  Loop_clocks.dyadic_clocks := true;
  (* the copy tree's level loop: k < d - 1, level k copies d - 1 - k words of 2^k CNOTs of 1,219 ns, plus 40 ns;
     the count reaches 0 at the loop's end, as there *)
  let cases =
    [
      (4, Add (Mul (Mul (Sub (Lit 4, Var "k"), Pow (Lit 2, Var "k")), Lit 1219), Lit 40));
      (2, Mul (Sub (Lit 2, Var "k"), Pow (Lit 2, Var "k")));
      (7, Mul (Pow (Lit 2, Add (Var "k", Lit 1)), Mul (Lit 7, Sub (Lit 7, Var "k"))));
    ]
  in
  Loop_clocks.level_clocks := false;
  check "without level-clocks: no clock for a falling count of a power"
    (Loop_clocks.dyadic_clock "k" (Lit 0) (Lit 3) (Mul (Sub (Lit 2, Var "k"), Pow (Lit 2, Var "k"))) = None);
  Loop_clocks.level_clocks := true;
  List.iter
    (fun (n, trip) ->
      match Loop_clocks.dyadic_clock "k" (Lit 0) (Lit n) trip with
      | None -> check (Printf.sprintf "%s: a clock" (pp trip)) false
      | Some (step, total) ->
          let steps = List.init n (fun k -> value "k" k step)
          and trips = List.init n (fun k -> value "k" k trip) in
          let total = match fold total with Lit t -> t | e -> failwith (pp e) in
          check (Printf.sprintf "%s: every step covers its trip" (pp trip)) (List.for_all2 ( >= ) steps trips);
          check
            (Printf.sprintf "%s: the steps sum to the total %d" (pp trip) total)
            (List.fold_left ( + ) 0 steps = total);
          let widest = List.fold_left max 0 trips * n in
          check
            (Printf.sprintf "%s: at most the widest-trip clock (%d <= %d)" (pp trip) total widest)
            (total <= widest))
    cases;
  Loop_clocks.level_clocks := false;
  Loop_clocks.dyadic_clocks := false;
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
