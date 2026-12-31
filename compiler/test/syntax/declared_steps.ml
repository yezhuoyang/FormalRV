(* Declared trip clocks in the compiler (docs/design/DECLARED_TRIP_CLOCKS.md).

   - Bounded sums in time expressions: folding (an empty range is zero), substitution (the
     binder shadows), occurrence, evaluation, printing in the VM's syntax.
   - The system AST: a loop whose period mentions its own binder or sums prints `step`, any other
     loop `every`; `case` prints its arms; listing tables print only when a listing reads them. *)

open Formalrv_compile
open Gexpr

let failures = ref 0

let check name ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)

let () =
  let body = Add (Mul (Lit 25, Var "w"), Var "n") in
  let s = Sum ("w", Var "k", body) in
  check "fold keeps a sum" (fold s = s);
  check "an empty sum folds to zero" (fold (Sum ("w", Lit 0, body)) = Lit 0);
  check "substitution reaches the bound and the body"
    (subst_idx [ ("k", Lit 3); ("n", Lit 1) ] s = Sum ("w", Lit 3, Add (Mul (Lit 25, Var "w"), Lit 1)));
  check "the binder shadows" (subst_idx [ ("w", Lit 7) ] s = s);
  check "occurrence: free names" (mentions "k" s && mentions "n" s);
  check "occurrence: not the binder" (not (mentions "w" s));
  let env = function "k" -> 4 | "n" -> 2 | v -> failwith v in
  check "evaluation" (idx_eval env s = (25 * (0 + 1 + 2 + 3)) + (4 * 2));
  check "printing" (pp s = "(\xce\xa3 w < k . 25*w + n)");
  Printf.printf "bounded sums: fold, substitution, occurrence, evaluation, printing\n"

let () =
  let op at =
    Sys_ast.Op (Sys_ast.mk (Sys_ast.Gate1q "H") ~at ~sites:[ Sys_ast.site_at Sys_ast.RData (Var "v") ])
  in
  let lines p = Sys_lines.prog_lines 0 p in
  let first p = List.hd (lines p) in
  let stepped = Sys_ast.ForRange ("v", Lit 0, Var "n", Add (Lit 25, Mul (Lit 25, Var "v")), op (Lit 0)) in
  let starts p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p in
  check ("a period in its binder is a step: " ^ first stepped) (starts "for 0 <= v < n step " (first stepped));
  let summed = Sys_ast.ForRange ("v", Lit 0, Var "n", Sum ("w", Var "m", Var "w"), op (Lit 0)) in
  check "a summed period is a step" (first summed = "for 0 <= v < n step (\xce\xa3 w < m . w) ns:");
  let every = Sys_ast.ForRange ("v", Lit 0, Var "n", Mul (Lit 25, Var "m"), op (Lit 0)) in
  check "any other period is every" (first every = "for 0 <= v < n every 25*m ns:");
  let dispatch = Sys_ast.Case (Arr ("code", Var "j"), [ (1, op (Lit 0)); (2, op (Lit 100)) ]) in
  check "case prints its arms"
    (List.map String.trim (lines dispatch)
    = [
        "case code[j]:";
        "1:";
        List.nth (List.map String.trim (lines (op (Lit 0)))) 0;
        "2:";
        List.nth (List.map String.trim (lines (op (Lit 100)))) 0;
      ]);
  check "case counts both arms" (Sys_ast.nodes dispatch = 3);
  Printf.printf "system AST: step, every, case\n"

let () =
  if !failures > 0 then (
    Printf.printf "%d failures\n" !failures;
    exit 1)
  else print_endline "declared steps: all checks passed"
