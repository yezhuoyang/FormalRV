open Formalrv_compile
open Gexpr
open Sys_ast
open Sys_census

let failures = ref []
let check name ok = if not ok then failures := name :: !failures
let zero = { t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 }

let gadget name formals totals =
  { gname = name; gformals = formals; gspan = Lit 1; gbody = Skip; gtotals = totals }

let attempt name action expected =
  try check name (action () = expected) with _ -> failures := name :: !failures

let refused action =
  try
    ignore (action ());
    false
  with Gexpr.Refused _ -> true

let () =
  let ordinary = gadget "ordinary" [ "base"; "width" ] { zero with t_data = Add (Var "base", Var "width") } in
  attempt "ordinary formals are substituted into the caller"
    (fun () -> (totals_env [ ordinary ] (Call ("ordinary", [ Lit 10; Lit 3 ], Lit 0))).t_data)
    (Lit 13);
  let framed = gadget "framed" [ "rv_pabase"; "width"; "unrelated" ] { zero with t_anc = Var "width" } in
  attempt "private frame uses its formal name, not argument position"
    (fun () -> (totals_env [ framed ] (Call ("framed", [ Lit 7; Lit 3; Lit 99 ], Lit 0))).t_anc)
    (Lit 10);
  let reordered = gadget "reordered" [ "unrelated"; "width"; "rv_pabase" ] framed.gtotals in
  attempt "reordering formals preserves the declared addresses"
    (fun () -> (totals_env [ reordered ] (Call ("reordered", [ Lit 99; Lit 3; Lit 7 ], Lit 0))).t_anc)
    (Lit 10);
  let scoped = gadget "scoped" [ "width" ] { zero with t_data = Add (Var "width", Var "global") } in
  attempt "only formals are rebound; caller globals remain explicit"
    (fun () ->
      let e = (totals_env [ scoped ] (Call ("scoped", [ Lit 3 ], Lit 0))).t_data in
      Lit (idx_eval (function "global" -> 7 | "width" -> 100 | _ -> 0) e))
    (Lit 10);
  attempt "call summaries compose with nonmonotone enclosing loops"
    (fun () ->
      (totals_env [ ordinary ]
         (ForRange ("i", Lit 0, Lit 4, Lit 1, Call ("ordinary", [ Sub (Lit 10, Var "i"); Lit 1 ], Lit 0))))
        .t_data)
    (Lit 11);
  check "unknown callees cannot contribute an empty declaration"
    (refused (fun () -> totals_env [] (Call ("missing", [], Lit 0))));
  check "wrong arity cannot be truncated"
    (refused (fun () -> totals_env [ ordinary ] (Call ("ordinary", [ Lit 2 ], Lit 0))));
  check "ambiguous callee names are refused"
    (refused (fun () -> totals_env [ ordinary; ordinary ] (Call ("ordinary", [ Lit 2; Lit 3 ], Lit 0))));
  let duplicate = gadget "duplicate" [ "base"; "base" ] zero in
  check "duplicate formals are refused"
    (refused (fun () -> totals_env [ duplicate ] (Call ("duplicate", [ Lit 2; Lit 3 ], Lit 0))));
  match List.rev !failures with
  | [] -> print_endline "declaration calls: nine argument and refusal controls passed"
  | bad -> failwith (String.concat "; " bad)
