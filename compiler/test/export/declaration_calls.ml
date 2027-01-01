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

let export directory =
  let write name text = Artifact_io.write_file (Filename.concat directory name) text in
  let example_calls =
    [
      ( gadget "ordinary" [ "base"; "width" ] { zero with t_data = Add (Var "base", Var "width") },
        [ Var "offset"; Var "count" ] );
      ( gadget "framed" [ "rv_pabase"; "width"; "unused" ] { zero with t_anc = Var "width" },
        [ Var "caller_base"; Var "caller_width"; Lit 99 ] );
      ( gadget "all_fields"
          [ "width"; "rv_recbase"; "rv_synbase"; "rv_pabase" ]
          {
            t_data = Add (Var "width", Var "global");
            t_anc = Var "width";
            t_c = Var "width";
            t_syn = Var "width";
          },
        [ Lit 3; Lit 17; Lit 11; Lit 7 ] );
    ]
  in
  let idx e = Lean_export.render (Lean_export.idx e) in
  let totals t =
    "{ data := " ^ idx t.t_data ^ ",\n     ancilla := " ^ idx t.t_anc ^ ",\n     c := " ^ idx t.t_c
    ^ ",\n     syndrome := " ^ idx t.t_syn ^ " }"
  in
  let entries =
    List.map
      (fun (g, args) ->
        "  (["
        ^ String.concat ", " (List.map (Printf.sprintf "%S") g.gformals)
        ^ "],\n   ["
        ^ String.concat ", " (List.map idx args)
        ^ "],\n   "
        ^ totals (gadget_totals_for_export g)
        ^ ",\n   "
        ^ totals (call_totals g args)
        ^ ")")
      example_calls
  in
  write "Bindings.lean"
    ("import FormalRV.Compile.Lowering.Calls.DeclarationCall\n\n"
   ^ "namespace FormalRV.Examples.DeclarationCalls\n\n"
   ^ "open FormalRV.QEC.Parametric (IdxExpr)\nopen FormalRV.System.SysProg (Totals)\n\n"
   ^ "-- Exact formal lists, actual arguments, emitted callee extents and inferred caller extents.\n"
   ^ "def cases : List (List String × List IdxExpr × Totals × Totals) := [\n" ^ String.concat ",\n" entries
   ^ "]\n\nend FormalRV.Examples.DeclarationCalls\n")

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
  | [] -> (
      print_endline "declaration calls: nine argument and refusal controls passed";
      match Array.to_list Sys.argv with
      | [ _; "--export"; directory ] -> export directory
      | [ _ ] -> ()
      | _ -> failwith "declaration_calls [--export directory]")
  | bad -> failwith (String.concat "; " bad)
