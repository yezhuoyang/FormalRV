open Formalrv_compile
open Gexpr

let require label condition = if not condition then failwith ("power associativity: " ^ label)

let () =
  List.iter
    (fun (text, expected) ->
      let actual =
        idx_eval (fun _ -> failwith "unexpected free variable") (of_gexpr (Qppm_parse.parse_expr text))
      in
      Printf.printf "%s = %d (expected %d)\n%!" text actual expected;
      require text (actual = expected))
    [
      ("2^3^2", 512);
      ("(2^3)^2", 64);
      ("2^(3^2)", 512);
      ("2^(3)^(2)", 512);
      ("2*3^2", 18);
      ("2^3*2", 16);
      ("20-3-2", 15);
      ("64/4/2", 8);
      ("(if 1 < 2 then 2 else 3)^3^2", 512);
    ];
  require "symbolic power tree" (Qppm_parse.parse_expr "a^b^c" = Pow (Var "a", Pow (Var "b", Var "c")));
  List.iter
    (fun text ->
      match Qppm_parse.parse_expr text with
      | _ -> failwith ("malformed power accepted: " ^ text)
      | exception Qppm_parse.Parse_error _ -> ())
    [ "2^"; "^2"; "2^^3"; "2^(3" ];
  let input = Artifact_io.read_file "../fixtures/translation/PowerAssociativity.qppm" in
  let source = Qppm_parse.parse_file input in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  require "compilation has no refused or lost operations"
    (result.refusals = [] && result.unresolved = [] && Qec_ast.drops_lost result.drops = 0);
  (match result.file.body with
  | Qec_ast.ForRange (_, lo, hi, _) ->
      require "retained loop has 512 iterations"
        (idx_eval (fun _ -> 0) lo = 0 && idx_eval (fun _ -> 0) hi = 512)
  | _ -> failwith "loop was removed or expanded");
  require "all measurement records reserved" (idx_eval (fun _ -> 0) result.file.ftotals.t_bits = 1024);
  print_endline "power associativity: symbolic tree, grouping and retained-loop resources checked"
