open Formalrv_compile
open Gexpr

let require label ok = if not ok then failwith ("conditional indices: " ^ label)

let () =
  let index = IfLt (Var "Xlimit", Var "Ylimit", Lit 0, Lit 1) in
  let factors = Qppm_parse.parse_pauli "Z data[if Xlimit < Ylimit then 0 else 1] X data[Ztable[0]]" in
  require "axis letters in index identifiers are not factor delimiters"
    (factors
    = [
        Qppm_ast.{ qubit = index; kind = Z; reg = Q; sel = None };
        Qppm_ast.{ qubit = Arr ("Ztable", Lit 0); kind = X; reg = Q; sel = None };
      ]);
  List.iter
    (fun (text, expected) ->
      let actual = idx_eval (fun _ -> 0) (of_gexpr (Qppm_parse.parse_expr text)) in
      require text (actual = expected))
    [
      ("if 1 < 2 then 7 else 3", 7);
      ("if 2 < 2 then 7 else 3", 3);
      ("3+(if 1 < 2 then 7 else 3)*2", 17);
      ("(if 1 < 2 then 2 else 3)^3^2", 512);
      ("24//(if 1 < 2 then 3 else 2)//2", 4);
      ("if 1 < 2 then (if 3 < 4 then 5 else 6) else 7", 5);
    ];
  let input = Artifact_io.read_file "../fixtures/translation/ConditionalIndices.qppm" in
  let source = Qppm_parse.parse_file input in
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  require "no refused or lost operations"
    (result.refusals = [] && result.unresolved = [] && Qec_ast.drops_lost result.drops = 0);
  let rotation =
    Qppm_parse.parse_file (Artifact_io.read_file "../fixtures/translation/ConditionalRotation.qppm")
  in
  (match rotation.prog_body with
  | Some (Qppm_ast.PpmRot r) ->
      require "conditional rotation resource bound"
        (r.anc_hi = IfLt (Var "Xlimit", Var "Ylimit", Lit 1, Lit 2))
  | _ -> failwith "conditional rotation was not parsed");
  let result = Rules1.compile (Code.of_name "surface" 1) rotation in
  require "conditional rotation lowering"
    (result.refusals = [] && result.unresolved = [] && Qec_ast.drops_lost result.drops = 0);
  print_endline "conditional indices: identifier boundaries, arithmetic, and R1 compilation checked"
