open Formalrv_compile
open Qppm_ast

let require label ok = if not ok then failwith ("duplicate gadgets: " ^ label)

let diagnostic reason =
  let needle = "duplicate gadget declaration `choose`" in
  let rec at i =
    i + String.length needle <= String.length reason
    && (String.sub reason i (String.length needle) = needle || at (i + 1))
  in
  require ("specific diagnostic: " ^ reason) (at 0)

let () =
  let text = Artifact_io.read_file Sys.argv.(1) in
  (match Qppm_parse.parse_file text with
  | _ -> failwith "duplicate gadgets: parser accepted conflicting definitions"
  | exception Qppm_parse.Parse_error reason -> diagnostic reason);
  let measurement kind =
    MeasP ([ { reg = Q; kind; qubit = Gexpr.Lit 0; sel = None } ], { creg = C; cidx = Gexpr.Lit 0 })
  in
  let first = { gname = "choose"; gparams = []; gbody = Call ("helper", [], MapId) } in
  let second = { gname = "choose"; gparams = []; gbody = measurement X } in
  let helper = { gname = "helper"; gparams = []; gbody = measurement Z } in
  let source =
    {
      empty_file with
      gadgets = [ first; second; helper ];
      prog_qubits = Some (Gexpr.Lit 1);
      prog_bits = Some (Gexpr.Lit 1);
      prog_body = Some (Call ("choose", [], MapId));
    }
  in
  let code = Code.of_name "surface" 3 in
  List.iter
    (fun gadgets ->
      let file = { source with gadgets } in
      (match Rules1.compile code file with
      | _ -> failwith "duplicate gadgets: AST compiler accepted conflicting definitions"
      | exception Lowering_context.Refuse1 reason -> diagnostic reason);
      match Gadget_lowering.lower_env_of (Lowering_context.ctx_of_code code) gadgets with
      | _ -> failwith "duplicate gadgets: environment lowerer accepted conflicting definitions"
      | exception Lowering_context.Refuse1 reason -> diagnostic reason)
    [ [ first; second; helper ]; [ second; first; helper ]; [ first; helper; first ] ];
  List.iter
    (fun gadgets ->
      let result = Rules1.compile code { source with gadgets } in
      require "unique definitions compile in either dependency order" (result.refusals = []);
      require "all unique gadgets emitted" (List.length result.file.gadgets = 2);
      let chosen = List.find (fun (g : Qec_ast.gadget) -> g.gname = "choose") result.file.gadgets in
      require "forward declaration retains the intended helper call"
        (match chosen.gbody with Qec_ast.Call ("helper", _) -> true | _ -> false))
    [ [ first; helper ]; [ helper; first ] ];
  Printf.printf "duplicate gadgets: parser, three AST/environment refusals and two unique orders passed\n"
