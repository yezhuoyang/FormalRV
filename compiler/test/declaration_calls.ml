open Formalrv_compile
open Gexpr
open Sys_ast

let failures=ref []
let check name ok=if not ok then failures:=name :: !failures
let zero={t_data=Lit 0;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0}
let gadget name formals totals={gname=name;gformals=formals;gspan=Lit 1;gbody=Skip;gtotals=totals}
let attempt name action expected =
  try check name (action ()=expected) with _ -> failures:=name :: !failures
let refused action = try ignore(action ());false with Gexpr.Refused _ -> true

let export directory machine_path =
  let write name text =
    let channel=open_out_bin (Filename.concat directory name) in
    Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text) in
  let original=Machine_decl.required_of_text (Artifact_io.read_file machine_path) in
  let code=Code.of_name "surface" 1 in
  let source : Qec_ast.qec_file={params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
    prog_formals=[];prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);body=Skip;
    ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 0}} in
  List.iter (fun (name,qubits,bandwidth,reset,runtime) ->
    let overrides=["qubits",qubits;"ancilla_bandwidth",bandwidth;"request_ancilla",reset] in
    let fields=List.map (fun (key,value) -> key,
      Option.value (List.assoc_opt key overrides) ~default:value) original in
    let machine=Rules2.machine_of_kvs fields in
    let program_contract=System_contracts.of_text (Printf.sprintf
      "spec program:\n  resource { qubits: %d total, runtime: %d ns }\n" qubits runtime) in
    let prepare_contract=System_contracts.of_text (Printf.sprintf
      "spec prepare:\n  resource { qubits: 4 total, runtime: %d ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: %d qubits/us }\n"
      reset (4000/reset)) in
    let template=Rules2.compile ~m:machine ~mkvs:fields ~contracts:program_contract code source in
    let width=Var "width" in
    let span=site_block RAnc (Lit 0) width in
    let prepare={gname="prepare";gformals=["rv_pabase";"width";"unused"];
      gspan=Lit reset;gtotals={zero with t_anc=width};
      gbody=seq_all [Op(mk (RequestAncilla width) ~sites:[span]);
        Op(mk (ReleaseAncilla width) ~at:(Lit reset) ~sites:[span])]} in
    let body=seq_all [Call("prepare",[Lit 0;Lit 2;Lit 99],Lit 0);
      Call("prepare",[Lit 10;Lit 4;Lit 77],Lit 0)] in
    let contracts=program_contract @ prepare_contract in
    let file={template with body;gadgets=[prepare];ftotals=totals_env [prepare] body;
      sblock=contracts;mhdr=List.filter
        (fun s -> not(String.starts_with ~prefix:"# resource scheduler:" s)) template.mhdr} in
    let output=Resource_schedule.optimize ~hold:(Rules2.hold_of machine) ~mkvs:fields
      ~factory:None ~envelopes:(System_contracts.envelopes contracts) file in
    write (name ^ ".sysprog") (Sys_ast.render output))
    ["parallel",8,8,1000,1000;"qubits_limited",4,8,1000,2000;
     "bandwidth_limited",8,6,1000,2000;"slower",8,4,2000,2000];
  let example_calls=[
    gadget "ordinary" ["base";"width"] {zero with t_data=Add(Var "base",Var "width")},
      [Var "offset";Var "count"];
    gadget "framed" ["rv_pabase";"width";"unused"] {zero with t_anc=Var "width"},
      [Var "caller_base";Var "caller_width";Lit 99];
    gadget "all_fields" ["width";"rv_recbase";"rv_synbase";"rv_pabase"]
      {t_data=Add(Var "width",Var "global");t_anc=Var "width";
       t_c=Var "width";t_syn=Var "width"},[Lit 3;Lit 17;Lit 11;Lit 7]] in
  let idx e=Lean_export.render (Lean_export.idx e) in
  let totals t="{ data := " ^ idx t.t_data ^ ",\n     ancilla := " ^ idx t.t_anc ^
    ",\n     c := " ^ idx t.t_c ^ ",\n     syndrome := " ^ idx t.t_syn ^ " }" in
  let entries=List.map (fun (g,args) ->
    "  ([" ^ String.concat ", " (List.map (Printf.sprintf "%S") g.gformals) ^ "],\n   [" ^
    String.concat ", " (List.map idx args) ^ "],\n   " ^ totals(gadget_totals_for_export g) ^
    ",\n   " ^ totals(call_totals g args) ^ ")") example_calls in
  write "Bindings.lean" ("import FormalRV.Compile.Lowering.Calls.DeclarationCall\n\n" ^
    "namespace FormalRV.Examples.DeclarationCalls\n\n" ^
    "open FormalRV.QEC.Parametric (IdxExpr)\nopen FormalRV.System.SysProg (Totals)\n\n" ^
    "-- Exact formal lists, actual arguments, emitted callee extents and inferred caller extents.\n" ^
    "def cases : List (List String × List IdxExpr × Totals × Totals) := [\n" ^
    String.concat ",\n" entries ^ "]\n\nend FormalRV.Examples.DeclarationCalls\n")

let () =
  let ordinary=gadget "ordinary" ["base";"width"]
    {zero with t_data=Add(Var "base",Var "width")} in
  attempt "ordinary formals are substituted into the caller"
    (fun () -> (totals_env [ordinary] (Call("ordinary",[Lit 10;Lit 3],Lit 0))).t_data) (Lit 13);
  let framed=gadget "framed" ["rv_pabase";"width";"unrelated"]
    {zero with t_anc=Var "width"} in
  attempt "private frame uses its formal name, not argument position"
    (fun () -> (totals_env [framed] (Call("framed",[Lit 7;Lit 3;Lit 99],Lit 0))).t_anc) (Lit 10);
  let reordered=gadget "reordered" ["unrelated";"width";"rv_pabase"] framed.gtotals in
  attempt "reordering formals preserves the declared addresses"
    (fun () -> (totals_env [reordered] (Call("reordered",[Lit 99;Lit 3;Lit 7],Lit 0))).t_anc)
    (Lit 10);
  let scoped=gadget "scoped" ["width"] {zero with t_data=Add(Var "width",Var "global")} in
  attempt "only formals are rebound; caller globals remain explicit"
    (fun () -> let e=(totals_env [scoped] (Call("scoped",[Lit 3],Lit 0))).t_data in
      Lit(idx_eval (function "global" -> 7 | "width" -> 100 | _ -> 0) e)) (Lit 10);
  attempt "call summaries compose with nonmonotone enclosing loops"
    (fun () -> (totals_env [ordinary] (ForRange("i",Lit 0,Lit 4,Lit 1,
      Call("ordinary",[Sub(Lit 10,Var "i");Lit 1],Lit 0)))).t_data) (Lit 11);
  check "unknown callees cannot contribute an empty declaration"
    (refused (fun () -> totals_env [] (Call("missing",[],Lit 0))));
  check "wrong arity cannot be truncated"
    (refused (fun () -> totals_env [ordinary] (Call("ordinary",[Lit 2],Lit 0))));
  check "ambiguous callee names are refused"
    (refused (fun () -> totals_env [ordinary;ordinary] (Call("ordinary",[Lit 2;Lit 3],Lit 0))));
  let duplicate=gadget "duplicate" ["base";"base"] zero in
  check "duplicate formals are refused"
    (refused (fun () -> totals_env [duplicate] (Call("duplicate",[Lit 2;Lit 3],Lit 0))));
  match List.rev !failures with
  | [] ->
    print_endline "declaration calls: nine argument and refusal controls passed";
    (match Array.to_list Sys.argv with
     | [_;"--export";directory;machine] -> export directory machine
     | [_] -> ()
     | _ -> failwith "declaration_calls [--export directory machine-input]")
  | bad -> failwith(String.concat "; " bad)
