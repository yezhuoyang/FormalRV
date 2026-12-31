open Formalrv_compile
open Gexpr
open Sys_ast

let source formal = Qppm_parse.parse_file (Printf.sprintf
  "params n\nwitness n=3\ncode steane\ngadget touch(%s):\n  measure Z data[0] -> c[0]\nprogram[q: n, c: 1]:\n  touch(0)\n" formal)

let compile_source source =
  let qec=(Rules1.compile Code.steane source).file in
  qec, Rules2.compile ~m:Rules2.default_machine Code.steane qec

(* Evaluate only the emitted control tree, keeping the actual operation bodies.
   In particular, callee arguments are evaluated before installing their bindings. *)
let measurements (file : sys_file) =
  let value env e = idx_eval (fun v -> List.assoc v env) e in
  let rec walk env = function
    | Case(sel,arms) -> (match List.assoc_opt (value env sel) arms with Some b -> walk env b | None -> 0)
    | Skip -> 0
    | Op {kind=Measure _;_} -> 1
    | Op _ -> 0
    | Seq(a,b) -> walk env a + walk env b
    | Guard(_,b) | GuardNot(_,b) -> walk env b
    | ForRange(v,lo,hi,_,b) ->
        let lo=value env lo and hi=value env hi in
        List.init (max 0 (hi-lo)) (fun j -> walk ((v,lo+j)::env) b)
        |> List.fold_left (+) 0
    | Call(name,args,_) ->
        let g=List.find (fun g -> g.gname=name) file.gadgets in
        let values=List.map (value env) args in
        walk (List.combine g.gformals values @ env) (gadget_body_for_export ~gadgets:file.gadgets g)
  in walk ["n",3] file.body

let require name ok = if not ok then failwith ("global capacity: " ^ name)
let refused source = match Rules1.compile Code.steane source with
  | _ -> failwith "global capacity: captured source admitted"
  | exception Rules1.Refuse1 message ->
      require "diagnostic identifies implicit capacity"
        (String.contains message '`')

let export_scope input output namespace =
  let source_text=Artifact_io.read_file input in
  let source=Qppm_parse.parse_file source_text in
  let normalized=Qppm_hygiene.normalize source in
  let path=if String.starts_with ~prefix:"../" input then
      String.sub input 3 (String.length input-3) else input in
  let original=Lowering_plan_export.source_certificate ~namespace ~source_text ~source ~path in
  Artifact_io.write_file output
    ("import FormalRV.Compile.Source.SourceFormalRenaming\n" ^ original ^
     "\nnamespace " ^ namespace ^ "\n\n" ^
     "noncomputable def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := " ^
     Lean_export.serialize_source normalized ^ "\n\n" ^
     "theorem normalization_checked :\n" ^
     "    FormalRV.Compile.SourceFormalRenaming.checkFile source normalizedSource = true := by\n" ^
     "  decide +kernel\n\n#verify_clean normalization_checked\n\n" ^
     "theorem public_header_preserved :\n" ^
     "    { normalizedSource with gadgets := source.gadgets } = source :=\n" ^
     "  FormalRV.Compile.SourceFormalRenaming.public_header normalization_checked\n\n" ^
     "#verify_clean public_header_preserved\n\nend " ^ namespace ^ "\n")

let () =
  let normalized,repaired=compile_source (source "n") in
  require "source formal shadowing is normalized before maintenance"
    (measurements repaired=61 && Qec_global_capacity.validate normalized=Ok ());
  let input=source "n" in
  let scoped=Qppm_hygiene.normalize input in
  require "normalization is idempotent" (Qppm_hygiene.normalize scoped=scoped);
  require "public input dimensions and witness remain unchanged"
    (scoped.params=input.params && scoped.prog_qubits=input.prog_qubits &&
     scoped.prog_bits=input.prog_bits && scoped.witness_decl=input.witness_decl &&
     scoped.prog_body=input.prog_body);
  let loop_identity=Qppm_parse.parse_file
    "params n\ncode steane\ngadget touch(n):\n  measure Z data[0] -> c[0]\nprogram[q: n, c: 1]:\n  for 0 <= n < 1:\n    touch(n)\n" in
  require "identity-looking actual inside a shadowing loop is separated"
    (measurements (snd (compile_source loop_identity))=61);
  let collision=Qppm_parse.parse_file
    "params n, qecParam0\ncode steane\ngadget touch(n):\n  measure Z data[n] -> c[0]\nprogram[q: n, c: 1]:\n  touch(0)\n" in
  let fresh=Qppm_hygiene.normalize collision in
  require "fresh formals cannot capture existing input names"
    ((List.hd fresh.gadgets).gparams=["qecParam1"]);
  let shadow=Qppm_parse.parse_file
    "params n\ncode steane\ngadget touch(n):\n  for n <= n < n+1:\n    measure Z data[n] -> c[0]\nprogram[q: n, c: 1]:\n  touch(0)\n" in
  (match (List.hd (Qppm_hygiene.normalize shadow).gadgets).gbody with
   | Qppm_ast.ForRange(v,Var outer,Add(Var same,Lit 1),
       Qppm_ast.MeasP([{qubit=Var inner;_}],_)) ->
       require "loop bounds see the formal; the body sees its own binder"
         (outer="qecParam0" && same=outer && inner=v && v<>outer && v<>"n")
   | _ -> failwith "global capacity: nested binder normalization changed structure");
  let safe,good=compile_source (source "d") in
  require "all three data blocks maintained" (measurements good=61);
  let missing_header={safe with Qec_ast.prog_q=None} in
  let recovered=Rules2.compile ~m:Rules2.default_machine Code.steane missing_header in
  require "typed width supplies a missing duplicate header" (measurements recovered=61);
  require "recovery preserves the entire correctly sized system program" (recovered=good);
  let redundant={safe with Qec_ast.prog_q=Some(Add(Var "n",Lit 0))} in
  require "equivalent redundant header uses the same admitted capacity"
    (Rules2.compile ~m:Rules2.default_machine Code.steane redundant=good);
  require "physical totals use the same typed width"
    (idx_eval (fun _ -> 3) recovered.ftotals.t_data=21);
  List.iter (fun width ->
    let input={safe with Qec_ast.prog_q=Some width} in
    require "mismatched header is not an admitted data register"
      (Result.is_error (Qec_data_capacity.admit input));
    match Rules2.compile ~m:Rules2.default_machine Code.steane input with
    | _ -> failwith "global capacity: contradictory header accepted"
    | exception Rules2.Refuse2 _ -> ()) [Lit 0;Lit 1;Add(Var "n",Lit 1)];
  let odd header={safe with
      Qec_ast.prog_formals=[Qec_ast.FFam(Code.steane.Code.name,Add(Mul(Lit 2,Var "n"),Lit 1),"LogicData")];
      prog_q=Some header} in
  require "a header in normal form is the width as written"
    (Result.is_ok (Qec_data_capacity.admit (odd (Add(Mul(Var "n",Lit 2),Lit 1)))));
  require "one block more is another width"
    (Result.is_error (Qec_data_capacity.admit (odd (Add(Mul(Var "n",Lit 2),Lit 2)))));
  let legacy={safe with prog_formals=[];prog_q=None} in
  require "unknown legacy width is distinct from explicitly zero"
    (Result.map Qec_data_capacity.blocks (Qec_data_capacity.admit legacy)=Ok None &&
     Result.map Qec_data_capacity.blocks
       (Qec_data_capacity.admit {legacy with prog_q=Some(Lit 0)})=Ok(Some(Lit 0)));
  let identity={(source "n") with Qppm_ast.prog_body=
      Some(Qppm_ast.Call("touch",[Var "n"],Qppm_ast.MapId))} in
  let _,same=compile_source identity in
  require "unchanged global parameter is accepted" (measurements same=61);
  let constant={(source "n") with Qppm_ast.prog_qubits=Some(Lit 3)} in
  let _,unrelated=compile_source constant in
  require "unrelated local shadowing remains accepted" (measurements unrelated=61);
  let capture={safe with Qec_ast.gadgets=List.map (fun (g:Qec_ast.gadget) ->
      {g with gformals=List.map (function Qec_ast.FIdx "d" -> Qec_ast.FIdx "n" | f -> f)
        g.gformals}) safe.gadgets} in
  require "old containment check accepts the captured smaller family"
    (Qec_call_arguments.validate_families ~code:Code.steane.Code.name capture=Ok ());
  require "new pass refuses independently authored QEC"
    (Result.is_error (Qec_global_capacity.validate capture));
  (match Rules2.compile ~m:Rules2.default_machine Code.steane capture with
   | _ -> failwith "global capacity: R2 bypass accepted"
   | exception Rules2.Refuse2 _ -> ());
  let hidden={capture with body=Qec_ast.ForRange("i",Lit 0,Lit 0,capture.body)} in
  require "zero-trip witness cannot hide capture"
    (Result.is_error (Qec_global_capacity.validate hidden));
  let loop={safe with body=Qec_ast.ForRange("n",Lit 0,Lit 0,Qec_ast.Skip)} in
  require "loops cannot capture capacities"
    (Result.is_error (Qec_global_capacity.validate loop));
  let table={capture with prog_q=Some(TableMax("width",Var "n"));prog_formals=[]} in
  require "table bounds are capacity dependencies"
    (Result.is_error (Qec_global_capacity.validate table));
  let logical={capture with prog_q=Some(Lit 1);
      prog_formals=[Qec_ast.FFam(Code.steane.Code.name,Var "n","LogicalAncilla")]} in
  require "logical-family extent is protected even with constant data width"
    (Result.is_error (Qec_global_capacity.validate logical));
  let nested=Qppm_parse.parse_file
    "params n\ncode steane\ngadget inner(d):\n  measure Z data[0] -> c[0]\ngadget outer(n):\n  inner(0)\nprogram[q: n, c: 1]:\n  outer(0)\n" in
  require "nested source shadowing preserves every data block"
    (measurements (snd (compile_source nested))=61);
  let ancestor=Qppm_parse.parse_file
    "params n\ncode steane\ngadget inner(n):\n  measure Z data[0] -> c[0]\ngadget outer(n):\n  inner(0)\nprogram[q: n, c: 1]:\n  outer(n)\n" in
  require "ancestor source shadowing preserves every data block"
    (measurements (snd (compile_source ancestor))=61);
  (match Array.to_list Sys.argv with
   | [_] -> ()
   | [_; "--refuse-source"; path] -> refused (Qppm_parse.parse_file (Artifact_io.read_file path))
   | [_; "--accept-source"; path] ->
       let input=Qppm_parse.parse_file (Artifact_io.read_file path) in
       let name,d=Option.value ~default:("surface",3) input.code_decl in
       let code=Code.resolve ~declared:input.codes_decl name d in
       let output=Rules1.compile code input in
       require "complete actual-source lowering" (output.refusals=[] && output.unresolved=[]);
       require "actual-source global capacities" (Qec_global_capacity.validate output.file=Ok ())
   | [_; "--export-scope"; input; output; namespace] -> export_scope input output namespace
   | [_; "--export-header"; dir] ->
       Artifact_io.write_file (Filename.concat dir "Recovered.sysprog") (Sys_ast.render recovered)
   | [_; "--export"; dir] ->
       Artifact_io.write_file (Filename.concat dir "Renamed.sysprog") (Sys_ast.render good);
       Artifact_io.write_file (Filename.concat dir "Before.lean")
         ("import FormalRV.Compile.Admission.QecGlobalCapacity\n\nnamespace FormalRV.Examples.GlobalCapacity.Before\n\n" ^
          "-- The actual R1 bug changes only the unused scalar formal; all other fields coincide.\n" ^
          "def captured : FormalRV.QParamQEC.Syntax.File :=\n  " ^
          Lean_export.serialize_target capture ^
          "\n\nend FormalRV.Examples.GlobalCapacity.Before\n")
   | _ -> invalid_arg "global_capacity [--export DIRECTORY | --export-header DIRECTORY | --refuse-source SOURCE | --accept-source SOURCE]");
  print_endline "global capacity: 61 measurements and 21 data qubits retained; normalized source shadowing, conflicting/missing headers, R2 capture, nested calls, dead loops and table bounds checked"






