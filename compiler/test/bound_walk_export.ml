open Formalrv_compile

let rec sources dir =
  Sys.readdir dir |> Array.to_list |> List.sort compare |> List.concat_map (fun name ->
    let path = Filename.concat dir name in
    if Sys.is_directory path && not (Filename.check_suffix path ".qppm") then sources path
    else if Filename.check_suffix path ".qppm" then [path] else [])

let () =
  let root, output, manifest_path = match Array.to_list Sys.argv with
    | [_;root;output] -> root,output,None
    | [_;root;output;"--manifest";manifest] -> root,output,Some manifest
    | _ -> failwith "usage: bound_walk_export <Examples-directory> <output.lean> [--manifest FILE]" in
  let inventory = sources root in
  let selected = match manifest_path with
    | None -> inventory
    | Some path ->
        let manifest = Corpus_manifest.load ~root ~sources:inventory path in
        Corpus_manifest.positive_sources manifest inventory in
  let entries = List.concat_map (fun path ->
    let source = Qppm_parse.parse_file (Artifact_io.read_file path) in
    let name,d = match source.Qppm_ast.code_decl with Some pair -> pair | None -> "surface",3 in
    let code = Code.resolve ~declared:source.Qppm_ast.codes_decl name d in
    let result = try Rules1.compile code source with
      | Rules1.Refuse1 why -> failwith ("bound export: " ^ path ^ ": " ^ why) in
    if result.refusals <> [] || result.unresolved <> [] then
      failwith ("bound export: incomplete lowering for required source " ^ path);
    List.map (fun bound -> path,bound) result.Rules1.bounds) selected in
  let buf = Buffer.create 65536 in
  Buffer.add_string buf "import FormalRV.Compile.Lowering.Resources.SymbolicBoundWalk\n\n";
  Buffer.add_string buf "namespace FormalRV.CompilerExportTests.CorpusBoundWalk\n";
  Buffer.add_string buf "open FormalRV.Compile FormalRV.QEC.Parametric\n";
  Buffer.add_string buf "def obligations : List (String × String × IdxExpr × IdxExpr × IdxExpr × IdxExpr) := [\n";
  List.iteri (fun i (path,b) ->
    if i > 0 then Buffer.add_string buf ",\n";
    let doc = Lean_export.tuple [Lean_export.string (Filename.basename path ^ ":" ^ b.Rules1.register);
      Lean_export.string b.binder;Lean_export.idx b.lower;Lean_export.idx b.upper;
      Lean_export.idx b.demand;Lean_export.idx b.ceiling] in
    Buffer.add_string buf ("  " ^ Lean_export.render doc)) entries;
  Buffer.add_string buf "\n]\nend FormalRV.CompilerExportTests.CorpusBoundWalk\n";
  Artifact_io.write_file output (Buffer.contents buf);
  Printf.printf "exported %d actual R1 bound queries from %d required source files (%d preserved controls)\n"
    (List.length entries) (List.length selected) (List.length inventory - List.length selected)
