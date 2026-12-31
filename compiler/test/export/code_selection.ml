open Formalrv_compile
open Qppm_ast

let require label ok = if not ok then failwith ("code selection: " ^ label)
let source = Qppm_parse.parse_file "code steane\nprogram[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n"

let wrong_sign =
  {
    Code.steane with
    log_z = List.map (fun (row : Code.oper) -> { row with negative = not row.negative }) Code.steane.log_z;
  }

let () =
  match Array.to_list Sys.argv with
  | [ _; "--export-registry"; output ] ->
      let cases =
        [ ("surface", 1); ("surface", 3); ("surface", 5); ("steane", 3); ("lp2", 2); ("fivequbit", 3) ]
      in
      let declarations =
        List.mapi
          (fun i (name, d) ->
            let label = Printf.sprintf "registry_%d_checked" i in
            Printf.sprintf
              "theorem %s : FormalRV.Compile.CodeSelection.registry %S %d = some\n\
              \    (%s : FormalRV.QParamQEC.Syntax.CodeBlock) := by\n\
              \  decide +kernel\n\n\
               #verify_clean %s\n"
              label name d
              (Lean_export.render (Lean_export.code_block (Code.of_name name d)))
              label)
          cases
      in
      let header =
        "/-!\n\
         # Code registry entries checked against the compiler's code selection\n\n\
         This module pins the code registry: `registry_0_checked` to `registry_5_checked` prove in the kernel\n\
         that the compiler's `CodeSelection.registry` returns, for one code name and distance each (Surface\n\
         at distances 1, 3 and 5, Steane, LP2 and FiveQubit), the `CodeBlock` the OCaml compiler prints for\n\
         them (`Code.of_name`). The file is exported by `compiler/test/export/code_selection.ml`.\n\
         -/\n\n"
      in
      Artifact_io.write_file output
        ("import FormalRV.Compile.Code.CodeSelection\n\n" ^ header
       ^ "set_option maxRecDepth 100000\n\
          set_option maxHeartbeats 8000000\n\
          namespace FormalRV.CodeRegistryAudit\n\n" ^ String.concat "\n" declarations
       ^ "\nend FormalRV.CodeRegistryAudit\n")
  | [ _; "--capture-before"; output ] ->
      let result = Rules1.compile (Code.rotated_surface 1) source in
      require "old API accepts wrong selected code" (result.refusals = []);
      Artifact_io.write_file
        (Filename.concat output "api_code_override.qppm")
        "code steane\nprogram[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n";
      Artifact_io.write_file (Filename.concat output "api_code_override.qec") (Qec_print.render result.file);
      let text = "code surface d=9\ncode surface d=3\nprogram[q: 1, c: 0]:\n  frame Z data[0]\n" in
      let parsed = Qppm_parse.parse_file text in
      require "old parser replaces distance" (parsed.code_decl = Some ("surface", 3));
      Artifact_io.write_file (Filename.concat output "overwritten_selection.qppm") text;
      print_endline "Captured wrong-code API output and overwritten source selection"
  | [ _ ] ->
      List.iter
        (fun name ->
          let code = { (Code.rotated_surface 1) with name } in
          let src = { source with code_decl = Some (name, 1); codes_decl = [ code ] } in
          let result = Rules1.compile code src in
          let names =
            List.map String.lowercase_ascii
              (code.name :: List.map (fun (name, _, _) -> name) result.file.merged_decls)
          in
          require "generated merged type cannot shadow the selected code"
            (List.length (List.sort_uniq String.compare names) = List.length names);
          let rec check = function
            | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some merged)) ->
                require "emission and declaration share the collision-free name"
                  (List.mem (merged.mty, code.name, 1) result.file.merged_decls)
            | Qec_ast.Seq (a, b) ->
                check a;
                check b
            | _ -> ()
          in
          check result.file.body)
        [ "merged1"; "Merged1"; "merged1_surgery" ];
      List.iter
        (fun code ->
          require "counterexample code itself is well formed" (Code.check_wf code).wf_ok;
          List.iter
            (fun staged ->
              let callbacks = ref 0 in
              let run () =
                if staged then
                  Rules1.compile_analyzed
                    ~plans:(fun _ _ -> incr callbacks)
                    code (Qppm_admission.prepare source)
                else Rules1.compile ~plans:(fun _ _ -> incr callbacks) code source
              in
              match run () with
              | _ -> failwith "code selection: API replaced source-selected code"
              | exception Lowering_context.Refuse1 _ -> require "rejected before allocation" (!callbacks = 0))
            [ false; true ])
        [ Code.rotated_surface 1; wrong_sign ];
      List.iter
        (fun header ->
          match Qppm_parse.parse_file (header ^ "\nprogram[q: 1, c: 0]:\n  frame Z data[0]\n") with
          | _ -> failwith "code selection: duplicate selector accepted"
          | exception Qppm_parse.Parse_error _ -> ())
        [ "code surface d=9\ncode surface d=3"; "code steane\ncode steane" ];
      let duplicate = { source with codes_decl = [ Code.steane; { Code.steane with name = "sTeAnE" } ] } in
      (match Rules1.compile Code.steane duplicate with
      | _ -> failwith "code selection: ambiguous declared names accepted"
      | exception Lowering_context.Refuse1 _ -> ());
      List.iter
        (fun (selected, code) ->
          let src = { source with code_decl = Some selected } in
          require "registry selection retained" ((Rules1.compile code src).refusals = []))
        [ (("StEaNe", 9), Code.steane); (("lp", 3), Code.two_logical); (("fivequbit", 3), Code.five_qubit) ];
      let custom = { wrong_sign with name = "Steane" } in
      let declared = { source with codes_decl = [ Code.five_qubit; custom ] } in
      require "source-declared code overrides registry" ((Rules1.compile custom declared).refusals = []);
      require "unselected API source retains explicit caller choice"
        ((Rules1.compile Code.steane { source with code_decl = None }).refusals = []);
      print_endline "Code selection: exact code, signs, staged entry, unique selection and overrides passed"
  | _ -> invalid_arg "code_selection [--capture-before OUTPUT | --export-registry OUTPUT.lean]"
