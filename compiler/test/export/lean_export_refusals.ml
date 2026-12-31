(* Sources and targets that the exporter must refuse. *)

open Formalrv_compile
open Gexpr
open Lean_export_sources
open Lean_export_mutations

let qec_text target =
  Qec_print.render target ^ "\n" ^ Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n"

let write path content =
  let ch = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () -> output_string ch content)

let read_file path =
  let ch = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ch) (fun () -> really_input_string ch (in_channel_length ch))

let parsed_example name =
  let path =
    match List.find_opt Sys.file_exists [ "examples/" ^ name; "../../examples/" ^ name ] with
    | Some path -> path
    | None -> fail "the parsed fixture examples/%s is unavailable" name
  in
  let text = read_file path in
  (text, Qppm_parse.parse_file text)

let check_source_only () =
  let source = joint_source in
  let target = compile source in
  let export ?include_target () =
    Lean_export.artifact_with_text ?include_target ~source_text:"actual parser input"
      ~namespace:"FormalRV.SourceOnlyTest" ~source ~target ~qec_text:(qec_text target) ()
  in
  let full = export () and explicit = export ~include_target:true () in
  let reduced = export ~include_target:false () in
  if full <> explicit then fail "explicit target flag changed the default artifact";
  let lines = String.split_on_char '\n' in
  let has_target artifact = List.exists (String.starts_with ~prefix:"def target :") (lines artifact) in
  if (not (has_target full)) || has_target reduced then
    fail "source-only target declaration selection is incorrect";
  let declarations artifact =
    let rec collect = function
      | header :: value :: rest
        when List.exists
               (fun prefix -> String.starts_with ~prefix header)
               [ "def source :"; "def sourceText :"; "def qecText :" ] ->
          (header, value) :: collect rest
      | _ :: rest -> collect rest
      | [] -> []
    in
    collect (lines artifact)
  in
  let selected = declarations reduced in
  if List.length selected <> 3 || selected <> declarations full then
    fail "source-only export changed source AST, parser input or QEC text";
  if String.length reduced >= String.length full then fail "source-only export did not remove the target AST";
  Printf.printf "source-only export: default and all retained declarations unchanged\n"

let check_refusals () =
  let target = compile joint_source in
  let refuse name thunk =
    match thunk () with
    | _ -> fail "exporter accepted %s without an exact Lean image" name
    | exception Lean_export.Refused _ -> ()
  in
  List.iter
    (fun (name, source) ->
      refuse name (fun () -> Lean_export.artifact ~namespace:"Fixture" ~source ~target ~qec_text:""))
    [
      ("negative natural", file (Qppm_ast.Meas (Lit (-1), Lit 0)));
      ("erased frame angle", file (Qppm_ast.FrameC [ z (Lit 0) ]));
      ("unsupported sum", file ~width:(Sum ("i", Lit 2, Var "i")) Qppm_ast.Nop);
      ("malformed UTF-8", file ~params:[ String.make 1 (Char.chr 255) ] Qppm_ast.Nop);
      ("unsupported control byte", file ~params:[ String.make 1 (Char.chr 1) ] Qppm_ast.Nop);
    ];
  refuse "namespace injection" (fun () ->
      Lean_export.artifact ~namespace:"Bad\naxiom forged : False" ~source:joint_source ~target ~qec_text:"");
  (match Qppm_parse.parse_file "program[q: 1, c: 0]:\n  frame(pi/2^1) Z q[0]\n" with
  | _ -> fail "source parser erased an unsupported frame angle"
  | exception Qppm_parse.Parse_error _ -> ());
  List.iter
    (fun body ->
      match Rules1.compile surface (file body) with
      | _ -> fail "R1 accepted a programmatic FrameC with an erased angle"
      | exception Lowering_context.Refuse1 _ -> ())
    [
      Qppm_ast.FrameC [ z (Lit 0) ];
      Qppm_ast.seq_all
        [ Qppm_ast.Meas (Lit 0, Lit 0); Qppm_ast.Cond (slot (Lit 0), Qppm_ast.FrameC [ z (Lit 0) ]) ];
    ];
  let missing_reverse =
    {
      reverse_call_source with
      gadgets = List.filter (fun (g : Qppm_ast.gadget) -> g.gname = "leaf") reverse_call_source.gadgets;
    }
  in
  match Rules1.compile surface missing_reverse with
  | _ -> fail "R1 resolved an absent materialized reverse through the forward declaration"
  | exception Lowering_context.Refuse1 _ -> ()
