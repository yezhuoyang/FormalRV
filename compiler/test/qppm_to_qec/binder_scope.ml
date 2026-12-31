open Formalrv_compile

let compile source =
  let result = Rules1.compile (Code.of_name "surface" 1) source in
  if result.refusals <> [] then failwith "unexpected refused gadget";
  result.file

let rejected name prefix source =
  match compile source with
  | _ -> failwith ("unsafe loop accepted: " ^ name)
  | exception Lowering_context.Refuse1 reason ->
      if not (String.starts_with ~prefix reason) then
        failwith ("unexpected refusal for " ^ name ^ ": " ^ reason)

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_cell index file =
  List.exists
    (fun (r, i) -> r = Qppm_ast.C && Gexpr.pp (Qec_print.fold_pr i) = index)
    (Qec_ast.file_source_reads file)

let register_read name index file =
  if not (reads_cell index file) then failwith ("the read does not name the source record register: " ^ name)

let parse = Qppm_parse.parse_file
let header = "code surface d=1\nprogram[q: 2, c: 2]:\n"
let carry = "program body: source ancilla anc[0]: loop-carried overwrite"
let shadow = "program body: source ancilla anc[qecLoop0] may alias a newer preparation anc[i]"

let rec loop_kind descending = function
  | Qppm_ast.App (a, b) -> Qppm_ast.App (loop_kind descending a, loop_kind descending b)
  | Qppm_ast.ForRange (v, _, hi, b) ->
      if descending then Qppm_ast.ForRangeDown (v, hi, b) else Qppm_ast.ForRangeH (v, Gexpr.Lit 0, hi, b)
  | p -> p

let () =
  let root = if Array.length Sys.argv = 2 then Sys.argv.(1) else "test/fixtures/translation" in
  let read name = parse (Artifact_io.read_file (Filename.concat root name)) in
  let captured = read "BinderCapture.qppm" in
  rejected "captured parameter" shadow captured;
  let carried = read "LoopCarry.qppm" in
  rejected "previous iteration" carry carried;
  List.iter
    (fun descending ->
      rejected "head-first/descending capture" shadow
        { captured with prog_body = Option.map (loop_kind descending) captured.prog_body };
      rejected "head-first/descending carry" carry
        { carried with prog_body = Option.map (loop_kind descending) carried.prog_body })
    [ false; true ];
  register_read "old record on the next iteration" "0"
    (compile
       (parse
          (header
         ^ "  measure Z data[0] -> c[0]\n\
           \  for 0 <= i < 2:\n\
           \    when c[0]:\n\
           \      frame X data[1]\n\
           \    measure Z data[1] -> c[0]\n")));
  rejected "call writes the carried port" carry
    (parse
       "code surface d=1\n\
        gadget write():\n\
       \  prepare |Y+> -> ancilla[0]\n\
        program[q: 1, c: 1]:\n\
       \  prepare |T> -> ancilla[0]\n\
       \  for 0 <= i < 2:\n\
       \    measure Z ancilla[0] -> c[0]\n\
       \    write()\n");
  ignore (compile (parse ("params i\n" ^ header ^ "  for i <= i < i+2:\n    frame X data[0]\n")));
  rejected "undeclared enclosing bound" "QEC program/loop bounds: unbound source scalar `i`"
    (parse (header ^ "  for i <= i < i+2:\n    frame X data[0]\n"));
  List.iter
    (fun trips ->
      ignore
        (compile
           (parse
              (header
              ^ Printf.sprintf
                  "  prepare |T> -> ancilla[0]\n\
                  \  for 0 <= i < %d:\n\
                  \    measure Z ancilla[0] -> c[0]\n\
                  \    prepare |Y+> -> ancilla[0]\n"
                  trips))))
    [ 0; 1 ];
  ignore
    (compile
       (parse (header ^ "  prepare |T> -> ancilla[0]\n  for 0 <= i < 2:\n    measure Z ancilla[0] -> c[0]\n")));
  ignore
    (compile
       (parse
          (header
         ^ "  prepare |T> -> ancilla[0]\n\
           \  for 0 <= i < 2:\n\
           \    prepare |T> -> ancilla[0]\n\
           \    measure Z ancilla[0] -> c[0]\n\
           \    prepare |Y+> -> ancilla[0]\n")));
  ignore
    (compile
       (parse (header ^ "  for 0 <= i < 2:\n    frame X data[0]\n  for 0 <= i < 2:\n    frame X data[1]\n")));
  print_endline
    "loop scope: normalization, port alias refusal, register read, carry, call, empty/single-trip and fresh \
     bindings passed"
