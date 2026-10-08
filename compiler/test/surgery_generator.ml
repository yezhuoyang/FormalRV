(* The window generator (Surgery_generator) is checked by the certificate it does not trust: for every product
   set below, its part and system are printed, read back, and accepted by Qec_surgery_certificate. *)
open Formalrv_compile

let code_text = String.concat "\n" [
  "codes:";
  "  FourTwoTwo [[4,2,2]]:";
  "    stab    X[0]X[1]X[2]X[3]";
  "    stab    Z[0]Z[1]Z[2]Z[3]";
  "    logX[0] X[0]X[1]";
  "    logX[1] X[0]X[2]";
  "    logZ[0] Z[0]Z[2]";
  "    logZ[1] Z[0]Z[1]";
  "  Steane [[7,1,3]]:";
  "    stab    X[3]X[4]X[5]X[6]";
  "    stab    X[1]X[2]X[5]X[6]";
  "    stab    X[0]X[2]X[4]X[6]";
  "    stab    Z[3]Z[4]Z[5]Z[6]";
  "    stab    Z[1]Z[2]Z[5]Z[6]";
  "    stab    Z[0]Z[2]Z[4]Z[6]";
  "    logX[0] X[0]X[1]X[2]";
  "    logZ[0] Z[0]Z[1]Z[2]" ]

let file_for code_name (w : Surgery_generator.window) (products : (Qppm_ast.pkind * int) list list) =
  let decl = String.concat "\n" (Qec_print.surgery_decl_lines (Qec_ast.SPart w.part) @ Qec_print.surgery_decl_lines (Qec_ast.SSystem w.system)) in
  let t = List.length products in
  let target ops = String.concat " " (List.map (fun (l, i) -> Printf.sprintf "%s[LogicData[0][%d]]" (Qppm_ast.pkind_pretty l) i) ops) in
  let prods = String.concat " & " (List.map target products) in
  let a = w.part.pancilla in
  String.concat "\n" [
    code_text; decl; "";
    Printf.sprintf "program[LogicData: 1, c: %d, ancilla: %d] (%s[1] LogicData):" (t + a) a code_name;
    Printf.sprintf "  alloc ancilla[0,%d)" a;
    Printf.sprintf "  %s W = surgery %s on LogicData[0] with ancilla[0,%d) -> c[0,%d) commuting=proved distinct=proved" w.system.sname prods a t;
    Printf.sprintf "  extract surgery W rounds=2 using ancilla[0,%d) -> syndrome[0,%d)" a a;
    Printf.sprintf "  %s = split W -> c[%d,%d)" prods t (t + a);
    "" ]

let () =
  let codes = (Qec_text_input.parse (code_text ^ "\n\nprogram[LogicData: 1, c: 0, ancilla: 0] (FourTwoTwo[1] LogicData):\n  skip\n")).Qec_ast.codes in
  let code name = List.find (fun (c : Code.block) -> c.name = name) codes in
  let cases = [
    "FourTwoTwo", [ [ Qppm_ast.Z, 0 ] ];
    "FourTwoTwo", [ [ Qppm_ast.Z, 0 ]; [ Qppm_ast.Z, 1 ] ];
    "FourTwoTwo", [ [ Qppm_ast.X, 1 ] ];
    "FourTwoTwo", [ [ Qppm_ast.Z, 0; Qppm_ast.Z, 1 ] ];
    "FourTwoTwo", [ [ Qppm_ast.X, 0 ]; [ Qppm_ast.X, 1 ] ];
    "Steane", [ [ Qppm_ast.Z, 0 ] ];
    "Steane", [ [ Qppm_ast.X, 0 ] ] ] in
  List.iteri (fun i (cn, products) ->
      let w = Surgery_generator.generate ~name:(Printf.sprintf "Gen%d" i) (code cn) products in
      let text = file_for cn w products in
      match Qec_text_input.parse text with
      | exception Qec_text_input.Error m -> Printf.printf "FAIL case %d: unreadable: %s\n%s\n" i m text; exit 1
      | f -> (match Qec_surgery_certificate.validate f with
          | Ok () -> Printf.printf "case %d (%s, %d products): ancilla %d, sites %d, cokernel %d: certified\n" i cn
                       (List.length products) w.part.pancilla w.part.psites w.part.pcokernel
          | Error m -> Printf.printf "FAIL case %d: refused: %s\n%s\n" i m text; exit 1))
    cases;
  (match Surgery_generator.generate ~name:"Bad" (code "FourTwoTwo") [ [ Qppm_ast.Z, 0 ]; [ Qppm_ast.X, 0 ] ] with
   | _ -> print_endline "FAIL: an anticommuting pair was generated"; exit 1
   | exception Surgery_generator.Refused m -> Printf.printf "refused an anticommuting pair: %s\n" m);
  print_endline "surgery generator: every generated window certified"
