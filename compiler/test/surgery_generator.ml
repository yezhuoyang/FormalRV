(* The window generator (Surgery_generator) is checked by the certificate it does not trust: for every product
   set below, its part and system are printed, read back, and accepted by Qec_surgery_certificate.
   With `--qec FILE` (opt-in, not part of the default run) it also generates and certifies windows on the code
   declared by FILE, read through Artifact_io, and prints their sizes and the generator's and the certificate's
   CPU time and peak heap: the LP24 measurement of the parallel-surgery plan. *)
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

let file_for ?(code_text = code_text) code_name (w : Surgery_generator.window) (products : (Qppm_ast.pkind * int) list list) =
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
          | Ok () ->
              let bys = List.filter (function Qec_ast.PrBy _ -> true | _ -> false) w.part.prows in
              Printf.printf "case %d (%s, %d products): ancilla %d, sites %d, cokernel %d, by rows %s: certified" i cn
                (List.length products) w.part.pancilla w.part.psites w.part.pcokernel
                (String.concat " " (List.map (function
                     | Qec_ast.PrBy (ops, _) ->
                         String.concat "" (List.map (fun (l, j) -> Printf.sprintf "%s[%d]" (Qppm_ast.pkind_pretty l) j) ops)
                     | _ -> "") bys));
              (* planted defect: without its last `by` row the window must be refused (the rows are independent) *)
              (match List.rev bys with
               | [] -> print_newline ()
               | last :: _ ->
                   let w' = { w with part = { w.part with prows = List.filter (fun r -> r != last) w.part.prows } } in
                   match Qec_surgery_certificate.validate (Qec_text_input.parse (file_for cn w' products)) with
                   | Ok () -> Printf.printf "\nFAIL case %d: accepted without its last by row\n" i; exit 1
                   | Error _ -> print_endline "; without its last by row: refused")
          | Error m -> Printf.printf "FAIL case %d: refused: %s\n%s\n" i m text; exit 1))
    cases;
  (match Surgery_generator.generate ~name:"Bad" (code "FourTwoTwo") [ [ Qppm_ast.Z, 0 ]; [ Qppm_ast.X, 0 ] ] with
   | _ -> print_endline "FAIL: an anticommuting pair was generated"; exit 1
   | exception Surgery_generator.Refused m -> Printf.printf "refused an anticommuting pair: %s\n" m);
  print_endline "surgery generator: every generated window certified";
  match Array.to_list Sys.argv with
  | [ _; "--qec"; path ] ->
      (* the declared codes section of FILE: "codes:" and its indented rows *)
      let lines = String.split_on_char '\n' (Formalrv_compile.Artifact_io.read_file path) in
      let rec from = function [] -> [] | l :: r -> if String.trim l = "codes:" then l :: body r else from r
      and body = function l :: r when String.length l > 0 && (l.[0] = ' ' || l.[0] = '\t') -> l :: body r | _ -> [] in
      let lp_text = String.concat "\n" (List.map (fun l -> let n = String.length l in
          if n > 0 && l.[n - 1] = '\r' then String.sub l 0 (n - 1) else l) (from lines)) in
      let lp = match (Qec_text_input.parse (lp_text ^ "\n\nprogram[LogicData: 1, c: 0, ancilla: 0] (LP24[1] LogicData):\n  skip\n")).Qec_ast.codes with
        | [ c ] -> c | _ -> failwith "--qec: one declared code expected" in
      Printf.printf "%s: n=%d k=%d, %d checks\n%!" lp.name lp.n lp.k (List.length lp.stabs);
      let rows l lo hi = List.init (hi - lo) (fun i -> [ (l, lo + i) ]) in
      let cases = [
        "Z[0]", rows Qppm_ast.Z 0 1;
        "Z[0..8)", rows Qppm_ast.Z 0 8;
        "Z[0..64)", rows Qppm_ast.Z 0 64;
        "X[0..64)", rows Qppm_ast.X 0 64;
        "Z[2i]Z[2i+1], i<32", List.init 32 (fun i -> [ (Qppm_ast.Z, 2 * i); (Qppm_ast.Z, 2 * i + 1) ]);
        "Z[700..764)", rows Qppm_ast.Z 700 764 ] in
      List.iteri (fun i (label, products) ->
          let t0 = Sys.time () in
          match Surgery_generator.generate ~name:(Printf.sprintf "Lp%d" i) lp products with
          | exception Surgery_generator.Refused m -> Printf.printf "%s: generator refused: %s\n%!" label m
          | w ->
              let t1 = Sys.time () in
              let text = file_for ~code_text:lp_text lp.name w products in
              let bys = List.length (List.filter (function Qec_ast.PrBy _ -> true | _ -> false) w.part.prows) in
              let maxw = List.fold_left (fun m r -> match r with Qec_ast.PrNew (_, _, l) -> max m (1 + List.length l) | _ -> m) 0 w.part.prows in
              (match Sys.getenv_opt "SURGERY_WINDOW_DUMP" with
               | Some d -> Out_channel.with_open_bin (Filename.concat d (Printf.sprintf "window%d.qec" i)) (fun oc -> output_string oc text)
               | None -> ());
              let verdict = match Qec_surgery_certificate.validate (Qec_text_input.parse text) with
                | Ok () -> "certified" | Error m -> "REFUSED: " ^ m | exception Qec_text_input.Error m -> "UNREADABLE: " ^ m in
              let t2 = Sys.time () in
              Printf.printf "%s: sites %d, ancilla %d, cokernel %d, by rows %d, max new-check weight %d, window text %d B; generate %.1f s, certify %.1f s, peak heap %d MB: %s\n%!"
                label w.part.psites w.part.pancilla w.part.pcokernel bys maxw
                (String.length text - String.length lp_text) (t1 -. t0) (t2 -. t1)
                ((Gc.quick_stat ()).Gc.top_heap_words * 8 / 1048576) verdict)
        cases
  | _ -> ()
