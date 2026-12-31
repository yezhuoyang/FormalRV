open Formalrv_compile

let crossed =
  "code surface d=1\n\
   program[q: 2, c: 3]:\n\
   \x20 for 0 <= i < 2:\n\
   \x20   measure Z data[0] -> c[i]\n\
   \x20   measure Z data[1] -> c[i+1]\n\
   \x20 when c[1]:\n\
   \x20   frame X data[0]\n"

let compile text = Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_cell index file =
  List.exists
    (fun (r, i) -> r = Qppm_ast.C && Gexpr.pp (Qec_print.fold_pr i) = index)
    (Qec_ast.file_source_reads file)

let register_read name index text =
  if not (reads_cell index (compile text).file) then
    failwith ("ambiguous loop record order is not read from the source record register: " ^ name)

let loop reg destination read =
  Printf.sprintf
    "code surface d=1\n\
     program[q: 2, c: 8]:\n\
     \x20 for 0 <= i < 2:\n\
     \x20   measure Z data[0] -> c[i]\n\
     \x20   measure Z data[1] -> %s[%s]\n\
     \x20 when c[%s]:\n\
     \x20   frame X data[0]\n"
    reg destination read

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([ SelBits (CRec, band, _) ], _)) -> [ band ]
  | Seq (a, b) -> selectors a @ selectors b
  | _ -> []

let check_selection name expected text =
  let result = compile text in
  match selectors result.file.body with
  | [ band ] when (Gexpr.fold band.lo, Gexpr.fold band.hi) = expected -> ()
  | _ -> failwith ("incorrect loop last writer: " ^ name)

let controls () =
  register_read "crossed loop output" "1" crossed;
  register_read "symbolic escaping read" "j" ("params j\n" ^ loop "c" "i+1" "j");
  register_read "callee loop output" "1"
    "code surface d=1\n\
     gadget write(k):\n\
    \  for 0 <= i < 2:\n\
    \    measure Z data[0] -> c[i+k]\n\
    \    measure Z data[1] -> c[i+k+1]\n\
     program[q: 2, c: 3]:\n\
    \  write(0)\n\
    \  when c[1]:\n\
    \    frame X data[0]\n";
  check_selection "same-trip last writer" (Gexpr.Lit 6, Lit 8) (loop "c" "i" "1");
  check_selection "disjoint iteration ranges" (Gexpr.Lit 4, Lit 6) (loop "c" "i+4" "1");
  check_selection "separate source registers" (Gexpr.Lit 4, Lit 6) (loop "m" "i+1" "1");
  check_selection "one trip has no cross-iteration overwrite" (Gexpr.Lit 2, Lit 4)
    "code surface d=1\n\
     program[q: 2, c: 2]:\n\
    \  for 0 <= i < 1:\n\
    \    measure Z data[0] -> c[i]\n\
    \    measure Z data[1] -> c[i+1]\n\
    \  when c[1]:\n\
    \    frame X data[0]\n";
  print_endline "loop record order: 3 register reads and 4 exact latest-writer controls passed"

let () =
  match Array.to_list Sys.argv with
  | [ _ ] -> controls ()
  | [ _; "--export"; output ] ->
      controls ();
      let source_text = loop "c" "i" "1" in
      let source = Qppm_parse.parse_file source_text in
      let target = (compile source_text).file in
      Artifact_io.write_file output
        (Lean_export.artifact_with_text ~source_text
           ~namespace:"FormalRV.CompilerExportTests.LoopRecordOrderFixture" ~source ~target
           ~qec_text:(Qec_print.render target) ());
      print_endline "exported actual same-trip loop record overwrite"
  | _ -> failwith "usage: loop_record_order [--export <output.lean>]"
