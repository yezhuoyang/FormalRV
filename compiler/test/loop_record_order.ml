open Formalrv_compile

let crossed =
  "code surface d=1\nprogram[q: 2, c: 3]:\n\
   \x20 for 0 <= i < 2:\n\
   \x20   measure Z data[0] -> c[i]\n\
   \x20   measure Z data[1] -> c[i+1]\n\
   \x20 when c[1]:\n\x20   frame X data[0]\n"

let compile text = Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)

let refusal name text =
  match compile text with
  | _ -> failwith ("accepted ambiguous loop record order: " ^ name)
  | exception Rules1.Refuse1 reason ->
      let needle = "iteration-before-body" in
      let rec contains i = i + String.length needle <= String.length reason &&
        (String.sub reason i (String.length needle) = needle || contains (i + 1)) in
      if not (contains 0) then failwith ("unexpected refusal: " ^ reason)

let loop reg destination read = Printf.sprintf
  "code surface d=1\nprogram[q: 2, c: 8]:\n\
   \x20 for 0 <= i < 2:\n\
   \x20   measure Z data[0] -> c[i]\n\
   \x20   measure Z data[1] -> %s[%s]\n\
   \x20 when c[%s]:\n\x20   frame X data[0]\n" reg destination read

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([SelBits (CRec, band, _)], _)) -> [band]
  | Seq (a,b) -> selectors a @ selectors b
  | _ -> []

let check_selection name expected text =
  let result = compile text in
  match selectors result.file.body with
  | [band] when (Gexpr.fold band.lo, Gexpr.fold band.hi) = expected -> ()
  | _ -> failwith ("incorrect loop last writer: " ^ name)

let controls () =
  refusal "crossed loop output" crossed;
  refusal "symbolic escaping read" ("params j\n" ^ loop "c" "i+1" "j");
  refusal "callee loop output"
    "code surface d=1\ngadget write(k):\n  for 0 <= i < 2:\n    measure Z data[0] -> c[i+k]\n    measure Z data[1] -> c[i+k+1]\nprogram[q: 2, c: 3]:\n  write(0)\n  when c[1]:\n    frame X data[0]\n";
  check_selection "same-trip last writer" (Gexpr.Lit 6, Lit 8) (loop "c" "i" "1");
  check_selection "disjoint iteration ranges" (Gexpr.Lit 4, Lit 6) (loop "c" "i+4" "1");
  check_selection "separate source registers" (Gexpr.Lit 4, Lit 6) (loop "m" "i+1" "1");
  check_selection "one trip has no cross-iteration overwrite" (Gexpr.Lit 2, Lit 4)
    "code surface d=1\nprogram[q: 2, c: 2]:\n  for 0 <= i < 1:\n    measure Z data[0] -> c[i]\n    measure Z data[1] -> c[i+1]\n  when c[1]:\n    frame X data[0]\n";
  print_endline "loop record order: 3 ambiguity refusals and 4 exact latest-writer controls passed"

let () =
  match Array.to_list Sys.argv with
  | [_] -> controls ()
  | [_; "--export"; output] ->
      controls ();
      let source_text = loop "c" "i" "1" in
      let source = Qppm_parse.parse_file source_text in
      let target = (compile source_text).file in
      Artifact_io.write_file output (Lean_export.artifact_with_text ~source_text
        ~namespace:"FormalRV.CompilerExportTests.LoopRecordOrderFixture" ~source ~target
        ~qec_text:(Qec_print.render target) ());
      print_endline "exported actual same-trip loop record overwrite"
  | _ -> failwith "usage: loop_record_order [--export <output.lean>]"
