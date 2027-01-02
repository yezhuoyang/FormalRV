(* `export_hierarchy`, run as the audits run it.

   A small stage, whose runtime is known by hand, goes through every `--hrs` mode: three Toffolis on one target,
   one after another, at 5 us each take 15 us.  Then each thing a report must not pass is changed: the bound, the
   certificate, an input, the source program. *)
open Test_support
module Json = Yojson.Safe.Util

let fail fmt = Printf.ksprintf failwith fmt
let write path text = Out_channel.with_open_bin path (fun out -> output_string out text)

let program =
  "map id()(i) = i\n\n\
   gadget step[q: a + b + t + 1](a, b, t):\n\
  \  CCX(a, b, t)\n\n\
   program small[q: 3, c: 1]:\n\
  \  for 0 ≤ i < n:\n\
  \    step(0, 1, 2) @ id()\n"

let services =
  "services small.prog\n\
   tick 1000 ns\n\
   service toffoli 5000 ns\n\
   assumption gates source OURS text a Toffoli takes five ticks, everything else takes no time\n"

let specification =
  "runtime small.prog\n\
   layer prog\n\
   program small.prog\n\
   inputs small.inputs\n\
   services small.services\n\
   paper small\n\
   source small.prog\n\
   timed step toffoli\n\
   bound 20000 ns\n"

let stage = [ "small.runtime"; "."; "report.json"; "small.cert" ]

let write_stage () =
  write "small.prog" program;
  write "small.services" services;
  write "small.inputs" "n = 3\n";
  write "small.runtime" specification

(* ---- the small stage ---- *)

let run tool arguments = run_program ~log:"log" tool arguments

let expect tool label arguments ~exit_code parts =
  let code, printed = run tool arguments in
  if code <> exit_code then fail "%s: exit code %d, not %d\n%s" label code exit_code printed;
  List.iter
    (fun part -> if not (contains printed part) then fail "%s: no `%s` in\n%s" label part printed)
    parts

let hrs tool mode = expect tool mode ("--hrs" :: mode :: stage)
let report () = Yojson.Safe.from_file "report.json"

let states label ?(runtime = Some "15000") status =
  let report = report () in
  let found = report |> Json.member "status" |> Json.to_string in
  if found <> status then fail "%s: the report is %s, not %s" label found status;
  let exact = Json.(report |> member "result") in
  match (runtime, exact) with
  | None, `Null -> ()
  | Some ns, result when Json.(result |> member "runtime" |> member "exact_ns" |> to_string) = ns -> ()
  | _ -> fail "%s: another runtime than expected in %s" label (Yojson.Safe.to_string exact)

let walks_and_checks tool =
  hrs tool "generate" ~exit_code:0 [ "CANDIDATE_GENERATED_NOT_CHECKED" ];
  states "generate" "CANDIDATE_GENERATED_NOT_CHECKED";
  hrs tool "settle" ~exit_code:2 [ "settle needs a check report" ];
  hrs tool "check" ~exit_code:0 [ "15000 ns"; "against 20000 ns: ESTABLISHED" ];
  states "check" "ESTABLISHED";
  hrs tool "both" ~exit_code:0 [ "ESTABLISHED" ];
  states "both" "ESTABLISHED";
  expect tool "count" [ "--hrs"; "count"; "small.cert.plan" ] ~exit_code:0 [ "unit applications: " ];
  expect tool "busy" [ "--hrs"; "busy"; "small.cert.plan" ] ~exit_code:0 [ "3 program wires, 45 busy ticks" ]

let bounds tool =
  write "small.runtime" (replace "bound 20000 ns" "bound 14999 ns" specification);
  hrs tool "settle" ~exit_code:0 [ "15000 ns against 14999 ns: NOT_ESTABLISHED" ];
  states "a bound below the runtime" "NOT_ESTABLISHED";
  hrs tool "pin" ~exit_code:0 [ "15000 ns against 15000 ns: ESTABLISHED" ];
  states "pin" "ESTABLISHED";
  if read_log "small.runtime" <> replace "bound 20000 ns" "bound 15000 ns" specification then
    fail "pin changed more than the bound";
  write "small.runtime" (specification ^ "bound 1 ns\n");
  hrs tool "pin" ~exit_code:2 [ "exactly one bound line" ];
  write_stage ()

let changed_files tool =
  hrs tool "both" ~exit_code:0 [ "ESTABLISHED" ];
  write "small.inputs" "n = 4\n";
  hrs tool "settle" ~exit_code:2 [ "small.inputs changed since the check" ];
  (* the certificate of three Toffolis is none of four *)
  write "small.inputs" "n = 3\n";
  write "small.cert" (read_log "small.cert" ^ "\n");
  hrs tool "settle" ~exit_code:2 [ "the certificate changed since the check" ];
  write_stage ();
  write "other.prog" (replace "step(0, 1, 2) @ id()" "step(0, 1, 2) @ id()\n    step(0, 1, 2) @ id()" program);
  write "small.runtime" (replace "source small.prog" "source other.prog" specification);
  hrs tool "both" ~exit_code:2 [ "Toffoli coverage: scheduled 3, source census 6" ];
  states "another source" "NOT_ESTABLISHED" ~runtime:None;
  write "small.runtime" (replace "timed step toffoli" "timed step" specification);
  hrs tool "both" ~exit_code:2 [ "`timed step <service>`" ]

let wrong_requests tool =
  expect tool "no request" [] ~exit_code:2 [ "usage: export_hierarchy" ];
  expect tool "an unknown mode" ("--hrs" :: "walk" :: stage) ~exit_code:2 [ "unknown --hrs mode walk" ];
  expect tool "counts of a program"
    [ "--state-counts"; "small.prog"; "small.inputs" ]
    ~exit_code:2
    [ "state counts read a .qppm or a .qec" ]

let () =
  let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let tool = absolute Sys.argv.(1) in
  let here = Sys.getcwd () in
  with_directory (fun directory ->
      Fun.protect
        ~finally:(fun () -> Sys.chdir here)
        (fun () ->
          Sys.chdir directory;
          write_stage ();
          walks_and_checks tool;
          bounds tool;
          changed_files tool;
          wrong_requests tool));
  print_endline "export_hierarchy: a small stage in every mode"
