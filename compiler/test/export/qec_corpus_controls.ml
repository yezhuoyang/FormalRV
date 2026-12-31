(* Exercise the real corpus executable: a declared refusal control is neither
   a positive failure nor permission to ignore an audit/IO failure. *)
open Formalrv_compile
open Test_support

let check label condition = if not condition then failwith ("corpus controls: " ^ label)

let invoke executable directory arguments =
  run_program ~log:(Filename.concat directory "audit.log") executable arguments

let run ?manifest executable directory option =
  invoke executable directory
    ([ directory; option ] @ match manifest with None -> [] | Some path -> [ "--manifest"; path ])

let valid = "params n\ncode surface d=3\nprogram[q: 1, c: 0]:\n  frame Z data[0]\n"

let invalid =
  "params n\ncode surface d=3\nprogram[q: 1, c: 0]:\n  "
  ^ "ppmrot(pi/2^3) Z data[0] with missing magic states anc[0,1) c[0,1)\n"

let () =
  let executable = Sys.argv.(1) in
  List.iter
    (fun option ->
      with_directory (fun directory ->
          let source = Filename.concat directory "UnboundBad.qppm" in
          let target = Filename.concat directory "UnboundBad.qec" in
          Artifact_io.write_file source invalid;
          Artifact_io.write_file target "preserved negative artifact\n";
          let code, log = run executable directory option in
          check "intended refusal failed the corpus" (code = 0);
          check
            ("control refusal lost its diagnostic: " ^ log)
            (contains log "CONTROL REFUSED" && contains log "missing");
          check "refused control overwritten" (Artifact_io.read_file target = "preserved negative artifact\n");
          Unix.rename source (Filename.concat directory "Unbound.qppm");
          let code, _ = run executable directory option in
          check "invalid positive was waived" (code = 1);
          check "invalid positive output was created"
            (not (Sys.file_exists (Filename.concat directory "Unbound.qec")))))
    [ "--check"; "--write" ];
  with_directory (fun directory ->
      let source = Filename.concat directory "AcceptedBad.qppm" in
      let target = Filename.concat directory "AcceptedBad.qec" in
      Artifact_io.write_file source valid;
      Artifact_io.write_file target "intentional specification control\n";
      let code, log = run executable directory "--write" in
      check "accepted specification control failed" (code = 0);
      check "accepted control not classified" (contains log "negative-control (not written)");
      check "accepted control overwritten"
        (Artifact_io.read_file target = "intentional specification control\n"));
  with_directory (fun directory ->
      Artifact_io.write_file (Filename.concat directory "UnreadableBad.qppm") valid;
      let target = Filename.concat directory "UnreadableBad.qec" in
      Unix.mkdir target 0o700;
      Fun.protect
        ~finally:(fun () -> Unix.rmdir target)
        (fun () ->
          let code, _ = run executable directory "--write" in
          check "control filename waived an artifact IO failure" (code <> 0)));
  let header = "source\texpected\tformat\tdiagnostic\n" in
  List.iter
    (fun option ->
      with_directory (fun directory ->
          let source = Filename.concat directory "Frozen.qppm" in
          let target = Filename.concat directory "Frozen.qec" in
          let manifest = Filename.concat directory "manifest.tsv" in
          let expect kind diagnostic =
            Artifact_io.write_file manifest
              (header ^ "Frozen.qppm\t" ^ kind ^ "\tcensus\t" ^ diagnostic ^ "\n")
          in
          Artifact_io.write_file source invalid;
          Artifact_io.write_file target "frozen wrong output\n";
          expect "refuse" "QEC program: unbound source scalar `missing`";
          check "explicit typed refusal should pass" (fst (run ~manifest executable directory option) = 0);
          check "explicit refusal output overwritten" (Artifact_io.read_file target = "frozen wrong output\n");
          expect "refuse" "unrelated refusal";
          check "different refusal was waived" (fst (run ~manifest executable directory option) = 1);
          expect "control" "";
          check "accepted control unexpectedly refused" (fst (run ~manifest executable directory option) = 1);
          Artifact_io.write_file source valid;
          expect "refuse" "QEC program: unbound source scalar `missing`";
          check "regression accepting a refusal control was waived"
            (fst (run ~manifest executable directory option) = 1);
          expect "control" "";
          check "explicit accepted control should pass" (fst (run ~manifest executable directory option) = 0);
          check "explicit accepted control output overwritten"
            (Artifact_io.read_file target = "frozen wrong output\n");
          Artifact_io.write_file (Filename.concat directory "New.qppm") valid;
          check "new source escaped registration" (fst (run ~manifest executable directory option) <> 0);
          Sys.remove source;
          Sys.remove (Filename.concat directory "New.qppm");
          check "removed source escaped registration" (fst (run ~manifest executable directory option) <> 0)))
    [ "--check"; "--write" ];
  with_directory (fun directory ->
      let source = Filename.concat directory "PositiveBad.qppm" in
      let manifest = Filename.concat directory "manifest.tsv" in
      Artifact_io.write_file source invalid;
      Artifact_io.write_file manifest (header ^ "PositiveBad.qppm\tcompile\traw\t\n");
      check "manifest positive inherited the Bad-name waiver"
        (fst (run ~manifest executable directory "--write") = 1);
      Artifact_io.write_file source valid;
      check "raw QEC format should write" (fst (run ~manifest executable directory "--write") = 0);
      check "raw QEC format should compare exactly" (fst (run ~manifest executable directory "--check") = 0);
      let text = Artifact_io.read_file (Filename.concat directory "PositiveBad.qec") in
      check "raw format grew a census footer" (not (contains text "resource {"));
      Artifact_io.write_file manifest
        (header ^ "PositiveBad.qppm\tcompile\traw\t\n" ^ "PositiveBad.qppm\tcompile\traw\t\n");
      check "duplicate registration accepted" (fst (run ~manifest executable directory "--write") <> 0));
  let bounds = Sys.argv.(2) in
  with_directory (fun directory ->
      let positive = Filename.concat directory "PositiveBad.qppm" in
      let refusal = Filename.concat directory "Frozen.qppm" in
      let control = Filename.concat directory "Control.qppm" in
      let manifest = Filename.concat directory "manifest.tsv" in
      let output = Filename.concat directory "Bounds.lean" in
      Artifact_io.write_file positive valid;
      Artifact_io.write_file refusal invalid;
      Artifact_io.write_file control valid;
      Artifact_io.write_file manifest
        (header ^ "PositiveBad.qppm\tcompile\tcensus\t\n"
       ^ "Frozen.qppm\trefuse\tcensus\tQEC program: unbound source scalar `missing`\n"
       ^ "Control.qppm\tcontrol\tcensus\t\n");
      let selected = Corpus_manifest.load ~root:directory ~sources:[ positive; refusal; control ] manifest in
      check "bound selection lost positive or included historical control"
        (Corpus_manifest.positive_sources selected [ positive; refusal; control ] = [ positive ]);
      let export () = invoke bounds directory [ directory; output; "--manifest"; manifest ] in
      let code, log = export () in
      check ("manifest bound export failed: " ^ log) (code = 0);
      check "bound exporter did not report complete selected inventory"
        (contains log "1 required source files (2 preserved controls)");
      let saved = Artifact_io.read_file output in
      Artifact_io.write_file positive invalid;
      let failed, diagnostic = export () in
      check "bound exporter waived a failed required source" (failed <> 0);
      check "bound exporter omitted the failing source path" (contains diagnostic "PositiveBad.qppm");
      check "failed bound export overwrote certificate" (Artifact_io.read_file output = saved);
      Artifact_io.write_file positive valid;
      Artifact_io.write_file (Filename.concat directory "Unregistered.qppm") valid;
      check "bound exporter omitted unregistered source" (fst (export ()) <> 0));
  print_endline
    "corpus controls: explicit outcomes, refusal reasons, exact inventory, formats, bound export and \
     artifact preservation passed"
