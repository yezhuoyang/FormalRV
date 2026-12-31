(* The executable: its exit statuses, `facts` and `index`. *)

open Verdict_json
open Point_fixtures

let call_tool arguments =
  let out = root // "scratch" // "tool.out" and err = root // "scratch" // "tool.err" in
  let code = Sys.command (Filename.quote_command tool ~stdout:out ~stderr:err arguments) in
  (code, read out, read err)

let said text = match parse_json text with Obj f -> f | _ -> [] | exception Bad _ -> []

let tool_tests () =
  let paper = new_paper () in
  let sources = paper_sources paper in
  let paper_install =
    [
      "install-paper";
      paper.point;
      "--stage";
      paper.stage;
      "--machine=" ^ sources.Point_install.machine;
      "--inputs";
      sources.Point_install.inputs;
      "--listing";
      Option.get sources.Point_install.listing;
      "--compile-report";
      sources.Point_install.compile_report;
      "--vm-json";
      Option.get sources.Point_install.vm_json;
    ]
  in
  let code, out, err = call_tool paper_install in
  expect "install-paper without --root: exit 2, nothing written"
    (code = 2 && out = ""
    && contains err "the following arguments are required: --root"
    && not (Sys.file_exists paper.point));
  let code, out, err = call_tool (paper_install @ [ "--root"; root ]) in
  expect "install-paper: exit 0" (code = 0 && text_of (said out) "status" = "INSTALLED" && err = "");
  let point = paper.sensitivity // "Q20" in
  let sources = point_sources paper in
  let install =
    [
      "install";
      point;
      "--name";
      "T";
      "--machine";
      sources.Point_install.machine;
      "--inputs";
      sources.Point_install.inputs;
      "--listing";
      Option.get sources.Point_install.listing;
      "--compile-report";
      sources.Point_install.compile_report;
      "--vm-json";
      Option.get sources.Point_install.vm_json;
      "--root";
      root;
    ]
  in
  let code, out, _ = call_tool install in
  expect "install: exit 0"
    (code = 0 && text_of (said out) "status" = "INSTALLED" && text_of (said out) "folder" = point);
  let code, out, err = call_tool install in
  expect "install over an installed point: exit 1, on the error channel"
    (code = 1 && out = "" && text_of (said err) "status" = "NOT_INSTALLED");
  let code, out, _ = call_tool [ "verify"; point; "--root"; root ] in
  expect "verify: exit 0"
    (code = 0
    && text_of (said out) "status" = "PASS"
    && text_of (said out) "verdict" = "RESOURCE_VALIDATED"
    && text_of (said out) "folder" = point);
  let code, out, _ = call_tool [ "verify"; point; "--recorded"; "ERROR CAPACITY"; "--root"; root ] in
  expect "verify of a point recorded otherwise: exit 1"
    (code = 1
    && text_of (said out) "status" = "FAIL"
    && text_of (said out) "verdict" = "ERROR CAPACITY"
    && list_of (said out) "errors" = [ "verdict RESOURCE_VALIDATED, recorded ERROR CAPACITY" ]);
  let code, out, _ = call_tool [ "verify"; paper.point; "--paper"; "--rerun"; vm; "--root=" ^ root ] in
  expect "verify --paper --rerun: exit 0" (code = 0 && contains (text_of (said out) "evidence") "level 3");
  let code, out, _ =
    call_tool [ "verify"; point; "--rerun"; vm; "--vm-arg=--exact-footprints"; "--root"; root ]
  in
  expect "verify --rerun --vm-arg: the option reaches the VM"
    (code = 1 && List.mem "--exact-footprints" (list_of (said out) "vm_arguments"));
  let code, out, _ = call_tool [ "recover"; paper.point; "--stage"; paper.stage; "--root"; root ] in
  expect "recover: exit 0" (code = 0 && text_of (said out) "status" = "NOTHING_TO_RECOVER");
  make_folders (paper.home // ("." ^ paper.name ^ ".sysprog.replaced"));
  let code, out, err = call_tool [ "recover"; paper.point; "--stage"; paper.stage; "--root"; root ] in
  expect "recover of a state it does not know: exit 1, on the error channel"
    (code = 1 && out = "" && text_of (said err) "status" = "NOT_RECOVERED");
  remove (paper.home // ("." ^ paper.name ^ ".sysprog.replaced"));
  List.iter
    (fun (label, arguments, message) ->
      let code, out, err = call_tool arguments in
      expect
        ("a command line the tool does not read: " ^ label)
        (code = 2 && out = "" && contains err "usage: point_folder install" && contains err message))
    [
      ("no command", [], "give a command");
      ("an unknown command", [ "check"; point ], "give a command");
      ("an unknown option", [ "verify"; point; "--fast" ], "unrecognized arguments: --fast");
      ( "an option without its value",
        [ "verify"; point; "--recorded" ],
        "argument --recorded: expected one argument" );
      ("two folders", [ "verify"; point; point ], "give one DIR");
      ( "install without a name",
        [ "install"; point; "--machine"; "m"; "--inputs"; "i"; "--compile-report"; "r" ],
        "the following arguments are required: --name" );
      ( "install-paper without a verdict",
        [
          "install-paper";
          point;
          "--machine";
          "m";
          "--inputs";
          "i";
          "--compile-report";
          "r";
          "--stage";
          "s";
          "--listing";
          "l";
        ],
        "the following arguments are required: --vm-json" );
    ];
  let code, out, _ = call_tool [ "verify"; point ^ "/./"; "--root"; root ] in
  expect "a folder written with idle steps" (code = 0 && text_of (said out) "folder" = point);
  if Sys.win32 then begin
    (* a file another program holds: the point has that defect, and the answer is still the JSON object *)
    let held = Unix.openfile (point // "T.machine") [ Unix.O_RDWR ] 0 in
    Unix.lockf held Unix.F_LOCK 0;
    let code, out, _ = call_tool [ "facts"; point; "--root"; root ] in
    let verify_code, verify_out, _ = call_tool [ "verify"; point; "--root"; root ] in
    Unix.lockf held Unix.F_ULOCK 0;
    Unix.close held;
    expect "facts of a point with a file it cannot read: exit 0, the defect"
      (code = 0
      &&
      match list_of (said out) "errors" with
      | [ only ] -> String.starts_with ~prefix:"the point could not be read: " only
      | _ -> false);
    expect "verify of a point with a file it cannot read: exit 1, FAIL"
      (verify_code = 1 && text_of (said verify_out) "status" = "FAIL")
  end;
  let code, out, err = call_tool [ "verify"; "--help" ] in
  expect "--help: the usage, exit 0"
    (code = 0 && err = ""
    && contains out "usage: point_folder install"
    && contains out "exit status: 0 installed");
  (* no default root: a point is judged against the repository the caller names, not the one holding it *)
  let code, out, err = call_tool [ "verify"; point ] in
  expect "verify without --root: exit 2"
    (code = 2 && out = "" && contains err "the following arguments are required: --root");
  let code, _, err = call_tool [ "recover"; paper.point ] in
  expect "recover without --root: exit 2"
    (code = 2 && contains err "the following arguments are required: --root");
  (* what scripts/check_audit_layout.py reads *)
  let code, out, _ = call_tool [ "facts"; point; "--root"; root ] in
  expect_text "facts of a sensitivity point"
    ~want:
      (Printf.sprintf
         "{\n\
         \  \"folder\": %s,\n\
         \  \"errors\": [],\n\
         \  \"verdict_stored\": true,\n\
         \  \"rerun\": false,\n\
         \  \"machine_identity\": \"%s\",\n\
         \  \"listing\": null\n\
          }\n"
         (Point_json.json_string point)
         (Point_names.md5 (Machine_block.machine_identity (machine_text "20"))))
    out;
  expect "facts: exit 0" (code = 0);
  let code, out, _ =
    call_tool
      [ "facts"; paper.point; "--paper"; "--recorded"; "ERROR CAPACITY"; "--rerun"; vm; "--root"; root ]
  in
  expect "facts of a paper point with a defect: exit 0, the defect, its listing, no run"
    (code = 0
    && list_of (said out) "errors" = [ "verdict RESOURCE_VALIDATED, recorded ERROR CAPACITY" ]
    && text_of (said out) "listing" = from_root paper.stage
    && Point_json.get (said out) "rerun" = Some (Bool false)
    && text_of (said out) "machine_identity"
       = Point_names.md5 (Machine_block.machine_identity (machine_text "16")));
  let _, out, _ = call_tool [ "facts"; point; "--rerun"; vm; "--root"; root ] in
  expect "facts --rerun: the VM is run on a point without a defect"
    (list_of (said out) "errors" = [] && Point_json.get (said out) "rerun" = Some (Bool true));
  edit_json (point // "vm.json") (set "runtime_upper_bound_ns" (Num "99"));
  let _, out, _ = call_tool [ "facts"; point; "--rerun"; vm; "--root"; root ] in
  expect "facts --rerun: the defects of level 3"
    (list_of (said out) "errors"
    = [
        "vm.json is not what the VM prints now (1 fields differ: runtime_upper_bound_ns: stored 99, fresh \
         100)";
      ]);
  let refused = world Refused in
  let _, out, _ =
    call_tool [ "facts"; refused.folder; "--recorded"; "REFUSED"; "--rerun"; vm; "--root"; root ]
  in
  expect "facts of a refused compile: no verdict stored, nothing run"
    (list_of (said out) "errors" = []
    && Point_json.get (said out) "verdict_stored" = Some (Bool false)
    && Point_json.get (said out) "rerun" = Some (Bool false)
    && text_of (said out) "machine_identity"
       = Point_names.md5 (Machine_block.machine_identity (machine_text "3")));
  let _, out, _ = call_tool [ "facts"; root // "nowhere"; "--root"; root ] in
  expect "facts of no folder"
    (list_of (said out) "errors" = [ (root // "nowhere") ^ ": no such folder" ]
    && Point_json.get (said out) "machine_identity" = Some Null);
  let readme = paper.sensitivity // "README.md" in
  put readme
    "| point | machine | verdict |\n\
     |---|---|---|\n\
     | `Q20` | 20 qubits | `RESOURCE_VALIDATED` |\n\
     | `Q3` | 3 qubits | `REFUSED` |\n";
  let code, out, _ = call_tool [ "index"; readme ] in
  expect_text "index" ~want:"{\n  \"Q20\": \"RESOURCE_VALIDATED\",\n  \"Q3\": \"REFUSED\"\n}\n" out;
  expect "index: exit 0" (code = 0);
  let _, out, _ = call_tool [ "index"; paper.sensitivity // "none.md" ] in
  expect_text "index of no file" ~want:"{}\n" out

let () = test_main tool_tests
