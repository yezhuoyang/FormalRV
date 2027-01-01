(* Levels 1 and 2: a passing sensitivity point, paper point and refused compile, and for every check a point that
   fails it. *)

open Verdict_json
open Point_fixtures

let md5_file path = Point_names.md5 (read path)
let listing_md5 w = Point_names.md5 (Artifact_io.read_file w.stage)
let tree_sha1 file = Point_names.sha1 (read (root // "ftq_vm/ocaml" // file))

let not_checked g =
  Printf.sprintf
    "spec %s: the VM did not check this contract (not in \"contracts\"): a gadget has a spec member exactly \
     when the VM checked it"
    g

let no_reach g =
  Printf.sprintf "vm.json: \"contracts\" names %s, which no `call` statement of the listing reaches" g

let not_validated verdict =
  Printf.sprintf "verdict %s: not RESOURCE_VALIDATED, and no recorded verdict accepts it" verdict

let not_from_root file =
  Printf.sprintf "%s: \"path\" must be a /-separated path from the repository root" file

let entries_of_a_point =
  "a point holds exactly T.machine, inputs.ref.json, compile.report.json, and (unless the compile was \
   refused) vm.json and at most one stage folder T.<ext>"

(* One point with one thing changed: the defects the check must find, all of them and in order. *)
let case ?recorded label form change want =
  let w = world form in
  change w;
  expect_lines label ~want:(want w) (Point_checks.check_point ?recorded ~paper:(form = Paper) ~root w.folder)

let unchanged _ = ()
let none _ = []

let level_tests () =
  let stage = "T.sysprog: " in
  (* passing points *)
  case "a sensitivity point" Sensitivity unchanged none;
  case "a paper point" Paper unchanged none;
  case "a refused compile, recorded" ~recorded:"REFUSED" Refused unchanged none;
  case "a refused compile, not recorded" Refused unchanged (fun _ -> [ not_validated "REFUSED" ]);
  case "a refused compile, recorded as something else" ~recorded:"ERROR CAPACITY" Refused unchanged (fun _ ->
      [ "verdict REFUSED, recorded ERROR CAPACITY" ]);
  case "a refusal of the VM, recorded" ~recorded:"ERROR CAPACITY" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f)))
    none;
  case "a refusal of the VM, not recorded" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f)))
    (fun _ -> [ not_validated "ERROR CAPACITY" ]);
  case "a validated point recorded as refused" ~recorded:"ERROR CAPACITY" Sensitivity unchanged (fun _ ->
      [ "verdict RESOURCE_VALIDATED, recorded ERROR CAPACITY" ]);
  case "a run a work limit ended, recorded" ~recorded:"INCONCLUSIVE STRUCTURE_LIMIT" Sensitivity
    (fun w ->
      edit_json w.verdict (fun f -> set "code" (Str "STRUCTURE_LIMIT") (set "status" (Str "INCONCLUSIVE") f)))
    none;
  case "a run a work limit ended, not recorded" Sensitivity
    (fun w ->
      edit_json w.verdict (fun f -> set "code" (Str "STRUCTURE_LIMIT") (set "status" (Str "INCONCLUSIVE") f)))
    (fun _ -> [ not_validated "INCONCLUSIVE STRUCTURE_LIMIT" ]);
  case "a refusal after a local work limit, recorded" ~recorded:"ERROR CAPACITY after SUM_TERMS_LIMIT"
    Sensitivity
    (fun w ->
      edit_json w.verdict (fun f ->
          set "work_limits_raised"
            (Arr [ Obj [ ("code", Str "SUM_TERMS_LIMIT"); ("line", Num "5") ] ])
            (set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f))))
    none;
  case "a refusal after a local work limit, recorded as a plain refusal" ~recorded:"ERROR CAPACITY"
    Sensitivity
    (fun w ->
      edit_json w.verdict (fun f ->
          set "work_limits_raised"
            (Arr [ Obj [ ("code", Str "SUM_TERMS_LIMIT"); ("line", Num "5") ] ])
            (set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f))))
    (fun _ -> [ "verdict ERROR CAPACITY after SUM_TERMS_LIMIT, recorded ERROR CAPACITY" ]);
  case "a failure of the VM is no stored verdict" ~recorded:"VM_FAILURE" Sensitivity
    (fun w -> edit_json w.verdict (fun f -> set "code" (Str "SPILL_IO") (set "status" (Str "VM_FAILURE") f)))
    (fun _ -> [ "vm.json: status VM_FAILURE is neither RESOURCE_VALIDATED nor a refusal" ]);
  expect "a rerun is compared without the memory variables of provenance.environment"
    (Verdict_facts.comparable
       [
         ("status", Str "RESOURCE_VALIDATED");
         ("provenance", Obj [ ("mode", Str "default"); ("environment", Obj [ ("memory", Arr []) ]) ]);
       ]
    = Verdict_facts.comparable
        [
          ("status", Str "RESOURCE_VALIDATED");
          ( "provenance",
            Obj [ ("mode", Str "default"); ("environment", Obj [ ("memory", Arr [ Str "TMPDIR=set" ]) ]) ] );
        ]);
  (let recording others =
     [
       ( "provenance",
         Obj
           [
             ("mode", Str "default");
             ( "environment",
               Obj [ ("memory", Arr [ Str "OCAMLRUNPARAM=s=8M" ]); ("other", Point_json.strings others) ] );
           ] );
     ]
   in
   expect "and with the other variables that carry a value"
     (Verdict_facts.comparable (recording [ "FORMALRV_VM_SUM_TERMS=5" ])
      <> Verdict_facts.comparable (recording [ "FORMALRV_VM_SUM_TERMS=6" ])
     && Verdict_facts.comparable (recording [ "FORMALRV_VM_SUM_TERMS=5" ])
        <> Verdict_facts.comparable (recording [])
     && Verdict_facts.comparable (recording [ "FORMALRV_VM_SUM_TERMS=5"; "FORMALRV_VM_MEASURE=set" ])
        = Verdict_facts.comparable (recording [ "FORMALRV_VM_SUM_TERMS=5" ])
     && Verdict_facts.comparable (recording [])
        = Verdict_facts.comparable [ ("provenance", Obj [ ("mode", Str "default") ]) ]));
  (* the folder *)
  expect_lines "no such folder"
    ~want:[ (root // "nowhere") ^ ": no such folder" ]
    (Point_checks.check_point ~root (root // "nowhere"));
  (let w = world Sensitivity in
   link ~target:w.folder (w.paper.sensitivity // "L20");
   expect_lines "the point folder is a link"
     ~want:[ "L20: is a link or junction; a point holds its own files" ]
     (Point_checks.check_point ~root (w.paper.sensitivity // "L20"));
   let other = new_paper () in
   make_folders (other.home // "Resource");
   link ~target:w.paper.sensitivity other.sensitivity;
   expect_lines "the point folder resolves outside its paper"
     ~want:
       [
         Printf.sprintf "Q20: resolves outside the paper folder %s (%s)" other.name
           (Point_paths.resolve w.folder);
       ]
     (Point_checks.check_point ~root (other.sensitivity // "Q20")));
  case "two machine files" Sensitivity
    (fun w -> put (w.folder // "U.machine") "machine { qubits: 1 total }\n")
    (fun _ ->
      [
        "entries ['T.machine', 'T.sysprog', 'U.machine', 'compile.report.json', 'inputs.ref.json', \
         'vm.json']; a point holds exactly one NAME.machine";
      ]);
  case "no machine file" Sensitivity
    (fun w -> remove w.machine)
    (fun _ ->
      [
        "entries ['T.sysprog', 'compile.report.json', 'inputs.ref.json', 'vm.json']; a point holds exactly \
         one NAME.machine";
      ]);
  case "a file that is no part of a point" Sensitivity
    (fun w -> put (w.folder // "notes.txt") "a note")
    (fun _ ->
      [
        "entries ['T.machine', 'T.sysprog', 'compile.report.json', 'inputs.ref.json', 'notes.txt', \
         'vm.json']; " ^ entries_of_a_point;
      ]);
  case "a listing without a verdict" Sensitivity
    (fun w -> remove w.verdict)
    (fun _ ->
      [
        "entries ['T.machine', 'T.sysprog', 'compile.report.json', 'inputs.ref.json']; " ^ entries_of_a_point;
      ]);
  case "a compact point (a verdict without its listing)" Sensitivity (fun w -> remove w.stage) none;
  case "a compact point whose report names another listing" Sensitivity
    (fun w ->
      remove w.stage;
      edit_json w.report (set "listing_md5" (Str (Point_names.md5 "another"))))
    (fun w ->
      [
        Printf.sprintf "vm.json: provenance.listing_md5 is %s; computed from the folder: %s"
          (text_of (inside "provenance" (fields w.verdict)) "listing_md5")
          (Point_names.md5 "another");
      ]);
  case "a compact point without the listing's md5" Sensitivity
    (fun w ->
      remove w.stage;
      edit_json w.report (drop "listing_md5"))
    (fun _ -> [ "compile.report.json: a point without its listing needs the listing's \"listing_md5\"" ]);
  case "a compact point whose report is a refusal" Sensitivity
    (fun w ->
      remove w.stage;
      edit_json w.report (set "status" (Str "REFUSED")))
    (fun _ -> [ "compile.report.json: status REFUSED beside a verdict" ]);
  case "two stage folders" Sensitivity
    (fun w -> copy w.stage (w.folder // "T.qec"))
    (fun _ ->
      [
        "entries ['T.machine', 'T.qec', 'T.sysprog', 'compile.report.json', 'inputs.ref.json', 'vm.json']; "
        ^ entries_of_a_point;
      ]);
  case "a stage folder of another name" Sensitivity
    (fun w -> Unix.rename w.stage (w.folder // "U.sysprog"))
    (fun _ ->
      [
        "entries ['T.machine', 'U.sysprog', 'compile.report.json', 'inputs.ref.json', 'vm.json']; "
        ^ entries_of_a_point;
      ]);
  case "a machine file named in capitals" Sensitivity
    (fun w -> Unix.rename w.machine (w.folder // "T.MACHINE"))
    (fun _ ->
      [
        "entries ['T.MACHINE', 'T.sysprog', 'compile.report.json', 'inputs.ref.json', 'vm.json']; a point \
         holds exactly one NAME.machine";
      ]);
  case "a stage folder named in capitals" Sensitivity
    (fun w -> Unix.rename w.stage (w.folder // "T.SYSPROG"))
    (fun _ ->
      [
        "entries ['T.SYSPROG', 'T.machine', 'compile.report.json', 'inputs.ref.json', 'vm.json']; "
        ^ entries_of_a_point;
      ]);
  if Sys.win32 then begin
    (* a path from the working folder of a drive (`D:Sensitivity/Q20`) is the same folder, with the same checks *)
    let w = world Sensitivity in
    let here = Sys.getcwd () in
    Sys.chdir (w.paper.home // "Resource");
    let drive = String.sub (Sys.getcwd ()) 0 2 in
    let folder = drive ^ "Sensitivity/Q20" in
    let plain_check = Point_checks.check_point ~root folder in
    let kept = w.paper.home // "Resource" // "Kept" // "T.sysprog" in
    copy w.stage kept;
    remove w.stage;
    link ~target:kept w.stage;
    let linked_check = Point_checks.check_point ~root folder in
    let staging = drive ^ "Sensitivity/.Q9.installing" in
    make_folders (w.paper.sensitivity // ".Q9.installing");
    link ~target:kept (w.paper.sensitivity // ".Q9.installing" // "junction");
    let removed = Folder_moves.remove_folder staging in
    Sys.chdir here;
    expect_lines "a point named from the working folder of its drive" ~want:[] plain_check;
    expect_lines "a link in a point named from the working folder of its drive"
      ~want:[ "T.sysprog: is a link or junction; a point holds its own files" ]
      linked_check;
    expect
      "a staging folder named from the working folder of its drive is removed, what its junction leads to is \
       kept"
      (removed = None
      && (not (Sys.file_exists (w.paper.sensitivity // ".Q9.installing")))
      && Sys.file_exists (kept // "sources"))
  end;
  case "the stage folder is a link" Sensitivity
    (fun w ->
      let kept = w.paper.home // "Resource" // "Kept" // "T.sysprog" in
      copy w.stage kept;
      remove w.stage;
      link ~target:kept w.stage)
    (fun _ -> [ "T.sysprog: is a link or junction; a point holds its own files" ]);
  (* the references *)
  List.iter
    (fun (label, path) ->
      case
        ("the inputs reference names " ^ label)
        Sensitivity
        (fun w -> edit_json (w.folder // "inputs.ref.json") (set "path" path))
        (fun _ -> [ not_from_root "inputs.ref.json"; "the execution inputs must be a file" ]))
    [
      ("a path from the system root", Str "/etc/passwd");
      ("a path with a drive", Str "C:/x/execution.inputs");
      ("a path that climbs", Str "FormalRV/../../x");
      ("a path with backslashes", Str "FormalRV\\Audit");
      ("nothing", Str "");
      ("a number", Num "5");
    ];
  case "the inputs reference has no path" Sensitivity
    (fun w -> edit_json (w.folder // "inputs.ref.json") (drop "path"))
    (fun _ -> [ not_from_root "inputs.ref.json"; "the execution inputs must be a file" ]);
  case "the inputs reference names a file that is not there" Sensitivity
    (fun w -> edit_json (w.folder // "inputs.ref.json") (set "path" (Str "FormalRV/none.inputs")))
    (fun _ ->
      [ "inputs.ref.json: FormalRV/none.inputs does not exist"; "the execution inputs must be a file" ]);
  case "the inputs reference names a folder" Sensitivity
    (fun w -> edit_json (w.folder // "inputs.ref.json") (set "path" (Str "FormalRV/Audit")))
    (fun _ -> [ "the execution inputs must be a file" ]);
  case "the inputs have another md5 than recorded" Sensitivity
    (fun w -> edit_json (w.folder // "inputs.ref.json") (set "md5" (Str "0")))
    (fun w ->
      [
        Printf.sprintf "inputs.ref.json: md5 of %s is d41d8cd98f00b204e9800998ecf8427e, recorded 0"
          (from_root w.paper.inputs_file);
      ]);
  case "the inputs changed after the install" Sensitivity
    (fun w -> write w.paper.inputs_file "n=1\n")
    (fun w ->
      let now = md5_file w.paper.inputs_file and before = "d41d8cd98f00b204e9800998ecf8427e" in
      [
        Printf.sprintf "inputs.ref.json: md5 of %s is %s, recorded %s" (from_root w.paper.inputs_file) now
          before;
        Printf.sprintf "compile.report.json \"point_md5\" is %s; computed from the folder: %s" before now;
        Printf.sprintf "vm.json: provenance.inputs_md5 is %s; computed from the folder: %s" before now;
      ]);
  case "the inputs reference is no JSON" Sensitivity
    (fun w -> write (w.folder // "inputs.ref.json") "{")
    (fun _ ->
      [
        "inputs.ref.json: not a JSON object (expected \" at 1)";
        not_from_root "inputs.ref.json";
        "the execution inputs must be a file";
      ]);
  case "the inputs reference is no UTF-8" Sensitivity
    (fun w -> write (w.folder // "inputs.ref.json") "{\"path\": \"\xff\"}")
    (fun _ ->
      [
        "inputs.ref.json: not a JSON object (not UTF-8)";
        not_from_root "inputs.ref.json";
        "the execution inputs must be a file";
      ]);
  case "the compile report is no JSON object" Sensitivity
    (fun w -> write w.report "[]")
    (fun w ->
      [
        "compile.report.json: not a JSON object";
        "compile.report.json \"machine_md5\" is None; computed from the folder: " ^ md5_file w.machine;
        "compile.report.json \"point_md5\" is None; computed from the folder: \
         d41d8cd98f00b204e9800998ecf8427e";
        "compile.report.json \"listing_md5\" is None; computed from the folder: " ^ listing_md5 w;
        "compile.report.json \"unreached\" is None; the gadgets without a spec member are ['idle']";
      ]);
  case "the verdict is no JSON" Sensitivity
    (fun w -> write w.verdict "not JSON")
    (fun _ ->
      [
        "vm.json: not a JSON object (unexpected text at 0)";
        "vm.json: no \"provenance\" block: not the output of a VM run with --require-specs";
        "vm.json: status None is neither RESOURCE_VALIDATED nor a refusal";
        "vm.json: no \"contracts\" object (the gadgets whose contract the VM checked)";
        not_validated "None";
      ]);
  case "a paper point with another entry" Paper
    (fun w -> put (w.folder // "extra.txt") "x")
    (fun _ ->
      [
        "entries ['compile.report.json', 'extra.txt', 'inputs.ref.json', 'listing.ref.json', \
         'machine.ref.json', 'vm.json']; a paper point holds exactly ['compile.report.json', \
         'inputs.ref.json', 'listing.ref.json', 'machine.ref.json', 'vm.json']";
      ]);
  case "the paper's machine has another md5 than recorded" Paper
    (fun w -> edit_json (w.folder // "machine.ref.json") (set "md5" (Str "0")))
    (fun w ->
      [
        Printf.sprintf "machine.ref.json: md5 of %s is %s, recorded 0" (from_root w.machine)
          (md5_file w.machine);
      ]);
  case "the machine reference names a folder" Paper
    (fun w -> edit_json (w.folder // "machine.ref.json") (set "path" (Str "FormalRV/Audit")))
    (fun _ -> [ "machine.ref.json: not a file" ]);
  case "the listing reference names a folder that is no stage" Paper
    (fun w -> edit_json (w.folder // "listing.ref.json") (set "path" (Str "FormalRV/Audit")))
    (fun _ -> [ "listing.ref.json: not a stage folder" ]);
  case "the listing has another md5 than recorded" Paper
    (fun w -> edit_json (w.folder // "listing.ref.json") (set "md5" (Str "0")))
    (fun w ->
      [ Printf.sprintf "listing.ref.json: md5 of the joined listing is %s, recorded 0" (listing_md5 w) ]);
  (let other = with_paper_point () in
   case "the listing reference names the listing of another paper" Paper
     (fun w -> edit_json (w.folder // "listing.ref.json") (set "path" (Str (from_root other.stage))))
     (fun w ->
       [
         Printf.sprintf "%s.sysprog: resolves outside the paper folder %s (%s)" other.name w.paper.name
           (Point_paths.resolve other.stage);
       ]));
  case "a listing reference with a closing separator" Paper
    (fun w -> edit_json (w.folder // "listing.ref.json") (set "path" (Str (from_root w.stage ^ "/"))))
    none;
  if not Sys.win32 then
    case "a file of the paper point is a link" Paper
      (fun w ->
        let kept = w.paper.home // "Resource" // "Kept" // "vm.json" in
        copy w.verdict kept;
        remove w.verdict;
        Unix.symlink kept w.verdict)
      (fun _ -> [ "vm.json: is a link or junction; a point holds its own files" ]);
  case "the paper's listing is a link" Paper
    (fun w ->
      let kept = w.paper.home // "Resource" // "Kept" // Filename.basename w.stage in
      copy w.stage kept;
      remove w.stage;
      link ~target:kept w.stage)
    (fun w -> [ Filename.basename w.stage ^ ": is a link or junction; a point holds its own files" ]);
  (* the stage folder *)
  case "a member is missing" Sensitivity
    (fun w -> remove (w.stage // "g.sysprog"))
    (fun w ->
      [ Printf.sprintf "%sunreadable stage folder: %s: missing [g.sysprog], not in sources []" stage w.stage ]);
  case "a listing that is no UTF-8" Sensitivity
    (fun w -> edit (w.stage // "main.sysprog") (fun text -> text ^ "  @200 ns  note \xff\n"))
    (fun _ -> [ stage ^ "unreadable stage folder: the listing is not UTF-8" ]);
  case "a file that `sources` does not list" Sensitivity
    (fun w -> put (w.stage // "extra.sysprog") "")
    (fun w ->
      [
        Printf.sprintf "%sunreadable stage folder: %s: missing [], not in sources [extra.sysprog]" stage
          w.stage;
      ]);
  if not Sys.win32 then
    case "a member is a link" Sensitivity
      (fun w ->
        let kept = w.paper.home // "Resource" // "Kept" // "g.sysprog" in
        copy (w.stage // "g.sysprog") kept;
        remove (w.stage // "g.sysprog");
        Unix.symlink kept (w.stage // "g.sysprog"))
      (fun _ -> [ stage ^ "members that are links: ['g.sysprog']" ]);
  case "a comment in the listing" Sensitivity
    (fun w ->
      edit (w.stage // "main.sysprog") (fun text -> text ^ "# a note\n");
      restate w)
    (fun _ ->
      [
        stage ^ "the listing holds a `#`";
        stage
        ^ "the shared split rule refuses the text: layout machine: the text holds a `#`; a stage in this \
           layout has no comments";
      ]);
  case "a stage folder in the plain layout" Sensitivity
    (fun w ->
      remove w.stage;
      Program_source.write_folder w.stage base)
    (fun _ -> [ stage ^ "not in the machine layout: `sources` does not start with T.machine" ]);
  case "a text the split rule refuses" Sensitivity
    (fun w ->
      write (w.stage // "T.sysprog") "";
      edit (w.stage // "main.sysprog") (fun text -> text ^ maintenance);
      restate w)
    (fun _ ->
      [
        stage
        ^ "the shared split rule refuses the text: layout machine: spec g directly after the machine block \
           names a gadget or the program";
      ]);
  case "two members in one file" Sensitivity
    (fun w ->
      edit (w.stage // "g.sysprog") (fun text -> read (w.stage // "g.spec.sysprog") ^ text);
      remove (w.stage // "g.spec.sysprog");
      edit (w.stage // "sources") (replace ~old:"g.spec.sysprog\n" ~by:""))
    (fun _ -> [ stage ^ "`sources` is not the member list of the shared split rule (differs at g.sysprog)" ]);
  case "a line in the neighbouring member" Sensitivity
    (fun w ->
      let head = Printf.sprintf "gadget g%s(q) spans 100 ns:\n" registers in
      edit (w.stage // "g.sysprog") (replace ~old:head ~by:"");
      edit (w.stage // "g.spec.sysprog") (fun text -> text ^ head))
    (fun _ ->
      [
        stage
        ^ "members do not hold the blocks the shared split rule gives them: ['g.spec.sysprog', 'g.sysprog']";
      ]);
  case "a gadget's spec among the header's declarations" Sensitivity
    (fun w -> relist w (replace ~old:(spec_of "g") ~by:(spec_of "g" ^ "define K = 1\n") base))
    (fun _ -> [ stage ^ "specs stand in the header member, not beside their gadgets: ['g']" ]);
  (* the listing *)
  case "a call of a gadget the listing does not have" Sensitivity
    (fun w -> relist w (base ^ "  @100 ns  call h(0)\n"))
    (fun _ -> [ stage ^ "call of h, which is no gadget of the listing (h <- <program>)" ]);
  let with_spec_of_idle w =
    relist w (replace ~old:(gadget "idle") ~by:(spec_of "idle" ^ gadget "idle") base);
    edit_json w.report (set "unreached" (Arr []));
    edit_json w.verdict (set "unreached_gadgets" (Arr []))
  in
  case "a spec of a gadget no call reaches" Sensitivity with_spec_of_idle (fun _ ->
      [
        stage ^ "spec idle: no `call` statement reaches the gadget, so no VM run can check the contract";
        not_checked "idle";
      ]);
  case "a contract the VM checked of a gadget no call reaches" Sensitivity
    (fun w ->
      with_spec_of_idle w;
      edit_json w.verdict (set_in "contracts" "idle" (Obj [ ("instances", Num "1") ])))
    (fun _ ->
      [
        stage ^ "spec idle: no `call` statement reaches the gadget, so no VM run can check the contract";
        no_reach "idle";
      ]);
  case "a program without a spec" Sensitivity
    (fun w -> relist w (replace ~old:spec_program ~by:"" base))
    (fun _ -> [ stage ^ "the program has no spec" ]);
  case "a gadget spec without its service window" Sensitivity
    (fun w -> relist w (replace ~old:" service_window: 0 .. 100 ns," ~by:"" base))
    (fun _ -> [ stage ^ "spec g is not the generated block: lacks ['service_window'], has besides []" ]);
  case "a gadget spec with a field of its own and a field twice" Sensitivity
    (fun w ->
      relist w (replace ~old:"runtime: 100 ns," ~by:"runtime: 100 ns, extra: 1 total, gates: 2 total," base))
    (fun _ -> [ stage ^ "spec g is not the generated block: lacks [], has besides ['extra', 'gates']" ]);
  case "a program spec with a service" Sensitivity
    (fun w -> relist w (replace ~old:"runtime: 100000 ns }" ~by:"runtime: 100000 ns, gates: 1 total }" base))
    (fun _ -> [ stage ^ "spec program is not the generated block: lacks [], has besides ['gates']" ]);
  case "a spec field that is no literal" Sensitivity
    (fun w ->
      relist w
        (replace ~old:"spec g:\n  resource { qubits: 1 total" ~by:"spec g:\n  resource { qubits: n total" base))
    (fun _ -> [ stage ^ "spec g: qubits is 'n total', not a literal" ]);
  case "a service window without its unit" Sensitivity
    (fun w -> relist w (replace ~old:"service_window: 0 .. 100 ns," ~by:"service_window: 0 .. 100," base))
    (fun _ -> [ stage ^ "spec g: service_window is '0 .. 100', not a literal" ]);
  case "a program spec field without its unit" Sensitivity
    (fun w -> relist w (replace ~old:"runtime: 100000 ns }" ~by:"runtime: 100000 }" base))
    (fun _ -> [ stage ^ "spec program: runtime is '100000', not a literal" ]);
  case "a spec whose block does not close" Sensitivity
    (fun w -> relist w (replace ~old:"runtime: 100000 ns }" ~by:"runtime: 100000 ns" base))
    (fun _ -> [ stage ^ "spec program has no closed `resource { ... }` block" ]);
  case "a spec of nothing" Sensitivity
    (fun w ->
      relist w
        (replace ~old:spec_program
           ~by:("spec nothing:\n  resource { qubits: 1 total }\n" ^ spec_program)
           base))
    (fun _ -> [ stage ^ "spec nothing names no gadget, no program and no maintenance contract" ]);
  (* the compile report *)
  case "a refusal without its message" ~recorded:"REFUSED" Refused
    (fun w -> edit_json w.report (drop "message"))
    (fun _ ->
      [ "compile.report.json: a point without a listing needs \"status\": \"REFUSED\" and a \"message\"" ]);
  case "a report without a status beside no listing" ~recorded:"REFUSED" Refused
    (fun w -> edit_json w.report (drop "status"))
    (fun _ ->
      [ "compile.report.json: a point without a listing needs \"status\": \"REFUSED\" and a \"message\"" ]);
  case "a refusal for another machine" ~recorded:"REFUSED" Refused
    (fun w -> edit_json w.report (set "machine_md5" (Str "0")))
    (fun w -> [ "compile.report.json \"machine_md5\" is 0; computed from the folder: " ^ md5_file w.machine ]);
  case "a refusal for other inputs" ~recorded:"REFUSED" Refused
    (fun w -> edit_json w.report (set "point_md5" (Str "0")))
    (fun _ ->
      [ "compile.report.json \"point_md5\" is 0; computed from the folder: d41d8cd98f00b204e9800998ecf8427e" ]);
  case "a report of another machine" Sensitivity
    (fun w -> edit_json w.report (set "machine_md5" (Str "0")))
    (fun w -> [ "compile.report.json \"machine_md5\" is 0; computed from the folder: " ^ md5_file w.machine ]);
  case "a report of other inputs" Sensitivity
    (fun w -> edit_json w.report (set "point_md5" Null))
    (fun _ ->
      [
        "compile.report.json \"point_md5\" is None; computed from the folder: \
         d41d8cd98f00b204e9800998ecf8427e";
      ]);
  case "a report of another listing" Paper
    (fun w -> edit_json w.report (set "listing_md5" (Str "0")))
    (fun w -> [ "compile.report.json \"listing_md5\" is 0; computed from the folder: " ^ listing_md5 w ]);
  case "a report that states its md5s in a block `md5`, which no compiler writes" Sensitivity
    (fun w ->
      edit_json w.report (fun f ->
          let old =
            Obj
              [
                ("machine", Option.get (Point_json.get f "machine_md5"));
                ("point", Option.get (Point_json.get f "point_md5"));
                ("listing", Option.get (Point_json.get f "listing_md5"));
              ]
          in
          set "md5" old (drop "machine_md5" (drop "point_md5" (drop "listing_md5" f)))))
    (fun w ->
      [
        "compile.report.json \"machine_md5\" is None; computed from the folder: " ^ md5_file w.machine;
        "compile.report.json \"point_md5\" is None; computed from the folder: \
         d41d8cd98f00b204e9800998ecf8427e";
        "compile.report.json \"listing_md5\" is None; computed from the folder: " ^ listing_md5 w;
      ]);
  case "a refusal beside a listing" Sensitivity
    (fun w -> edit_json w.report (set "status" (Str "REFUSED")))
    (fun _ -> [ "compile.report.json: status REFUSED beside a listing" ]);
  case "a report with other unreached gadgets" Sensitivity
    (fun w -> edit_json w.report (set "unreached" (Arr [])))
    (fun _ -> [ "compile.report.json \"unreached\" is []; the gadgets without a spec member are ['idle']" ]);
  case "a report whose unreached gadgets are no list" Sensitivity
    (fun w -> edit_json w.report (set "unreached" (Str "idle")))
    (fun _ -> [ "compile.report.json \"unreached\" is idle; the gadgets without a spec member are ['idle']" ]);
  case "a machine input that is not the listing's machine member" Sensitivity
    (fun w ->
      write w.machine (machine_text "21");
      edit_json w.report (set "machine_md5" (Str (Point_names.md5 (machine_text "21")))))
    (fun _ ->
      [
        Printf.sprintf "%sthe machine member differs from the machine input (md5 %s against %s)" stage
          (Point_names.md5 (machine_text "20"))
          (Point_names.md5 (machine_text "21"));
      ]);
  (* the verdict *)
  case "an absolute path in the verdict" Sensitivity
    (fun w -> edit_json w.verdict (set "source" (Str "/work/T.sysprog")))
    (fun _ -> [ "vm.json: absolute local path stored at ['source']" ]);
  case "absolute paths deeper in the verdict" Sensitivity
    (fun w ->
      edit_json w.verdict (fun f ->
          set "universally_bounded_tables"
            (Arr [ Str "x"; Str "\\\\host\\x" ])
            (set_in "machine_input" "path" (Str "C:\\work\\T.machine") f)))
    (fun _ ->
      [ "vm.json: absolute local path stored at ['universally_bounded_tables[1]', 'machine_input.path']" ]);
  case "a verdict without provenance" Sensitivity
    (fun w -> edit_json w.verdict (drop "provenance"))
    (fun _ -> [ "vm.json: no \"provenance\" block: not the output of a VM run with --require-specs" ]);
  List.iter
    (fun key ->
      case ("provenance without " ^ key) Sensitivity
        (fun w -> edit_json w.verdict (drop_in "provenance" key))
        (fun _ -> [ Printf.sprintf "vm.json: provenance lacks \"%s\"" key ]))
    [
      "listing_md5";
      "machine_md5";
      "inputs_md5";
      "mode";
      "require_specs";
      "bounds_only";
      "loc_count_only";
      "vm_source_sha1";
      "vm_symsum_sha1";
    ];
  List.iter
    (fun (key, computed) ->
      case ("a verdict of another " ^ key) Sensitivity
        (fun w -> edit_json w.verdict (set_in "provenance" key (Str "0")))
        (fun w ->
          [ Printf.sprintf "vm.json: provenance.%s is 0; computed from the folder: %s" key (computed w) ]))
    [
      ("listing_md5", listing_md5);
      ("machine_md5", fun w -> md5_file w.machine);
      ("inputs_md5", fun _ -> "d41d8cd98f00b204e9800998ecf8427e");
    ];
  List.iter
    (fun (key, value, said) ->
      case
        (Printf.sprintf "a verdict taken with %s %s" key said)
        Sensitivity
        (fun w -> edit_json w.verdict (set_in "provenance" key value))
        (fun _ ->
          [
            Printf.sprintf "vm.json: provenance.%s is %s, a point needs %s" key said
              (Point_json.json_line (List.assoc key Point_names.provenance_values));
          ]))
    [
      ("mode", Str "memory-tails", "\"memory-tails\"");
      ("require_specs", Bool false, "false");
      ("require_specs", Num "1", "1");
      ("bounds_only", Bool true, "true");
      ("loc_count_only", Bool true, "true");
      ("loc_count_only", Null, "null");
    ];
  List.iter
    (fun (key, file) ->
      case
        ("a verdict of a VM built from another " ^ file)
        Sensitivity
        (fun w -> edit_json w.verdict (set_in "provenance" key (Str "0")))
        (fun _ ->
          [
            Printf.sprintf
              "vm.json: provenance.%s is 0; ftq_vm/ocaml/%s of the tree is %s: the verdict is not from the \
               VM of this tree"
              key file (tree_sha1 file);
          ]))
    [ ("vm_source_sha1", "resource_vm.ml"); ("vm_symsum_sha1", "symsum.ml") ];
  (let w = world Sensitivity in
   let source = root // "ftq_vm/ocaml/symsum.ml" in
   Unix.rename source (source ^ ".away");
   let got = Point_checks.check_point ~root w.folder in
   Unix.rename (source ^ ".away") source;
   expect_lines "a tree without a VM source"
     ~want:
       [
         Printf.sprintf
           "vm.json: ftq_vm/ocaml/symsum.ml is missing below %s: the VM that ran cannot be compared with the \
            tree"
           root;
       ]
     got);
  case "a status that is no verdict of a point" Sensitivity
    (fun w -> edit_json w.verdict (set "status" (Str "RESOURCE_BOUND")))
    (fun _ ->
      [
        "vm.json: status RESOURCE_BOUND is neither RESOURCE_VALIDATED nor a refusal";
        not_validated "RESOURCE_BOUND";
      ]);
  case "a status that is no verdict of a point, recorded" ~recorded:"RESOURCE_BOUND" Sensitivity
    (fun w -> edit_json w.verdict (set "status" (Str "RESOURCE_BOUND")))
    (fun _ -> [ "vm.json: status RESOURCE_BOUND is neither RESOURCE_VALIDATED nor a refusal" ]);
  case "a verdict without its contracts" Sensitivity
    (fun w -> edit_json w.verdict (drop "contracts"))
    (fun _ -> [ "vm.json: no \"contracts\" object (the gadgets whose contract the VM checked)" ]);
  case "a contract the VM checked without a spec member" Sensitivity
    (fun w ->
      relist w (base ^ "  @100 ns  call idle(1)\n");
      edit_json w.verdict (set_in "contracts" "idle" (Obj [ ("instances", Num "1") ])))
    (fun _ -> [ "gadget idle: the VM checked its contract and the folder has no spec member for it" ]);
  case "a contract of no gadget" Sensitivity
    (fun w -> edit_json w.verdict (set_in "contracts" "zz" (Obj [ ("instances", Num "2") ])))
    (fun _ -> [ "vm.json: \"contracts\" names zz, which is no gadget"; no_reach "zz" ]);
  case "a spec member the VM did not check" Sensitivity
    (fun w -> edit_json w.verdict (set "contracts" (Obj [])))
    (fun _ -> [ not_checked "g" ]);
  case "a contract with no instance is not checked" Sensitivity
    (fun w -> edit_json w.verdict (set_in "contracts" "g" (Obj [ ("instances", Num "0") ])))
    (fun _ -> [ not_checked "g" ]);
  case "a refusal of the VM stops early: its contracts need not be all" ~recorded:"ERROR CAPACITY" Sensitivity
    (fun w ->
      edit_json w.verdict (fun f ->
          set "contracts" (Obj [])
            (drop "unreached_gadgets" (set "code" (Str "CAPACITY") (set "status" (Str "ERROR") f)))))
    none;
  case "a verdict with other unreached gadgets" Sensitivity
    (fun w -> edit_json w.verdict (set "unreached_gadgets" (Arr [ Str "idle"; Str "g" ])))
    (fun _ ->
      [ "vm.json \"unreached_gadgets\" is ['idle', 'g']; the gadgets without a spec member are ['idle']" ]);
  case "a verdict without its unreached gadgets" Sensitivity
    (fun w -> edit_json w.verdict (drop "unreached_gadgets"))
    (fun _ -> [ "vm.json \"unreached_gadgets\" is None; the gadgets without a spec member are ['idle']" ]);
  (* a validated verdict *)
  case "a validation that is not full" Sensitivity
    (fun w -> edit_json w.verdict (set "full_resource_validation" (Bool false)))
    (fun _ -> [ "vm.json: \"full_resource_validation\" is not true" ]);
  case "a contract the VM made up" Sensitivity
    (fun w -> edit_json w.verdict (set "inferred_gadget_specs" (Arr [ Str "g" ])))
    (fun _ -> [ "vm.json: \"inferred_gadget_specs\" is [\"g\"], not []: the VM made up a contract" ]);
  case "a verdict that does not say which contracts it made up" Sensitivity
    (fun w -> edit_json w.verdict (drop "inferred_gadget_specs"))
    (fun _ -> [ "vm.json: \"inferred_gadget_specs\" is null, not []: the VM made up a contract" ]);
  case "a machine member that is no list of fields" Sensitivity
    (fun w ->
      let machine = machine_line "5" ^ factory in
      write w.machine machine;
      relist w (machine ^ body);
      edit_json w.report (set "machine_md5" (Str (Point_names.md5 machine)));
      edit_json w.verdict (set_in "provenance" "machine_md5" (Str (Point_names.md5 machine))))
    (fun _ ->
      [ stage ^ "machine member: machine field 'qubits: 5' is not `key: <natural> <unit>`, or repeats" ]);
  case "a verdict without the machine it ran on" Sensitivity
    (fun w -> edit_json w.verdict (drop "machine"))
    (fun _ -> [ "vm.json: no \"machine\" echo" ]);
  List.iter
    (fun (label, change, said) ->
      case ("a machine echo with " ^ label) Sensitivity
        (fun w -> edit_json w.verdict change)
        (fun _ -> [ "vm.json: machine echo " ^ said ]))
    [
      ( "another value",
        set_in "machine" "decoders" (Obj [ ("value", Num "5"); ("unit", Str "total") ]),
        "decoders is (5, 'total'), the machine member has (4, 'total')" );
      ( "another unit",
        set_in "machine" "decoders" (Obj [ ("value", Num "4"); ("unit", Str "ns") ]),
        "decoders is (4, 'ns'), the machine member has (4, 'total')" );
      ("a field less", drop_in "machine" "decoders", "decoders is None, the machine member has (4, 'total')");
      ( "a field more",
        set_in "machine" "extra" (Obj [ ("value", Num "1"); ("unit", Str "x") ]),
        "extra is (1, 'x'), the machine member has None" );
      ( "a bare number",
        set_in "machine" "decoders" (Num "4"),
        "decoders is 4, the machine member has (4, 'total')" );
      ( "a value beside the member's",
        set_in "machine" "decoders" (Obj [ ("value", Num "4.5"); ("unit", Str "total") ]),
        "decoders is (4.5, 'total'), the machine member has (4, 'total')" );
      ( "a text",
        set_in "machine" "decoders" (Str "four"),
        "decoders is four, the machine member has (4, 'total')" );
      ( "a truth value",
        set_in "machine" "decoders" (Obj [ ("value", Bool true); ("unit", Str "total") ]),
        "decoders is (True, 'total'), the machine member has (4, 'total')" );
      ( "a value without its unit",
        set_in "machine" "decoders" (Obj [ ("value", Num "4") ]),
        "decoders is (4, None), the machine member has (4, 'total')" );
    ];
  List.iter
    (fun (label, change, said) ->
      case ("a figure that is " ^ label) Sensitivity
        (fun w -> edit_json w.verdict change)
        (fun _ -> [ "vm.json: " ^ said ]))
    [
      ("a text", set "peak_qubits_upper_bound" (Str "x"), "\"peak_qubits_upper_bound\" is \"x\", not a number");
      ( "no whole number",
        set "peak_qubits_upper_bound" (Num "2.0"),
        "\"peak_qubits_upper_bound\" is 2.0, not a number" );
      ( "a truth value",
        set "peak_qubits_upper_bound" (Bool true),
        "\"peak_qubits_upper_bound\" is true, not a number" );
      ( "missing",
        drop_in "service_reservations" "decoders",
        "\"service_reservations.decoders\" is null, not a number" );
      ( "above the machine's qubits",
        set "peak_qubits_upper_bound" (Num "21"),
        "\"peak_qubits_upper_bound\" is 21, above the machine member's qubits 20: not a validated run on \
         this machine" );
      ( "far above the machine's qubits",
        set "peak_qubits_upper_bound" (Num "100000000000000000000000000000"),
        "\"peak_qubits_upper_bound\" is 100000000000000000000000000000, above the machine member's qubits \
         20: not a validated run on this machine" );
      ( "above the machine's factories",
        set_in "service_reservations" "factories" (Num "3"),
        "\"service_reservations.factories\" is 3, above the machine member's factories 2: not a validated \
         run on this machine" );
      ( "above the machine's parallel gates",
        set_in "service_reservations" "max_parallel_gates" (Num "5"),
        "\"service_reservations.max_parallel_gates\" is 5, above the machine member's max_parallel_gates 4: \
         not a validated run on this machine" );
    ];
  case "figures at the machine's values" Sensitivity
    (fun w ->
      edit_json w.verdict (fun f ->
          set "peak_qubits_upper_bound" (Num "20") (set_in "service_reservations" "factories" (Num "2") f)))
    none;
  case "a machine echo that writes the member's value another way" Sensitivity
    (fun w ->
      edit_json w.verdict
        (set_in "machine" "decoders" (Obj [ ("value", Num "40e-1"); ("unit", Str "total") ])))
    none;
  (* the neighbours of a sensitivity point: `verify` *)
  let verify_errors ?recorded folder =
    list_of (printed (Point_command.verify ~root ?recorded folder)) "errors"
  in
  let w = world Sensitivity in
  expect_lines "verify: a sensitivity point beside its paper point" ~want:[] (verify_errors w.folder);
  installed "a second point"
    (Point_install.install ~root ~point:"T" (point_sources ~qubits:"24" w.paper) (w.paper.sensitivity // "Q24"));
  expect_lines "verify: two points of two machines" ~want:[] (verify_errors w.folder);
  let elsewhere = w.paper.home // "Resource" // "Elsewhere" // "Q20" in
  copy w.folder elsewhere;
  expect_lines "verify: a point that is not under Sensitivity"
    ~want:[ elsewhere ^ ": a sensitivity point is a folder <paper>/Resource/Sensitivity/<point>" ]
    (verify_errors elsewhere);
  copy w.folder (w.paper.sensitivity // "Twin");
  expect_lines "verify: two points of one machine"
    ~want:[ "the machine equals the machine of the point Twin" ]
    (verify_errors w.folder);
  remove (w.paper.sensitivity // "Twin");
  copy w.folder (w.paper.sensitivity // ".Twin.installing");
  expect_lines "verify: a staging folder is no point" ~want:[] (verify_errors w.folder);
  remove (w.paper.sensitivity // ".Twin.installing");
  (* the paper point's machine, re-spaced, as this point's: its listing and verdict are the paper's *)
  let same =
    replace ~old:"machine { qubits: 16 total, factories: 2 total,"
      ~by:"machine {  factories: 2 total,qubits: 016 total," (machine_text "16")
  in
  expect "the paper point's machine in another order"
    (Machine_block.machine_identity same = Machine_block.machine_identity (machine_text "16"));
  expect_lines "the neighbour rule on the paper point's machine"
    ~want:[ "the machine equals the paper point's: the point changes nothing" ]
    (Point_neighbours.neighbour_errors ~machine:same w.folder root);
  Unix.rename w.paper.point (w.paper.point ^ ".away");
  expect_lines "verify: a sensitivity point without a paper point"
    ~want:
      [
        Printf.sprintf
          "no paper point (PaperPoint under %s): sensitivity points are variations of an installed paper \
           point"
          (w.paper.home // "Resource" // "Reports");
      ]
    (verify_errors w.folder);
  Unix.rename (w.paper.point ^ ".away") w.paper.point

let () = test_main level_tests
