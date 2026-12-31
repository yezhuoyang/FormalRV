(* Installing: clean installs, refused installs that change nothing, a move that fails, a run killed at every step
   and recovered, a leftover. *)

open Verdict_json
open Install_steps
open Point_fixtures

exception Killed

(* The `count`-th move, or removal, does what `at` says instead. *)
let at_move count action =
  let seen = ref 0 in
  Folder_moves.rename_gate :=
    fun src dst ->
      incr seen;
      if !seen = count then action src dst else Folder_moves.move src dst

let open_gates () = Folder_moves.rename_gate := Folder_moves.move
let kill _ _ = raise Killed
let break _ dst = raise (Unix.Unix_error (Unix.EXDEV, "rename", dst))

let killed run =
  match run () with
  | _ ->
      open_gates ();
      false
  | exception Killed ->
      open_gates ();
      true

let install_tests () =
  (* clean installs *)
  let paper = new_paper () in
  let first = Point_install.install_paper ~root ~stage:paper.stage (paper_sources paper) paper.point in
  expect "a paper point is installed" (first.code = 0 && first.err = "");
  expect_text "what an install prints"
    ~want:
      (Printf.sprintf
         "{\n\
         \  \"status\": \"INSTALLED\",\n\
         \  \"folder\": %s,\n\
         \  \"verdict\": \"RESOURCE_VALIDATED\",\n\
         \  \"evidence\": \"consistency of the stored files (levels 1 and 2); run `verify --rerun VM_EXE` \
          for the VM itself\"\n\
          }\n"
         (Point_json.json_string paper.point))
    first.out;
  expect_lines "the entries of a paper point"
    ~want:[ "compile.report.json"; "inputs.ref.json"; "listing.ref.json"; "machine.ref.json"; "vm.json" ]
    (List.sort compare (Array.to_list (Sys.readdir paper.point)));
  expect_lines "the listing at the paper root, in the machine layout"
    ~want:
      [
        paper.name ^ ".machine";
        paper.name ^ ".sysprog";
        "g.spec.sysprog";
        "g.sysprog";
        "idle.sysprog";
        "main.spec.sysprog";
        "main.sysprog";
      ]
    (Program_source.members paper.stage);
  expect_text "the listing is the compiled text" ~want:(listing "16") (Artifact_io.read_file paper.stage);
  expect "nothing is left beside the installed folders"
    (dot_entries paper.home = [] && dot_entries (Filename.dirname paper.point) = []);
  expect_text "a reference file"
    ~want:
      (Printf.sprintf "{\n  \"path\": \"FormalRV/Audit/%s/%s.sysprog\",\n  \"md5\": \"%s\"\n}\n" paper.name
         paper.name
         (Point_names.md5 (listing "16")))
    (read (paper.point // "listing.ref.json"));
  let raw = read (compile ~machine:(machine_text "16") ~listing:(listing "16") paper.inputs_file).vm_file in
  let stored = fields (paper.point // "vm.json") in
  expect "the VM was given absolute paths"
    (Verdict_facts.absolute_strings (parse_json raw) "" = [ "source"; "machine_input.path" ]);
  expect "the stored verdict names the stage folder and no local path"
    (text_of stored "source" = paper.name ^ ".sysprog"
    && text_of (inside "machine_input" stored) "path" = "T.machine"
    && Verdict_facts.absolute_strings (Obj stored) "" = []);
  expect "the stored verdict is the VM's text but for those paths"
    (String.length raw > String.length (read (paper.point // "vm.json"))
    && Point_json.json_equal
         (Obj (Verdict_facts.comparable stored))
         (Obj (Verdict_facts.comparable (match parse_json raw with Obj f -> f | _ -> []))));
  let point = paper.sensitivity // "Q20" in
  let second = Point_install.install ~root ~point:"T" (point_sources paper) point in
  expect "a sensitivity point is installed"
    (second.code = 0 && status second = "INSTALLED" && dot_entries paper.sensitivity = []);
  expect_lines "the entries of a sensitivity point"
    ~want:[ "T.machine"; "T.sysprog"; "compile.report.json"; "inputs.ref.json"; "vm.json" ]
    (List.sort compare (Array.to_list (Sys.readdir point)));
  expect "the installed points pass"
    ((Point_command.verify ~root point).code = 0
    && (Point_command.verify ~root ~paper:true paper.point).code = 0);
  (* refused installs change nothing *)
  let refused label ?(folder = paper.home) want run =
    let before = snapshot folder in
    let outcome : outcome = run () in
    expect
      (label ^ ": exit 1, on the error channel")
      (outcome.code = 1 && outcome.out = "" && status outcome = "NOT_INSTALLED");
    expect_lines (label ^ ": the errors") ~want (list_of (printed outcome) "errors");
    expect (label ^ ": nothing changed") (snapshot folder = before)
  in
  let fresh = paper.sensitivity // "Q24" in
  let good = point_sources ~qubits:"24" paper in
  refused "a listing without a verdict"
    [ "give --listing and --vm-json together (a refused compile has neither)" ] (fun () ->
      Point_install.install ~root ~point:"T" { good with Point_install.vm_json = None } fresh);
  refused "a point that is installed"
    [ point ^ " exists: a point folder is installed once; remove it to reinstall" ]
    (fun () -> Point_install.install ~root ~point:"T" good point);
  let refusal = root // "scratch" // "refusal.vm.json" in
  write refusal
    (Point_json.json_line
       (Obj
          (set "code" (Str "CAPACITY")
             (set "status" (Str "ERROR") (fields (Option.get good.Point_install.vm_json))))));
  refused "a refusal of the VM without --accept-refusal"
    [
      "the verdict is ERROR CAPACITY, not RESOURCE_VALIDATED: a refused point is installed only with \
       --accept-refusal, and is then recorded as refused in the index of the points";
    ] (fun () ->
      Point_install.install ~root ~point:"T" { good with Point_install.vm_json = Some refusal } fresh);
  refused "a refused compile without --accept-refusal"
    [
      "the verdict is REFUSED, not RESOURCE_VALIDATED: a refused point is installed only with \
       --accept-refusal, and is then recorded as refused in the index of the points";
    ] (fun () ->
      Point_install.install ~root ~point:"T" { good with Point_install.listing = None; vm_json = None } fresh);
  refused "a verdict file that is not there"
    [
      "the verdict is None, not RESOURCE_VALIDATED: a refused point is installed only with --accept-refusal, \
       and is then recorded as refused in the index of the points";
    ] (fun () ->
      Point_install.install ~root ~point:"T"
        { good with Point_install.vm_json = Some (root // "scratch" // "none.json") }
        fresh);
  refused "the paper point's machine" [ "the machine equals the paper point's: the point changes nothing" ]
    (fun () -> Point_install.install ~root ~point:"T" (point_sources ~qubits:"16" paper) fresh);
  refused "the machine of another point" [ "the machine equals the machine of the point Q20" ] (fun () ->
      Point_install.install ~root ~point:"T" (point_sources ~qubits:"20" paper) fresh);
  let astray = paper.home // "Resource" // "Points" // "Q24" in
  refused "a name that is a path"
    [ "--name ../Q20/T: the name of the point's machine file and stage folder, not a path" ] (fun () ->
      Point_install.install ~root ~point:"../Q20/T" good fresh);
  refused "a point that is not under Sensitivity"
    [ astray ^ ": a sensitivity point is a folder <paper>/Resource/Sensitivity/<point>" ]
    (fun () -> Point_install.install ~root ~point:"T" good astray);
  (let bare = new_paper () in
   refused "a sensitivity point before the paper point" ~folder:bare.home
     [
       Printf.sprintf
         "no paper point (PaperPoint under %s): sensitivity points are variations of an installed paper point"
         (bare.home // "Resource" // "Reports");
     ]
     (fun () -> Point_install.install ~root ~point:"T" (point_sources bare) (bare.sensitivity // "Q20")));
  let wrong_report = root // "scratch" // "wrong.report.json" in
  write wrong_report
    (Point_json.json_line (Obj (set "listing_md5" (Str "0") (fields good.Point_install.compile_report))));
  refused "a report of another listing"
    [
      "compile.report.json \"listing_md5\" is 0; computed from the folder: " ^ Point_names.md5 (listing "24");
    ]
    (fun () ->
      Point_install.install ~root ~point:"T" { good with Point_install.compile_report = wrong_report } fresh);
  let outside =
    Filename.get_temp_dir_name () // Printf.sprintf "machine_point_tests_%d.inputs" (Unix.getpid ())
  in
  write outside "";
  refused "inputs outside the repository"
    [ Printf.sprintf "%s: not below the repository root %s" outside root ]
    (fun () -> Point_install.install ~root ~point:"T" { good with Point_install.inputs = outside } fresh);
  Sys.remove outside;
  refused "a listing that is no program stage"
    [ good.Point_install.compile_report ^ ": a listing is a program stage NAME.prog|.qppm|.qec|.sysprog" ]
    (fun () ->
      Point_install.install ~root ~point:"T"
        { good with Point_install.listing = Some good.Point_install.compile_report }
        fresh);
  let commented = root // "scratch" // "commented.sysprog" in
  write commented (listing "24" ^ "# a note\n");
  refused "a listing with a comment"
    [ "layout machine: the text holds a `#`; a stage in this layout has no comments" ] (fun () ->
      Point_install.install ~root ~point:"T" { good with Point_install.listing = Some commented } fresh);
  refused "a paper point over an installed one, without --replace"
    [ paper.point ^ " exists: give --replace to install a new paper point over it" ]
    (fun () -> Point_install.install_paper ~root ~stage:paper.stage (paper_sources paper) paper.point);
  refused "a stage that is no program stage"
    [ paper.home // "X.txt: a stage folder is named NAME.prog|.qppm|.qec|.sysprog" ]
    (fun () ->
      Point_install.install_paper ~root ~stage:(paper.home // "X.txt") ~replace:true (paper_sources paper)
        paper.point);
  refused "a refused paper point without --accept-refusal"
    [
      "the verdict is ERROR CAPACITY, not RESOURCE_VALIDATED: a refused paper point is installed only with \
       --accept-refusal";
    ] (fun () ->
      Point_install.install_paper ~root ~stage:paper.stage ~replace:true
        { (paper_sources paper) with Point_install.vm_json = Some refusal }
        paper.point);
  refused "a paper point whose verdict is of another machine"
    [
      "vm.json: provenance.listing_md5 is "
      ^ Point_names.md5 (listing "24")
      ^ "; computed from the folder: "
      ^ Point_names.md5 (listing "16");
      "vm.json: provenance.machine_md5 is "
      ^ Point_names.md5 (machine_text "24")
      ^ "; computed from the folder: "
      ^ Point_names.md5 (machine_text "16");
      "vm.json: machine echo qubits is (24, 'total'), the machine member has (16, 'total')";
    ]
    (fun () ->
      Point_install.install_paper ~root ~stage:paper.stage ~replace:true
        { (paper_sources paper) with Point_install.vm_json = good.Point_install.vm_json }
        paper.point);
  (let other = new_paper () in
   put other.stage "a file";
   refused "a stage that is a file" ~folder:other.home
     [ other.stage ^ ": exists and is not a stage folder of its own" ]
     (fun () -> Point_install.install_paper ~root ~stage:other.stage (paper_sources other) other.point));
  (* a refusal is installed when it is accepted, and passes when it is recorded *)
  let accepted =
    Point_install.install ~root ~point:"T"
      { good with Point_install.vm_json = Some refusal; accept_refusal = true }
      fresh
  in
  expect "a refusal of the VM, accepted"
    (accepted.code = 0
    && status accepted = "INSTALLED_NOT_VALIDATED"
    && text_of (printed accepted) "verdict" = "ERROR CAPACITY");
  expect_text "an accepted refusal is announced"
    ~want:
      (Printf.sprintf
         "NOT VALIDATED: %s holds the verdict ERROR CAPACITY; record it in the index of the points\n" fresh)
    accepted.err;
  expect "an accepted refusal passes when it is recorded, and only then"
    ((Point_command.verify ~root ~recorded:"ERROR CAPACITY" fresh).code = 0
    && (Point_command.verify ~root fresh).code = 1);
  (let w = world Refused in
   expect_lines "the entries of a refused compile"
     ~want:[ "T.machine"; "compile.report.json"; "inputs.ref.json" ]
     (List.sort compare (Array.to_list (Sys.readdir w.folder)));
   expect "a refused compile passes when it is recorded, and only then"
     ((Point_command.verify ~root ~recorded:"REFUSED" w.folder).code = 0
     && (Point_command.verify ~root w.folder).code = 1));
  (* a paper point replaced *)
  let replaced =
    Point_install.install_paper ~root ~stage:paper.stage ~replace:true
      (paper_sources ~listing:second_listing paper)
      paper.point
  in
  expect "a paper point is replaced" (replaced.code = 0 && status replaced = "INSTALLED");
  expect_text "the listing is the new one" ~want:second_listing (Artifact_io.read_file paper.stage);
  expect "nothing is left beside the replaced folders"
    (dot_entries paper.home = [] && dot_entries (Filename.dirname paper.point) = []);
  expect "the replaced point passes" ((Point_command.verify ~root ~paper:true paper.point).code = 0);
  (* a move that fails: everything is put back *)
  let stage_name = paper.name ^ ".sysprog" in
  let first_listing = paper_sources paper in
  List.iter
    (fun count ->
      let before = snapshot paper.home in
      at_move count break;
      let outcome =
        Point_install.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point
      in
      open_gates ();
      expect
        (Printf.sprintf "move %d of a replacement fails: not installed" count)
        (outcome.code = 1 && status outcome = "NOT_INSTALLED");
      expect
        (Printf.sprintf "move %d of a replacement fails: everything is put back" count)
        (snapshot paper.home = before))
    [ 1; 2; 3; 4 ];
  List.iter
    (fun count ->
      let fresh_paper = new_paper () in
      let before = snapshot fresh_paper.home in
      at_move count break;
      let outcome =
        Point_install.install_paper ~root ~stage:fresh_paper.stage (paper_sources fresh_paper)
          fresh_paper.point
      in
      open_gates ();
      expect
        (Printf.sprintf "move %d of a first install fails: not installed, nothing left" count)
        (outcome.code = 1 && snapshot fresh_paper.home = before))
    [ 1; 2 ];
  (let before = snapshot paper.home in
   at_move 4 (fun src dst ->
       Folder_moves.move src dst;
       write (dst // "vm.json") "{}");
   let outcome =
     Point_install.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point
   in
   open_gates ();
   expect "the check after the swap fails: not installed"
     (outcome.code = 1
     && List.mem "vm.json: no \"provenance\" block: not the output of a VM run with --require-specs"
          (list_of (printed outcome) "errors"));
   expect "the check after the swap fails: everything is put back" (snapshot paper.home = before));
  (let before = snapshot paper.sensitivity in
   at_move 1 break;
   let outcome =
     Point_install.install ~root ~point:"T" (point_sources ~qubits:"28" paper) (paper.sensitivity // "Q28")
   in
   open_gates ();
   expect "the move of a sensitivity point fails: not installed, nothing left"
     (outcome.code = 1 && snapshot paper.sensitivity = before));
  (* a run killed at every step, and recovered *)
  let rolling_back = "the swap was interrupted: rolling back to the folders that were installed before" in
  let staged_point = "removed .PaperPoint.installing (staged point folder)" in
  let staged_listing = Printf.sprintf "removed .%s.installing (staged listing)" stage_name in
  let listing_back =
    [
      Printf.sprintf "removed %s (the new listing)" stage_name;
      Printf.sprintf "moved .%s.replaced back to %s" stage_name stage_name;
    ]
  in
  List.iter
    (fun (count, actions) ->
      let before = snapshot paper.home in
      at_move count kill;
      expect
        (Printf.sprintf "a replacement killed at move %d" count)
        (killed (fun () ->
             Point_install.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point));
      expect (Printf.sprintf "killed at move %d: dot-folders are left" count) (snapshot paper.home <> before);
      let recovered = Point_install.recover ~root ~stage:paper.stage paper.point in
      expect
        (Printf.sprintf "killed at move %d: recovered" count)
        (recovered.code = 0 && status recovered = "RECOVERED");
      expect_lines
        (Printf.sprintf "killed at move %d: what the recovery did" count)
        ~want:actions
        (list_of (printed recovered) "actions");
      expect
        (Printf.sprintf "killed at move %d: the folders installed before are back" count)
        (snapshot paper.home = before))
    [
      (1, [ rolling_back; staged_point; staged_listing ]);
      ( 2,
        [
          rolling_back;
          Printf.sprintf "moved .%s.replaced back to %s" stage_name stage_name;
          staged_point;
          staged_listing;
        ] );
      (3, (rolling_back :: listing_back) @ [ staged_point; staged_listing ]);
      ( 4,
        (rolling_back :: "moved .PaperPoint.replaced back to PaperPoint" :: listing_back)
        @ [ staged_point; staged_listing ] );
    ];
  List.iter
    (fun (count, actions) ->
      let fresh_paper = new_paper () in
      let before = snapshot fresh_paper.home in
      at_move count kill;
      expect
        (Printf.sprintf "a first install killed at move %d" count)
        (killed (fun () ->
             Point_install.install_paper ~root ~stage:fresh_paper.stage (paper_sources fresh_paper)
               fresh_paper.point));
      let recovered = Point_install.recover ~root ~stage:fresh_paper.stage fresh_paper.point in
      expect_lines
        (Printf.sprintf "a first install killed at move %d: what the recovery did" count)
        ~want:(actions fresh_paper)
        (list_of (printed recovered) "actions");
      (* but the folder Reports, which the killed run made for the point *)
      expect
        (Printf.sprintf "a first install killed at move %d: nothing is left" count)
        (List.filter (fun entry -> entry <> ("Resource/Reports/", "folder")) (snapshot fresh_paper.home)
        = before))
    [
      ( 1,
        fun p ->
          [
            rolling_back;
            staged_point;
            Printf.sprintf "removed .%s.sysprog.installing (staged listing)" p.name;
          ] );
      ( 2,
        fun p ->
          [
            rolling_back;
            Printf.sprintf "removed %s.sysprog (the new listing; there was none before)" p.name;
            staged_point;
            Printf.sprintf "removed .%s.sysprog.installing (staged listing)" p.name;
          ] );
    ];
  (* killed after the swap: the install is completed *)
  let home_dots () =
    List.sort compare (dot_entries paper.home @ dot_entries (Filename.dirname paper.point))
  in
  let all_dots =
    List.sort compare
      [ ".PaperPoint.replaced"; "." ^ stage_name ^ ".installing"; "." ^ stage_name ^ ".replaced" ]
  in
  (Folder_moves.remove_gate := fun _ -> raise Killed);
  let was_killed =
    match Point_install.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point with
    | _ -> false
    | exception Killed -> true
  in
  Folder_moves.remove_gate := Folder_moves.remove_folder;
  expect "a replacement killed after the swap" was_killed;
  expect_lines "killed after the swap: the marker and the replaced folders are left" ~want:all_dots
    (home_dots ());
  expect "killed after the swap: the marker"
    (Sys.file_exists (paper.home // ("." ^ stage_name ^ ".installing") // "SWAPPING"));
  let completed = Point_install.recover ~root ~stage:paper.stage paper.point in
  expect_lines "killed after the swap: what the recovery did"
    ~want:
      [
        "the swap was complete and the installed point passes its check: completing the install";
        Printf.sprintf "removed .%s.replaced (the replaced listing)" stage_name;
        "removed .PaperPoint.replaced (the replaced point folder)";
        Printf.sprintf "removed .%s.installing (empty staging folder)" stage_name;
      ]
    (list_of (printed completed) "actions");
  expect_text "killed after the swap: the new listing is installed" ~want:(listing "16")
    (Artifact_io.read_file paper.stage);
  expect "killed after the swap: nothing is left, and the point passes"
    (home_dots () = [] && (Point_command.verify ~root ~paper:true paper.point).code = 0);
  expect_text "nothing to recover" ~want:"{\n  \"status\": \"NOTHING_TO_RECOVER\",\n  \"actions\": []\n}\n"
    (Point_install.recover ~root ~stage:paper.stage paper.point).out;
  (* the next install recovers first *)
  at_move 3 kill;
  expect "a replacement killed at move 3"
    (killed (fun () ->
         Point_install.install_paper ~root ~stage:paper.stage ~replace:true
           (paper_sources ~listing:second_listing paper)
           paper.point));
  let next =
    Point_install.install_paper ~root ~stage:paper.stage ~replace:true
      (paper_sources ~listing:second_listing paper)
      paper.point
  in
  expect "the next install recovers first and installs"
    (next.code = 0 && status next = "INSTALLED" && home_dots () = []);
  expect_lines "the next install says what it recovered"
    ~want:((rolling_back :: listing_back) @ [ staged_point; staged_listing ])
    (list_of (printed next) "recovered_first");
  expect_text "the next install installed its listing" ~want:second_listing
    (Artifact_io.read_file paper.stage);
  (* killed before the marker: nothing was moved *)
  let before = snapshot paper.home in
  copy paper.stage (paper.home // ("." ^ stage_name ^ ".installing") // stage_name);
  copy paper.point (Filename.dirname paper.point // ".PaperPoint.installing");
  let early = Point_install.recover ~root ~stage:paper.stage paper.point in
  expect_lines "killed before the marker: what the recovery did"
    ~want:
      [
        Printf.sprintf "removed .%s.installing (staged listing; the swap had not begun)" stage_name;
        "removed .PaperPoint.installing (staged point folder; the swap had not begun)";
      ]
    (list_of (printed early) "actions");
  expect "killed before the marker: the installed folders are untouched" (snapshot paper.home = before);
  (* a state no interrupted run leaves *)
  let old_stage = paper.home // ("." ^ stage_name ^ ".replaced") in
  copy paper.stage old_stage;
  let before = snapshot paper.home in
  let strange = Point_install.recover ~root ~stage:paper.stage paper.point in
  expect "a replaced folder without a marker: not recovered"
    (strange.code = 1 && strange.out = "" && status strange = "NOT_RECOVERED");
  expect_lines "a replaced folder without a marker: the error"
    ~want:
      [
        Printf.sprintf
          "%s exists without the marker %s: not a state an interrupted install leaves; inspect it" old_stage
          (paper.home // ("." ^ stage_name ^ ".installing") // "SWAPPING");
      ]
    (list_of (printed strange) "errors");
  expect "a replaced folder without a marker: nothing changed" (snapshot paper.home = before);
  let blocked =
    Point_install.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point
  in
  expect "an install does not run over such a state"
    (blocked.code = 1 && status blocked = "NOT_INSTALLED" && snapshot paper.home = before);
  remove old_stage;
  (* the swap complete, the installed point damaged: nothing is removed *)
  (Folder_moves.remove_gate := fun _ -> raise Killed);
  ignore
    (killed (fun () ->
         Point_install.install_paper ~root ~stage:paper.stage ~replace:true first_listing paper.point));
  Folder_moves.remove_gate := Folder_moves.remove_folder;
  let kept_verdict = read (paper.point // "vm.json") in
  edit_json (paper.point // "vm.json") (set "full_resource_validation" (Bool false));
  let before = snapshot paper.home in
  let damaged = Point_install.recover ~root ~stage:paper.stage paper.point in
  expect_lines "the swap complete, the point failing its check: not recovered"
    ~want:
      [
        Printf.sprintf
          "both new folders are in place but the point does not pass its check (vm.json: \
           \"full_resource_validation\" is not true); the replaced folders are .%s.replaced and \
           .PaperPoint.replaced; nothing was changed"
          stage_name;
      ]
    (list_of (printed damaged) "errors");
  expect "the swap complete, the point failing its check: nothing changed"
    (damaged.code = 1 && snapshot paper.home = before);
  write (paper.point // "vm.json") kept_verdict;
  expect "the point repaired: the install is completed"
    ((Point_install.recover ~root ~stage:paper.stage paper.point).code = 0 && home_dots () = []);
  (* a leftover: the old folder cannot be removed *)
  (Folder_moves.remove_gate :=
     fun path ->
       if Filename.check_suffix path ".replaced" then Some (path ^ ": in use")
       else Folder_moves.remove_folder path);
  let leftover =
    Point_install.install_paper ~root ~stage:paper.stage ~replace:true
      (paper_sources ~listing:second_listing paper)
      paper.point
  in
  Folder_moves.remove_gate := Folder_moves.remove_folder;
  let old_point = Filename.dirname paper.point // ".PaperPoint.replaced" in
  expect "a leftover: exit 3, installed" (leftover.code = 3 && status leftover = "INSTALLED_WITH_LEFTOVER");
  expect_lines "a leftover: what remains"
    ~want:[ old_stage ^ ": in use"; old_point ^ ": in use" ]
    (list_of (printed leftover) "leftover");
  expect_text "a leftover is announced"
    ~want:
      (Printf.sprintf
         "INSTALLED, WITH LEFTOVER: the new folders are in place; remove by hand or run `recover`: %s\n"
         (Point_text.quoted_list [ old_stage ^ ": in use"; old_point ^ ": in use" ]))
    leftover.err;
  expect_lines "a leftover: the marker stays with the replaced folders" ~want:all_dots (home_dots ());
  expect "a leftover: the new point is installed and passes"
    (Artifact_io.read_file paper.stage = second_listing
    && (Point_command.verify ~root ~paper:true paper.point).code = 0);
  expect "a leftover: `recover` finishes the tidying"
    ((Point_install.recover ~root ~stage:paper.stage paper.point).code = 0 && home_dots () = []);
  (* an interrupted install of a sensitivity point: its staging folder was never installed *)
  let staging = paper.sensitivity // ".Q32.installing" in
  copy point staging;
  expect_text "a staging folder of a sensitivity point is removed"
    ~want:
      "{\n\
      \  \"status\": \"RECOVERED\",\n\
      \  \"actions\": [\n\
      \    \"removed .Q32.installing (an interrupted install; nothing had been installed)\"\n\
      \  ]\n\
       }\n"
    (Point_install.recover ~root (paper.sensitivity // "Q32")).out;
  copy point staging;
  let after =
    Point_install.install ~root ~point:"T" (point_sources ~qubits:"32" paper) (paper.sensitivity // "Q32")
  in
  expect "the next install of the point recovers first"
    (after.code = 0
    && list_of (printed after) "recovered_first"
       = [ "removed .Q32.installing (an interrupted install; nothing had been installed)" ]
    && dot_entries paper.sensitivity = [])

let () = test_main install_tests
