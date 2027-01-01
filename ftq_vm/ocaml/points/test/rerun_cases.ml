(* Level 3: the VM run again, a program that replays a stored verdict, a stored verdict that the VM does not print. *)

open Verdict_json
open Install_steps
open Point_fixtures

let rerun_tests () =
  let w = world Sensitivity in
  let again = Point_command.verify ~root ~vm_exe:vm w.folder in
  let said = printed again in
  expect "the VM run again prints the stored verdict" (again.code = 0 && text_of said "status" = "PASS");
  expect_text "level 3 is named" ~want:"the VM was run again and printed the stored verdict (level 3)"
    (text_of said "evidence");
  expect_text "the binary that ran" ~want:(Point_names.sha1 (read vm)) (text_of said "vm_binary_sha1");
  expect_lines "what the VM was given"
    ~want:
      [ "T.sysprog"; "--json"; "--require-specs"; "--machine"; "T.machine"; "--inputs"; "execution.inputs" ]
    (list_of said "vm_arguments");
  expect "the VM's exit status" (Point_json.get said "vm_exit" = Some (Num "0"));
  expect "a paper point run again" ((Point_command.verify ~root ~paper:true ~vm_exe:vm w.paper.point).code = 0);
  (* a stored verdict the VM does not print: levels 1 and 2 cannot see it *)
  edit_json w.verdict (set "runtime_upper_bound_ns" (Num "99"));
  expect "a changed figure passes levels 1 and 2" ((Point_command.verify ~root w.folder).code = 0);
  let changed = Point_command.verify ~root ~vm_exe:vm w.folder in
  expect_lines "a changed figure fails level 3"
    ~want:
      [
        "vm.json is not what the VM prints now (1 fields differ: runtime_upper_bound_ns: stored 99, fresh \
         100)";
      ]
    (list_of (printed changed) "errors");
  expect_text "a failed level 3 is named" ~want:"the VM run did NOT reproduce the stored verdict"
    (text_of (printed changed) "evidence");
  expect "a failed level 3: exit 1" (changed.code = 1);
  edit_json w.verdict (set "runtime_upper_bound_ns" (Num "100"));
  let option = Point_command.verify ~root ~vm_exe:vm ~vm_args:[ "--exact-footprints" ] w.folder in
  expect "an option of the VM is passed on, and its verdict is another"
    (option.code = 1
    && List.mem "--exact-footprints" (list_of (printed option) "vm_arguments")
    && contains (String.concat "" (list_of (printed option) "errors")) "provenance: stored");
  (* a program that replays the stored verdict *)
  let log = root // "scratch" // "replay.log" in
  Unix.putenv "POINT_TEST_REPLAY" w.verdict;
  Unix.putenv "POINT_TEST_LOG" log;
  Unix.putenv "FORMALRV_POINT_TEST" "1";
  Unix.putenv "V44_POINT_TEST" "1";
  Unix.putenv "formalrv_point_test_lower" "1";
  Unix.putenv "POINT_TEST_KEPT" "1";
  let errors, info = Vm_rerun.rerun ~root w.folder replaying in
  let stored = inside "provenance" (fields w.verdict) in
  expect "a replayed verdict fails the fresh listing"
    (match errors with
    | [ listing; machine ] ->
        String.starts_with
          ~prefix:
            ("answer of the executable to a fresh listing: provenance.listing_md5 is "
           ^ text_of stored "listing_md5" ^ "; computed from the folder: ")
          listing
        && String.starts_with
             ~prefix:
               ("answer of the executable to a fresh listing: provenance.machine_md5 is "
              ^ text_of stored "machine_md5" ^ "; computed from the folder: ")
             machine
    | _ -> false);
  expect "the folder is not run on after a failed answer"
    (Point_json.get info "vm_exit" = None
    && Point_json.get info "vm_binary_sha1" = Some (Str (Point_names.sha1 (read replaying))));
  let logged = String.split_on_char '\n' (read log) in
  let variables =
    List.filter_map
      (fun line ->
        if String.starts_with ~prefix:"env " line then Some (String.uppercase_ascii line) else None)
      logged
  in
  expect "the VM's own variables are taken out of its environment"
    (List.exists (fun v -> String.starts_with ~prefix:"ENV POINT_TEST_KEPT=" v) variables
    && not
         (List.exists
            (fun v -> String.starts_with ~prefix:"ENV FORMALRV_" v || String.starts_with ~prefix:"ENV V44_" v)
            variables));
  expect "what the fresh listing is run with"
    (match
       List.filter_map
         (fun line ->
           if String.starts_with ~prefix:"arg " line then Some (String.sub line 4 (String.length line - 4))
           else None)
         logged
     with
    | [ _; "c.sysprog"; "--json"; "--require-specs"; "--machine"; machine; "--inputs"; inputs ] ->
        Filename.basename machine = "c.machine"
        && Filename.basename inputs = "c.inputs"
        && not (Filename.is_relative machine)
    | _ -> false);
  Unix.putenv "POINT_TEST_REPLAY" "";
  Unix.putenv "POINT_TEST_LOG" "";
  expect_lines "a program that prints nothing"
    ~want:[ "the executable printed no JSON object for a fresh listing (exit 0): not the VM" ]
    (fst (Vm_rerun.rerun ~root w.folder replaying));
  (* what is not run *)
  expect_lines "no such executable"
    ~want:[ (root // "scratch" // "no_vm.exe") ^ ": no such VM executable" ]
    (fst (Vm_rerun.rerun ~root w.folder (root // "scratch" // "no_vm.exe")));
  put (root // "scratch" // "vm.PY") "print('{}')\n";
  expect_lines "a script"
    ~want:
      [
        (root // "scratch" // "vm.PY")
        ^ ": a script is not the VM; give the binary built from ftq_vm/ocaml/resource_vm.ml";
      ]
    (fst (Vm_rerun.rerun ~root w.folder (root // "scratch" // "vm.PY")));
  put (root // "scratch" // "no_program.bin") "not a program\n";
  put (root // "scratch" // "vm.exe") "@echo off\r\necho {}\r\n";
  expect_lines "a script under the name of a program"
    ~want:
      [
        (root // "scratch" // "vm.exe")
        ^ ": a script is not the VM; give the binary built from ftq_vm/ocaml/resource_vm.ml";
      ]
    (fst (Vm_rerun.rerun ~root w.folder (root // "scratch" // "vm.exe")));
  (* a field the VM does not print, null in the stored verdict: no field differs by name, and the verdict is not the VM's *)
  edit w.verdict (fun text ->
      replace ~old:"{" ~by:"{\"reviewed_by\": null, " (String.sub text 0 1)
      ^ String.sub text 1 (String.length text - 1));
  expect "a null field more passes levels 1 and 2" ((Point_command.verify ~root w.folder).code = 0);
  expect_lines "a null field more fails level 3"
    ~want:[ "vm.json is not what the VM prints now (0 fields differ: )" ]
    (fst (Vm_rerun.rerun ~root w.folder vm));
  edit w.verdict (replace ~old:"\"reviewed_by\": null, " ~by:"");
  expect "the verdict without it passes level 3 again" (fst (Vm_rerun.rerun ~root w.folder vm) = []);
  (* the variables a stored verdict records: given to the run, and compared *)
  let as_made = read w.verdict in
  let record others =
    edit_json w.verdict
      (set_in "provenance" "environment" (Obj [ ("memory", Arr []); ("other", Point_json.strings others) ]))
  in
  record [ "FORMALRV_VM_STRUCTURE_LIMIT=4000000000" ];
  expect "a recorded variable passes levels 1 and 2" ((Point_command.verify ~root w.folder).code = 0);
  let errors, info = Vm_rerun.rerun ~root w.folder vm in
  expect "a verdict that records a variable of the VM is run again with it"
    (errors = []
    && Point_json.get info "vm_variables"
       = Some (Point_json.strings [ "FORMALRV_VM_STRUCTURE_LIMIT=4000000000" ])
    && Point_json.get info "vm_variables_not_given" = Some (Point_json.strings [])
    && Point_json.get info "vm_exit" = Some (Num "0"));
  let said = printed (Point_command.verify ~root ~vm_exe:vm w.folder) in
  expect_lines "the variables the run was given are printed"
    ~want:[ "FORMALRV_VM_STRUCTURE_LIMIT=4000000000" ]
    (list_of said "vm_variables");
  record [];
  expect "a verdict that records none is run with none"
    (let errors, info = Vm_rerun.rerun ~root w.folder vm in
     errors = [] && Point_json.get info "vm_variables" = Some (Point_json.strings []));
  record [ "FORMALRV_VM_NOT_READ_BY_THE_VM=1" ];
  expect "a recorded variable the VM does not read fails level 3: the VM does not record it"
    (match Vm_rerun.rerun ~root w.folder vm with
    | [ error ], info ->
        contains error "vm.json is not what the VM prints now (1 fields differ: provenance: stored"
        && Point_json.get info "vm_exit" = Some (Num "0")
    | _ -> false);
  record [ "FORMALRV_VM_MEASURE=set" ];
  expect "a variable recorded as a path is not given, and the verdict is compared without it"
    (let errors, info = Vm_rerun.rerun ~root w.folder vm in
     errors = []
     && Point_json.get info "vm_variables" = Some (Point_json.strings [])
     && Point_json.get info "vm_variables_not_given" = Some (Point_json.strings [ "FORMALRV_VM_MEASURE" ]));
  List.iter
    (fun (label, others, want) ->
      record others;
      let errors, info = Vm_rerun.rerun ~root w.folder vm in
      expect_lines label ~want:[ want ] errors;
      expect (label ^ ": nothing is run") (Point_json.get info "vm_exit" = None))
    [
      ( "a recorded name that is no variable of the VM",
        [ "LD_PRELOAD=x" ],
        "vm.json records the variable LD_PRELOAD, which is not a variable of the VM: nothing is run" );
      ( "a recorded name in small letters",
        [ "FORMALRV_VM_diag=1" ],
        "vm.json records the variable FORMALRV_VM_diag, which is not a variable of the VM: nothing is run" );
      ( "a test hook of the VM",
        [ "FORMALRV_VM_TEST_CHILD_FAIL=io" ],
        "vm.json was made under the test hook FORMALRV_VM_TEST_CHILD_FAIL: nothing is run" );
      ( "a value that is not a plain word",
        [ "FORMALRV_VM_DIAG=a b" ],
        "vm.json records FORMALRV_VM_DIAG with a value that is not a plain word: nothing is run" );
      ( "a variable without a value",
        [ "FORMALRV_VM_DIAG" ],
        "vm.json records FORMALRV_VM_DIAG with a value that is not a plain word: nothing is run" );
      ( "a variable recorded twice",
        [ "FORMALRV_VM_SUM_TERMS=5"; "FORMALRV_VM_SUM_TERMS=6" ],
        "vm.json records the variable FORMALRV_VM_SUM_TERMS twice: nothing is run" );
    ];
  put w.verdict as_made;
  expect "the verdict as the VM made it passes level 3" (fst (Vm_rerun.rerun ~root w.folder vm) = []);
  expect "path strings are left out of the comparison, a gadget named path is not"
    (Verdict_facts.comparable
       [
         ("cpu_seconds", Num "1");
         ("source", Str "s");
         ("machine_input", Obj [ ("path", Str "x"); ("md5", Str "m") ]);
         ("contracts", Obj [ ("path", Obj [ ("instances", Num "1") ]) ]);
         ("path", Num "5");
       ]
    = [
        ("machine_input", Obj [ ("md5", Str "m") ]);
        ("contracts", Obj [ ("path", Obj [ ("instances", Num "1") ]) ]);
        ("path", Num "5");
      ]);
  let refused = world Refused in
  expect_lines "a refused compile has nothing to run"
    ~want:[ "nothing to run: the point has no listing" ]
    (fst (Vm_rerun.rerun ~root refused.folder vm));
  let failing = Point_command.verify ~root ~vm_exe:vm ~recorded:"ERROR CAPACITY" w.folder in
  expect "a point that fails levels 1 and 2 is not run"
    (failing.code = 1
    && Point_json.get (printed failing) "vm_binary_sha1" = None
    && contains (text_of (printed failing) "evidence") "levels 1 and 2")

let () = test_main rerun_tests
