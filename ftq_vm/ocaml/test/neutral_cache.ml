(* neutral_cache VM DIR: the summary caches never change what the VM reports (docs/design/VM_NEUTRAL_CACHE.md).

   Each case runs the listing DIR/NAME.sysprog with `--json --validate-resources --report-contracts`
   under every memory bound: the unbounded memo (FORMALRV_VM_CACHE_LIMIT=1000000000), the default
   tables, cache limits 1 and 2, the size bound at one word (FORMALRV_VM_CACHE_WORDS=1), the region
   scope at levels 1 and 2 (FORMALRV_VM_CACHE_SCOPE), and cache limit 1 with the spill check
   (FORMALRV_VM_SPILL_CHECK=1, exit 87 on a difference).  No memo entry is walked again, so the runs
   must be one execution: their whole verdicts are compared, the work counters included, only
   `cpu_seconds` and `source` left out, and the exit codes too (2 ERROR, 3 INCONCLUSIVE, 4
   VM_FAILURE, otherwise 0).  A case can also name fields of the unbounded run's verdict.  A run given
   a work limit (FORMALRV_VM_STRUCTURE_LIMIT, FORMALRV_VM_SUM_TERMS) that validates gives the
   verdict of the run without the limit, apart from `work_limits_recovered`.  Every run is given
   FORMALRV_VM_CACHE_STATS=1, and a case names the settings in which some process of the run (the
   main pass or the reactive second pass) must read entries back from the spill file: the test fails
   when the spill stops being exercised.  The listings cover:
   memo entries evicted and walked again, speculative and
   exact walks of one key, the sum term budget, the structure limit, the reactive second pass, the
   round body's walk, local work limits that the caller recovers from or that end the run.

   The failure runs must end in a VM failure or a failed spill check, never in a verdict: a damaged
   spill file (FORMALRV_VM_TEST_SPILL_CORRUPT), an unusable temporary or diagnostic directory, a
   reactive second pass that cannot read its input (FORMALRV_VM_TEST_CHILD_FAIL).  In an
   environment, %SPILL% is a directory that does not exist and %DIR% the listings' folder. *)
open Verdict_json

let settings =
  [
    ("unbounded", [ "FORMALRV_VM_CACHE_LIMIT=1000000000" ]);
    ("default", []);
    ("cache_limit_1", [ "FORMALRV_VM_CACHE_LIMIT=1" ]);
    ("cache_limit_2", [ "FORMALRV_VM_CACHE_LIMIT=2" ]);
    ("size_bound_1_word", [ "FORMALRV_VM_CACHE_WORDS=1" ]);
    ("region_scope_1", [ "FORMALRV_VM_CACHE_SCOPE=1" ]);
    ("region_scope_2", [ "FORMALRV_VM_CACHE_SCOPE=2" ]);
    ("spill_check_cache_limit_1", [ "FORMALRV_VM_CACHE_LIMIT=1"; "FORMALRV_VM_SPILL_CHECK=1" ]);
  ]

(* listing, options (%DIR% is the listings' folder), environment, whether a work limit is set,
   fields of the unbounded run's verdict (a value "*" asks only that the field is there), and the
   settings in which entries must be read back from the spill file *)
let cases =
  [
    ( "a1_footprint",
      [ "--no-record-order"; "--exact-footprints" ],
      [],
      false,
      [ ("code", "RECORD_NOT_READY") ],
      [] );
    ( "a2_footprint",
      [ "--no-record-order"; "--exact-footprints" ],
      [],
      false,
      [ ("code", "RECORD_NOT_READY") ],
      [ "region_scope_2" ] );
    ( "b2_footprint",
      [ "--no-record-order"; "--exact-footprints" ],
      [],
      false,
      [ ("code", "RECORD_NOT_READY") ],
      [] );
    ("b2_status", [ "--no-record-order"; "--collect-contract-violations" ], [], false, [], []);
    ("b2_retry", [ "--collect-contract-violations" ], [], false, [], []);
    ("b1_root", [ "--no-record-order" ], [], false, [ ("status", "RESOURCE_VALIDATED") ], []);
    ("a1_evict", [], [], false, [ ("contracts.g.instances", "2") ], []);
    ("a2_scope", [], [], false, [ ("status", "RESOURCE_VALIDATED") ], []);
    ( "a1_evict",
      [],
      [ "FORMALRV_VM_STRUCTURE_LIMIT=9" ],
      true,
      [ ("status", "INCONCLUSIVE"); ("code", "STRUCTURE_LIMIT") ],
      [] );
    ("a2_scope", [], [ "FORMALRV_VM_STRUCTURE_LIMIT=7" ], true, [ ("status", "INCONCLUSIVE") ], []);
    ( "r1_gate_regress",
      [],
      [],
      false,
      [ ("contracts.h0.instances", "8"); ("contracts.h0.symbolic_instances", "3") ],
      [ "cache_limit_1"; "cache_limit_2" ] );
    ( "r2_fresh_step_symbol",
      [ "--inputs"; "%DIR%/r2_fresh_step_symbol.inputs" ],
      [],
      false,
      [ ("contracts.g.instances", "2") ],
      [] );
    ( "r1_gate_regress",
      [],
      [ "FORMALRV_VM_STRUCTURE_LIMIT=30" ],
      true,
      [ ("status", "RESOURCE_VALIDATED") ],
      [] );
    ("r1_gate_regress", [], [ "FORMALRV_VM_STRUCTURE_LIMIT=20" ], true, [ ("status", "INCONCLUSIVE") ], []);
    ( "r4_round_body_events",
      [ "--classical-memory" ],
      [],
      false,
      [ ("classical_memory_breakdown.parity_families_outside_reads", "1"); ("contracts.rb.instances", "2") ],
      [] );
    ( "s1_sum_budget",
      [ "--inputs"; "%DIR%/s1_sum_budget.inputs" ],
      [ "FORMALRV_VM_SUM_TERMS=3" ],
      false,
      [ ("status", "RESOURCE_VALIDATED") ],
      [] );
    ( "s2_structure_work",
      [],
      [ "FORMALRV_VM_NO_PARAM=1"; "FORMALRV_VM_STRUCTURE_LIMIT=200" ],
      true,
      [ ("summary_nodes_visited", "52") ],
      [] );
    ("s3_no_residue", [ "--exact-footprints" ], [ "FORMALRV_VM_NO_PARAM=1" ], false, [], []);
    ( "s4_check_perturbs",
      [ "--inputs"; "%DIR%/s4_check_perturbs.inputs" ],
      [ "FORMALRV_VM_SUM_TERMS=7" ],
      false,
      [ ("status", "RESOURCE_VALIDATED") ],
      [] );
    (* the summaries, parametric and arm memos: at cache limit 1 nearly every entry is spilled and every
     later hit is read back *)
    ( "spill_all",
      [],
      [],
      false,
      [ ("status", "RESOURCE_VALIDATED") ],
      [ "cache_limit_1"; "cache_limit_2"; "size_bound_1_word"; "spill_check_cache_limit_1" ] );
    ( "c1_reactive_child",
      [ "--reactive-uniform"; "c[0:32]" ],
      [],
      false,
      [ ("reactive_expected_runtime.status", "COMPUTED") ],
      [] );
    ( "c1_reactive_child",
      [ "--reactive-uniform"; "c[0:32]" ],
      [ "FORMALRV_VM_STRUCTURE_LIMIT=20" ],
      false,
      [ ("reactive_expected_runtime.status", "INCONCLUSIVE") ],
      [] );
    ( "c1_reactive_child",
      [ "--reactive-uniform"; "c[0:32]" ],
      [ "FORMALRV_VM_SPILL_DIR=%SPILL%" ],
      false,
      [ ("status", "VM_FAILURE"); ("code", "SPILL_IO") ],
      [] );
    ( "c2_reactive_slow",
      [ "--reactive-uniform"; "c[0:4064]" ],
      [],
      false,
      [ ("reactive_expected_runtime.status", "COMPUTED") ],
      [] );
    ( "spill_all",
      [],
      [ "FORMALRV_VM_SPILL_DIR=%SPILL%" ],
      false,
      [ ("status", "VM_FAILURE"); ("code", "SPILL_IO") ],
      [] );
    (* local work limits: a limit's own refusal ends the run INCONCLUSIVE; one a fallback recovers
     from is listed; a refusal that a caller makes of it, or that follows it, stays the refusal *)
    ("l1_sum_budget_refuses", [], [], false, [ ("status", "RESOURCE_VALIDATED") ], []);
    ( "l1_sum_budget_refuses",
      [],
      [ "FORMALRV_VM_SUM_TERMS=3" ],
      true,
      [ ("status", "INCONCLUSIVE"); ("code", "SUM_TERMS_LIMIT"); ("refusal_code", "NONUNIFORM_LOOP") ],
      [] );
    ( "l2_sum_budget_recovered",
      [],
      [ "FORMALRV_VM_SUM_TERMS=11" ],
      true,
      [ ("status", "RESOURCE_VALIDATED"); ("work_limits_recovered", "*") ],
      [] );
    ( "l2_sum_budget_recovered",
      [],
      [ "FORMALRV_VM_SUM_TERMS=3" ],
      true,
      [ ("status", "RESOURCE_VALIDATED"); ("work_limits_recovered", "*") ],
      [] );
    ("l3_recursion_limit", [], [], false, [ ("status", "INCONCLUSIVE"); ("code", "RECURSION_LIMIT") ], []);
    ( "l4_recovered_then_refuses",
      [],
      [ "FORMALRV_VM_SUM_TERMS=11" ],
      true,
      [ ("status", "ERROR"); ("code", "REGISTER_BOUNDS"); ("work_limits_raised", "*") ],
      [] );
    ("m1_round_header_sum", [], [], false, [ ("status", "RESOURCE_VALIDATED") ], []);
    ( "m1_round_header_sum",
      [],
      [ "FORMALRV_VM_SUM_TERMS=3" ],
      true,
      [ ("code", "MAINTENANCE_ROUND"); ("work_limits_raised", "*") ],
      [] );
    ( "m1_round_header_sum",
      [],
      [ "FORMALRV_VM_SUM_TERMS=11" ],
      true,
      [ ("code", "MAINTENANCE_ROUND"); ("work_limits_raised", "*") ],
      [] );
    ("p1_parity_sum", [ "--classical-memory" ], [], false, [ ("status", "RESOURCE_VALIDATED") ], []);
    ( "p1_parity_sum",
      [ "--classical-memory" ],
      [ "FORMALRV_VM_SUM_TERMS=11" ],
      true,
      [ ("code", "PARITY_FAMILY"); ("work_limits_raised", "*") ],
      [] );
    ("r2_recursion_evict", [], [], false, [ ("status", "RESOURCE_VALIDATED") ], [ "cache_limit_1" ]);
    ("t1_raised_then_refuses", [], [], false, [ ("code", "REGISTER_BOUNDS") ], []);
    ( "t1_raised_then_refuses",
      [],
      [ "FORMALRV_VM_SUM_TERMS=3" ],
      true,
      [ ("code", "REGISTER_BOUNDS"); ("work_limits_raised", "*") ],
      [] );
    (* the case-join memo: its 24 joins at the default setting, and nearly every entry at cache limit
     1, are spilled and read back *)
    ( "cj2_case_join_readback",
      [],
      [ "FORMALRV_VM_NO_PARAM=1" ],
      false,
      [ ("status", "RESOURCE_VALIDATED") ],
      [
        "default";
        "cache_limit_1";
        "cache_limit_2";
        "size_bound_1_word";
        "region_scope_1";
        "region_scope_2";
        "spill_check_cache_limit_1";
      ] );
    (* the reactive second pass reads back what it spilled *)
    ( "c3_reactive_readback",
      [ "--reactive-uniform"; "c[0:32]" ],
      [],
      false,
      [ ("reactive_expected_runtime.status", "COMPUTED") ],
      [ "cache_limit_1"; "cache_limit_2"; "size_bound_1_word"; "spill_check_cache_limit_1" ] );
  ]

(* listing, options, environment, the exit codes allowed, the status printed (None: no object) *)
let failure_runs =
  [
    ( "spill_all",
      [],
      [ "FORMALRV_VM_CACHE_LIMIT=1"; "FORMALRV_VM_TEST_SPILL_CORRUPT=value" ],
      [ 4 ],
      Some "VM_FAILURE" );
    ( "spill_all",
      [],
      [ "FORMALRV_VM_CACHE_LIMIT=1"; "FORMALRV_VM_TEST_SPILL_CORRUPT=key" ],
      [ 4 ],
      Some "VM_FAILURE" );
    ( "spill_all",
      [],
      [ "FORMALRV_VM_CACHE_LIMIT=1"; "FORMALRV_VM_SPILL_CHECK=1"; "FORMALRV_VM_TEST_SPILL_CORRUPT=value" ],
      [ 87 ],
      None );
    ( "spill_all",
      [],
      [ "FORMALRV_VM_CACHE_LIMIT=1"; "FORMALRV_VM_SPILL_CHECK=1"; "FORMALRV_VM_TEST_SPILL_CORRUPT=key" ],
      [ 87 ],
      None );
    ("c1_reactive_child", [ "--reactive-uniform"; "c[0:32]" ], [ "TMPDIR=%SPILL%" ], [ 4 ], Some "VM_FAILURE");
    ( "c1_reactive_child",
      [ "--reactive-uniform"; "c[0:32]" ],
      [ "TMPDIR=%SPILL%"; "FORMALRV_VM_SPILL_DIR=%DIR%" ],
      [ 4 ],
      Some "VM_FAILURE" );
    ( "c1_reactive_child",
      [ "--reactive-uniform"; "c[0:32]" ],
      [ "FORMALRV_VM_TEST_CHILD_FAIL=io" ],
      [ 4 ],
      Some "VM_FAILURE" );
    ("spill_all", [], [ "FORMALRV_VM_DIAG=%SPILL%/diag.txt" ], [ 4 ], Some "VM_FAILURE");
    ("l3_recursion_limit", [], [ "FORMALRV_VM_MEASURE=%SPILL%/m.txt" ], [ 4 ], Some "VM_FAILURE");
    ("spill_all", [], [ "FORMALRV_VM_MEMPROF=%SPILL%/mp.txt:0.001" ], [ 4 ], Some "VM_FAILURE");
  ]

let volatile = [ [ "cpu_seconds" ]; [ "source" ] ]
let work = [ [ "summary_nodes_visited" ]; [ "cached_gadget_instances" ]; [ "summary_cache_hits" ] ]

(* one run of the VM: its exit code, its verdict object if it printed one, and the entries read back
   from the spill file by its processes (FORMALRV_VM_CACHE_STATS lines on stderr) *)
let launch vm listing options env =
  let env = env @ [ "FORMALRV_VM_CACHE_STATS=1" ] in
  let out = Filename.temp_file "neutral_cache_" ".json"
  and err = Filename.temp_file "neutral_cache_" ".err" in
  let fo = Unix.openfile out [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
  let fe = Unix.openfile err [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
  let name v = match String.index_opt v '=' with Some i -> String.sub v 0 i | None -> v in
  let keep v =
    (not (String.length v > 7 && String.sub v 0 7 = "FORMALR")) && not (List.mem (name v) (List.map name env))
  in
  let environment = Array.of_list (List.filter keep (Array.to_list (Unix.environment ())) @ env) in
  let argv =
    Array.of_list ([ vm; listing; "--json"; "--validate-resources"; "--report-contracts" ] @ options)
  in
  let pid = Unix.create_process_env vm argv environment Unix.stdin fo fe in
  Unix.close fo;
  Unix.close fe;
  let code = match snd (Unix.waitpid [] pid) with Unix.WEXITED c -> c | _ -> -1 in
  let text = read out and stats = read err in
  Sys.remove out;
  Sys.remove err;
  let read_back =
    List.fold_left
      (fun n line ->
        try
          Scanf.sscanf line "resource_vm cache: %d entries spilled, %d bytes; %d read back" (fun _ _ r ->
              n + r)
        with _ -> n)
      0 (String.split_on_char '\n' stats)
  in
  (code, (try Some (parse_json (String.trim text)) with _ -> None), read_back)

(* the paths where two verdicts differ; a field of [ignored] may also be absent on one side *)
let rec diff ignored path a b acc =
  if List.mem (List.rev path) ignored then acc
  else
    match (a, b) with
    | Obj fa, Obj fb ->
        let keys = List.sort_uniq compare (List.map fst fa @ List.map fst fb) in
        List.fold_left
          (fun acc k ->
            match (List.assoc_opt k fa, List.assoc_opt k fb) with
            | Some x, Some y -> diff ignored (k :: path) x y acc
            | _ ->
                if List.mem (List.rev (k :: path)) ignored then acc
                else String.concat "." (List.rev (k :: path)) :: acc)
          acc keys
    | x, y -> if x = y then acc else String.concat "." (List.rev path) :: acc

let status j = match field j [ "status" ] with Some (Str s) -> s | _ -> "?"
let exit_of = function "ERROR" -> 2 | "INCONCLUSIVE" -> 3 | "VM_FAILURE" -> 4 | _ -> 0

let shown = function
  | Some (Str s) -> s
  | Some (Num n) -> n
  | Some (Bool b) -> string_of_bool b
  | Some _ -> "*"
  | None -> "(absent)"

let () =
  let vm, dir =
    match Sys.argv with
    | [| _; vm; dir |] -> (vm, dir)
    | _ ->
        prerr_endline "usage: neutral_cache VM DIR";
        exit 2
  in
  let failures = ref 0 and runs = ref 0 in
  let place =
    List.map (fun o ->
        Str.global_replace (Str.regexp_string "%SPILL%")
          (Filename.concat dir "no_such_spill_dir")
          (Str.global_replace (Str.regexp_string "%DIR%") dir o))
  in
  let read_backs = ref 0 in
  List.iter
    (fun (name, options, env, limited, wanted, must_read) ->
      let listing = Filename.concat dir (name ^ ".sysprog") and options = place options and env = place env in
      let shown_case = String.concat " " (List.map Filename.basename options @ env) in
      let bad tag why =
        incr failures;
        Printf.printf "FAIL %s %s [%s]: %s\n" name shown_case tag why
      in
      let results =
        List.map
          (fun (tag, extra) ->
            incr runs;
            (tag, launch vm listing options (env @ extra)))
          settings
      in
      (match List.hd results with
      | _, (c0, Some j0, _) ->
          if c0 <> exit_of (status j0) then
            bad "unbounded" (Printf.sprintf "exit %d with status %s" c0 (status j0));
          List.iter
            (fun (path, value) ->
              let got = field j0 (String.split_on_char '.' path) in
              if (value = "*" && got = None) || (value <> "*" && shown got <> value) then
                bad "unbounded" (Printf.sprintf "%s is %s, not %s" path (shown got) value))
            wanted;
          List.iter
            (fun (tag, (c, j, _)) ->
              match j with
              | None -> bad tag "no verdict object"
              | Some j -> (
                  if c <> c0 then bad tag (Printf.sprintf "exit %d, the unbounded run's %d" c c0)
                  else
                    match diff volatile [] j0 j [] with
                    | [] -> ()
                    | ps -> bad tag ("differs from the unbounded run at " ^ String.concat ", " ps)))
            (List.tl results);
          if limited && (status j0 = "RESOURCE_VALIDATED" || status j0 = "RESOURCE_BOUND") then (
            let is_limit v =
              List.exists
                (fun p -> String.length v > String.length p && String.sub v 0 (String.length p) = p)
                [ "FORMALRV_VM_STRUCTURE_LIMIT="; "FORMALRV_VM_SUM_TERMS=" ]
            in
            incr runs;
            match launch vm listing options (List.filter (fun v -> not (is_limit v)) env) with
            | rc, Some rj, _ -> (
                if rc <> c0 then bad "unlimited" (Printf.sprintf "exit %d, the limited run's %d" rc c0)
                else
                  match diff (volatile @ work @ [ [ "work_limits_recovered" ] ]) [] rj j0 [] with
                  | [] -> ()
                  | ps -> bad "unlimited" ("the run without the limit differs at " ^ String.concat ", " ps))
            | _ -> bad "unlimited" "no verdict object")
      | _, (c0, None, _) -> bad "unbounded" (Printf.sprintf "no verdict object (exit %d)" c0));
      List.iter
        (fun tag ->
          match List.assoc_opt tag results with
          | Some (_, _, r) when r > 0 -> incr read_backs
          | Some _ -> bad tag "nothing was read back from the spill file"
          | None -> bad tag "no such setting")
        must_read;
      Printf.printf "%-24s %-50s %s\n" name shown_case
        (String.concat " "
           (List.map
              (fun (tag, (c, j, r)) ->
                Printf.sprintf "%s=%s%s" tag
                  (match j with Some j -> status j | None -> string_of_int c)
                  (if r > 0 then Printf.sprintf "/read %d" r else ""))
              results)))
    cases;
  List.iter
    (fun (name, options, env, codes, wanted) ->
      let listing = Filename.concat dir (name ^ ".sysprog") and options = place options and env = place env in
      incr runs;
      let c, j, _ = launch vm listing options env in
      let got = Option.map status j in
      if not (List.mem c codes && got = wanted) then (
        incr failures;
        Printf.printf "FAIL %s %s: exit %d, status %s\n" name (String.concat " " env) c
          (Option.value ~default:"(no object)" got));
      Printf.printf "%-24s %-50s exit %d %s\n" name
        (String.concat " " (List.map Filename.basename env))
        c
        (Option.value ~default:"(no object)" got))
    failure_runs;
  Printf.printf
    "neutral cache: %d cases, %d failure runs, %d runs, %d runs that had to read the spill file back and \
     did, %d failures\n"
    (List.length cases) (List.length failure_runs) !runs !read_backs !failures;
  exit (if !failures = 0 then 0 else 1)
