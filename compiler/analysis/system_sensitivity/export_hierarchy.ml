open Formalrv_compile
open Walk_costs
open Hierarchy_inputs
open Runtime_certificates
open Attempt_budgets

let () =
  (* SYSC_MEMPROF=FILE[:RATE]: what holds the memory (diagnostics only; Compile_profile.memprof_live) *)
  Compile_profile.memprof_live ();
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--hrs" && Sys.argv.(2) = "busy" then begin
    (* Each program wire's busy time in a cached plan: the durations of the
       events on it, through every loop and call, in ticks. A wire's events run
       one after another, so the busiest wire bounds the longest path from
       below; when the two are close, that wire is what the stage waits for. *)
    let ch = open_in_bin Sys.argv.(3) in
    let (_ : string) = Marshal.from_channel ch in
    let (s : Longest_path.snapshot) = Marshal.from_channel ch in
    let (p : Layer_runtime.planned) = Marshal.from_channel ch in
    close_in ch;
    (* per form: busy ticks of each of its globals *)
    let form_busy = Hashtbl.create 64 in
    let busy_of id =
      match Hashtbl.find_opt form_busy id with
      | Some b -> b
      | None ->
          let f = Hashtbl.find s.s_forms id in
          let index = Hashtbl.create 64 in
          Array.iteri (fun k c -> Hashtbl.replace index c k) f.globals;
          let b = Array.make (Array.length f.globals) 0 in
          Array.iteri
            (fun i (e : Prog_events.event) ->
              Array.iter
                (fun q ->
                  match Hashtbl.find_opt index q with Some k -> b.(k) <- b.(k) + f.dur.(i) | None -> ())
                e.quantum)
            f.events;
          Hashtbl.add form_busy id b;
          b
    in
    let add acc k v =
      Hashtbl.replace acc k (Z.add v (Option.value ~default:Z.zero (Hashtbl.find_opt acc k)))
    in
    (* How many times each unit and each shared call runs: from the root, then
       through the shared calls with every caller before its callees. *)
    let runs = Hashtbl.create 4096 and calls = Hashtbl.create 1024 and bodies = Hashtbl.create 1024 in
    let rec visit times (n : Walk_costs.execution_plan) =
      match n with
      | Plan_empty -> ()
      | Plan_charges cs ->
          List.iter (fun (tag, v) -> if tag = Unit_keys.id_tag then add runs (Z.to_int v) times) cs
      | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) ->
          visit times a;
          visit times b
      | Plan_repeat (k, b) | Plan_parallel_repeat (k, b) -> visit (Z.mul times k) b
      | Plan_shared (id, b) ->
          add calls id times;
          if not (Hashtbl.mem bodies id) then Hashtbl.add bodies id b
    in
    visit Z.one p.p_plan;
    (* callers before callees: reverse post-order of the call graph *)
    let order = ref [] and seen = Hashtbl.create 1024 in
    let rec callees acc (n : Walk_costs.execution_plan) =
      match n with
      | Plan_empty | Plan_charges _ -> acc
      | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> callees (callees acc a) b
      | Plan_repeat (_, b) | Plan_parallel_repeat (_, b) -> callees acc b
      | Plan_shared (id, b) ->
          if not (Hashtbl.mem bodies id) then Hashtbl.add bodies id b;
          id :: acc
    in
    let rec dfs id =
      if not (Hashtbl.mem seen id) then begin
        Hashtbl.add seen id ();
        List.iter dfs (callees [] (Hashtbl.find bodies id));
        order := id :: !order
      end
    in
    List.iter dfs (Hashtbl.fold (fun id _ l -> id :: l) calls []);
    List.iter
      (fun id ->
        match Hashtbl.find_opt calls id with Some times -> visit times (Hashtbl.find bodies id) | None -> ())
      !order;
    (* the unit forms the walk applies most: an application is one unit the walk computes or memoizes *)
    let by_form = Hashtbl.create 64 in
    Hashtbl.iter
      (fun iid times ->
        add by_form (Hashtbl.find s.s_forms (Hashtbl.find s.s_instances iid).form).label times)
      runs;
    let forms =
      List.sort (fun (_, a) (_, b) -> Z.compare b a) (Hashtbl.fold (fun l v acc -> (l, v) :: acc) by_form [])
    in
    Printf.printf "%d unit forms, %s applications; the most applied:\n" (List.length forms)
      (Z.to_string (List.fold_left (fun a (_, v) -> Z.add a v) Z.zero forms));
    List.iteri (fun i (l, v) -> if i < 12 then Printf.printf "  %s: %s\n" l (Z.to_string v)) forms;
    (* D_max, the longest any form takes alone: shared calls and loop bodies
       are memoized only once their wires are past it *)
    let alone =
      Hashtbl.fold
        (fun _ (f : Unit_forms.form) acc ->
          let z = Array.make f.nrecords 0 in
          let _, _, _, _, latest, _ =
            Unit_schedule.schedule f
              ~entry:(Array.make (Array.length f.globals) 0)
              ~seed_w:z ~seed_a:z ~given:None
          in
          (f.label, latest, Array.length f.events) :: acc)
        s.s_forms []
      |> List.sort (fun (_, a, _) (_, b, _) -> compare b a)
    in
    Printf.printf "the longest forms alone (ticks, events):\n";
    List.iteri (fun i (l, t, n) -> if i < 6 then Printf.printf "  %s: %d, %d\n" l t n) alone;
    let total = Hashtbl.create 1024 in
    Hashtbl.iter
      (fun iid times ->
        let i = Hashtbl.find s.s_instances iid in
        let b = busy_of i.form in
        Array.iteri (fun k w -> if b.(k) > 0 then add total w (Z.mul times (Z.of_int b.(k)))) i.wires)
      runs;
    let top =
      List.sort (fun (_, a) (_, b) -> Z.compare b a) (Hashtbl.fold (fun w v l -> (w, v) :: l) total [])
    in
    Printf.printf "%d program wires, %s busy ticks in all; the busiest (ticks):\n" (List.length top)
      (Z.to_string (List.fold_left (fun a (_, v) -> Z.add a v) Z.zero top));
    List.iteri (fun i (w, v) -> if i < 12 then Printf.printf "  wire %d: %s\n" w (Z.to_string v)) top;
    exit 0
  end;
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--hrs" && Sys.argv.(2) = "count" then begin
    (* Unit applications a cached plan will walk (loops multiplied out). *)
    let ch = open_in_bin Sys.argv.(3) in
    let (_ : string) = Marshal.from_channel ch in
    let (s : Longest_path.snapshot) = Marshal.from_channel ch in
    let (p : Layer_runtime.planned) = Marshal.from_channel ch in
    close_in ch;
    let label iid =
      match Hashtbl.find_opt s.s_instances iid with
      | Some (i : Unit_forms.instance) ->
          let f = Hashtbl.find s.s_forms i.form in
          Printf.sprintf "%s (%d program wires)" f.label (Array.length i.wires)
      | None -> "unknown instance"
    in
    let rec first (n : Walk_costs.execution_plan) =
      match n with
      | Plan_charges ((_, v) :: _) -> Some (label (Z.to_int v))
      | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> (
          match first a with None -> first b | x -> x)
      | Plan_repeat (_, b) | Plan_parallel_repeat (_, b) | Plan_shared (_, b) -> first b
      | _ -> None
    in
    let seen = Hashtbl.create 1024 and loops = ref [] in
    let rec count (n : Walk_costs.execution_plan) : Z.t =
      match n with
      | Plan_empty -> Z.zero
      | Plan_charges cs -> Z.of_int (List.length (List.filter (fun (t, _) -> t = Unit_keys.id_tag) cs))
      | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> Z.add (count a) (count b)
      | Plan_repeat (k, b) | Plan_parallel_repeat (k, b) ->
          let c = count b in
          loops := (Z.mul k c, k, first b) :: !loops;
          if List.length !loops > 4096 then
            loops :=
              List.filteri (fun i _ -> i < 64) (List.sort (fun (a, _, _) (b, _, _) -> Z.compare b a) !loops);
          Z.mul k c
      | Plan_shared (id, b) -> (
          match Hashtbl.find_opt seen id with
          | Some c -> c
          | None ->
              let c = count b in
              Hashtbl.add seen id c;
              c)
    in
    Printf.printf "unit applications: %s\n" (Z.to_string (count p.p_plan));
    (* the repeated bodies with the most applications (once per plan node; a node inside a
       shared call is counted for one visit) *)
    List.sort (fun (a, _, _) (b, _, _) -> Z.compare b a) !loops
    |> List.iteri (fun i (v, k, l) ->
           if i < 20 then
             Printf.printf "  repeat %s x body = %s, first unit %s\n" (Z.to_string k) (Z.to_string v)
               (Option.value ~default:"none" l));
    exit 0
  end;
  if Array.length Sys.argv = 7 && Sys.argv.(1) = "--hrs" then begin
    if Sys.argv.(2) = "settle" then hrs_settle Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6)
    else if Sys.argv.(2) = "pin" then hrs_pin Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6)
    else hrs Sys.argv.(2) Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6);
    exit 0
  end;
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--state-counts" then begin
    (* The states one artifact asks for at a point: a .qppm's printed counts
       N_L/N_T (and their CCZ-type part), or the states a .qec requests and
       the |T> states a listing compiled from it walks. *)
    let path = Sys.argv.(2) in
    let point, arrays, unknown_tables = inputs Sys.argv.(3) in
    let body = Artifact_io.read_file path in
    let counts =
      if Filename.check_suffix path ".qppm" then
        fst (Shot_count.printed_counts ~point ~arrays ~unknown_tables (Qppm_parse.parse_file body))
      else if Filename.check_suffix path ".qec" then
        let file = Qec_text_input.parse body in
        match fst (Shot_count.qec_counts ~point ~arrays ~unknown_tables file) with
        | `Assoc xs ->
            `Assoc
              (xs
              @ [
                  ( "T_listing",
                    `String (Z.to_string (Shot_count.listing_t_states ~point ~arrays ~unknown_tables file)) );
                  ("declared_tsynth_is_words", `Bool (Shot_count.tsynth_is_words ~arrays));
                ])
        | j -> j
      else refuse "state counts read a .qppm or a .qec"
    in
    print_endline
      (Yojson.Safe.to_string
         (`Assoc
            [
              ("artifact", text path); ("md5", text (Digest.to_hex (Digest.string body))); ("counts", counts);
            ]));
    exit 0
  end;
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--context-counts" then begin
    (* The volumes of a .qec's noise contexts at a point: merges, merged and gadget block-rounds,
       logical measurements, magic states (Shot_count.qec_context_counts), for `sys_stim fit --term`. *)
    let path = Sys.argv.(2) in
    let point, arrays, unknown_tables = inputs Sys.argv.(3) in
    let body = Artifact_io.read_file path in
    if not (Filename.check_suffix path ".qec") then refuse "context counts read a .qec";
    let counts = Shot_count.qec_context_counts ~point ~arrays ~unknown_tables (Qec_text_input.parse body) in
    print_endline
      (Yojson.Safe.to_string
         (`Assoc
            [
              ("artifact", text path);
              ("md5", text (Digest.to_hex (Digest.string body)));
              ("counts", `Assoc (List.map (fun (k, v) -> (k, `String (Z.to_string v))) counts));
            ]));
    exit 0
  end;
  if Array.length Sys.argv >= 4 && Sys.argv.(1) = "--expected-attempts" then begin
    let root = Sys.argv.(2) and output = Sys.argv.(3) in
    (* `--system-runtime STEM NS SOURCE` gives STEM's System row a runtime and its source. *)
    let rec parse stems given = function
      | "--system-runtime" :: stem :: ns :: source :: rest ->
          parse stems ((stem, (Q.of_string ns, source)) :: given) rest
      | stem :: rest -> parse (stem :: stems) given rest
      | [] -> (List.rev stems, given)
    in
    let stems, given = parse [] [] (Array.to_list (Array.sub Sys.argv 4 (Array.length Sys.argv - 4))) in
    save output
      (`Assoc
         [
           ("schema", text "expected-attempts-v2");
           ("producing_executable_md5", text (producing_executable_md5 ()));
           ("source_revision", text (git_head root));
           ( "scope",
             text
               "The shot count is proved at the .qppm layer: its printed shots line E[N] <= 1/(exp(-Λ)·b), \
                with Λ over its own locations at the paper's published rates (its printed counts N_L and \
                N_T, and its idle locations N_I = V, one logical carrier for one round). The layers below \
                are assumed to realise these rates and supply only time: each row's V is every logical qubit \
                of the program for the row's runtime, in rounds of the paper's code cycle, and on the PPM \
                row also every fresh PPM qubit for its lifetime in the row's certificate. A row's expected \
                time is its attempts times its runtime. Conditional on the rates." );
           ( "papers",
             `Assoc
               (List.map
                  (fun stem -> expected_attempts ?system_runtime:(List.assoc_opt stem given) root stem)
                  stems) );
         ]);
    Printf.eprintf "Expected attempts saved to %s\n%!" output;
    exit 0
  end;
  prerr_endline
    "usage: export_hierarchy --hrs (generate|check|both|settle|pin) STAGE.runtime ROOT REPORT.json CERT\n\
    \       export_hierarchy --hrs (busy|count) CERT.plan\n\
    \       export_hierarchy --expected-attempts ROOT OUTPUT.json [--system-runtime STEM NS SOURCE] \
     RUNTIME_STEM...\n\
    \       export_hierarchy --state-counts ARTIFACT INPUTS\n\
    \       export_hierarchy --context-counts ARTIFACT.qec INPUTS";
  exit 2
