open Formalrv_compile
open Gexpr
open Walk_costs
open Contract_nodes

let require label condition = if not condition then failwith ("logical certificate: " ^ label)

let plan_profile : profile =
  {
    name = "logical-certificate-plan-tests";
    prices = [ ("a", Q.of_int 2); ("b", Q.of_int 5); ("marker", Q.zero) ];
    ppm_leaf = (fun _ -> failwith "manual-node test unexpectedly requested PPM lowering");
    qec_leaf = (fun _ _ _ -> failwith "manual-node test unexpectedly requested QEC lowering");
  }

let charged tag count = Charges [ { tag; count } ]
let leaf tag n = Plan_charges [ (tag, Z.of_int n) ]

let run_plan ?(capture_plan = true) ?(declarations = []) node =
  let decls = Hashtbl.create 8 in
  List.iter
    (fun (name, formals, body) -> Hashtbl.add decls name { formals; body; needed = Names.empty })
    declarations;
  Layer_walk.run ~capture_plan ~unknown_tables:[ "T" ] ~point:[]
    ~arrays:(fun _ _ -> None)
    ~profile:plan_profile decls node

let check_plan_results label expected span work captured plain =
  require (label ^ " exact ordered plan") (captured.plan = Some expected);
  require (label ^ " disabled capture has no plan") (plain.plan = None);
  require (label ^ " capture preserves span") (Q.equal captured.totals.span_ns plain.totals.span_ns);
  require (label ^ " capture preserves work") (captured.totals.work = plain.totals.work);
  require (label ^ " hand-computed span") (Q.equal captured.totals.span_ns (Q.of_string span));
  require (label ^ " hand-computed work")
    (captured.totals.work = List.map (fun (tag, n) -> (tag, Z.of_string n)) work);
  captured

let plan_case ?(declarations = []) label node expected span work =
  let captured = run_plan ~declarations node and plain = run_plan ~capture_plan:false ~declarations node in
  check_plan_results label expected span work captured plain

let plan_capture_cases () =
  let a = charged "a" (Lit 1) and b = charged "b" (Lit 2) and marker = charged "marker" (Lit 7) in
  ignore
    (plan_case "serial order and zero-price event"
       (Sequence (a, Sequence (marker, b)))
       (Plan_seq (leaf "a" 1, Plan_seq (leaf "marker" 7, leaf "b" 2)))
       "12"
       [ ("a", "1"); ("b", "2"); ("marker", "7") ]);
  ignore
    (plan_case "charge-list order is not sorted by work key"
       (Charges
          [ { tag = "b"; count = Lit 1 }; { tag = "marker"; count = Lit 4 }; { tag = "a"; count = Lit 2 } ])
       (Plan_charges [ ("b", Z.one); ("marker", Z.of_int 4); ("a", Z.of_int 2) ])
       "9"
       [ ("a", "2"); ("b", "1"); ("marker", "4") ]);
  let repeated =
    plan_case "billion-trip serial repetition stays compact"
      (Loop ("i", Lit 0, Lit 1_000_000_000, false, Sequence (a, charged "b" (Lit 1))))
      (Plan_repeat (Z.of_string "1000000000", Plan_seq (leaf "a" 1, leaf "b" 1)))
      "7000000000"
      [ ("a", "1000000000"); ("b", "1000000000") ]
  in
  require "constant repetition does not visit a billion trips"
    (repeated.stats.loops_collapsed = 1 && repeated.stats.trips_visited = 0);
  let called =
    plan_case
      ~declarations:[ ("helper", [], Sequence (a, marker)) ]
      "memoized calls retain every occurrence"
      (Sequence (Invoke ("helper", []), Invoke ("helper", [])))
      (Plan_seq (Plan_seq (leaf "a" 1, leaf "marker" 7), Plan_seq (leaf "a" 1, leaf "marker" 7)))
      "4"
      [ ("a", "2"); ("marker", "14") ]
  in
  require "call plan exercises summary reuse" (called.stats.calls_computed = 1 && called.stats.cache_hits = 1);
  let descending_body =
    Charges [ { tag = "b"; count = Var "i" }; { tag = "a"; count = Add (Var "i", Lit 1) } ]
  in
  let descending_trip i = Plan_charges [ ("b", Z.of_int i); ("a", Z.of_int (i + 1)) ] in
  ignore
    (plan_case "descending loop preserves 3,2,1,0 and within-trip charge order"
       (Loop_down ("i", Lit 4, false, descending_body))
       (Plan_seq
          (Plan_seq (Plan_seq (descending_trip 3, descending_trip 2), descending_trip 1), descending_trip 0))
       "50"
       [ ("a", "10"); ("b", "6") ]);
  ignore
    (plan_case "parallel repetition is not serialized"
       (Loop ("i__par", Lit 0, Lit 4, true, a))
       (Plan_parallel_repeat (Z.of_int 4, leaf "a" 1))
       "2"
       [ ("a", "4") ]);
  let bounded =
    plan_case "unknown table alternative remains an envelope"
      (Choice (PNonzero (Arr ("T", Lit 0)), charged "a" (Lit 2), charged "b" (Lit 1)))
      (Plan_envelope (leaf "a" 2, leaf "b" 1))
      "5"
      [ ("a", "2"); ("b", "1") ]
  in
  require "unknown alternatives were not sampled" (bounded.stats.unknown_branches = 1);
  ignore
    (plan_case "empty unknown alternative is retained"
       (Envelope (Zero, charged "b" (Lit 1)))
       (Plan_envelope (Plan_empty, leaf "b" 1))
       "5"
       [ ("b", "1") ]);
  let masked =
    plan_case "unknown table-bit loop retains its untaken alternative"
      (Loop ("mask", Lit 0, Mod (Arr ("T", Lit 0), Lit 2), false, marker))
      (Plan_envelope (Plan_empty, leaf "marker" 7))
      "0"
      [ ("marker", "7") ]
  in
  require "unknown table-bit loop remains unresolved" (masked.stats.unknown_branches = 1);
  let masked =
    plan_case "unavailable scalar-bit descending loop retains its alternative"
      (Loop_down ("mask", Mod (Var "missing", Lit 2), false, a))
      (Plan_envelope (Plan_empty, leaf "a" 1))
      "2"
      [ ("a", "1") ]
  in
  require "interval-bounded loop remains unresolved" (masked.stats.unknown_branches = 1);
  List.iter
    (fun capture_plan ->
      match run_plan ~capture_plan (Loop ("i", Lit 0, Var "missing", false, a)) with
      | _ -> failwith "unconstrained unavailable loop bound was accepted"
      | exception Walk_costs.Refused _ -> ())
    [ false; true ];
  ignore
    (plan_case "known branch is not reported as unresolved"
       (Choice (PNonzero (Lit 1), a, b))
       (leaf "a" 1) "2"
       [ ("a", "1") ]);
  ignore
    (plan_case "empty traversal has an explicit empty captured plan"
       (Loop ("i", Lit 0, Lit 0, false, a))
       Plan_empty "0" [])

let source_guard_cases () =
  let run capture_plan body =
    let source =
      {
        Prog.empty_prog_file with
        fprograms = [ { Prog.pname = "guarded"; pqubits = Lit 1; precords = Lit 2; pbody = body } ];
      }
    in
    Layer_program.run ~capture_plan ~point:[]
      ~arrays:(fun _ _ -> None)
      ~profile:plan_profile
      ~macro:(fun ~controls:_ _ _ -> None)
      ~node:(fun _ -> None)
      ~leaf:(fun ~controls:_ -> function Prog.CH _ -> [ { tag = "marker"; count = Lit 7 } ] | _ -> [])
      source
  in
  List.iter
    (fun (label, body) ->
      let captured =
        check_plan_results label
          (Plan_envelope (Plan_empty, leaf "marker" 7))
          "0"
          [ ("marker", "7") ]
          (run true body) (run false body)
      in
      require (label ^ " remains unresolved despite zero price") (captured.stats.unknown_branches = 1))
    [
      ("record guard", Prog.CCif (Lit 0, Prog.CH (Lit 0)));
      ("record parity guard", Prog.CCifPar ("j", Lit 2, Var "j", PNonzero (Lit 1), Prog.CH (Lit 0)));
    ];
  let body = Prog.CCif (Lit 0, Prog.CSkip) in
  ignore
    (check_plan_results "truly free guarded source body may prune" Plan_empty "0" [] (run true body)
       (run false body))

let () =
  plan_capture_cases ();
  source_guard_cases ();
  Printf.printf "ordered plan capture and source guards: passed\n%!"
