(* What a stage is given: unresolved inputs, written specifications, a paper's success model. *)

open Formalrv_compile
open Runtime_checks

let () =
  (* Unresolved inputs never become free work. *)
  let file = Prog.parse_file "map id()(i) = i\n\nprogram p[q: 2]:\n  g(0) @ id()\n" in
  refuses "an unknown gadget is refused" (fun () ->
      Prog_events.extract Prog_events.unitary_options ~arrays:(fun _ _ -> None) file ~gadget:"g" ~arguments:[]);
  let file = Prog.parse_file "gadget g[q: 4](n):\n  for 0 <= i < T[n]:\n    X(i)\n" in
  refuses "an unavailable loop bound is refused" (fun () ->
      Prog_events.extract
        { Prog_events.unitary_options with unknown_tables = [ "T" ] }
        ~arrays:(fun _ _ -> None)
        file ~gadget:"g" ~arguments:[ Event_index.Value 0 ]);
  (* A record index beyond the machine integers names one merged record. *)
  let file = Prog.parse_file "gadget g[q: 2](w):\n  measure (0) ↦ c[2^w]\n  measure (1) ↦ c[2^(w+1)]\n" in
  let x =
    Prog_events.extract
      { Prog_events.unitary_options with unitary_only = false }
      ~arrays:(fun _ _ -> None)
      file ~gadget:"g" ~arguments:[ Event_index.Value 100 ]
  in
  check "overflowing record indices merge into one record"
    (match x.events with
    | [| a; b |] -> a.writes = [| Event_index.merged_record |] && b.writes = [| Event_index.merged_record |]
    | _ -> false);
  refuses "durations must cover the unit" (fun () ->
      Unit_forms.register (Unit_forms.create `Generate) ~label:"x" ~durations:[| 1 |]
        ~is_local:(fun _ -> false)
        [| ev "a" [| 0 |]; ev "b" [| 1 |] |]);
  refuses "a negative duration is refused" (fun () ->
      Unit_forms.register (Unit_forms.create `Generate) ~label:"x" ~durations:[| -1 |]
        ~is_local:(fun _ -> false)
        [| ev "a" [| 0 |] |]);
  check "the empty stage takes no time" (path (Unit_forms.create `Generate) Walk_costs.Plan_empty = 0)

let () =
  (* Written specifications: absent fields, units, limits. *)
  ignore (Runtime_spec.parse_services "services s\ntick 1 ns\nservice a 3 ns\n");
  refuses "missing tick" (fun () -> Runtime_spec.parse_services "services s\nservice a 1 ns\n");
  refuses "wrong unit" (fun () -> Runtime_spec.parse_services "services s\ntick 1 us\nservice a 1 ns\n");
  refuses "negative duration" (fun () ->
      Runtime_spec.parse_services "services s\ntick 1 ns\nservice a -1 ns\n");
  refuses "duplicate service" (fun () ->
      Runtime_spec.parse_services "services s\ntick 1 ns\nservice a 1 ns\nservice a 2 ns\n");
  refuses "a duration that is not a whole tick" (fun () ->
      Runtime_spec.parse_services "services s\ntick 2 ns\nservice a 3 ns\n");
  refuses "a cap is a System assumption" (fun () ->
      Runtime_spec.parse_services "services s\ntick 1 ns\nservice a 1 ns cap 2\n");
  refuses "a factory is a System assumption" (fun () ->
      Runtime_spec.parse_services "services s\ntick 1 ns\nservice a 1 ns\nfactory CCZ count 1 period 1 ns\n");
  let spec = "runtime x\nlayer prog\nprogram p\ninputs i\nservices s\nbound 5 ns\n" in
  ignore (Runtime_spec.parse_spec spec);
  refuses "missing bound" (fun () ->
      Runtime_spec.parse_spec "runtime x\nlayer prog\nprogram p\ninputs i\nservices s\n");
  refuses "duplicate bound" (fun () -> Runtime_spec.parse_spec (spec ^ "bound 6 ns\n"));
  refuses "unknown layer" (fun () ->
      Runtime_spec.parse_spec "runtime x\nlayer sys\nprogram p\ninputs i\nservices s\nbound 5 ns\n");
  refuses "unknown field" (fun () -> Runtime_spec.parse_spec (spec ^ "slack 1 ns\n"));
  (* How a stage is planned is written with it, never known to the tool. *)
  let planned =
    Runtime_spec.parse_spec
      (spec ^ "paper p\nsource s.prog\ntimed add toffoli\ntimed lookup\nreserve T\nspecialize a.args\n")
  in
  check "planning lines are read"
    (planned.paper = Some "p" && planned.source = Some "s.prog"
    && planned.timed = [ ("add", Some "toffoli"); ("lookup", None) ]
    && planned.reserve = [ "T" ] && planned.specialize = [ "a.args" ]);
  check "planning lines are optional" ((Runtime_spec.parse_spec spec).timed = []);
  refuses "a macro timed twice" (fun () -> Runtime_spec.parse_spec (spec ^ "timed add\ntimed add toffoli\n"));
  refuses "a timed line with three words" (fun () ->
      Runtime_spec.parse_spec (spec ^ "timed add toffoli extra\n"));
  refuses "two sources" (fun () -> Runtime_spec.parse_spec (spec ^ "source a\nsource b\n"));
  check "a walk option is read"
    ((Runtime_spec.parse_spec (spec ^ "walk marks\n")).walk = [ "marks" ]
    && (Runtime_spec.parse_spec spec).walk = []);
  refuses "an unknown walk option" (fun () -> Runtime_spec.parse_spec (spec ^ "walk fast\n"));
  check "two walk options are read"
    ((Runtime_spec.parse_spec (spec ^ "walk marks\nwalk wide-parities\n")).walk = [ "marks"; "wide-parities" ]);
  check "loop-runs is a walk option"
    ((Runtime_spec.parse_spec (spec ^ "walk loop-runs\n")).walk = [ "loop-runs" ]);
  check "shared-calls is a walk option"
    ((Runtime_spec.parse_spec (spec ^ "walk shared-calls\n")).walk = [ "shared-calls" ]);
  refuses "a walk option twice" (fun () -> Runtime_spec.parse_spec (spec ^ "walk marks\nwalk marks\n"));
  check "decompose and split are read"
    (let s = Runtime_spec.parse_spec (spec ^ "decompose g\ndecompose h\nsplit g 2\n") in
     s.decompose = [ "g"; "h" ] && s.split = [ ("g", 2) ] && (Runtime_spec.parse_spec spec).split = []);
  refuses "a gadget decomposed twice" (fun () ->
      Runtime_spec.parse_spec (spec ^ "decompose g\ndecompose g\n"));
  refuses "a split without a depth" (fun () -> Runtime_spec.parse_spec (spec ^ "split g\n"));
  refuses "a split of depth 0" (fun () -> Runtime_spec.parse_spec (spec ^ "split g 0\n"));
  refuses "a gadget split twice" (fun () -> Runtime_spec.parse_spec (spec ^ "split g 1\nsplit g 2\n"))

let () =
  (* A paper's success model: its own formula, rounded as it prints it. *)
  let md =
    Runtime_spec.parse_success
      "success t\n\
       reported 89/100 rounding error up 1/100 source s text x\n\
       idle 100 at 1/1000 by union source s text x\n\
       factor 99/100 source s text x\n"
  in
  let raw, printed = Runtime_spec.paper_success md in
  check "union survival times the factors, the error rounded up"
    (Q.equal printed (Q.of_string "89/100") && abs_float (raw -. 0.891) < 1e-12);
  let md =
    Runtime_spec.parse_success
      "success t\nidle 1000 at 1/1000 by product rounded nearest 1/100 source s text x\n"
  in
  check "product survival printed to the nearest step"
    (Q.equal (snd (Runtime_spec.paper_success md)) (Q.of_string "37/100"));
  refuses "an unknown rule" (fun () ->
      Runtime_spec.parse_success "success t\nidle 1 at 1/2 by sum source s text x\n");
  refuses "a rate of one" (fun () ->
      Runtime_spec.parse_success "success t\nidle 1 at 1 by union source s text x\n");
  refuses "a line without its citation" (fun () -> Runtime_spec.parse_success "success t\nfactor 1/2\n");
  refuses "a second reported success" (fun () ->
      Runtime_spec.parse_success "success t\nreported 1/2 source s text x\nreported 1/3 source s text x\n")

let () = finish "stage input"
