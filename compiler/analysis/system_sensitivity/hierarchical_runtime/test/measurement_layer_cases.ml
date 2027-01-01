(* The runtime of a `.qppm` stage: how a stage is cut into units changes nothing but the cost of finding its path. *)

open Formalrv_compile
open Runtime_checks

(* The cut changes nothing at the measurement layer *)
let () =
  let services =
    Runtime_spec.parse_services
      (String.concat "\n"
         [
           "services s";
           "tick 1 ns";
           "service joint_pauli_product_measurement 3 ns";
           "service single_qubit_measurement 1 ns";
           "service measured_outcome_reaction 10 ns";
           "service ccz_state_preparation 21 ns";
           "service t_state_preparation 21 ns";
           "service y_state_preparation 7 ns";
           "service rotation_t_step 26 ns";
           "";
         ])
  in
  let walk ?(timed = []) ?(decompose = []) lines =
    (Layer_runtime.qppm ~lp:(Unit_forms.create `Generate) ~services ~timed ~decompose ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[]
       (Qppm_parse.parse_file (String.concat "\n" (lines @ [ "" ]))))
      .ticks
  in
  let same name expected results =
    check
      (Printf.sprintf "%s: %d in every cut (got %s)" name expected
         (String.concat ", " (List.map string_of_int results)))
      (List.for_all (( = ) expected) results)
  in
  let program lines = "program[q: 4, c: 100]:" :: List.map (fun l -> "  " ^ l) lines in
  (* A record measured in a gadget through its formal and read by the caller: the
     measurement (1) and its reaction (11), a frame under it, and the reaction of a
     measurement of the framed qubit (21). *)
  let reader = [ "when c[5]:"; "  frame X q[1]"; "measure Z q[1] -> c[9]" ] in
  let w = [ "gadget w(cb):"; "  measure Z q[0] -> c[cb]" ] in
  same "PPM: a record measured through a formal and read by the caller" 21
    [
      walk (program ("measure Z q[0] -> c[5]" :: reader));
      walk (w @ program ("w(5) @ id()" :: reader));
      walk ~timed:[ "w" ] (w @ [ "gadget mid(b):"; "  w(b+2) @ id()" ] @ program ("mid(3) @ id()" :: reader));
    ];
  (* A call under a guard: the record's reaction (11), then under it a |Y+> state (18), a
     product with it (21), its readout (22) and that outcome's reaction (32). *)
  let g = [ "prepare |Y+> -> anc[0]"; "measure Z q[1] Z anc[0] -> m[0]"; "measure X anc[0] -> m[1]" ] in
  let cell = "measure Z q[0] -> c[5]" in
  same "PPM: a call under a guard" 32
    [
      walk (program (cell :: "when c[5]:" :: List.map (fun l -> "  " ^ l) g));
      walk (("gadget g():" :: List.map (fun l -> "  " ^ l) g) @ program [ cell; "when c[5]:"; "  g() @ id()" ]);
      walk ~decompose:[ "g" ]
        (("gadget g():" :: List.map (fun l -> "  " ^ l) g) @ program [ cell; "when c[5]:"; "  g() @ id()" ]);
    ];
  (* A wide parity (`walk wide-parities`) after a write of a program record in its own
     unit reads that record too, as when the records are read one by one: what is under
     the parity's outcome waits for the measurement. *)
  let wide lines =
    (Layer_runtime.qppm ~lp:(Unit_forms.create `Generate) ~services ~timed:[] ~wide_parity:2 ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[]
       (Qppm_parse.parse_file (String.concat "\n" (lines @ [ "" ]))))
      .ticks
  in
  let stored =
    program
      [
        "measure Z q[0] -> c[5]";
        "parity m[0] <- ⊕ k < 4 . (c[k + 5] ∧ 1 != 0)";
        "when m[0]:";
        "  frame X q[1]";
        "measure Z q[1] -> m[1]";
      ]
  in
  let one_by_one = walk stored in
  same "PPM: a wide parity after a program record written in its unit" one_by_one [ wide stored ];
  check
    (Printf.sprintf "PPM: the parity waits for the measurement (%d)" one_by_one)
    (one_by_one > walk (program [ "when m[0]:"; "  frame X q[1]"; "measure Z q[1] -> m[1]" ]));
  (* A loop of calls on records that move with its trips: planned once, and equal to the
     same calls written out. *)
  let t =
    [
      "gadget t(cb):";
      "  measure Z q[0] -> c[cb]";
      "  when c[cb]:";
      "    frame X q[1]";
      "  measure Z q[1] -> c[cb+1]";
    ]
  in
  let looped = t @ program [ "for 0 <= i < 4:"; "  t(3·i+7) @ id()" ]
  and unrolled = t @ program (List.init 4 (fun i -> Printf.sprintf "t(%d) @ id()" ((3 * i) + 7))) in
  same "PPM: a loop on records that move with its trips" (walk unrolled) [ walk looped ];
  let nest = t @ program [ "for 0 <= i < 3:"; "  for 0 <= j < 2:"; "    t(10·i+3·j+7) @ id()" ]
  and written =
    t
    @ program
        (List.concat
           (List.init 3 (fun i ->
                List.init 2 (fun j -> Printf.sprintf "t(%d) @ id()" ((10 * i) + (3 * j) + 7)))))
  in
  same "PPM: a loop inside a loop, each trip on its own records" (walk written) [ walk nest ];
  (* the outer trips differ in their work: walked trip by trip, the inner loop one loop *)
  let v = [ "gadget v(n):"; "  for 0 <= g < n:"; "    measure Z q[2] Z q[3] -> m[g]" ] in
  let varying =
    t @ v @ program [ "for 0 <= i < 3:"; "  v(i) @ id()"; "  for 0 <= j < 2:"; "    t(10·i+3·j+7) @ id()" ]
  and written =
    t @ v
    @ program
        (List.concat
           (List.init 3 (fun i ->
                Printf.sprintf "v(%d) @ id()" i
                :: List.init 2 (fun j -> Printf.sprintf "t(%d) @ id()" ((10 * i) + (3 * j) + 7)))))
  in
  same "PPM: a loop inside a loop whose trips differ" (walk written) [ walk varying ];
  (* A lookup's tree, a call and a record a node, in the inner loop of such a nest, each
     lookup on its own records: the nest against the lookups written out, with the tree a
     unit and with the tree walked through its calls (computed for the first lookup, found
     again at the others). *)
  let tree =
    [
      "gadget tree(d, cb):";
      "  if d != 0:";
      "    measure Z q[0] -> c[cb+2^(d)-2]";
      "    when c[cb+2^(d)-2]:";
      "      frame X q[1]";
      "    tree(d-1, cb) @ id()";
      "    measure Z q[1] -> m[0]";
      "    tree(d-1, cb+2^(d-1)-1) @ id()";
    ]
  in
  let lookups =
    tree @ v
    @ program [ "for 0 <= i < 2:"; "  v(i) @ id()"; "  for 0 <= j < 2:"; "    tree(2, 7+3·j+6·i) @ id()" ]
  and written =
    tree @ v
    @ program
        (List.concat
           (List.init 2 (fun i ->
                Printf.sprintf "v(%d) @ id()" i
                :: List.init 2 (fun j -> Printf.sprintf "tree(2, %d) @ id()" (7 + (3 * j) + (6 * i))))))
  in
  same "PPM: a tree of calls in a nest whose outer trips differ" (walk written) [ walk lookups ];
  (* Review cases, round 3: the PPM layer *)
  let r3_try f = try string_of_int (f ()) with e -> "EXN " ^ Printexc.to_string e in
  let r3_wide ?(timed = []) ?(decompose = []) lines =
    (Layer_runtime.qppm ~lp:(Unit_forms.create `Generate) ~services ~timed ~decompose ~wide_parity:2 ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[]
       (Qppm_parse.parse_file (String.concat "\n" (lines @ [ "" ]))))
      .ticks
  in
  let r3_cmp ?(timed = []) ?(decompose = []) name lines =
    Printf.printf "REVIEW3P %s: narrow=%s wide=%s\n%!" name
      (r3_try (fun () -> walk ~timed ~decompose lines))
      (r3_try (fun () -> r3_wide ~timed ~decompose lines))
  in
  let gw = [ "gadget w():"; "  for 0 <= g < 30:"; "    measure Z q[1] Z q[0] -> m[g+10]" ] in
  let gp =
    [
      "gadget p():";
      "  parity m[0] <- ⊕ k < 4 . (c[3·k + 7] ∧ 1 != 0)";
      "  when m[0]:";
      "    frame X q[1]";
      "  for 0 <= g < 20:";
      "    measure Z q[1] Z q[0] -> m[g+10]";
    ]
  in
  let gs =
    [
      "gadget s(cb):";
      "  for 0 <= g < 200:";
      "    measure Z q[2] Z q[3] -> m[g+40]";
      "  measure Z q[2] -> c[cb]";
    ]
  in
  let gt =
    [
      "gadget t(cb):";
      "  measure Z q[2] Z q[3] -> m[50]";
      "  when m[50]:";
      "    frame X q[3]";
      "  measure Z q[2] -> c[cb]";
    ]
  in
  let gt2 =
    [
      "gadget t2(cb):";
      "  for 0 <= g < 30:";
      "    measure Z q[2] Z q[3] -> m[g+40]";
      "  measure Z q[2] -> c[cb]";
    ]
  in
  let all = gw @ gp @ gs @ gt @ gt2 in
  let pr = function l -> all @ program l in
  (* P11: the unit memo (T11 at the PPM layer) *)
  r3_cmp "P11 w; p; s(7); p" (pr [ "w() @ id()"; "p() @ id()"; "s(7) @ id()"; "p() @ id()" ]);
  (* P5: a guarded wide parity before a relocated loop that stores the cells it reads *)
  let head = [ "s(2) @ id()"; "when c[2]:"; "  parity m[0] <- ⊕ k < 4 . (c[3·k + 7] ∧ 1 != 0)" ] in
  r3_cmp "P5 looped" (pr (head @ [ "for 0 <= i < 4:"; "  t(3·i+7) @ id()" ]));
  r3_cmp "P5 written out" (pr (head @ List.init 4 (fun i -> Printf.sprintf "t(%d) @ id()" ((3 * i) + 7))));
  (* P9: a wire-bound relocated loop (skipped cycles), then a wide parity over its cells *)
  let tail n =
    [
      Printf.sprintf "parity m[0] <- ⊕ k < %d . (c[3·k + 7] ∧ 1 != 0)" n;
      "when m[0]:";
      "  frame X q[1]";
      "for 0 <= g < 100:";
      "  measure Z q[1] Z q[0] -> m[g+10]";
    ]
  in
  List.iter
    (fun n ->
      r3_cmp (Printf.sprintf "P9 %d looped" n)
        (pr ([ "for 0 <= i < " ^ string_of_int n ^ ":"; "  t2(3·i+7) @ id()" ] @ tail n));
      r3_cmp
        (Printf.sprintf "P9 %d written out" n)
        (pr (List.init n (fun i -> Printf.sprintf "t2(%d) @ id()" ((3 * i) + 7)) @ tail n)))
    [ 4; 40 ];
  (* P12: a store and a wide parity in two units of one trip *)
  List.iter
    (fun n ->
      r3_cmp (Printf.sprintf "P12 %d looped" n)
        (pr [ "w() @ id()"; "for 0 <= i < " ^ string_of_int n ^ ":"; "  s(3·i+7) @ id()"; "  p() @ id()" ]);
      r3_cmp
        (Printf.sprintf "P12 %d written out" n)
        (pr
           ("w() @ id()"
           :: List.concat
                (List.init n (fun i -> [ Printf.sprintf "s(%d) @ id()" ((3 * i) + 7); "p() @ id()" ])))))
    [ 4; 12 ];
  (* P16: a relocated loop inside a gadget walked through its calls, called twice, then a parity *)
  let gm = all @ [ "gadget mid(b):"; "  for 0 <= i < 4:"; "    t2(b+3·i) @ id()" ] in
  r3_cmp ~timed:[ "t2"; "w"; "p" ] "P16 walked mid, looped"
    (gm @ program [ "mid(7) @ id()"; "mid(40) @ id()"; "p() @ id()" ]);
  r3_cmp ~timed:[ "t2"; "w"; "p" ] "P16 written out"
    (gm
    @ program
        (List.init 4 (fun i -> Printf.sprintf "t2(%d) @ id()" (7 + (3 * i)))
        @ List.init 4 (fun i -> Printf.sprintf "t2(%d) @ id()" (40 + (3 * i)))
        @ [ "p() @ id()" ]));
  (* P17: a wide parity in the trip of a loop over a walked gadget, many trips *)
  let gq = all @ [ "gadget q(b):"; "  t2(b) @ id()"; "  p() @ id()" ] in
  List.iter
    (fun n ->
      r3_cmp ~timed:[ "t2"; "p" ] (Printf.sprintf "P17 %d looped" n)
        (gq @ program [ "for 0 <= i < " ^ string_of_int n ^ ":"; "  q(3·i+7) @ id()" ]);
      r3_cmp ~timed:[ "t2"; "p" ]
        (Printf.sprintf "P17 %d written out" n)
        (gq @ program (List.init n (fun i -> Printf.sprintf "q(%d) @ id()" ((3 * i) + 7)))))
    [ 4; 30 ];
  (* Claim (3) at the PPM layer: no Program_all, the ticks and every certificate *)
  let r3_digest ?(timed = []) lines =
    let lp = Unit_forms.create `Generate in
    let r =
      Layer_runtime.qppm ~lp ~services ~timed ~point:[]
        ~arrays:(fun _ _ -> None)
        ~unknown_tables:[]
        (Qppm_parse.parse_file (String.concat "\n" (lines @ [ "" ])))
    in
    let certs = List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) lp.certificates []) in
    Printf.sprintf "%d/%d/%s" r.ticks (List.length certs)
      (Digest.to_hex (Digest.string (Marshal.to_string certs [])))
  in
  List.iteri
    (fun i (timed, lines) ->
      Printf.printf "REVIEW3D %d %s\n%!" i (try r3_digest ~timed lines with e -> Printexc.to_string e))
    [
      ([], pr [ "w() @ id()"; "p() @ id()"; "s(7) @ id()"; "p() @ id()" ]);
      ([], pr ([ "for 0 <= i < 40:"; "  t2(3·i+7) @ id()" ] @ tail 40));
      ([], pr [ "w() @ id()"; "for 0 <= i < 12:"; "  s(3·i+7) @ id()"; "  p() @ id()" ]);
      ([ "t2"; "w"; "p" ], gm @ program [ "mid(7) @ id()"; "mid(40) @ id()"; "p() @ id()" ]);
      ([ "t2"; "p" ], gq @ program [ "for 0 <= i < 30:"; "  q(3·i+7) @ id()" ]);
      ([], lookups);
      ([], varying);
      ([], nest);
    ];
  (* Round 4 at the PPM layer: `walk marks`, `wide-parities`, `free-table-indices` together *)
  let r4_ppm ?(timed = []) ~pin lines =
    let lp = Unit_forms.create `Generate in
    lp.marks_key <- pin;
    (Layer_runtime.qppm ~lp ~services ~timed
       ?wide_parity:(if pin then Some 2 else None)
       ~free_table_indices:pin ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[]
       (Qppm_parse.parse_file (String.concat "\n" (lines @ [ "" ]))))
      .ticks
  in
  let r4p ?(timed = []) name exact_lines lines =
    let exact = r4_ppm ~timed ~pin:false exact_lines in
    let got =
      try r4_ppm ~timed ~pin:true lines
      with e ->
        Printf.printf "EXN %s\n" (Printexc.to_string e);
        -1
    in
    Printf.printf "REVIEW4P %s: exact=%d pinnacle-walk=%d%s\n%!" name exact got
      (if got < exact then "  <-- BELOW" else "")
  in
  let wr n f = List.init n f in
  r4p "P11"
    (pr [ "w() @ id()"; "p() @ id()"; "s(7) @ id()"; "p() @ id()" ])
    (pr [ "w() @ id()"; "p() @ id()"; "s(7) @ id()"; "p() @ id()" ]);
  r4p "P5"
    (pr (head @ wr 4 (fun i -> Printf.sprintf "t(%d) @ id()" ((3 * i) + 7))))
    (pr (head @ [ "for 0 <= i < 4:"; "  t(3·i+7) @ id()" ]));
  List.iter
    (fun n ->
      r4p (Printf.sprintf "P9 %d" n)
        (pr (wr n (fun i -> Printf.sprintf "t2(%d) @ id()" ((3 * i) + 7)) @ tail n))
        (pr ([ "for 0 <= i < " ^ string_of_int n ^ ":"; "  t2(3·i+7) @ id()" ] @ tail n)))
    [ 4; 40 ];
  List.iter
    (fun n ->
      r4p (Printf.sprintf "P12 %d" n)
        (pr
           ("w() @ id()"
           :: List.concat (wr n (fun i -> [ Printf.sprintf "s(%d) @ id()" ((3 * i) + 7); "p() @ id()" ]))))
        (pr [ "w() @ id()"; "for 0 <= i < " ^ string_of_int n ^ ":"; "  s(3·i+7) @ id()"; "  p() @ id()" ]))
    [ 4; 12 ];
  r4p ~timed:[ "t2"; "w"; "p" ] "P16"
    (gm
    @ program
        (wr 4 (fun i -> Printf.sprintf "t2(%d) @ id()" (7 + (3 * i)))
        @ wr 4 (fun i -> Printf.sprintf "t2(%d) @ id()" (40 + (3 * i)))
        @ [ "p() @ id()" ]))
    (gm @ program [ "mid(7) @ id()"; "mid(40) @ id()"; "p() @ id()" ]);
  List.iter
    (fun n ->
      r4p ~timed:[ "t2"; "p" ] (Printf.sprintf "P17 %d" n)
        (gq @ program (wr n (fun i -> Printf.sprintf "q(%d) @ id()" ((3 * i) + 7))))
        (gq @ program [ "for 0 <= i < " ^ string_of_int n ^ ":"; "  q(3·i+7) @ id()" ]))
    [ 4; 30 ];
  r4p "P-tree lookups" lookups lookups;
  r4p "P-varying" varying varying;
  r4p "P-nest" nest nest;
  same "PPM: the tree walked through its calls, in the nest and written out"
    (walk ~decompose:[ "tree" ] written)
    [ walk ~decompose:[ "tree" ] lookups ];
  (* A known over-approximation, pinned: a gadget that calls itself and is walked through
     its calls starts its frame afresh at the inner call, and after that call the outer
     call's records are the inner call's of the same name, so the outer call's measurement
     into m[0] waits for the inner call's. One lookup of depth two takes 32 as a unit (and
     walked through its calls with a record of its own at each depth) and 43 walked through
     its calls. *)
  let one = tree @ program [ "tree(2, 7) @ id()" ] in
  check
    (Printf.sprintf
       "PPM: a gadget that calls itself, as a unit and walked through its calls: 32 and 43 (got %d and %d)"
       (walk one) (walk ~decompose:[ "tree" ] one))
    (walk one = 32 && walk ~decompose:[ "tree" ] one = 43);
  (* A record of the frame on both sides of the gadget's call of itself is refused when the
     gadget is walked through its calls (Frame_checks.check_frames): the outer call
     measures into m[0], calls itself (the inner call measures another qubit into m[5]),
     then frames a qubit under m[0] and measures it. A unit, it takes 21; walked, the
     frame would not wait for m[0] and the walk would take 11. The refusal names the
     gadget, the record, the two runs with their statements, and what to do. *)
  let refused name ~mentions lines gadget =
    match walk ~decompose:[ gadget ] lines with
    | n ->
        incr failures;
        Printf.printf "FAIL %s: walked to %d\n%!" name n
    | exception Invalid_argument m ->
        List.iter
          (fun part ->
            check
              (Printf.sprintf "%s: the refusal says `%s` (it says: %s)" name part m)
              (try
                 ignore (Str.search_forward (Str.regexp_string part) m 0);
                 true
               with Not_found -> false))
          mentions
  in
  let lost =
    [
      "gadget tr(d):";
      "  if d != 0:";
      "    for 0 <= g < d-1:";
      "      measure Z q[0] -> m[0]";
      "    for 0 <= g < 2-d:";
      "      measure Z q[2] -> m[5]";
      "    tr(d-1) @ id()";
      "    for 0 <= g < d-1:";
      "      when m[0]:";
      "        frame X q[1]";
      "      measure Z q[1] -> m[1]";
      "program[q: 8, c: 100]:";
      "  tr(2) @ id()";
    ]
  in
  check
    (Printf.sprintf
       "PPM: a record on both sides of the gadget's call of itself, the gadget a unit: 21 (got %d)"
       (walk lost))
    (walk lost = 21);
  refused "PPM: a record on both sides of the gadget's call of itself, the gadget walked" lost "tr"
    ~mentions:
      [
        "tr is walked through its calls and calls itself between two uses of a record of its frame";
        "m[0] as settled";
        "by tr#1";
        "by tr#2";
        "before the call, tr#1:";
        "measure Z q[0] -> m[0]";
        "after the call, tr#2:";
        "when m[0]:";
        "Keep tr as one unit";
        "or change the stage";
      ];
  (* the same record written again after the call, and a guard on it around the call *)
  refused "PPM: a record written on both sides of the call"
    [
      "gadget ww(d):";
      "  if d != 0:";
      "    measure Z q[0] -> m[0]";
      "    ww(d-1) @ id()";
      "    measure Z q[1] -> m[0]";
      "program[q: 4, c: 100]:";
      "  ww(2) @ id()";
    ]
    "ww" ~mentions:[ "m[0]"; "by ww#1"; "by ww#2" ];
  refused "PPM: a guard on a record of the frame around the call"
    [
      "gadget gd(d):";
      "  if d != 0:";
      "    measure Z q[0] -> m[0]";
      "    when m[0]:";
      "      gd(d-1) @ id()";
      "program[q: 4, c: 100]:";
      "  gd(2) @ id()";
    ]
    "gd"
    ~mentions:[ "m[0] as settled"; "read by what is under the guard gd#2" ];
  (* What is not told apart is refused: m[1], which nothing writes, is read on both sides of
     the call (no dependency), but before the call it is in one run of outcomes with m[0],
     which the run writes, and the walk knows a run as written or not. *)
  refused "PPM: a read on both sides of the call, in a run that is written"
    [
      "gadget und(d):";
      "  if d != 0:";
      "    measure Z q[0] -> m[0]";
      "    when m[1]:";
      "      frame X q[1]";
      "    und(d-1) @ id()";
      "    when m[1]:";
      "      frame X q[2]";
      "program[q: 4, c: 100]:";
      "  und(2) @ id()";
    ]
    "und"
    ~mentions:[ "m[1] as settled"; "in a run of records written by und#1"; "read by und#2" ];
  (* A lookup of the installed kind is accepted: its nodes use outcomes before the first call
     of the gadget itself, between the two calls and after the second, each outcome on one
     side of each call, a source cell after both, and its leaves use the outcomes of the
     nodes' names. Walked, it takes what the frame's names add (the fourth rule). *)
  let look =
    [
      "gadget look(d, cb):";
      "  if d != 0:";
      "    prepare |Y+> -> anc[0]";
      "    measure Z q[0] Z anc[0] -> m[0]";
      "    measure X anc[0] -> m[1]";
      "    when m[0]:";
      "      frame Z q[0]";
      "    when m[1]:";
      "      frame Z q[0]";
      "    look(d-1, cb) @ id()";
      "    prepare |Y+> -> anc[1]";
      "    measure Z q[1] Z anc[1] -> m[2]";
      "    measure X anc[1] -> m[3]";
      "    when m[2]:";
      "      frame Z q[1]";
      "    when m[3]:";
      "      frame Z q[1]";
      "    look(d-1, cb+2^(d-1)-1) @ id()";
      "    measure Z q[1] -> c[cb+2^(d)-2]";
      "    when c[cb+2^(d)-2]:";
      "      prepare |Y+> -> anc[2]";
      "      measure Z q[0] Z anc[2] -> m[4]";
      "      measure X anc[2] -> m[5]";
      "      when m[4]:";
      "        frame Z q[0]";
      "  else:";
      "    measure Z q[2] -> m[0]";
      "    when m[0]:";
      "      frame X q[2]";
      "program[q: 4, c: 100]:";
      "  look(2, 7) @ id()";
    ]
  in
  check
    (Printf.sprintf
       "PPM: a lookup whose outcomes each lie on one side of its calls of itself: 81 a unit, 86 walked (got \
        %d and %d)"
       (walk look) (walk ~decompose:[ "look" ] look))
    (walk look = 81 && walk ~decompose:[ "look" ] look = 86)

(* `walk one-record <root>`: the source cells named under the calls of a gadget
   are one record. The merged walk is at least the true longest path (the program as
   one unit, cells exact) and at least the exact walk of the same cut; a program that
   names a merged cell outside the subtree is refused at planning, and a merge that
   leaves one gadget of the subtree out falls below the true longest path (so the
   first check catches it). *)
let () =
  let services =
    Runtime_spec.parse_services
      (String.concat "\n"
         [
           "services s";
           "tick 1 ns";
           "service joint_pauli_product_measurement 3 ns";
           "service single_qubit_measurement 1 ns";
           "service measured_outcome_reaction 10 ns";
           "service ccz_state_preparation 21 ns";
           "service t_state_preparation 21 ns";
           "service y_state_preparation 7 ns";
           "service rotation_t_step 26 ns";
           "";
         ])
  in
  let walk ?(decompose = []) ?one_record ?one_record_skip ?one_record_keep_cut ?(guard_rule = true) lines =
    let lp = Unit_forms.create `Generate in
    lp.guard_writes <- guard_rule;
    (Layer_runtime.qppm ~lp ~services ~timed:[] ~decompose ?one_record ?one_record_skip ?one_record_keep_cut
       ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[]
       (Qppm_parse.parse_file (String.concat "\n" (lines @ [ "" ]))))
      .ticks
  in
  let indent = List.map (fun l -> "  " ^ l) in
  (* [a] measures a cell after a chain of products; [b] waits for it under a guard,
     measures another cell; [r] calls both; [top] holds the program, so that the
     program as one unit (no decomposition) is the true longest path *)
  let gadgets =
    [
      "gadget a(cb):";
      "  for 0 <= g < 6:";
      "    measure Z q[0] Z q[1] -> m[g]";
      "  measure Z q[0] -> c[cb]";
      "gadget b(cb):";
      "  when c[cb]:";
      "    frame X q[2]";
      "  measure Z q[2] -> m[0]";
      "  when m[0]:";
      "    frame X q[3]";
      "  measure Z q[3] -> c[cb+1]";
      "  when c[cb+1]:";
      "    frame X q[2]";
      "gadget r(cb):";
      "  a(cb) @ id()";
      "  b(cb) @ id()";
    ]
  in
  let stage body =
    gadgets @ ("gadget top():" :: indent body) @ [ "program[q: 4, c: 100]:"; "  top() @ id()" ]
  in
  let base =
    [
      "measure Z q[3] -> c[0]";
      "r(5) @ id()";
      "for 0 <= i < 2:";
      "  r(20+10·i) @ id()";
      "when c[0]:";
      "  frame X q[1]";
    ]
  in
  let s = stage base in
  let truth = walk s and exact = walk ~decompose:[ "top"; "r" ] s in
  let merged = walk ~decompose:[ "top"; "r" ] ~one_record:"r" s and merged_unit = walk ~one_record:"r" s in
  let mid = walk ~decompose:[ "top" ] ~one_record:"r" s in
  check
    (Printf.sprintf "one-record: the exact walk is the true longest path here (%d, %d)" exact truth)
    (exact = truth);
  check
    (Printf.sprintf
       "one-record: merged walks at least the true longest path %d (got %d walked, %d with r a unit, %d as \
        one unit)"
       truth merged mid merged_unit)
    (merged >= truth && mid >= truth && merged_unit >= truth);
  (* a cell the merge joins with the earlier calls' cells: the next call's guard waits
     for every merged write, so the merged walk is strictly above here *)
  check (Printf.sprintf "one-record: the merge adds dependencies (%d > %d)" merged truth) (merged > truth);
  (* the merge left out for b: b's cells are exact while a writes the one record, so
     b's guard no longer waits for a, and the walk falls below the true longest path *)
  let broken = walk ~decompose:[ "top"; "r" ] ~one_record:"r" ~one_record_skip:"b" s in
  check
    (Printf.sprintf "one-record: a merge without b falls below the true longest path (%d < %d)" broken truth)
    (broken < truth);
  (* refusals at planning: a merged cell named outside the subtree, at a guard, at the
     last trip of a loop, as the result of a measurement, as a parity source, at a
     selector; a gadget of the subtree called from outside; an unknown root *)
  let by_check name f =
    match f () with
    | v -> check (Printf.sprintf "one-record refuses %s: accepted (%d)" name v) false
    | exception Invalid_argument m ->
        check
          (Printf.sprintf "one-record refuses %s, by its check (got: %s)" name m)
          (String.starts_with ~prefix:"qppm plan: one-record" m)
  in
  let by_check_lp name truth f =
    match f () with
    | v -> check (Printf.sprintf "one-record refuses %s: accepted (%d against a true %d)" name v truth) false
    | exception Invalid_argument m ->
        check
          (Printf.sprintf "one-record refuses %s, by the guard rule (got: %s)" name m)
          (String.starts_with ~prefix:"longest path: a unit under a guard writes a record the guard reads: " m)
  in
  let refused name body =
    by_check name (fun () -> walk ~decompose:[ "top"; "r" ] ~one_record:"r" (stage body))
  in
  refused "a guard on a merged cell" (base @ [ "when c[5]:"; "  frame X q[1]" ]);
  refused "a cell named at the last trip of a loop"
    (base @ [ "for 0 <= i < 3:"; "  measure Z q[1] -> c[19+i]" ]);
  refused "a measurement into a merged cell" ("measure Z q[1] -> c[31]" :: base);
  refused "a parity over a range that holds a merged cell"
    (base @ [ "parity m[0] <- ⊕ k < 4 . (c[k + 3] ∧ 1 != 0)" ]);
  refused "a selector on a merged cell" (base @ [ "measure Z q[1]^c[6] -> m[3]" ]);
  refused "a call of a subtree gadget from outside" (base @ [ "b(50) @ id()" ]);
  by_check "an unknown root" (fun () -> walk ~one_record:"nowhere" s);
  (* accepted: cells beside the merged ones, and a parity over cells apart from them *)
  let beside =
    base
    @ [ "measure Z q[1] -> c[4]"; "measure Z q[1] -> c[7]"; "parity m[0] <- ⊕ k < 3 . (c[k + 40] ∧ 1 != 0)" ]
  in
  let t2 = walk (stage beside) and m2 = walk ~decompose:[ "top"; "r" ] ~one_record:"r" (stage beside) in
  check
    (Printf.sprintf
       "one-record: cells beside the merged ones are kept, at least the true longest path (%d >= %d)" m2 t2)
    (m2 >= t2);
  (* a loop of more than 64 trips under the root is bound to the span of its trips: the
     cells of its trips, every other one, are held by the span [1000, 1198]; a cell past it
     is accepted, and one inside it is refused, though no trip names it (conservative) *)
  let wl =
    [
      "gadget wl(cb):";
      "  for 0 <= i < 100:";
      "    measure Z q[0] Z q[1] -> m[0]";
      "    measure Z q[0] -> c[cb+2·i]";
      "  when c[cb+198]:";
      "    frame X q[2]";
    ]
  in
  let wstage extra =
    wl
    @ ("gadget top():" :: indent ([ "wl(1000) @ id()"; "wl(2000) @ id()" ] @ extra))
    @ [ "program[q: 4, c: 3000]:"; "  top() @ id()" ]
  in
  let past = wstage [ "measure Z q[2] -> c[1199]"; "when c[1199]:"; "  frame X q[3]" ] in
  let wt = walk past and wm = walk ~decompose:[ "top" ] ~one_record:"wl" past in
  check
    (Printf.sprintf
       "one-record: a looped root, a cell past its span accepted, at least the true longest path (%d >= %d)"
       wm wt)
    (wm >= wt);
  by_check "a cell inside a looped root's span that no trip names" (fun () ->
      walk ~decompose:[ "top" ] ~one_record:"wl" (wstage [ "measure Z q[2] -> c[1001]" ]));
  (* A guard on the one record over a unit that writes it: a(41)
     writes c[42] under `when c[42]`; the exact walk refuses it by its write marks, and
     with the merge the guard's latest write is the one record's, the end of the loop,
     onto which the zero-duration parity is raised, so the marks tie. The rule by record
     identity refuses it; left to the marks, the merged walk is accepted below the
     true longest path (the program as one unit). *)
  let break_stage =
    [
      "gadget a(cb):";
      "  when m[0]:";
      "    when m[2]:";
      "      frame X q[1]";
      "    parity c[cb + (cb mod 4)] <- ⊕ t < 3 . (m[t] ∧ 1 != 0)";
      "  b(cb+1) @ id()";
      "gadget b(cb):";
      "  measure Z q[1] Z q[3] -> m[1]";
      "gadget r(cb):";
      "  for 0 <= i < 62:";
      "    measure Z q[0] Z q[1] -> m[0]";
      "    measure Z q[0] -> c[cb + i / 8]";
      "  b(cb+0) @ id()";
      "  when c[cb+2]:";
      "    a(cb+1) @ id()";
      "gadget top():";
      "  r(40) @ id()";
      "program[q: 4, c: 300]:";
      "  top() @ id()";
    ]
  in
  let bt = walk break_stage in
  refuses "one-record: the exact walk refuses a unit under a guard that writes its record" (fun () ->
      walk ~decompose:[ "top"; "r" ] break_stage);
  by_check_lp "a unit under a guard on the one record that writes it" bt (fun () ->
      walk ~decompose:[ "top"; "r" ] ~one_record:"r" break_stage);
  let marks_only = walk ~decompose:[ "top"; "r" ] ~one_record:"r" ~guard_rule:false break_stage in
  check
    (Printf.sprintf
       "one-record: left to the write marks, the guard falls below the true longest path (%d < %d)" marks_only
       bt)
    (marks_only < bt);
  Printf.printf "ONE-RECORD guard: true %d, left to the marks %d\n%!" bt marks_only;
  (* The guard rule holds in every walk, with no option: r(40)
     calls a(41) under `when c[42]`, and a's zero-duration parity writes c[42] at the
     guard's latest write, so the write marks tie.
     The rule refuses it; turned off, the walk accepts it. *)
  let by_rule ?(names = "") name f =
    match f () with
    | v -> check (Printf.sprintf "the guard rule refuses %s: accepted (%d)" name v) false
    | exception Invalid_argument m ->
        let prefix = "longest path: a unit under a guard writes a record the guard reads: " in
        let has sub =
          let n = String.length sub and k = String.length m in
          let rec at i = i + n <= k && (String.sub m i n = sub || at (i + 1)) in
          at 0
        in
        check
          (Printf.sprintf "the guard rule refuses %s, naming %S (got: %s)" name names m)
          (String.starts_with ~prefix m && has names)
  in
  let hole =
    [
      "gadget a(cb):";
      "  frame X q[1]";
      "  parity c[cb+1] <- ⊕ t < 1 . (m[t] ∧ 1 != 0)";
      "  measure Z q[1] -> m[1]";
      "gadget r(cb):";
      "  measure Z q[1] -> m[1]";
      "  when c[cb+2]:";
      "    a(cb+1) @ id()";
      "gadget top():";
      "  r(40) @ id()";
      "program[q: 4, c: 300]:";
      "  top() @ id()";
    ]
  in
  let ht = walk hole in
  by_rule ~names:"program record" "a unit under a guard that writes its cell, with no option" (fun () ->
      walk ~decompose:[ "top"; "r" ] hole);
  let hoff = walk ~decompose:[ "top"; "r" ] ~guard_rule:false hole in
  Printf.printf "GUARD-RULE hole: true %d, without the rule %d\n%!" ht hoff;
  (* By overlap: `when m[2]` reads the run [2, 3) of r's outcomes, and the parity
     under it writes m[2] in the run [1, 3) of its unit, another record that holds
     the guard's; a write at the guard's latest write, so the marks tie. *)
  let over =
    [
      "gadget s():";
      "  measure Z q[3] -> m[0]";
      "gadget r():";
      "  for 0 <= g < 4:";
      "    measure Z q[0] Z q[1] -> m[0]";
      "  measure Z q[1] -> m[1]";
      "  measure Z q[2] -> m[2]";
      "  when m[2]:";
      "    parity m[2] <- ⊕ t < 1 . (m[t + 1] ∧ 1 != 0)";
      "    s() @ id()";
      "gadget top():";
      "  r() @ id()";
      "program[q: 4, c: 300]:";
      "  top() @ id()";
    ]
  in
  let ot = walk over in
  by_rule ~names:"run [1, 3)" "a unit under an outcome guard that writes a run over its record" (fun () ->
      walk ~decompose:[ "top"; "r" ] over);
  let ooff = walk ~decompose:[ "top"; "r" ] ~guard_rule:false over in
  Printf.printf "GUARD-RULE overlap: true %d, without the rule %d\n%!" ot ooff;
  (* A case of overlap (run_overlap.qppm): `when m[0]` reads the run [0, 1),
     and the unit under it writes m[0] in its run [0, 2); one unit takes 23, and the
     cut walk without the rule takes 22, below it. *)
  let rover =
    [
      "gadget z():";
      "  frame X q[3]";
      "gadget w():";
      "  measure Z q[0] -> m[0]";
      "  when m[0]:";
      "    measure Z q[1] -> m[3]";
      "    parity m[0] <- ⊕ t < 1 . (m[t+7] ∧ 1 != 0)";
      "    parity m[1] <- ⊕ t < 1 . (m[t+7] ∧ 1 != 0)";
      "    measure Z q[2] -> m[4]";
      "    z() @ id()";
      "gadget top():";
      "  w() @ id()";
      "program[q: 4, c: 300]:";
      "  top() @ id()";
    ]
  in
  let rt = walk rover in
  by_rule ~names:"run [0, 2)" "a unit under an outcome guard that writes a run over its record (review)"
    (fun () -> walk ~decompose:[ "top"; "w" ] rover);
  by_rule ~names:"run [0, 2)" "the same with w merged as one record" (fun () ->
      walk ~decompose:[ "top"; "w" ] ~one_record:"w" rover);
  let roff = walk ~decompose:[ "top"; "w" ] ~guard_rule:false rover in
  check
    (Printf.sprintf
       "the guard rule: without it, the review's overlap falls below the true longest path (%d < %d)" roff rt)
    (roff < rt);
  Printf.printf "GUARD-RULE run overlap: true %d, without the rule %d\n%!" rt roff;
  (* a gadget of the subtree named program would take the program body's runs in *)
  by_check "a subtree gadget named program" (fun () ->
      walk ~one_record:"r2"
        [
          "gadget program(cb):";
          "  measure Z q[0] -> c[cb]";
          "gadget r2(cb):";
          "  program(cb) @ id()";
          "program[q: 4, c: 100]:";
          "  r2(5) @ id()";
        ]);
  (* the same cut: planned as the exact walk is, the merge alone, at least the exact walk *)
  List.iter
    (fun (name, decompose) ->
      let kept = walk ~decompose ~one_record:"r" ~one_record_keep_cut:true s and plain = walk ~decompose s in
      check
        (Printf.sprintf "one-record: at least the exact walk of the same cut, %s (%d >= %d)" name kept plain)
        (kept >= plain))
    [ ("r walked", [ "top"; "r" ]); ("r a unit", [ "top" ]); ("one unit", []) ];
  Printf.printf
    "ONE-RECORD truth=%d exact=%d merged=%d (r a unit %d, one unit %d) without-b=%d beside=%d/%d \
     same-cut=%d/%d\n\
     %!"
    truth exact merged mid merged_unit broken m2 t2
    (walk ~decompose:[ "top"; "r" ] ~one_record:"r" ~one_record_keep_cut:true s)
    exact

let () =
  (* A run too large for one unit walks one loop level at a time: depth 1 gives one
     unit per row of a table write, depth 2 one per cell. *)
  let file =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "gadget g(n):";
           "  for 0 <= l < 3:";
           "    for 0 <= j < 4:";
           "      measure Z q[l] Z q[j+10] -> m[4·l+j]";
           "program[q: 20, c: 1]:";
           "  g(0) @ id()";
           "";
         ])
  in
  let units depth =
    let calls = ref [] in
    let split = if depth = 0 then [] else [ ("g", depth) ] in
    ignore
      (Qppm_plan.plan ~decompose:[ "g" ] ~split ~point:[]
         ~arrays:(fun _ _ -> None)
         ~unknown_tables:[] ~timed:[] file
         ~register:(fun _ (c : Qppm_plan.unit_call) _ ->
           calls := c.arguments :: !calls;
           [ { Layer_walk.tag = Unit_keys.id_tag; count = Gexpr.Lit 1 } ]));
    List.length (List.sort_uniq compare !calls)
  in
  check (Printf.sprintf "a run is one unit (got %d)" (units 0)) (units 0 = 1);
  check (Printf.sprintf "one loop level walked: a unit per row (got %d)" (units 1)) (units 1 = 3);
  check (Printf.sprintf "two loop levels walked: a unit per cell (got %d)" (units 2)) (units 2 = 12);

  (* `walk free-table-indices`: the census keys no index into an unavailable
     table, and counts every trip as the keyed census does. *)
  let file =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "gadget g(n):";
           "  for 0 <= l < 1000:";
           "    measure Z q[T[l]] -> m[l]";
           "program[q: 20, c: 1000]:";
           "  g(0) @ id()";
           "";
         ])
  in
  let m1 free =
    Option.value ~default:Z.zero
      (List.assoc_opt "M1"
         (Qppm_plan.census ~free_table_indices:free ~point:[]
            ~arrays:(fun _ _ -> None)
            ~unknown_tables:[ "T" ] file))
  in
  check
    (Printf.sprintf "free table indices: the census counts every trip (got %s)" (Z.to_string (m1 true)))
    (Z.equal (m1 true) (Z.of_int 1000));
  check "free table indices: the census equals the keyed census" (Z.equal (m1 true) (m1 false));
  (* A walked call placed by a shift moves every unit inside it, a nested
     placement added to its caller's (the textbook program's `@ shift(m)`). *)
  let file =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "gadget u(k):";
           "  measure Z q[k] -> m[0]";
           "gadget w(k):";
           "  u(k) @ id()";
           "  measure Z q[k+1] -> m[1]";
           "  u(k) @ shift(2)";
           "program[q: 20, c: 2]:";
           "  w(1) @ shift(5)";
           "";
         ])
  in
  let shifts = ref [] in
  ignore
    (Qppm_plan.plan ~decompose:[ "w" ] ~point:[]
       ~arrays:(fun _ _ -> None)
       ~unknown_tables:[] ~timed:[] file
       ~register:(fun key (c : Qppm_plan.unit_call) _ ->
         shifts := (key, c.shift) :: !shifts;
         [ { Layer_walk.tag = Unit_keys.id_tag; count = Gexpr.Lit 1 } ]));
  check "a shifted walked call moves its units"
    (List.sort compare !shifts
    = List.sort compare
        [ (Qppm_plan.Unit_gadget "u", 5); (Qppm_plan.Unit_gadget "u", 7); (Qppm_plan.Unit_segment 1, 5) ])

let () = finish "measurement layer"
