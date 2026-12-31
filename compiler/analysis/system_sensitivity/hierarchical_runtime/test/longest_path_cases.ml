(* What the longest path over a stage's units must respect: wires, records, bands and frames. *)

open Runtime_checks

let () =
  (* Independent units overlap: no barrier between them (longestPath). *)
  let lp = Unit_forms.create `Generate in
  let a = unit lp [ ev "g" [| 0 |] ] [ 10 ] and b = unit lp [ ev "g" [| 1 |] ] [ 5 ] in
  check "independent units overlap: 10, not 15" (path lp (seq [ charge a; charge b ]) = 10);
  let lp = Unit_forms.create `Generate in
  let a = unit lp [ ev "g" [| 0 |] ] [ 10 ] and b = unit lp [ ev "g" [| 0 |] ] [ 5 ] in
  check "dependent units do not: 15" (path lp (seq [ charge a; charge b ]) = 15);

  (* The two chains: asynchronous 11, not the 20 of synchronized layers
     (twoChain_longestPath). *)
  let lp = Unit_forms.create `Generate in
  let u = unit lp [ ev "a1" [| 0 |]; ev "a2" [| 0 |]; ev "b1" [| 1 |]; ev "b2" [| 1 |] ] [ 10; 1; 1; 10 ] in
  check "two chains in one unit: 11" (path lp (charge u) = 11);
  let lp = Unit_forms.create `Generate in
  let l1 = unit lp [ ev "a1" [| 0 |]; ev "b1" [| 1 |] ] [ 10; 1 ]
  and l2 = unit lp [ ev "a2" [| 0 |]; ev "b2" [| 1 |] ] [ 1; 10 ] in
  check "the same chains as two layer units, without barriers: 11"
    (path lp (seq [ charge l1; charge l2 ]) = 11);

  (* A zero-duration event still orders its successors (zero_duration_keeps_order). *)
  let lp = Unit_forms.create `Generate in
  let u = unit lp [ ev "a" [| 0 |]; ev "cx" [| 0; 1 |]; ev "b" [| 1 |] ] [ 7; 0; 3 ] in
  check "a free CX carries the dependency: 10" (path lp (charge u) = 10);

  (* Static branches reserve both alternatives (static_branch_worst_case). *)
  let lp = Unit_forms.create `Generate in
  let m = unit lp [ ev ~writes:[| 9 |] "m" [| 0 |] ] [ 0 ] in
  let cheap = unit lp [ ev ~reads:[| 9 |] "cheap" [| 1 |] ] [ 1 ]
  and costly = unit lp [ ev ~reads:[| 9 |] "costly" [| 2 |] ] [ 100 ] in
  let v = path lp (seq [ charge m; Layer_walk.Plan_envelope (charge cheap, charge costly) ]) in
  check (Printf.sprintf "the worse alternative counts: 100, not 1 (got %d)" v) (v = 100);

  (* A record read in a later unit waits for its writer (its write mark). *)
  let lp = Unit_forms.create `Generate in
  let w = unit lp [ ev ~writes:[| 3 |] "measure" [| 0 |] ] [ 5 ]
  and r = unit lp [ ev ~reads:[| 3 |] "guard" [| 7 |] ] [ 2 ] in
  check "a guard in a later unit waits for the measurement: 7" (path lp (seq [ charge w; charge r ]) = 7);

  (* Every reader of a record waits for an earlier unit's writer, even after a
     reader of the same record in its own unit; a writer waits for earlier
     readers (depsOK_append_frontier). *)
  let lp = Unit_forms.create `Generate in
  let w = unit lp [ ev ~writes:[| 3 |] "measure" [| 0 |] ] [ 5 ]
  and rr = unit lp [ ev ~reads:[| 3 |] "guard" [| 7 |]; ev ~reads:[| 3 |] "guard" [| 8 |] ] [ 0; 1 ] in
  check "a second reader waits for the write: 6" (path lp (seq [ charge w; charge rr ]) = 6);
  let lp = Unit_forms.create `Generate in
  let r = unit lp [ ev ~reads:[| 3 |] "read" [| 0 |] ] [ 5 ]
  and rw = unit lp [ ev ~reads:[| 3 |] "read" [| 7 |]; ev ~writes:[| 3 |] "overwrite" [| 8 |] ] [ 0; 1 ] in
  check "a writer after a local reader waits for the earlier reader: 6"
    (path lp (seq [ charge r; charge rw ]) = 6);

  (* Marks are per record: units on different records and wires overlap, and
     a reader waits only for its own record's writer (depsOK_append_frontier). *)
  let lp = Unit_forms.create `Generate in
  let a = unit lp [ ev ~writes:[| 1 |] "measure" [| 0 |] ] [ 10 ]
  and b = unit lp [ ev ~writes:[| 2 |] "measure" [| 1 |] ] [ 5 ] in
  check "writers of two records overlap: 10, not 15" (path lp (seq [ charge a; charge b ]) = 10);
  let lp = Unit_forms.create `Generate in
  let a = unit lp [ ev ~writes:[| 1 |] "measure" [| 0 |] ] [ 10 ]
  and b = unit lp [ ev ~writes:[| 2 |] "measure" [| 1 |] ] [ 3 ]
  and r = unit lp [ ev ~reads:[| 2 |] "guard" [| 2 |] ] [ 20 ] in
  check "a reader waits for its record's writer only: 23, not 30"
    (path lp (seq [ charge a; charge b; charge r ]) = 23);

  (* A record of a walked gadget's frame is fresh at each call of it, and
     orders the units of one call. *)
  let lp = Unit_forms.create `Generate in
  let framed r = if r = 5 then Unit_forms.Frame ("X", 5) else Unit_forms.Program r in
  let a = unit lp ~record_id:framed [ ev ~writes:[| 5 |] "measure" [| 0 |] ] [ 10 ]
  and b = unit lp ~record_id:framed [ ev ~writes:[| 5 |] "measure" [| 1 |] ] [ 10 ]
  and c = unit lp ~record_id:framed [ ev ~reads:[| 5 |] "guard" [| 2 |] ] [ 1 ] in
  check "two calls of a gadget have their own frames: 10, not 20"
    (path lp (seq [ Layer_walk.Plan_shared (1, charge a); Layer_walk.Plan_shared (2, charge b) ]) = 10);
  check "one call's units are ordered by its frame: 11"
    (path lp (Layer_walk.Plan_shared (3, seq [ charge a; charge c ])) = 11);

  (* A run of consecutive records of a frame is one record: a read of one of
     them waits for the run's last write, and another call's run is its own. *)
  let lp = Unit_forms.create `Generate in
  let run r =
    if r = 1 || r = 2 then Unit_forms.Run ("X", 0, 0, 2)
    else if r = 3 then Unit_forms.Run ("X", 0, 1, 2)
    else Unit_forms.Program r
  in
  let w =
    unit lp ~record_id:run
      [ ev ~writes:[| 1 |] "measure" [| 0 |]; ev ~writes:[| 2 |] "measure" [| 1 |] ]
      [ 10; 1 ]
  and r = unit lp ~record_id:run [ ev ~reads:[| 3 |] "guard" [| 2 |] ] [ 1 ] in
  check "a read of a run's record waits for the run: 11"
    (path lp (Layer_walk.Plan_shared (1, seq [ charge w; charge r ])) = 11);
  check "another call's run is its own: 10"
    (path lp (seq [ Layer_walk.Plan_shared (2, charge w); Layer_walk.Plan_shared (3, charge r) ]) = 10);

  (* A gadget that calls itself. The call starts the gadget's frame afresh, so a plan in
     which the outer call uses a record of the frame on both sides of it, one use a write, is
     refused (Frame_checks.check_frames): the later use would not wait for the earlier one. A
     record on one side of the call only is accepted, and so is a call inside that uses no
     record of the frame (it starts nothing afresh). *)
  let crossed ?(first = true) ?(second = false) name f =
    match f () with
    | (_ : int) ->
        incr failures;
        Printf.printf "FAIL %s: accepted\n%!" name
    | exception Frame_checks.Frame_crossed c ->
        check
          (name ^ ": the gadget and its two uses")
          (c.gadget = "X" && c.first.write = first && c.second.write = second)
  in
  let lp = Unit_forms.create `Generate in
  let framed r = if r >= 5 then Unit_forms.Frame ("X", r) else Unit_forms.Program r in
  let w5 = unit lp ~record_id:framed [ ev ~writes:[| 5 |] "measure" [| 0 |] ] [ 10 ]
  and r5 = unit lp ~record_id:framed [ ev ~reads:[| 5 |] "guard" [| 2 |] ] [ 1 ]
  and g5 = unit lp ~record_id:framed [ ev ~reads:[| 5 |] "guard" [||] ] [ 0 ]
  and w6 = unit lp ~record_id:framed [ ev ~writes:[| 6 |] "measure" [| 1 |] ] [ 3 ]
  and r6 = unit lp ~record_id:framed [ ev ~reads:[| 6 |] "guard" [| 3 |] ] [ 1 ]
  and plain = unit lp [ ev "g" [| 4 |] ] [ 5 ] in
  let inner k = Layer_walk.Plan_shared (k, seq [ charge w6; charge r6 ]) in
  crossed "a record written before the gadget's call of itself and read after it" (fun () ->
      path lp (Layer_walk.Plan_shared (10, seq [ charge w5; inner 11; charge r5 ])));
  crossed ~first:false ~second:true "a record read before the call and written after it" (fun () ->
      path lp (Layer_walk.Plan_shared (12, seq [ charge r5; inner 13; charge w5 ])));
  crossed ~second:true "a record written on both sides of the call" (fun () ->
      path lp (Layer_walk.Plan_shared (14, seq [ charge w5; inner 15; charge w5 ])));
  (* the checker refuses the plan as the generator does, before it reads a certificate *)
  let checker = Unit_forms.create `Check in
  let cw = unit checker ~record_id:framed [ ev ~writes:[| 5 |] "measure" [| 0 |] ] [ 10 ]
  and cr = unit checker ~record_id:framed [ ev ~reads:[| 5 |] "guard" [| 2 |] ] [ 1 ]
  and cx = unit checker ~record_id:framed [ ev ~writes:[| 6 |] "measure" [| 1 |] ] [ 3 ] in
  crossed "a record written before the call and read after it, in the checker" (fun () ->
      path checker
        (Layer_walk.Plan_shared (1, seq [ charge cw; Layer_walk.Plan_shared (2, charge cx); charge cr ])));
  check "each record on one side of the call: 11"
    (path lp (Layer_walk.Plan_shared (16, seq [ charge w5; charge r5; inner 17; charge w6; charge r6 ])) = 11);
  check "a call inside that uses no record of the frame: 11"
    (path lp
       (Layer_walk.Plan_shared (18, seq [ charge w5; Layer_walk.Plan_shared (19, charge plain); charge r5 ]))
    = 11);
  (* the gadget's call of itself inside a call of another gadget *)
  let other r = if r = 7 then Unit_forms.Frame ("Y", 7) else Unit_forms.Program r in
  let y = unit lp ~record_id:other [ ev ~writes:[| 7 |] "measure" [| 5 |] ] [ 2 ] in
  crossed "the call of the gadget itself inside a call of another gadget" (fun () ->
      path lp
        (Layer_walk.Plan_shared
           (20, seq [ charge w5; Layer_walk.Plan_shared (21, seq [ charge y; inner 22 ]); charge r5 ])));
  (* a guard on a record of the frame, around the call or after it: what is under the guard
     reads the record *)
  let guard iid = Layer_walk.Plan_charges [ (Unit_keys.guard_tag, Z.of_int iid) ] in
  crossed "a guard around the call on a record written before it" (fun () ->
      path lp (Layer_walk.Plan_shared (23, seq [ charge w5; Layer_walk.Plan_envelope (guard g5, inner 24) ])));
  crossed "a guard after the call on a record written before it" (fun () ->
      path lp
        (Layer_walk.Plan_shared
           (25, seq [ charge w5; inner 26; Layer_walk.Plan_envelope (guard g5, charge plain) ])));
  (* two runs of one register that meet are one record to the walk *)
  let lp = Unit_forms.create `Generate in
  let run r =
    match r with
    | 1 | 2 -> Unit_forms.Run ("X", 0, 0, 2)
    | 3 -> Unit_forms.Run ("X", 0, 1, 2)
    | 4 -> Unit_forms.Run ("X", 0, 2, 3)
    | 5 -> Unit_forms.Run ("X", 0, 7, 8)
    | _ -> Unit_forms.Program r
  in
  let w =
    unit lp ~record_id:run
      [ ev ~writes:[| 1 |] "measure" [| 0 |]; ev ~writes:[| 2 |] "measure" [| 1 |] ]
      [ 10; 1 ]
  and r = unit lp ~record_id:run [ ev ~reads:[| 3 |] "guard" [| 2 |] ] [ 1 ]
  and beside =
    unit lp ~record_id:run
      [ ev ~writes:[| 4 |] "measure" [| 3 |]; ev ~reads:[| 4 |] "guard" [| 3 |] ]
      [ 1; 1 ]
  and x = unit lp ~record_id:run [ ev ~writes:[| 5 |] "measure" [| 4 |] ] [ 1 ] in
  let inner k = Layer_walk.Plan_shared (k, charge x) in
  crossed "a run written before the call and a run that meets it read after" (fun () ->
      path lp (Layer_walk.Plan_shared (1, seq [ charge w; inner 2; charge r ])));
  check "a run beside it after the call: 11"
    (path lp (Layer_walk.Plan_shared (3, seq [ charge w; charge r; inner 4; charge beside ])) = 11);
  (* bands: only a write before the call and a read after it; in a loop the read of the
     third trip comes after the second trip's call, and the first trip's write before it *)
  let lp = Unit_forms.create `Generate in
  let band r =
    match r with
    | 1 -> Unit_forms.Band_write ("X", 0, 0, 10)
    | 2 -> Unit_forms.Band_read ("X", 0, 5, 7)
    | 3 -> Unit_forms.Band_write ("X", 0, 20, 30)
    | 4 -> Unit_forms.Band_read ("X", 0, 20, 22)
    | _ -> Unit_forms.Program r
  in
  let w = unit lp ~record_id:band [ ev ~writes:[| 1 |] "merge" [| 0 |] ] [ 10 ]
  and r = unit lp ~record_id:band [ ev ~reads:[| 2 |] "frame" [| 1 |] ] [ 1 ]
  and w' = unit lp ~record_id:band [ ev ~writes:[| 3 |] "merge" [| 2 |] ] [ 3 ]
  and r' = unit lp ~record_id:band [ ev ~reads:[| 4 |] "frame" [| 3 |] ] [ 1 ] in
  let inner k = Layer_walk.Plan_shared (k, seq [ charge w'; charge r' ]) in
  crossed "the bits of a band written before the call and read after it" (fun () ->
      path lp (Layer_walk.Plan_shared (1, seq [ charge w; inner 2; charge r ])));
  check "a band read before the call and written after it: 10"
    (path lp (Layer_walk.Plan_shared (3, seq [ charge r; inner 4; charge w ])) = 10);
  let trip k = seq [ charge r; inner k; charge w ] in
  let two = path lp (Layer_walk.Plan_shared (5, Layer_walk.Plan_repeat (Z.of_int 2, trip 6))) in
  check
    (Printf.sprintf
       "two trips of read, call, write: each read follows its write with no call between: 20 (got %d)" two)
    (two = 20);
  crossed "three trips of read, call, write" (fun () ->
      path lp (Layer_walk.Plan_shared (7, Layer_walk.Plan_repeat (Z.of_int 3, trip 8))));

  (* Past the shared memo's budget the tables of the deepest calls go first: a
     call repeated around many distinct inner calls whose entries fill the memo
     is still found again (the textbook program's 4,096 multiplications, each
     around 10^4 inner calls). Restarting every table would drop the repeated
     call's entry each time it is added, and every call would be walked anew. *)
  let lp = Unit_forms.create `Generate in
  let inner =
    List.init 60 (fun k -> Layer_walk.Plan_shared (k + 1, charge (unit lp [ ev "g" [| 0; 1 |] ] [ 5 ])))
  in
  let outer = Layer_walk.Plan_shared (1000, seq inner) in
  Unix.putenv "FORMALRV_HRS_SHARED_MEMO_INTS" "242";
  let t = path lp (seq (List.init 8 (fun _ -> outer))) in
  Unix.putenv "FORMALRV_HRS_SHARED_MEMO_INTS" "100000000";
  check
    (Printf.sprintf "a repeated call survives a full shared memo (%d, %d shared hits)" t
       lp.Unit_forms.shared_hits)
    (t = 2400 && lp.Unit_forms.shared_hits > 0);

  (* The frame record of a wire moves with the wire. *)
  let lp = Unit_forms.create `Generate in
  let wire_frame r = Unit_forms.Wire_frame r in
  let u = unit lp ~record_id:wire_frame [ ev ~writes:[| 0 |] "frame" [| 0 |] ] [ 10 ] in
  let r = unit lp ~record_id:wire_frame [ ev ~reads:[| 1 |] "settle" [| 5 |] ] [ 1 ] in
  check "a translated unit writes its own wire's frame record: 11"
    (path lp (seq [ charge u; charge (Unit_forms.translate lp u 1); charge r ]) = 11);

  (* A record only read by a repeated body still lets its cycles recur. *)
  let lp = Unit_forms.create `Generate in
  let w = unit lp [ ev ~writes:[| 1 |] "measure" [| 0 |] ] [ 5 ]
  and g = unit lp [ ev ~reads:[| 1 |] "guard" [| 1 |] ] [ 3 ] in
  check "10^9 guarded repetitions skipped exactly"
    (path lp (seq [ charge w; Layer_walk.Plan_repeat (Z.of_int 1_000_000_000, charge g) ]) = 3_000_000_005);

  (* Bands: a write is a fresh value and waits for nothing; a read waits for
     every write of the bits it reads in earlier units of the same call. *)
  let band r =
    match r with
    | 1 -> Unit_forms.Band_write ("X", 0, 0, 10)
    | 2 -> Unit_forms.Band_read ("X", 0, 5, 7)
    | 3 -> Unit_forms.Band_write ("X", 0, 20, 30)
    | 4 -> Unit_forms.Band_read ("X", 0, 0, 10)
    | 5 -> Unit_forms.Band_read ("X", 0, 40, 42)
    | _ -> Unit_forms.Program r
  in
  let lp = Unit_forms.create `Generate in
  let a = unit lp ~record_id:band [ ev ~writes:[| 1 |] "merge" [| 0 |] ] [ 10 ]
  and b = unit lp ~record_id:band [ ev ~reads:[| 2 |] "frame" [| 1 |] ] [ 1 ]
  and c = unit lp ~record_id:band [ ev ~writes:[| 3 |] "merge" [| 2 |] ] [ 3 ]
  and d = unit lp ~record_id:band [ ev ~writes:[| 1 |] "merge" [| 3 |] ] [ 2 ]
  and e = unit lp ~record_id:band [ ev ~reads:[| 4 |] "frame" [| 4 |] ] [ 1 ]
  and f = unit lp ~record_id:band [ ev ~reads:[| 5 |] "frame" [| 5 |] ] [ 1 ] in
  check "a read of part of a band waits for its write: 11"
    (path lp (Layer_walk.Plan_shared (1, seq [ charge a; charge b ])) = 11);
  check "writes of two bands overlap: 10"
    (path lp (Layer_walk.Plan_shared (2, seq [ charge a; charge c ])) = 10);
  check "a read waits for every earlier writer of its bits: 11"
    (path lp (Layer_walk.Plan_shared (3, seq [ charge a; charge d; charge e ])) = 11);
  check "bits never written order nothing: 10"
    (path lp (Layer_walk.Plan_shared (4, seq [ charge a; charge f ])) = 10);
  check "another call's bands are its own: 10"
    (path lp (seq [ Layer_walk.Plan_shared (5, charge a); Layer_walk.Plan_shared (6, charge e) ]) = 10);
  let g = unit lp ~record_id:band [ ev ~reads:[| 2 |] "frame" [| 1 |] ] [ 3 ] in
  let w = unit lp ~record_id:band [ ev ~writes:[| 1 |] "merge" [| 0 |] ] [ 5 ] in
  check "10^9 band reads after a write skipped exactly"
    (path lp
       (Layer_walk.Plan_shared (7, seq [ charge w; Layer_walk.Plan_repeat (Z.of_int 1_000_000_000, charge g) ]))
    = 3_000_000_005)

let () =
  (* A known over-approximation, pinned: the lagging-wire rule. A unit whose wires are
     ready more than its own length apart starts its early wire at the late one less that
     length, so the early wire leaves the unit later than its events need (here at 91 and
     not at 1), and a later unit on that wire alone ends at 121 where the events allow 110. *)
  let lp = Unit_forms.create `Generate in
  let before = unit lp [ ev "g" [| 1 |] ] [ 100 ]
  and split = unit lp [ ev "g" [| 0 |]; ev "g" [| 1 |] ] [ 1; 10 ]
  and after = unit lp [ ev "g" [| 0 |] ] [ 30 ] in
  check "the lagging-wire rule delays a wire's release: 121"
    (path lp (seq [ charge before; charge split; charge after ]) = 121);

  refuses "two records of one unit named alike" (fun () ->
      unit (Unit_forms.create `Generate)
        ~record_id:(fun _ -> Unit_forms.Program 0)
        [ ev ~writes:[| 1 |] "a" [| 0 |]; ev ~writes:[| 2 |] "b" [| 1 |] ]
        [ 1; 1 ])

let () = finish "longest path"
