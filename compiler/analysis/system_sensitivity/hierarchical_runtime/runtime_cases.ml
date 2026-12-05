(* Regressions of the longest-path checker: what a stage's runtime must
   respect, and what may not pass. Each case names the Lean statement it
   mirrors (FormalRV/Resource/Runtime). *)
open Formalrv_compile

let failures = ref 0
let check name cond = if not cond then (incr failures; Printf.printf "FAIL %s\n%!" name)
let refuses name f = match f () with
  | _ -> incr failures; Printf.printf "FAIL %s: accepted\n%!" name
  | exception Invalid_argument _ -> ()

let ev ?(reads=[||]) ?(writes=[||]) gate quantum : Source_events.event =
  { gate; quantum; reads; writes; service=0 }

(* A stage of units: each unit is (events, durations); the plan runs them in
   order. Returns the longest path. *)
let unit lp ?(is_local=fun _ -> false) ?record_id events durations =
  Longest_path.register ?record_id lp ~label:"u" ~durations:(Array.of_list durations) ~is_local (Array.of_list events)
let charge iid = Layer_walk.Plan_charges [Unit_keys.id_tag,Z.of_int iid]
let seq = function
  | [] -> Layer_walk.Plan_empty
  | p::ps -> List.fold_left (fun a b -> Layer_walk.Plan_seq (a,b)) p ps
let path lp plan = fst (Longest_path.run lp plan)

let () =
  (* Independent units overlap: no barrier between them (longestPath). *)
  let lp=Longest_path.create `Generate in
  let a=unit lp [ev "g" [|0|]] [10] and b=unit lp [ev "g" [|1|]] [5] in
  check "independent units overlap: 10, not 15" (path lp (seq [charge a;charge b])=10);
  let lp=Longest_path.create `Generate in
  let a=unit lp [ev "g" [|0|]] [10] and b=unit lp [ev "g" [|0|]] [5] in
  check "dependent units do not: 15" (path lp (seq [charge a;charge b])=15);

  (* The two chains: asynchronous 11, not the 20 of synchronized layers
     (twoChain_longestPath). *)
  let lp=Longest_path.create `Generate in
  let u=unit lp [ev "a1" [|0|];ev "a2" [|0|];ev "b1" [|1|];ev "b2" [|1|]] [10;1;1;10] in
  check "two chains in one unit: 11" (path lp (charge u)=11);
  let lp=Longest_path.create `Generate in
  let l1=unit lp [ev "a1" [|0|];ev "b1" [|1|]] [10;1] and l2=unit lp [ev "a2" [|0|];ev "b2" [|1|]] [1;10] in
  check "the same chains as two layer units, without barriers: 11" (path lp (seq [charge l1;charge l2])=11);

  (* A zero-duration event still orders its successors (zero_duration_keeps_order). *)
  let lp=Longest_path.create `Generate in
  let u=unit lp [ev "a" [|0|];ev "cx" [|0;1|];ev "b" [|1|]] [7;0;3] in
  check "a free CX carries the dependency: 10" (path lp (charge u)=10);

  (* Static branches reserve both alternatives (static_branch_worst_case). *)
  let lp=Longest_path.create `Generate in
  let m=unit lp [ev ~writes:[|9|] "m" [|0|]] [0] in
  let cheap=unit lp [ev ~reads:[|9|] "cheap" [|1|]] [1] and costly=unit lp [ev ~reads:[|9|] "costly" [|2|]] [100] in
  let v=path lp (seq [charge m;Layer_walk.Plan_envelope (charge cheap,charge costly)]) in
  check (Printf.sprintf "the worse alternative counts: 100, not 1 (got %d)" v) (v=100);

  (* A record read in a later unit waits for its writer (its write mark). *)
  let lp=Longest_path.create `Generate in
  let w=unit lp [ev ~writes:[|3|] "measure" [|0|]] [5] and r=unit lp [ev ~reads:[|3|] "guard" [|7|]] [2] in
  check "a guard in a later unit waits for the measurement: 7" (path lp (seq [charge w;charge r])=7);

  (* Every reader of a record waits for an earlier unit's writer, even after a
     reader of the same record in its own unit; a writer waits for earlier
     readers (depsOK_append_frontier). *)
  let lp=Longest_path.create `Generate in
  let w=unit lp [ev ~writes:[|3|] "measure" [|0|]] [5]
  and rr=unit lp [ev ~reads:[|3|] "guard" [|7|];ev ~reads:[|3|] "guard" [|8|]] [0;1] in
  check "a second reader waits for the write: 6" (path lp (seq [charge w;charge rr])=6);
  let lp=Longest_path.create `Generate in
  let r=unit lp [ev ~reads:[|3|] "read" [|0|]] [5]
  and rw=unit lp [ev ~reads:[|3|] "read" [|7|];ev ~writes:[|3|] "overwrite" [|8|]] [0;1] in
  check "a writer after a local reader waits for the earlier reader: 6" (path lp (seq [charge r;charge rw])=6);

  (* Marks are per record: units on different records and wires overlap, and
     a reader waits only for its own record's writer (depsOK_append_frontier). *)
  let lp=Longest_path.create `Generate in
  let a=unit lp [ev ~writes:[|1|] "measure" [|0|]] [10] and b=unit lp [ev ~writes:[|2|] "measure" [|1|]] [5] in
  check "writers of two records overlap: 10, not 15" (path lp (seq [charge a;charge b])=10);
  let lp=Longest_path.create `Generate in
  let a=unit lp [ev ~writes:[|1|] "measure" [|0|]] [10] and b=unit lp [ev ~writes:[|2|] "measure" [|1|]] [3]
  and r=unit lp [ev ~reads:[|2|] "guard" [|2|]] [20] in
  check "a reader waits for its record's writer only: 23, not 30" (path lp (seq [charge a;charge b;charge r])=23);

  (* A record of a walked gadget's frame is fresh at each call of it, and
     orders the units of one call. *)
  let lp=Longest_path.create `Generate in
  let framed r = if r=5 then Longest_path.Frame ("X",5) else Longest_path.Program r in
  let a=unit lp ~record_id:framed [ev ~writes:[|5|] "measure" [|0|]] [10]
  and b=unit lp ~record_id:framed [ev ~writes:[|5|] "measure" [|1|]] [10]
  and c=unit lp ~record_id:framed [ev ~reads:[|5|] "guard" [|2|]] [1] in
  check "two calls of a gadget have their own frames: 10, not 20"
    (path lp (seq [Layer_walk.Plan_shared (1,charge a);Layer_walk.Plan_shared (2,charge b)])=10);
  check "one call's units are ordered by its frame: 11"
    (path lp (Layer_walk.Plan_shared (3,seq [charge a;charge c]))=11);

  (* A run of consecutive records of a frame is one record: a read of one of
     them waits for the run's last write, and another call's run is its own. *)
  let lp=Longest_path.create `Generate in
  let run r = if r=1 || r=2 then Longest_path.Run ("X",0,0,2) else if r=3 then Longest_path.Run ("X",0,1,2)
    else Longest_path.Program r in
  let w=unit lp ~record_id:run [ev ~writes:[|1|] "measure" [|0|];ev ~writes:[|2|] "measure" [|1|]] [10;1]
  and r=unit lp ~record_id:run [ev ~reads:[|3|] "guard" [|2|]] [1] in
  check "a read of a run's record waits for the run: 11"
    (path lp (Layer_walk.Plan_shared (1,seq [charge w;charge r]))=11);
  check "another call's run is its own: 10"
    (path lp (seq [Layer_walk.Plan_shared (2,charge w);Layer_walk.Plan_shared (3,charge r)])=10);

  (* A gadget that calls itself. The call starts the gadget's frame afresh, so a plan in
     which the outer call uses a record of the frame on both sides of it, one use a write, is
     refused (Longest_path.check_frames): the later use would not wait for the earlier one. A
     record on one side of the call only is accepted, and so is a call inside that uses no
     record of the frame (it starts nothing afresh). *)
  let crossed ?(first=true) ?(second=false) name f = match f () with
    | (_ : int) -> incr failures; Printf.printf "FAIL %s: accepted\n%!" name
    | exception Longest_path.Frame_crossed c ->
        check (name^": the gadget and its two uses") (c.gadget="X" && c.first.write=first && c.second.write=second) in
  let lp=Longest_path.create `Generate in
  let framed r = if r >= 5 then Longest_path.Frame ("X",r) else Longest_path.Program r in
  let w5=unit lp ~record_id:framed [ev ~writes:[|5|] "measure" [|0|]] [10]
  and r5=unit lp ~record_id:framed [ev ~reads:[|5|] "guard" [|2|]] [1]
  and g5=unit lp ~record_id:framed [ev ~reads:[|5|] "guard" [||]] [0]
  and w6=unit lp ~record_id:framed [ev ~writes:[|6|] "measure" [|1|]] [3]
  and r6=unit lp ~record_id:framed [ev ~reads:[|6|] "guard" [|3|]] [1]
  and plain=unit lp [ev "g" [|4|]] [5] in
  let inner k = Layer_walk.Plan_shared (k,seq [charge w6;charge r6]) in
  crossed "a record written before the gadget's call of itself and read after it"
    (fun () -> path lp (Layer_walk.Plan_shared (10,seq [charge w5;inner 11;charge r5])));
  crossed ~first:false ~second:true "a record read before the call and written after it"
    (fun () -> path lp (Layer_walk.Plan_shared (12,seq [charge r5;inner 13;charge w5])));
  crossed ~second:true "a record written on both sides of the call"
    (fun () -> path lp (Layer_walk.Plan_shared (14,seq [charge w5;inner 15;charge w5])));
  (* the checker refuses the plan as the generator does, before it reads a certificate *)
  let checker=Longest_path.create `Check in
  let cw=unit checker ~record_id:framed [ev ~writes:[|5|] "measure" [|0|]] [10]
  and cr=unit checker ~record_id:framed [ev ~reads:[|5|] "guard" [|2|]] [1]
  and cx=unit checker ~record_id:framed [ev ~writes:[|6|] "measure" [|1|]] [3] in
  crossed "a record written before the call and read after it, in the checker"
    (fun () -> path checker (Layer_walk.Plan_shared (1,seq [charge cw;Layer_walk.Plan_shared (2,charge cx);charge cr])));
  check "each record on one side of the call: 11"
    (path lp (Layer_walk.Plan_shared (16,seq [charge w5;charge r5;inner 17;charge w6;charge r6]))=11);
  check "a call inside that uses no record of the frame: 11"
    (path lp (Layer_walk.Plan_shared (18,seq [charge w5;Layer_walk.Plan_shared (19,charge plain);charge r5]))=11);
  (* the gadget's call of itself inside a call of another gadget *)
  let other r = if r=7 then Longest_path.Frame ("Y",7) else Longest_path.Program r in
  let y=unit lp ~record_id:other [ev ~writes:[|7|] "measure" [|5|]] [2] in
  crossed "the call of the gadget itself inside a call of another gadget"
    (fun () -> path lp (Layer_walk.Plan_shared (20,seq [charge w5;Layer_walk.Plan_shared (21,seq [charge y;inner 22]);charge r5])));
  (* a guard on a record of the frame, around the call or after it: what is under the guard
     reads the record *)
  let guard iid = Layer_walk.Plan_charges [Unit_keys.guard_tag,Z.of_int iid] in
  crossed "a guard around the call on a record written before it"
    (fun () -> path lp (Layer_walk.Plan_shared (23,seq [charge w5;Layer_walk.Plan_envelope (guard g5,inner 24)])));
  crossed "a guard after the call on a record written before it"
    (fun () -> path lp (Layer_walk.Plan_shared (25,seq [charge w5;inner 26;Layer_walk.Plan_envelope (guard g5,charge plain)])));
  (* two runs of one register that meet are one record to the walk *)
  let lp=Longest_path.create `Generate in
  let run r = match r with
    | 1 | 2 -> Longest_path.Run ("X",0,0,2) | 3 -> Longest_path.Run ("X",0,1,2)
    | 4 -> Longest_path.Run ("X",0,2,3) | 5 -> Longest_path.Run ("X",0,7,8) | _ -> Longest_path.Program r in
  let w=unit lp ~record_id:run [ev ~writes:[|1|] "measure" [|0|];ev ~writes:[|2|] "measure" [|1|]] [10;1]
  and r=unit lp ~record_id:run [ev ~reads:[|3|] "guard" [|2|]] [1]
  and beside=unit lp ~record_id:run [ev ~writes:[|4|] "measure" [|3|];ev ~reads:[|4|] "guard" [|3|]] [1;1]
  and x=unit lp ~record_id:run [ev ~writes:[|5|] "measure" [|4|]] [1] in
  let inner k = Layer_walk.Plan_shared (k,charge x) in
  crossed "a run written before the call and a run that meets it read after"
    (fun () -> path lp (Layer_walk.Plan_shared (1,seq [charge w;inner 2;charge r])));
  check "a run beside it after the call: 11"
    (path lp (Layer_walk.Plan_shared (3,seq [charge w;charge r;inner 4;charge beside]))=11);
  (* bands: only a write before the call and a read after it; in a loop the read of the
     third trip comes after the second trip's call, and the first trip's write before it *)
  let lp=Longest_path.create `Generate in
  let band r = match r with
    | 1 -> Longest_path.Band_write ("X",0,0,10) | 2 -> Longest_path.Band_read ("X",0,5,7)
    | 3 -> Longest_path.Band_write ("X",0,20,30) | 4 -> Longest_path.Band_read ("X",0,20,22) | _ -> Longest_path.Program r in
  let w=unit lp ~record_id:band [ev ~writes:[|1|] "merge" [|0|]] [10]
  and r=unit lp ~record_id:band [ev ~reads:[|2|] "frame" [|1|]] [1]
  and w'=unit lp ~record_id:band [ev ~writes:[|3|] "merge" [|2|]] [3]
  and r'=unit lp ~record_id:band [ev ~reads:[|4|] "frame" [|3|]] [1] in
  let inner k = Layer_walk.Plan_shared (k,seq [charge w';charge r']) in
  crossed "the bits of a band written before the call and read after it"
    (fun () -> path lp (Layer_walk.Plan_shared (1,seq [charge w;inner 2;charge r])));
  check "a band read before the call and written after it: 10"
    (path lp (Layer_walk.Plan_shared (3,seq [charge r;inner 4;charge w]))=10);
  let trip k = seq [charge r;inner k;charge w] in
  let two=path lp (Layer_walk.Plan_shared (5,Layer_walk.Plan_repeat (Z.of_int 2,trip 6))) in
  check (Printf.sprintf "two trips of read, call, write: each read follows its write with no call between: 20 (got %d)" two)
    (two=20);
  crossed "three trips of read, call, write"
    (fun () -> path lp (Layer_walk.Plan_shared (7,Layer_walk.Plan_repeat (Z.of_int 3,trip 8))));

  (* Past the shared memo's budget the tables of the deepest calls go first: a
     call repeated around many distinct inner calls whose entries fill the memo
     is still found again (the textbook program's 4,096 multiplications, each
     around 10^4 inner calls). Restarting every table dropped the repeated
     call's entry each time it was added, and every call was walked anew. *)
  let lp=Longest_path.create `Generate in
  let inner=List.init 60 (fun k -> Layer_walk.Plan_shared (k+1,charge (unit lp [ev "g" [|0;1|]] [5]))) in
  let outer=Layer_walk.Plan_shared (1000,seq inner) in
  Unix.putenv "FORMALRV_HRS_SHARED_MEMO_INTS" "242";
  let t=path lp (seq (List.init 8 (fun _ -> outer))) in
  Unix.putenv "FORMALRV_HRS_SHARED_MEMO_INTS" "100000000";
  check (Printf.sprintf "a repeated call survives a full shared memo (%d, %d shared hits)" t lp.Longest_path.shared_hits)
    (t=2400 && lp.Longest_path.shared_hits>0);

  (* The frame record of a wire moves with the wire. *)
  let lp=Longest_path.create `Generate in
  let wire_frame r = Longest_path.Wire_frame r in
  let u=unit lp ~record_id:wire_frame [ev ~writes:[|0|] "frame" [|0|]] [10] in
  let r=unit lp ~record_id:wire_frame [ev ~reads:[|1|] "settle" [|5|]] [1] in
  check "a translated unit writes its own wire's frame record: 11"
    (path lp (seq [charge u;charge (Longest_path.translate lp u 1);charge r])=11);

  (* A record only read by a repeated body still lets its cycles recur. *)
  let lp=Longest_path.create `Generate in
  let w=unit lp [ev ~writes:[|1|] "measure" [|0|]] [5] and g=unit lp [ev ~reads:[|1|] "guard" [|1|]] [3] in
  check "10^9 guarded repetitions skipped exactly"
    (path lp (seq [charge w;Layer_walk.Plan_repeat (Z.of_int 1_000_000_000,charge g)])=3_000_000_005);

  (* Bands: a write is a fresh value and waits for nothing; a read waits for
     every write of the bits it reads in earlier units of the same call. *)
  let band r = match r with
    | 1 -> Longest_path.Band_write ("X",0,0,10) | 2 -> Longest_path.Band_read ("X",0,5,7)
    | 3 -> Longest_path.Band_write ("X",0,20,30) | 4 -> Longest_path.Band_read ("X",0,0,10)
    | 5 -> Longest_path.Band_read ("X",0,40,42) | _ -> Longest_path.Program r in
  let lp=Longest_path.create `Generate in
  let a=unit lp ~record_id:band [ev ~writes:[|1|] "merge" [|0|]] [10]
  and b=unit lp ~record_id:band [ev ~reads:[|2|] "frame" [|1|]] [1]
  and c=unit lp ~record_id:band [ev ~writes:[|3|] "merge" [|2|]] [3]
  and d=unit lp ~record_id:band [ev ~writes:[|1|] "merge" [|3|]] [2]
  and e=unit lp ~record_id:band [ev ~reads:[|4|] "frame" [|4|]] [1]
  and f=unit lp ~record_id:band [ev ~reads:[|5|] "frame" [|5|]] [1] in
  check "a read of part of a band waits for its write: 11"
    (path lp (Layer_walk.Plan_shared (1,seq [charge a;charge b]))=11);
  check "writes of two bands overlap: 10" (path lp (Layer_walk.Plan_shared (2,seq [charge a;charge c]))=10);
  check "a read waits for every earlier writer of its bits: 11"
    (path lp (Layer_walk.Plan_shared (3,seq [charge a;charge d;charge e]))=11);
  check "bits never written order nothing: 10" (path lp (Layer_walk.Plan_shared (4,seq [charge a;charge f]))=10);
  check "another call's bands are its own: 10"
    (path lp (seq [Layer_walk.Plan_shared (5,charge a);Layer_walk.Plan_shared (6,charge e)])=10);
  let g=unit lp ~record_id:band [ev ~reads:[|2|] "frame" [|1|]] [3] in
  let w=unit lp ~record_id:band [ev ~writes:[|1|] "merge" [|0|]] [5] in
  check "10^9 band reads after a write skipped exactly"
    (path lp (Layer_walk.Plan_shared (7,seq [charge w;Layer_walk.Plan_repeat (Z.of_int 1_000_000_000,charge g)]))=3_000_000_005);

  (* A QEC frame update in a loop, guarded by a band the run before it decoded,
     waits for that decode, and a later decode of the block waits for the
     update: 10 rounds of merge, a 100 ns decode, then a 100 ns decode of the
     updated block (not 110: the update would otherwise go at tick 0). *)
  let () =
    let open Qec_ast in
    let b lo hi = {lo=Gexpr.Lit lo;hi=Gexpr.Lit hi} in
    let data q = {lfam="LogicData";patch=Gexpr.Lit q;logical=Gexpr.Lit 0;lkind=Qppm_ast.Z;bound_depth=0;lsel=None} in
    let seq xs = List.fold_left (fun a x -> if a=Skip then x else Seq (a,x)) Skip xs in
    let totals={t_bits=Gexpr.Lit 0;t_anc=Gexpr.Lit 0;t_qubits=Gexpr.Lit 0} in
    let body=seq [
      Stmt (MergeOp ([data 0;data 1],Some {mty="Surface";mname="M";manc=b 0 1;mcheck_anc=b 1 2;mout=b 0 2;
        mcommuting=true;mfan=None}));
      Stmt (Extract (Gexpr.Lit 10,Some {eblk={fam="M";blk=Gexpr.Lit 0;log=Gexpr.Lit 0};edst=b 20 30;eblocks=2;
        eanc=None;eparents=None;ephase=None;erange=None}));
      Stmt (Split (Some {sblk="M";yields=[data 0;data 1]}));
      Stmt (Decode (Gexpr.Lit 10,Some (CRec,b 0 2)));
      ForRange ("i",Gexpr.Lit 0,Gexpr.Lit 1,Stmt (CondFrame ([SelBits (CRec,b 0 2,0)],[{(data 2) with lkind=Qppm_ast.X}])));
      Stmt (Extract (Gexpr.Lit 1,Some {eblk={fam="LogicData";blk=Gexpr.Lit 2;log=Gexpr.Lit 0};edst=b 40 42;eblocks=1;
        eanc=None;eparents=None;ephase=None;erange=None}));
      Stmt (Decode (Gexpr.Lit 1,Some (CSyn,b 40 42)))] in
    let file={params=[];witness=[];codes=[];merged_decls=[];fsurgery=[];gadgets=[];prog_formals=[];
      prog_q=None;prog_c=None;prog_anc=None;ftotals=totals;body} in
    let services=Runtime_spec.parse_services (String.concat "\n" ["services s";"tick 1 ns";
      "service syndrome_round 1 ns";"service readout_round 1 ns";"service decode_reaction 100 ns";
      "service magic_state_production 1 ns";""]) in
    let r=Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~point:[]
      ~arrays:(fun _ _ -> None) ~unknown_tables:[] file in
    check (Printf.sprintf "a QEC guard after a loop boundary waits for its decode: 210 (got %d)" r.ticks) (r.ticks=210);
    (* The same with a native surgery: its extract is the merge's 10 rounds on both
       blocks, its split writes its band at no time, and the guard and the later
       decode wait as for a merge. *)
    let surgery=seq [
      Stmt (Surgery {sys="S";wname="W";products=[[data 0;data 1]];blocks=[("LogicData",Gexpr.Lit 0);("LogicData",Gexpr.Lit 1)];
        pfam=None;bfam=None;sanc=b 0 1;sout=b 0 2;scommuting=true;sdistinct=true});
      Stmt (ExtractSurgery ("W",Gexpr.Lit 10,b 1 2,b 20 30));
      Stmt (SplitSurgery ([[data 0;data 1]],None,"W",b 2 4));
      Stmt (Decode (Gexpr.Lit 10,Some (CRec,b 0 2)));
      ForRange ("i",Gexpr.Lit 0,Gexpr.Lit 1,Stmt (CondFrame ([SelBits (CRec,b 2 4,0)],[{(data 2) with lkind=Qppm_ast.X}])));
      Stmt (CondFrame ([SelBits (CRec,b 0 2,0)],[{(data 2) with lkind=Qppm_ast.X}]));
      Stmt (Extract (Gexpr.Lit 1,Some {eblk={fam="LogicData";blk=Gexpr.Lit 2;log=Gexpr.Lit 0};edst=b 40 42;eblocks=1;
        eanc=None;eparents=None;ephase=None;erange=None}));
      Stmt (Decode (Gexpr.Lit 1,Some (CSyn,b 40 42)))] in
    let r=Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~point:[]
      ~arrays:(fun _ _ -> None) ~unknown_tables:[] {file with body=surgery} in
    check (Printf.sprintf "a native surgery is timed as a merge: 210 (got %d)" r.ticks) (r.ticks=210);
    (* A guard on a decoded band over a unit that writes a piece of that band (review,
       2026-12-05): the guard reads CRec[0, 2), and a parity under it, beside the call that
       makes the guard an envelope, writes CRec[1, 3) at no time, at the guard's latest
       write, so the marks tie. A band read and a band write are never one record, so
       only their intervals tell; the guard rule refuses it. *)
    let z={gname="z";gformals=[];gbody=Stmt (Frame [{(data 3) with lkind=Qppm_ast.X}]);gtotals=totals;grequires=[];gmagic_in=[]} in
    let guarded=seq [
      Stmt (MergeOp ([data 0;data 1],Some {mty="Surface";mname="M";manc=b 0 1;mcheck_anc=b 1 2;mout=b 0 2;
        mcommuting=true;mfan=None}));
      Stmt (Extract (Gexpr.Lit 10,Some {eblk={fam="M";blk=Gexpr.Lit 0;log=Gexpr.Lit 0};edst=b 20 30;eblocks=2;
        eanc=None;eparents=None;ephase=None;erange=None}));
      Stmt (Split (Some {sblk="M";yields=[data 0;data 1]}));
      Stmt (Decode (Gexpr.Lit 10,Some (CRec,b 0 2)));
      Guard ([SelBits (CRec,b 0 2,0)],seq [Stmt (ParityRec ("t",Gexpr.Lit 1,Gexpr.Lit 0,[SelBits (CRec,b 0 2,0)],b 1 3));Call ("z",[])])] in
    let band_file={file with gadgets=[z];body=guarded} in
    let qwalk rule = let lp=Longest_path.create `Generate in lp.guard_writes<-rule;
      (Layer_runtime.qec ~lp ~services ~timed:[] ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] band_file).ticks in
    (match qwalk true with
     | n -> check (Printf.sprintf "the guard rule refuses a unit under a QEC guard that writes a piece of its band: accepted (%d)" n) false
     | exception Invalid_argument m ->
         let want="longest path: a unit under a guard writes a record the guard reads: " in
         check (Printf.sprintf "the guard rule refuses a unit under a QEC guard that writes a piece of its band, naming band [1, 3) (got: %s)" m)
           (String.starts_with ~prefix:want m
            && (let sub="band [1, 3)" in let n=String.length sub and k=String.length m in
                let rec at i = i+n <= k && (String.sub m i n=sub || at (i+1)) in at 0)));
    Printf.printf "GUARD-RULE QEC band: without the rule %d\n%!" (qwalk false);
    refuses "an extract of a surgery that is not open" (fun () ->
      Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~point:[]
        ~arrays:(fun _ _ -> None) ~unknown_tables:[] {file with body=Stmt (ExtractSurgery ("W",Gexpr.Lit 10,b 1 2,b 20 30))}) in

  (* Covering statements (docs/design/COVER_ACCESS_PROPOSAL.md), read from the text of a small
     stage: two blocks of a toy code with six logical qubits each (family Data) and fresh blocks
     of declared chain codes laid over their logical X rows. A round takes 1 ns, a readout 1 ns
     and a decode 100 ns. *)
  let () =
    let stage ?(templates=[]) ?(gadgets=[]) body = Qec_text_input.parse (String.concat "\n" ([
      "codes:";
      "  RepCat3 [[3,1,3]]:";
      "    stab    Z[0]Z[1]";"    stab    Z[1]Z[2]";
      "    logX[0] X[0]X[1]X[2]";"    logZ[0] Z[0]";
      "  CatLDPC11 [[11,6,2]]:";
      "    stab    Z[1]Z[3]Z[6]";"    stab    Z[0]Z[2]Z[4]Z[7]";"    stab    Z[1]Z[5]Z[8]";
      "    stab    Z[0]Z[9]";"    stab    Z[2]Z[10]";
      "    logX[0] X[0]X[7]X[9]";"    logX[1] X[3]X[6]";"    logX[2] X[1]X[6]X[8]";
      "    logX[3] X[4]X[7]";"    logX[4] X[2]X[7]X[10]";"    logX[5] X[5]X[8]";
      "    logZ[0] Z[0]";"    logZ[1] Z[3]";"    logZ[2] Z[1]";"    logZ[3] Z[4]";"    logZ[4] Z[2]";"    logZ[5] Z[5]";
      "  Chain3Zd2 [[3,1,2]]:";
      "    stab    Z[0]Z[1]";"    stab    Z[1]Z[2]";
      "    logX[0] X[0]X[1]X[2]";"    logZ[0] Z[0]";
      "  Chain8Zd2 [[8,1,2]]:";
      "    stab    Z[0]Z[1]";"    stab    Z[1]Z[2]";"    stab    Z[2]Z[3]";"    stab    Z[3]Z[4]";
      "    stab    Z[4]Z[5]";"    stab    Z[5]Z[6]";"    stab    Z[6]Z[7]";
      "    logX[0] X[0]X[1]X[2]X[3]X[4]X[5]X[6]X[7]";"    logZ[0] Z[0]"] @ templates @ [
      ""] @ gadgets @ [
      "program[LogicData: 13, c: 64, ancilla: 64] (CatLDPC11[2] Data, RepCat3[1] Aux, RepCat3[4] LogicalAncilla):"]
      @ List.map (fun l -> "  "^l) body @ [""])) in
    let services=Runtime_spec.parse_services (String.concat "\n" ["services s";"tick 1 ns";
      "service syndrome_round 1 ns";"service readout_round 1 ns";"service decode_reaction 100 ns";
      "service magic_state_production 1 ns";""]) in
    let ticks ?(unknown_tables=[]) file = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~point:[]
      ~arrays:(fun _ _ -> None) ~unknown_tables file).ticks in
    let lay k code rows = [
      Printf.sprintf "alloc LogicalAncilla@%s[%d,%d)" code k (k+1);
      Printf.sprintf "prepare |+> -> LogicalAncilla@%s[%d,%d)" code k (k+1);
      Printf.sprintf "transversal CX LogicalAncilla@%s[%d] %s" code k rows] in
    let read k code lo = [
      Printf.sprintf "measure X[LogicalAncilla@%s[%d][0]] -> c[%d,%d)" code k lo (lo+3);
      Printf.sprintf "decode rounds=1 c[%d,%d)" lo (lo+3)] in
    (* One cover: its two rounds beside the block's two, its readout, the decode. *)
    let one=stage (lay 0 "Chain3Zd2" "X[Data[0][0]]" @ [
      "extract LogicalAncilla@Chain3Zd2[0][0] rounds=2 using ancilla[0,2) -> syndrome[0,4)";
      "extract Data[0][0] rounds=2 using ancilla[2,7) -> syndrome[4,14)"] @ read 0 "Chain3Zd2" 0) in
    check (Printf.sprintf "a cover, the rounds after it and its readout: 103 (got %d)" (ticks one)) (ticks one=103);
    (* The second cover is laid after 4 rounds of the block the first one covers: it waits for
       them when its row is on that block (4 + 3 rounds, readout, decode), not on another. *)
    let two second = stage (lay 0 "Chain3Zd2" "X[Data[0][0]]" @ [
      "extract Data[0][0] rounds=4 using ancilla[0,5) -> syndrome[0,20)"]
      @ lay 1 "Chain3Zd2" second @ [
      "extract LogicalAncilla@Chain3Zd2[1][0] rounds=3 using ancilla[5,7) -> syndrome[20,26)"] @ read 1 "Chain3Zd2" 0) in
    check (Printf.sprintf "two covers on one block are ordered: 108 (got %d)" (ticks (two "X[Data[0][3]]")))
      (ticks (two "X[Data[0][3]]")=108);
    check (Printf.sprintf "covers on two blocks overlap: 104 (got %d)" (ticks (two "X[Data[1][3]]")))
      (ticks (two "X[Data[1][3]]")=104);
    (* The family form holds the block whatever its word selects, an unavailable word included. *)
    let family mask = two (Printf.sprintf "PROD j from 0 to 3 if %s . X[Data[0][2*j]]" mask) in
    check "a cover a table word selects is read from the stage's text"
      (List.exists (function Qec_ast.TransversalFan _ -> true | _ -> false) (Qec_plan.prog_stmts (family "T[0]/2^j%2").body));
    check (Printf.sprintf "a cover under an unavailable word is ordered after the block's rounds: 108 (got %d)"
      (ticks ~unknown_tables:["T"] (family "T[0]/2^j%2"))) (ticks ~unknown_tables:["T"] (family "T[0]/2^j%2")=108);
    check "a cover whose word selects no row is ordered the same" (ticks (family "0")=108);
    (* A fresh block of a declared code is its unit's own: allocated in the program's run and
       used in a gadget's unit, nothing would order the two. *)
    let across=stage ~gadgets:[
      "gadget use[LogicData: 13, c: 8, ancilla: 8](rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, CatLDPC11[2] Data, RepCat3[1] Aux, RepCat3[4] LogicalAncilla):";
      "  transversal CX LogicalAncilla@Chain3Zd2[0] X[Data[0][0]]";
      ""]
      ["alloc LogicalAncilla@Chain3Zd2[0,1)";"prepare |+> -> LogicalAncilla@Chain3Zd2[0,1)";
       "use(0, 0, 0, 0, 0, Data, Aux, LogicalAncilla)"] in
    refuses "a fresh block of a declared code used in another unit than its alloc" (fun () -> ticks across);
    (* The index of a fresh block names no data: a gadget called at three of them is one unit,
       and at two data rows two. *)
    let keys body =
      let seen=Hashtbl.create 8 in
      ignore (Qec_plan.plan ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] ~timed:["lay"]
        (stage ~gadgets:[
          "gadget lay[LogicData: 13, c: 8, ancilla: 8](s, l, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, CatLDPC11[2] Data, RepCat3[1] Aux, RepCat3[4] LogicalAncilla):";
          "  alloc LogicalAncilla@Chain3Zd2[s,s + 1)";
          "  prepare |+> -> LogicalAncilla@Chain3Zd2[s,s + 1)";
          "  transversal CX LogicalAncilla@Chain3Zd2[s] X[Data[0][l]]";
          "  extract LogicalAncilla@Chain3Zd2[s][0] rounds=2 using ancilla[0,2) -> syndrome[0,4)";
          ""] body)
        ~register:(fun key slots _ _ _ -> Hashtbl.replace seen (key,slots) ();
          [{Layer_walk.tag=Unit_keys.id_tag;count=Gexpr.Lit (Hashtbl.length seen)}]));
      Hashtbl.length seen in
    check "the index of a fresh block of a declared code keys no unit"
      (keys ["for 0 <= i < 3:";"  lay(i, 0, 0, 0, 0, 0, 0, Data, Aux, LogicalAncilla)"]=1);
    check "the covered row keys the unit"
      (keys ["for 0 <= i < 2:";"  lay(0, i, 0, 0, 0, 0, 0, Data, Aux, LogicalAncilla)"]=2);

    (* ---- The cut of a stage into units changes nothing (QEC) ----
       [cuts gadgets body]: the stage walked with every gadget a unit, and with each of the
       gadgets of [timed] a unit and the others walked through their loops and calls. *)
    let header name formals = Printf.sprintf
      "gadget %s[LogicData: 13, c: 64, ancilla: 64](%srv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, CatLDPC11[2] Data, RepCat3[1] Aux, RepCat3[4] LogicalAncilla):"
      name (String.concat "" (List.map (fun f -> f^", ") formals)) in
    let gadget name formals lines = (header name formals :: List.map (fun l -> "  "^l) lines) @ [""] in
    let rest = "0, 0, 0, 0, 0, Data, Aux, LogicalAncilla" in
    let walk ?(timed=[]) ?(loop_runs=false) file = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed ~loop_runs
      ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file).ticks in
    let same name expected results =
      check (Printf.sprintf "%s: %d in every cut (got %s)" name expected (String.concat ", " (List.map string_of_int results)))
        (List.for_all ((=) expected) results) in
    (* A source cell stored in a gadget through its formal and read by its caller: the
       readout (1), its decode (100), then the block's round under the stored cell and its
       decode (100). One run, the gadget a unit, and the gadget a unit below a walked one. *)
    let store = ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[cb] <- c[0,3)"] in
    let reader cell = [Printf.sprintf "frame on source c[%s] X[Data[0][0]]" cell;
      "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";"decode rounds=1 syndrome[0,5)"] in
    let subst cb = List.map (fun l -> Str.global_replace (Str.regexp_string "c[cb]") ("c["^cb^"]") l) in
    same "a cell stored through a formal and read by the caller" 201 [
      walk (stage (subst "5" store @ reader "5"));
      walk (stage ~gadgets:(gadget "w" ["cb"] store) (("w(5, "^rest^")") :: reader "5"));
      walk ~timed:["w"] (stage ~gadgets:(gadget "w" ["cb"] store @ gadget "mid" ["b"] [("w(b + 2, "^rest^")")])
        (("mid(3, "^rest^")") :: reader "5"))];
    (* A unit under a guard waits for the guard's record: the readout and its decode (101),
       then under the stored cell three rounds of a fresh block, its readout and decode (205),
       a frame of the block under them and the decode of the block's rounds (305): one run,
       the guarded call a unit, the guarded call walked. *)
    let cell = ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[5] <- c[0,3)"] in
    let guarded = [
      "alloc LogicalAncilla[0,1)";"prepare |+> -> LogicalAncilla[0,1)";
      "extract LogicalAncilla[0][0] rounds=3 using ancilla[0,2) -> syndrome[10,16)";
      "measure X[LogicalAncilla[0][0]] -> c[10,13)";"decode rounds=1 c[10,13)";
      "frame on c[10,13) X[Data[0][0]]";
      "extract Data[0][0] rounds=2 using ancilla[2,7) -> syndrome[16,26)";"decode rounds=2 syndrome[16,26)"] in
    let under lines = "when source c[5]:" :: List.map (fun l -> "  "^l) lines in
    same "a call under a guard" 305 [
      walk (stage (cell @ under guarded));
      walk (stage ~gadgets:(gadget "g" [] guarded) (cell @ under [("g("^rest^")")]));
      walk ~timed:["g"] (stage ~gadgets:(gadget "g" [] guarded @ gadget "mid" [] [("g("^rest^")")])
        (cell @ under [("mid("^rest^")")]))];
    refuses "a unit under a guard that stores the guard's cell" (fun () ->
      walk (stage ~gadgets:(gadget "w" ["cb"] store) (cell @ under [("w(5, "^rest^")")])));
    (* The same guard around a loop of calls, each trip on its own cells: the loop is
       walked once for its trips, and trip by trip when a later statement reads a cell of
       its second trip by its index. *)
    let trip = ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[cb] <- c[0,3)";
      "frame on source c[cb] X[Data[0][0]]";
      "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";"decode rounds=1 syndrome[0,5)"] in
    let looped tail = stage ~gadgets:(gadget "t" ["cb"] trip)
      (["for 0 <= i < 4:";("  t(i*3 + 7, "^rest^")")] @ tail) in
    let unrolled tail = stage ~gadgets:(gadget "t" ["cb"] trip)
      (List.init 4 (fun i -> Printf.sprintf "t(%d, %s)" (i*3+7) rest) @ tail) in
    same "a loop on cells that move with its trips" 501 [walk (looped []);walk (unrolled [])];
    let tail = reader "10" in
    same "a cell of a trip read after the loop" (walk (unrolled tail)) [walk (looped tail)];
    (* What is shared. A gadget called on other cells is one form (one extraction, one set
       of certificates) placed on each call's cells; a loop whose trips have their own cells
       is planned at its first trip; a loop whose cells something else names is planned
       trip by trip. *)
    let units file =
      let lp=Longest_path.create `Generate in
      ignore (Layer_runtime.qec ~lp ~services ~timed:[] ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file);
      let forms=Hashtbl.fold (fun id (f:Longest_path.form) acc -> if f.label="t" then id::acc else acc) lp.forms [] in
      let cells=Hashtbl.create 8 in
      Hashtbl.iter (fun _ (i:Longest_path.instance) -> if List.mem i.form forms then Hashtbl.replace cells i.records ()) lp.instances;
      List.length forms,Hashtbl.length cells in
    check "four calls on four cells: one form, four placements" (units (unrolled [])=(1,4));
    check "a loop on its own cells: one form, the placement of its first trip" (units (looped [])=(1,1));
    (* the plan made first, on the first trip's placement, leaves its instance behind *)
    check "a loop whose cell is read after it: one form, a placement a trip"
      (let forms,placements=units (looped tail) in forms=1 && placements >= 4);
    (* ---- `walk wide-inputs`: a family selected by host-input source cells (`mask=input`)
       reads every source cell at once. [lookup a cb]: an entry merge whose members are
       selected by the cells c[cb], c[cb+1] (table T unavailable: both members taken), on
       logical ancilla a. *)
    let wi_stage ?gadgets body = stage ~templates:["  merged1 = canonical_product base=CatLDPC11 factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z"] ?gadgets body in
    let wi_walk ?(timed=[]) ?(wide=false) file = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed
      ~wide_inputs:wide ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:["T"] file).ticks in
    let lookup ?(d=0) a cb = [
      Printf.sprintf "alloc LogicalAncilla@CatLDPC11[%d,%d)" a (a+1);Printf.sprintf "prepare |+> -> LogicalAncilla@CatLDPC11[%d,%d)" a (a+1);
      Printf.sprintf "merged1 M%d = merge X[LogicalAncilla@CatLDPC11[%d][0]] * PROD j from 0 to 2 if T[j]%%2 . X[Data[%d][j]] mask=input source c[%s] with ancilla[0,1) checks ancilla[1,3) -> c[%d,%d) commuting=proved" a a d cb (20+4*a) (24+4*a);
      Printf.sprintf "extract M%d[0][0] over Data[%d,%d) rounds=2 using ancilla[3,5) -> syndrome[%d,%d)" a d (d+1) (8*a) (8*a+4);
      Printf.sprintf "decode rounds=2 syndrome[%d,%d)" (8*a) (8*a+4);
      Printf.sprintf "decode rounds=2 c[%d,%d)" (20+4*a) (24+4*a);
      Printf.sprintf "X[LogicalAncilla@CatLDPC11[%d][0]] = split M%d" a a] in
    let slow_store cell = ["extract Aux[0][0] rounds=2000 using ancilla[5,6) -> syndrome[40,2040)";
      "measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";Printf.sprintf "source c[%s] <- c[0,3)" cell] in
    let wi_cmp name ?(timed=[]) file =
      let n=wi_walk ~timed file and w=wi_walk ~timed ~wide:true file in
      check (Printf.sprintf "wide-inputs %s: wide %d below the exact %d" name w n) (w >= n); n,w in
    (* a store of one of the cells the entry reads, before it: the same in both *)
    let n,w=wi_cmp "a store of a selection cell before the entry" (wi_stage (slow_store "51" @ lookup 0 "50")) in
    check (Printf.sprintf "wide-inputs: the entry waits for the store of its cell (%d = %d)" n w) (n=w && n > 2000);
    (* a store of another cell: only the wide read waits for it *)
    let n,w=wi_cmp "a store of another cell before the entry" (wi_stage (slow_store "60" @ lookup 0 "50")) in
    check (Printf.sprintf "wide-inputs: the wide entry waits for any store (%d < %d)" n w) (n < w);
    (* a store after the entry in one unit: ordered after the entry, not refused *)
    let g = gadget "u" [] (lookup 0 "50" @ slow_store "51") in
    ignore (wi_cmp ~timed:["u"] "a store of a selection cell after the entry, in one unit" (wi_stage ~gadgets:g [("u("^rest^")")]));
    (* a quick store of a selection cell after a late entry, in one unit, read by a later
       statement: the store waits for the entry, so the reader follows both *)
    let late = ["extract Data[0][0] rounds=300 using ancilla[5,6) -> syndrome[100,700)";"decode rounds=300 syndrome[100,700)"] in
    let quick cell = ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";Printf.sprintf "source c[%s] <- c[0,3)" cell] in
    let reads1 cell = [Printf.sprintf "when source c[%s]:" cell;
      "  extract Data[1][0] rounds=500 using ancilla[0,5) -> syndrome[100,600)"] in
    let g3 = gadget "u" [] (late @ lookup 0 "50" @ quick "51") in
    let n,w=wi_cmp ~timed:["u"] "a quick store after a late entry, in one unit, read later" (wi_stage ~gadgets:g3 (("u("^rest^")") :: reads1 "51")) in
    check (Printf.sprintf "wide-inputs: the in-unit store waits for the entry (%d, %d > 800)" n w) (n > 800 && w >= n);
    let g4 = gadget "u" [] (late @ lookup 0 "50" @ lookup 1 "52" @ quick "53") in
    ignore (wi_cmp ~timed:["u"] "two late entries then a quick store, read later" (wi_stage ~gadgets:g4 (("u("^rest^")") :: reads1 "53")));
    (* a late entry that reads the stored cell, then a quick entry on another block, then the
       store: the store must wait for the first entry too (the wide events chain) *)
    let g5 = gadget "u" [] (late @ lookup 0 "53" @ lookup ~d:1 1 "50" @ quick "53") in
    let n,w=wi_cmp ~timed:["u"] "a late entry, a quick entry, then a store of the first one's cell" (wi_stage ~gadgets:g5 (("u("^rest^")") :: reads1 "53")) in
    check (Printf.sprintf "wide-inputs: the store waits for the earlier entry (%d, %d > 800)" n w) (n > 800 && w >= n);
    let g2 = gadget "u" [] (lookup 0 "50" @ lookup 1 "52" @ slow_store "53") in
    ignore (wi_cmp ~timed:["u"] "two entries then a store, in one unit" (wi_stage ~gadgets:g2 [("u("^rest^")")]));
    (* the CX26 pattern: a loop whose trips read their own input band and store a cell that
       lies in a later trip's band; exact and wide in every cut, wide never below *)
    let wi_trip = lookup 0 "ib" @ slow_store "cb" in
    let wi_looped = wi_stage ~gadgets:(gadget "t" ["ib";"cb"] wi_trip)
      ["for 0 <= i < 4:";("  t(i*2 + 50, i + 52, "^rest^")")] in
    let wi_unrolled = wi_stage ~gadgets:(gadget "t" ["ib";"cb"] wi_trip)
      (List.init 4 (fun i -> Printf.sprintf "t(%d, %d, %s)" (i*2+50) (i+52) rest)) in
    let n,_=wi_cmp "overlapping bands, looped" wi_looped in
    let n',_=wi_cmp "overlapping bands, unrolled" wi_unrolled in
    check "wide-inputs: exact looped and unrolled agree" (n=n');
    check "wide-inputs: the timed unit, exact and wide" (let a,b=wi_cmp ~timed:["t"] "overlapping bands, t timed" wi_looped in a=n && b >= a);
    (* ---- REVIEW round 2 (hrs-review-20261204) ---- *)
    let r2_wide ?(timed=[]) file = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed ~wide_parity:2
      ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file).ticks in
    let r2_try f = try string_of_int (f ()) with e -> "EXN " ^ Printexc.to_string e in
    let r2_cmp ?(timed=[]) name file =
      Printf.printf "REVIEW2 %s: narrow=%s wide=%s\n%!" name (r2_try (fun () -> walk ~timed file)) (r2_try (fun () -> r2_wide ~timed file)) in
    let g_w = gadget "w" [] ["extract Data[1][0] rounds=500 using ancilla[5,6) -> syndrome[200,700)"] in
    let g_p = gadget "p" [] ["parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)";"when c[60,61):";
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";"  decode rounds=300 syndrome[200,500)"] in
    let g_s = gadget "s" ["cb"] ["extract Aux[0][0] rounds=2000 using ancilla[0,1) -> syndrome[0,2000)";
      "measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[cb] <- c[0,3)"] in
    let call g = g^"("^rest^")" and calls g cb = Printf.sprintf "%s(%d, %s)" g cb rest in
    (* T11: the unit memo. The parity unit p is applied twice at the same relative wires;
       between the two a late store raises Program_all's write mark but not its access
       mark, which alone decides whether a record keys the unit. *)
    let gs = g_w @ g_p @ g_s in
    r2_cmp "T11 w; p; s(7); p" (stage ~gadgets:gs [call "w";call "p";calls "s" 7;call "p"]);
    r2_cmp "T11b w; s(7); p (control)" (stage ~gadgets:gs [call "w";calls "s" 7;call "p"]);
    (* T12: a store in one unit and a wide parity in a later unit of the same trip, relocated *)
    let r2_loop n = stage ~gadgets:gs [call "w";Printf.sprintf "for 0 <= i < %d:" n;("  s(i*3 + 7, "^rest^")");("  "^call "p")] in
    let r2_unr n = stage ~gadgets:gs (call "w" :: List.concat (List.init n (fun i -> [calls "s" (i*3+7);call "p"]))) in
    List.iter (fun n -> r2_cmp (Printf.sprintf "T12 %d trips of s; p, written out" n) (r2_unr n);
      r2_cmp (Printf.sprintf "T12 %d trips of s; p, looped" n) (r2_loop n)) [1;4;12];
    (* T13: the shared-call memo: mid (walked) calls p; visited before and after a late store *)
    let gm = gs @ gadget "mid" [] [call "p"] in
    r2_cmp ~timed:["p";"s";"w"] "T13 w; mid; mid; s(7); mid" (stage ~gadgets:gm [call "w";call "mid";call "mid";calls "s" 7;call "mid"]);
    (* T14: nested relocated loops, then a wide parity *)
    let g_t = gadget "t" ["cb"] ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[cb] <- c[0,3)";
      "frame on source c[cb] X[Data[0][0]]";"extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";"decode rounds=1 syndrome[0,5)"] in
    let par_all = ["parity c[60,61) <- ⊕ k < 40 . (source c[k] ∧ 1)";"when c[60,61):";
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";"  decode rounds=300 syndrome[200,500)"] in
    r2_cmp "T14 nest then parity, looped" (stage ~gadgets:g_t (["for 0 <= i < 3:";"  for 0 <= j < 4:";("    t(i*13 + j*3 + 1, "^rest^")")] @ par_all));
    r2_cmp "T14 nest then parity, written out" (stage ~gadgets:g_t (List.concat (List.init 3 (fun i -> List.init 4 (fun j -> calls "t" (i*13+j*3+1)))) @ par_all));
    (* T15: a guard around a wide parity inside every trip *)
    let g_t2 = gadget "t" ["cb"] ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[cb] <- c[0,3)";
      "when source c[cb]:";"  parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)";"when c[60,61):";
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";"  decode rounds=300 syndrome[200,500)"] in
    r2_cmp "T15 guarded parity in every trip, looped" (stage ~gadgets:g_t2 ["for 0 <= i < 4:";("  t(i*3 + 7, "^rest^")")]);
    r2_cmp "T15 guarded parity in every trip, written out" (stage ~gadgets:g_t2 (List.init 4 (fun i -> calls "t" (i*3+7))));
    (* T16: the loop recurrence alone: a late store on its own chain, then a loop whose
       body is a wide parity unit (no store in the body), many trips *)
    List.iter (fun n ->
      r2_cmp (Printf.sprintf "T16 s(7); %d trips of p, looped" n) (stage ~gadgets:gs [calls "s" 7;Printf.sprintf "for 0 <= i < %d:" n;"  "^call "p"]);
      r2_cmp (Printf.sprintf "T16 s(7); %d trips of p, written out" n) (stage ~gadgets:gs (calls "s" 7 :: List.init n (fun _ -> call "p")));
      r2_cmp (Printf.sprintf "T16b w; %d trips of p; s(7) in the middle, looped" n)
        (stage ~gadgets:gs ([call "w";Printf.sprintf "for 0 <= i < %d:" n;"  "^call "p";calls "s" 7;Printf.sprintf "for 0 <= i < %d:" n;"  "^call "p"]));
      r2_cmp (Printf.sprintf "T16b w; %d trips of p; s(7) in the middle, written out" n)
        (stage ~gadgets:gs (call "w" :: List.init n (fun _ -> call "p") @ [calls "s" 7] @ List.init n (fun _ -> call "p")))) [3;20];
    let r2_sound ?(timed=[]) name file =
      let n=walk ~timed file and w=r2_wide ~timed file in
      check (Printf.sprintf "REVIEW2 %s: wide %d below the exact %d" name w n) (w >= n) in
    r2_sound "T11 unit memo: Program_all's write mark not in the key (w; p; s(7); p)"
      (stage ~gadgets:gs [call "w";call "p";calls "s" 7;call "p"]);
    r2_sound ~timed:["p";"s";"w"] "T13 shared-call memo: Program_all's write mark not in the key (w; mid; mid; s(7); mid)"
      (stage ~gadgets:gm [call "w";call "mid";call "mid";calls "s" 7;call "mid"]);
    (* The fix, as exact equalities: Program_all keys a unit and a shared call by the later
       of its marks, so the parity after the store is not taken from before it. *)
    let t11=stage ~gadgets:gs [call "w";call "p";calls "s" 7;call "p"] in
    same "T11: a wide parity unit applied before and after a store" (walk t11) [r2_wide t11];
    let t13=stage ~gadgets:gm [call "w";call "mid";call "mid";calls "s" 7;call "mid"] in
    same "T13: a shared call of a wide parity visited before and after a store" (walk ~timed:["p";"s";"w"] t13)
      [r2_wide ~timed:["p";"s";"w"] t13];
    (* The shared call's own key (`walk shared-calls`): its visits start past the longest
       unit, so its memo is consulted, each long after the last parity read, so Program_all's
       access mark is below the floor; the store comes after the block is free, on a chain
       of its own. *)
    let gm2 = gm @ gadget "u" [] ["extract Aux[0][0] rounds=2000 using ancilla[0,1) -> syndrome[0,2000)"]
      @ gadget "s1" ["cb"] ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[cb] <- c[0,3)"] in
    let ws = List.init 6 (fun _ -> call "w") in
    let t13b=stage ~gadgets:gm2 (List.init 5 (fun _ -> call "u") @ ws @ [call "mid"] @ ws @ [call "mid"] @ ws
      @ [calls "s1" 7;call "mid"]) in
    let timed=["p";"s1";"u";"w"] in
    let shared ?wide_parity file = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed ?wide_parity
      ~decompose:["mid"] ~shared_calls:true ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file).ticks in
    let exact=shared t13b in
    check (Printf.sprintf "T13b: the last parity waits for the late store (%d)" exact)
      (exact > shared (stage ~gadgets:gm2 (List.init 5 (fun _ -> call "u") @ [calls "s1" 7] @ ws @ ws @ ws)));
    same "T13b: a shared call visited past the longest unit, before and after a store" exact
      [shared ~wide_parity:2 t13b;walk ~timed t13b;r2_wide ~timed t13b];
    (* Claim (3): stages that name no Program_all: the ticks and every certificate *)
    let r2_digest ?(timed=[]) file =
      let lp=Longest_path.create `Generate in
      let r=Layer_runtime.qec ~lp ~services ~timed ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file in
      let certs=List.sort compare (Hashtbl.fold (fun k v acc -> (k,v)::acc) lp.certificates []) in
      Printf.sprintf "%d/%d/%s" r.ticks (List.length certs) (Digest.to_hex (Digest.string (Marshal.to_string certs []))) in
    List.iteri (fun i (timed,file) -> Printf.printf "REVIEW3 %d %s\n%!" i (r2_try (fun () -> 0) |> fun _ -> try r2_digest ~timed file with e -> Printexc.to_string e))
      [[],looped [];[],looped (reader "10");[],unrolled [];[],r2_loop 12;[],r2_unr 12;
       ["p";"s";"w"],stage ~gadgets:gm [call "w";call "mid";call "mid";calls "s" 7;call "mid"];
       [],stage ~gadgets:g_t (["for 0 <= i < 3:";"  for 0 <= j < 4:";("    t(i*13 + j*3 + 1, "^rest^")")] @ par_all);
       [],stage ~gadgets:g_t2 ["for 0 <= i < 40:";("  t(i*3 + 7, "^rest^")")];
       [],stage ~gadgets:(gadget "t" ["cb"] trip) ["for 0 <= i < 200:";("  t(i*3 + 7, "^rest^")")];
       ["t"],stage ~gadgets:(gadget "t" ["cb"] trip @ gadget "mid" ["b"] ["t(b, "^rest^")"]) ["for 0 <= i < 40:";("  mid(i*3 + 7, "^rest^")")]];
    (* A wide parity (`walk wide-parities`) reads every source cell at once, the cells
       of a relocated loop's frame included: after the loop, and inside it. The rounds
       under its outcome wait for the parity, which waits for the latest store. The loop
       stays relocated. *)
    let wide_walk file = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~wide_parity:2
      ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file).ticks in
    let wide_units file =
      let lp=Longest_path.create `Generate in
      ignore (Layer_runtime.qec ~lp ~services ~timed:[] ~wide_parity:2 ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file);
      let forms=Hashtbl.fold (fun id (f:Longest_path.form) acc -> if f.label="t" then id::acc else acc) lp.forms [] in
      let cells=Hashtbl.create 8 in
      Hashtbl.iter (fun _ (i:Longest_path.instance) -> if List.mem i.form forms then Hashtbl.replace cells i.records ()) lp.instances;
      List.length forms,Hashtbl.length cells in
    let parity at = [Printf.sprintf "parity c[%d,%d) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)" at (at+1);
      Printf.sprintf "when c[%d,%d):" at (at+1);
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";"  decode rounds=300 syndrome[200,500)"] in
    let tail = parity 60 in
    let t=wide_walk (unrolled tail) in
    check (Printf.sprintf "a wide parity waits for the loop's last store: the rounds under its outcome end last (%d)" t)
      (t > wide_walk (unrolled []));
    same "a wide parity after a loop on cells that move with its trips, and the cells read one by one" t
      [wide_walk (looped tail);walk (unrolled tail);walk (looped tail)];
    check "a loop read by a wide parity after it: one form, the placement of its first trip" (wide_units (looped tail)=(1,1));
    let trip_wide = trip @ parity 60 in
    let looped_wide = stage ~gadgets:(gadget "t" ["cb"] trip_wide)
      ["for 0 <= i < 4:";("  t(i*3 + 7, "^rest^")")] in
    let unrolled_wide = stage ~gadgets:(gadget "t" ["cb"] trip_wide)
      (List.init 4 (fun i -> Printf.sprintf "t(%d, %s)" (i*3+7) rest)) in
    same "a wide parity in every trip of a loop on cells that move with its trips" (wide_walk unrolled_wide) [wide_walk looped_wide];
    check "a loop with a wide parity in every trip: one form, the placement of its first trip" (wide_units looped_wide=(1,1));
    (* ---- REVIEW (hrs-review-20261204): try to break the relocated-loop / Program_all join ---- *)
    let rv_wide file = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~wide_parity:2
      ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file).ticks in
    let rv_try f = try string_of_int (f ()) with e -> "EXN " ^ Printexc.to_string e in
    let rv_report name pairs =
      Printf.printf "REVIEW %s: %s\n%!" name (String.concat "  " (List.map (fun (k,f) -> k^"="^rv_try f) pairs)) in
    let rv_par n at = [Printf.sprintf "parity c[%d,%d) <- ⊕ k < %d . (source c[k*3 + 7] ∧ 1)" at (at+1) n;
      Printf.sprintf "when c[%d,%d):" at (at+1);
      "  extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";"  decode rounds=300 syndrome[200,500)"] in
    let rv_loop ?(tr=trip) n head tail = stage ~gadgets:(gadget "t" ["cb"] tr)
      (head @ [Printf.sprintf "for 0 <= i < %d:" n;("  t(i*3 + 7, "^rest^")")] @ tail) in
    let rv_unr ?(tr=trip) n head tail = stage ~gadgets:(gadget "t" ["cb"] tr)
      (head @ List.init n (fun i -> Printf.sprintf "t(%d, %s)" (i*3+7) rest) @ tail) in
    let rv_cmp name ?tr n head tail =
      rv_report name ["wide_unrolled",(fun () -> rv_wide (rv_unr ?tr n head tail));
        "narrow_unrolled",(fun () -> walk (rv_unr ?tr n head tail));
        "wide_looped",(fun () -> rv_wide (rv_loop ?tr n head tail));
        "narrow_looped",(fun () -> walk (rv_loop ?tr n head tail))] in
    (* T1: a wide parity BEFORE the loop that reads a cell stored late: each trip's store
       must wait for the parity's read (write after read). *)
    let late = ["extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";"decode rounds=300 syndrome[200,500)";
      "measure X[Data[1][0]] -> c[40,43)";"decode rounds=1 c[40,43)";"source c[2] <- c[40,43)";
      "parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)"] in
    rv_cmp "T1 parity before a 4-trip loop" 4 late [];
    rv_cmp "T1b parity before a 24-trip loop" 24 late [];
    (* T5: a wide parity before the loop, delayed by a guard on a cell stored late; the
       parity really reads the cells the loop's trips store after it (write after read). *)
    let late_guarded = ["extract Data[1][0] rounds=300 using ancilla[5,6) -> syndrome[200,500)";"decode rounds=300 syndrome[200,500)";
      "measure X[Data[1][0]] -> c[40,43)";"decode rounds=1 c[40,43)";"source c[2] <- c[40,43)";
      "when source c[2]:";"  parity c[60,61) <- ⊕ k < 4 . (source c[k*3 + 7] ∧ 1)"] in
    rv_report "T5 head alone" ["narrow",(fun () -> walk (stage late_guarded));"wide",(fun () -> rv_wide (stage late_guarded))];
    rv_cmp "T5 guarded parity before a 4-trip loop" 4 late_guarded [];
    rv_cmp "T5b guarded parity before a 1-trip loop" 1 late_guarded [];
    rv_cmp "T5c guarded parity before a 24-trip loop" 24 late_guarded [];
    (* T2: many trips (recurrence skipping) then a wide parity after the loop *)
    List.iter (fun n -> rv_cmp (Printf.sprintf "T2 %d-trip loop then parity" n) n [] (rv_par 4 200)) [4;8;16;24;40];
    (* T3: wide parity in every trip, many trips *)
    List.iter (fun n -> rv_cmp ~tr:(trip @ rv_par 4 60) (Printf.sprintf "T3 %d-trip loop, parity in every trip" n) n [] []) [4;16;40];
    (* T4: the loop's trips all store the same (unmoving) cell, then a wide parity *)
    let rv_fixed n tail = stage ~gadgets:(gadget "t" ["cb"] trip) ([Printf.sprintf "for 0 <= i < %d:" n;("  t(5, "^rest^")")] @ tail) in
    let rv_fixed_unr n tail = stage ~gadgets:(gadget "t" ["cb"] trip) (List.init n (fun _ -> "t(5, "^rest^")") @ tail) in
    List.iter (fun n -> rv_report (Printf.sprintf "T4 %d trips on one cell then parity" n)
      ["wide_unrolled",(fun () -> rv_wide (rv_fixed_unr n (rv_par 4 200)));"wide_looped",(fun () -> rv_wide (rv_fixed n (rv_par 4 200)))]) [4;24;40];
    (* T6: many trips, so that the recurrence skips cycles, then a wide parity after the loop *)
    List.iter (fun n -> rv_cmp (Printf.sprintf "T6 %d-trip loop then parity" n) n [] (rv_par 4 200)) [100;200];
    List.iter (fun n -> rv_report (Printf.sprintf "T6b %d trips on one cell then parity" n)
      ["wide_unrolled",(fun () -> rv_wide (rv_fixed_unr n (rv_par 4 200)));"wide_looped",(fun () -> rv_wide (rv_fixed n (rv_par 4 200)))]) [100;200];
    List.iter (fun n -> rv_cmp (Printf.sprintf "T8 %d-trip loop then parity" n) n [] (rv_par 4 200)) [600;1000];
    List.iter (fun n -> rv_report (Printf.sprintf "T8b %d trips on one cell then parity" n)
      ["wide_unrolled",(fun () -> rv_wide (rv_fixed_unr n (rv_par 4 200)));"wide_looped",(fun () -> rv_wide (rv_fixed n (rv_par 4 200)))]) [600;1000];
    (* T9: a wire-bound trip (the store follows the trip's long extraction on one block), so
       that the loop's recurrence skips cycles; then a wide parity after the loop. *)
    let trip2 = ["extract Data[0][0] rounds=500 using ancilla[0,5) -> syndrome[0,5)";
      "measure X[Data[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[cb] <- c[0,3)"] in
    List.iter (fun n -> rv_cmp ~tr:trip2 (Printf.sprintf "T9 %d-trip wire-bound loop then parity" n) n [] (rv_par 4 200)) [1;4;12;40];
    (* T9b: the parity reads every trip's cell (k < n), so the truth needs the last store *)
    List.iter (fun n -> rv_cmp ~tr:trip2 (Printf.sprintf "T9b %d-trip wire-bound loop then a parity over all its cells" n) n [] (rv_par n 200)) [4;12;40];
    (* T10: the same with the trip inside a gadget walked through its calls (a shared call). *)
    let rv_wide_t ?(timed=[]) file = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed ~wide_parity:2
      ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file).ticks in
    let mids = gadget "t" ["cb"] trip2 @ gadget "mid" ["b"] [("t(b, "^rest^")")] in
    let rv_mid_loop n tail = stage ~gadgets:mids ([Printf.sprintf "for 0 <= i < %d:" n;("  mid(i*3 + 7, "^rest^")")] @ tail) in
    let rv_mid_unr n tail = stage ~gadgets:mids (List.init n (fun i -> Printf.sprintf "mid(%d, %s)" (i*3+7) rest) @ tail) in
    let rv_mid_same n tail = stage ~gadgets:mids (List.init n (fun _ -> "mid(7, "^rest^")") @ tail) in
    List.iter (fun n -> rv_report (Printf.sprintf "T10 %d trips through a walked gadget then parity" n)
      ["wide_unrolled",(fun () -> rv_wide_t ~timed:["t"] (rv_mid_unr n (rv_par 4 200)));
       "narrow_unrolled",(fun () -> walk ~timed:["t"] (rv_mid_unr n (rv_par 4 200)));
       "wide_looped",(fun () -> rv_wide_t ~timed:["t"] (rv_mid_loop n (rv_par 4 200)));
       "narrow_looped",(fun () -> walk ~timed:["t"] (rv_mid_loop n (rv_par 4 200)));
       "wide_same_unr",(fun () -> rv_wide_t ~timed:["t"] (rv_mid_same n (rv_par 4 200)));
       "narrow_same_unr",(fun () -> walk ~timed:["t"] (rv_mid_same n (rv_par 4 200)))]) [1;4;12;40];
    (* The breaks as checks: a wide parity only adds reads, so it never ends below the
       cells read one by one (the exact longest path), looped or written out. *)
    let rv_sound name truth got = check (Printf.sprintf "REVIEW %s: %d below the exact %d" name got truth) (got >= truth) in
    rv_sound "T5 a guarded wide parity before a relocated loop (write after read)"
      (walk (rv_unr 4 late_guarded [])) (rv_wide (rv_loop 4 late_guarded []));
    rv_sound "T9b a wide parity after a relocated loop whose cycles are skipped"
      (walk (rv_unr ~tr:trip2 40 [] (rv_par 40 200))) (rv_wide (rv_loop ~tr:trip2 40 [] (rv_par 40 200)));
    rv_sound "T3 a store and a wide parity in one unit (both commits)"
      (walk (rv_unr ~tr:(trip @ rv_par 4 60) 4 [] [])) (rv_wide (rv_unr ~tr:(trip @ rv_par 4 60) 4 [] []));
    (* The fixes, as exact equalities: looped as written out, wide as read one by one
       where the parity reads every cell stored. *)
    same "T5: a guarded wide parity before a relocated loop" (walk (rv_unr 4 late_guarded []))
      [rv_wide (rv_unr 4 late_guarded []);rv_wide (rv_loop 4 late_guarded [])];
    same "T9b: a wide parity over every cell after a relocated loop whose cycles are skipped"
      (walk (rv_unr ~tr:trip2 40 [] (rv_par 40 200))) [rv_wide (rv_unr ~tr:trip2 40 [] (rv_par 40 200));rv_wide (rv_loop ~tr:trip2 40 [] (rv_par 40 200))];
    same "T10: the same with the trip a shared call" (rv_wide_t ~timed:["t"] (rv_mid_unr 40 (rv_par 4 200)))
      [rv_wide_t ~timed:["t"] (rv_mid_loop 40 (rv_par 4 200));rv_wide_t ~timed:["t"] (rv_mid_same 40 (rv_par 4 200))];
    (* ---- REVIEW round 4 (hrs-review-20261204): `walk marks` with `walk wide-parities` ---- *)
    let r4_qec ?(timed=[]) ?(decompose=[]) ?(shared_calls=false) ~marks ~wide file =
      let lp=Longest_path.create `Generate in
      lp.marks_key <- marks;
      (Layer_runtime.qec ~lp ~services ~timed ~decompose ~shared_calls ?wide_parity:(if wide then Some 2 else None)
        ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] file).ticks in
    let r4 ?(timed=[]) ?decompose ?shared_calls name exact_file looped_file =
      let t f = try string_of_int (f ()) with e -> "EXN "^Printexc.to_string e in
      let exact=try r4_qec ~timed ?decompose ?shared_calls ~marks:false ~wide:false exact_file with _ -> -1 in
      let mw=try r4_qec ~timed ?decompose ?shared_calls ~marks:true ~wide:true looped_file with _ -> -1 in
      Printf.printf "REVIEW4 %s: exact=%d marks+wide=%d marks+wide(written)=%s marks(narrow)=%s%s\n%!" name exact mw
        (t (fun () -> r4_qec ~timed ?decompose ?shared_calls ~marks:true ~wide:true exact_file))
        (t (fun () -> r4_qec ~timed ?decompose ?shared_calls ~marks:true ~wide:false looped_file))
        (if mw < exact then "  <-- BELOW" else "") in
    r4 "T5 guarded parity before a relocated loop" (rv_unr 4 late_guarded []) (rv_loop 4 late_guarded []);
    r4 "T5c 24 trips" (rv_unr 24 late_guarded []) (rv_loop 24 late_guarded []);
    List.iter (fun n -> r4 (Printf.sprintf "T9b %d wire-bound trips then a parity" n)
      (rv_unr ~tr:trip2 n [] (rv_par n 200)) (rv_loop ~tr:trip2 n [] (rv_par n 200))) [4;40];
    List.iter (fun n -> r4 (Printf.sprintf "T2 %d trips (record-bound) then a parity" n)
      (rv_unr n [] (rv_par n 200)) (rv_loop n [] (rv_par n 200))) [4;40;200];
    List.iter (fun n -> r4 (Printf.sprintf "T3 %d trips, parity in every trip" n)
      (rv_unr ~tr:(trip @ rv_par 4 60) n [] []) (rv_loop ~tr:(trip @ rv_par 4 60) n [] [])) [4;40];
    r4 "T11 w; p; s(7); p" (stage ~gadgets:gs [call "w";call "p";calls "s" 7;call "p"]) (stage ~gadgets:gs [call "w";call "p";calls "s" 7;call "p"]);
    r4 ~timed:["p";"s";"w"] "T13 w; mid; mid; s(7); mid" (stage ~gadgets:gm [call "w";call "mid";call "mid";calls "s" 7;call "mid"])
      (stage ~gadgets:gm [call "w";call "mid";call "mid";calls "s" 7;call "mid"]);
    List.iter (fun n -> r4 (Printf.sprintf "T12 %d trips of s; p" n) (r2_unr n) (r2_loop n)) [4;12];
    List.iter (fun n -> r4 (Printf.sprintf "T16 s(7); %d trips of p" n) (stage ~gadgets:gs (calls "s" 7 :: List.init n (fun _ -> call "p")))
      (stage ~gadgets:gs [calls "s" 7;Printf.sprintf "for 0 <= i < %d:" n;"  "^call "p"])) [3;20];
    List.iter (fun n -> r4 ~timed:["t"] (Printf.sprintf "T10 %d trips through a walked gadget" n)
      (rv_mid_unr n (rv_par n 200)) (rv_mid_loop n (rv_par n 200))) [4;40];
    (* A shared call whose key leaves Program_all out: its visits come long after every
       parity read and every store (both marks below the floor), then a late store and a
       last visit; walked as shared calls (`walk shared-calls`) and through the unit memo. *)
    let gm4 = gm @ gadget "u" [] ["extract Aux[0][0] rounds=2000 using ancilla[0,1) -> syndrome[0,2000)"]
      @ gadget "s1" ["cb"] ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)";"source c[cb] <- c[0,3)"] in
    let ws = List.init 12 (fun _ -> call "w") in
    let f4 = stage ~gadgets:gm4 ([calls "s1" 7] @ ws @ [call "mid"] @ ws @ [call "mid"] @ ws @ [call "mid"]
      @ List.init 3 (fun _ -> call "u") @ [calls "s1" 10;call "mid"]) in
    r4 ~timed:["p";"s1";"u";"w"] ~decompose:["mid"] ~shared_calls:true "T17 shared call, Program_all below the floor, then a store" f4 f4;
    r4 ~timed:["p";"s1";"u";"w"] "T17b the same through the unit memo" f4 f4;
    let f5 = stage ~gadgets:gm4 ([calls "s1" 7] @ List.init 10 (fun _ -> call "u") @ ws @ [call "mid"] @ ws @ [call "mid"] @ ws @ [call "mid"]
      @ [calls "s1" 10;call "mid"]) in
    r4 ~timed:["p";"s1";"u";"w"] ~decompose:["mid"] ~shared_calls:true "T18 shared call, Program_all below the floor, store binds the last visit" f5 f5;
    r4 ~timed:["p";"s1";"u";"w"] "T18b the same through the unit memo" f5 f5;
    r4 ~timed:["p";"s1";"u";"w"] "T18c control: without the late store" (stage ~gadgets:gm4 ([calls "s1" 7] @ List.init 10 (fun _ -> call "u") @ ws @ [call "mid"] @ ws @ [call "mid"] @ ws @ [call "mid"; call "mid"]))
      (stage ~gadgets:gm4 ([calls "s1" 7] @ List.init 10 (fun _ -> call "u") @ ws @ [call "mid"] @ ws @ [call "mid"] @ ws @ [call "mid"; call "mid"]));
    same "T3: a store and a wide parity in one unit" (walk (rv_unr ~tr:(trip @ rv_par 4 60) 4 [] []))
      [rv_wide (rv_unr ~tr:(trip @ rv_par 4 60) 4 [] []);rv_wide (rv_loop ~tr:(trip @ rv_par 4 60) 4 [] [])];
    (* Relocated loops nest: a loop inside a loop, each trip of the two on its own cell.
       The nest against the six calls written out and against one run of their statements
       (each copy on bands of its own); then with a statement after the nest that reads the
       cell of an inner trip, which makes the loops loops as any other. *)
    let cell_of i j = i*10+j*3+7 in
    let nest tail = stage ~gadgets:(gadget "t" ["cb"] trip)
      (["for 0 <= i < 3:";"  for 0 <= j < 2:";("    t(i*10 + j*3 + 7, "^rest^")")] @ tail) in
    let written tail = stage ~gadgets:(gadget "t" ["cb"] trip)
      (List.concat (List.init 3 (fun i -> List.init 2 (fun j -> Printf.sprintf "t(%d, %s)" (cell_of i j) rest))) @ tail) in
    let one_run tail = stage (List.concat (List.init 6 (fun k ->
      let cb=cell_of (k/2) (k mod 2) and at=100*k in
      [Printf.sprintf "measure X[Aux[0][0]] -> c[%d,%d)" at (at+3);Printf.sprintf "decode rounds=1 c[%d,%d)" at (at+3);
       Printf.sprintf "source c[%d] <- c[%d,%d)" cb at (at+3);Printf.sprintf "frame on source c[%d] X[Data[0][0]]" cb;
       Printf.sprintf "extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[%d,%d)" at (at+5);
       Printf.sprintf "decode rounds=1 syndrome[%d,%d)" at (at+5)])) @ tail) in
    same "a loop inside a loop, each trip on its own cell" (walk (one_run [])) [walk (nest []);walk (written [])];
    check "a nest on its own cells: one form, one placement" (units (nest [])=(1,1));
    check "the six calls written out: one form, six placements" (units (written [])=(1,6));
    let tail = reader (string_of_int (cell_of 1 1)) in
    same "a cell of an inner trip read after the nest" (walk (one_run tail)) [walk (nest tail);walk (written tail)];
    check "a nest whose cell is read after it: one form, a placement a trip"
      (let forms,placements=units (nest tail) in forms=1 && placements >= 6);
    (* An outer loop whose trips differ in their work is walked trip by trip; the loop
       inside is one loop at every outer trip, on cells that move with both loops. *)
    let work = gadget "v" ["p"] ["for 0 <= g < p:";"  extract Data[0][0] rounds=1 using ancilla[0,5) -> syndrome[0,5)";
      "  decode rounds=1 syndrome[0,5)"] in
    let varying tail = stage ~gadgets:(gadget "t" ["cb"] trip @ work)
      (["for 0 <= i < 3:";("  v(i, "^rest^")");"  for 0 <= j < 2:";("    t(i*10 + j*3 + 7, "^rest^")")] @ tail)
    and varying_written tail = stage ~gadgets:(gadget "t" ["cb"] trip @ work)
      (List.concat (List.init 3 (fun i -> Printf.sprintf "v(%d, %s)" i rest
        :: List.init 2 (fun j -> Printf.sprintf "t(%d, %s)" (cell_of i j) rest))) @ tail) in
    same "a loop inside a loop whose trips differ" (walk (varying_written [])) [walk (varying [])];
    check "a nest whose outer trips differ: one form, one placement" (units (varying [])=(1,1));
    same "a cell of an inner trip read after a nest whose outer trips differ"
      (walk (varying_written tail)) [walk (varying tail)];
    (* An inner loop on cells that do not move with the outer loop: the same cells at every
       outer trip, so the inner loop is not relocated, and the nest is the calls written out. *)
    let reused = stage ~gadgets:(gadget "t" ["cb"] trip)
      ["for 0 <= i < 3:";"  for 0 <= j < 2:";("    t(j*3 + 7, "^rest^")")]
    and reused_written = stage ~gadgets:(gadget "t" ["cb"] trip)
      (List.concat (List.init 3 (fun _ -> List.init 2 (fun j -> Printf.sprintf "t(%d, %s)" (j*3+7) rest)))) in
    same "an inner loop on the same cells at every outer trip" (walk reused_written) [walk reused];
    (* A gadget that calls itself, its calls shared plans (`walk shared-calls`): a band it
       measures and decodes before the call and frames a block under after it is refused
       when the gadget is walked through its calls (Longest_path.check_frames); with the
       frame before the call, it is accepted. Without shared calls the gadget has one
       frame for the stage and nothing is started afresh. *)
    let rec_gadget lines = gadget "w" ["d"] ("for 0 <= g < 1 - (1 - d):" :: List.map (fun l -> "  "^l) lines) in
    let self = "w(d - 1, "^rest^")" in
    let readout = ["measure X[Aux[0][0]] -> c[0,3)";"decode rounds=1 c[0,3)"] and framed = "frame on c[0,3) X[Data[0][0]]" in
    let across = rec_gadget (readout @ [self;framed]) and one_side = rec_gadget (readout @ [framed;self]) in
    let walked ?(shared_calls=true) ?(decompose=["w"]) g = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[]
      ~decompose ~shared_calls ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] (stage ~gadgets:g [("w(2, "^rest^")")])).ticks in
    (match walked across with
     | n -> incr failures; Printf.printf "FAIL a band on both sides of the gadget's call of itself: walked to %d\n%!" n
     | exception Invalid_argument m ->
         List.iter (fun part ->
           check (Printf.sprintf "a band on both sides of the gadget's call of itself: the refusal says `%s` (it says: %s)" part m)
             (try ignore (Str.search_forward (Str.regexp_string part) m 0); true with Not_found -> false))
           ["w is walked through its calls and calls itself between two uses of a record of its frame";"c[0,3)";
            "written by w#";"read by w#";"Keep w as one unit"]);
    same "a band on both sides of the call, the gadget a unit or its calls not shared" (walked ~decompose:[] across)
      [walked ~shared_calls:false across];
    same "a band on one side of the gadget's call of itself" (walked ~decompose:[] one_side) [walked one_side];
    (* A known over-approximation, pinned: a walked gadget's formal that is unavailable at
       one call is unavailable at every call (its unit then reserves what the formal
       decides), where the gadget as a unit is keyed call by call. The round is reserved
       once with the gadget a unit (5) and at both calls when it is walked (10). *)
    let reserved decompose = (Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~decompose
      ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:["T"]
      (stage ~gadgets:(gadget "u" ["p"] ["for 0 <= g < p%2:";"  extract Data[0][0] rounds=5 using ancilla[0,5) -> syndrome[0,25)"]
          @ gadget "mid" ["p"] [("u(p, "^rest^")")])
        [("mid(0, "^rest^")");("mid(T[0], "^rest^")")])).ticks in
    check (Printf.sprintf "an unavailable formal of a unit reserves at its call only: 5 (got %d)" (reserved [])) (reserved []=5);
    check (Printf.sprintf "an unavailable formal of a walked gadget reserves at every call: 10 (got %d)" (reserved ["mid"]))
      (reserved ["mid"]=10) in

  (* ---- The cut changes nothing at the measurement layer ---- *)
  let () =
    let services=Runtime_spec.parse_services (String.concat "\n" ["services s";"tick 1 ns";
      "service joint_pauli_product_measurement 3 ns";"service single_qubit_measurement 1 ns";
      "service measured_outcome_reaction 10 ns";"service ccz_state_preparation 21 ns";
      "service t_state_preparation 21 ns";"service y_state_preparation 7 ns";"service rotation_t_step 26 ns";""]) in
    let walk ?(timed=[]) ?(decompose=[]) lines =
      (Layer_runtime.qppm ~lp:(Longest_path.create `Generate) ~services ~timed ~decompose ~point:[] ~arrays:(fun _ _ -> None)
        ~unknown_tables:[] (Qppm_parse.parse_file (String.concat "\n" (lines @ [""])))).ticks in
    let same name expected results =
      check (Printf.sprintf "%s: %d in every cut (got %s)" name expected (String.concat ", " (List.map string_of_int results)))
        (List.for_all ((=) expected) results) in
    let program lines = "program[q: 4, c: 100]:" :: List.map (fun l -> "  "^l) lines in
    (* A record measured in a gadget through its formal and read by the caller: the
       measurement (1) and its reaction (11), a frame under it, and the reaction of a
       measurement of the framed qubit (21). *)
    let reader = ["when c[5]:";"  frame X q[1]";"measure Z q[1] -> c[9]"] in
    let w = ["gadget w(cb):";"  measure Z q[0] -> c[cb]"] in
    same "PPM: a record measured through a formal and read by the caller" 21 [
      walk (program ("measure Z q[0] -> c[5]" :: reader));
      walk (w @ program ("w(5) @ id()" :: reader));
      walk ~timed:["w"] (w @ ["gadget mid(b):";"  w(b+2) @ id()"] @ program ("mid(3) @ id()" :: reader))];
    (* A call under a guard: the record's reaction (11), then under it a |Y+> state (18), a
       product with it (21), its readout (22) and that outcome's reaction (32). *)
    let g = ["prepare |Y+> -> anc[0]";"measure Z q[1] Z anc[0] -> m[0]";"measure X anc[0] -> m[1]"] in
    let cell = "measure Z q[0] -> c[5]" in
    same "PPM: a call under a guard" 32 [
      walk (program (cell :: "when c[5]:" :: List.map (fun l -> "  "^l) g));
      walk (("gadget g():" :: List.map (fun l -> "  "^l) g) @ program [cell;"when c[5]:";"  g() @ id()"]);
      walk ~decompose:["g"] (("gadget g():" :: List.map (fun l -> "  "^l) g) @ program [cell;"when c[5]:";"  g() @ id()"])];
    (* A wide parity (`walk wide-parities`) after a write of a program record in its own
       unit reads that record too, as when the records are read one by one: what is under
       the parity's outcome waits for the measurement. *)
    let wide lines = (Layer_runtime.qppm ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~wide_parity:2 ~point:[]
      ~arrays:(fun _ _ -> None) ~unknown_tables:[] (Qppm_parse.parse_file (String.concat "
" (lines @ [""])))).ticks in
    let stored = program ["measure Z q[0] -> c[5]";"parity m[0] <- ⊕ k < 4 . (c[k + 5] ∧ 1 != 0)";
      "when m[0]:";"  frame X q[1]";"measure Z q[1] -> m[1]"] in
    let one_by_one=walk stored in
    same "PPM: a wide parity after a program record written in its unit" one_by_one [wide stored];
    check (Printf.sprintf "PPM: the parity waits for the measurement (%d)" one_by_one) (one_by_one > walk (program ["when m[0]:";"  frame X q[1]";"measure Z q[1] -> m[1]"]));
    (* A loop of calls on records that move with its trips: planned once, and equal to the
       same calls written out. *)
    let t = ["gadget t(cb):";"  measure Z q[0] -> c[cb]";"  when c[cb]:";"    frame X q[1]";"  measure Z q[1] -> c[cb+1]"] in
    let looped = t @ program ["for 0 <= i < 4:";"  t(3·i+7) @ id()"]
    and unrolled = t @ program (List.init 4 (fun i -> Printf.sprintf "t(%d) @ id()" (3*i+7))) in
    same "PPM: a loop on records that move with its trips" (walk unrolled) [walk looped];
    let nest = t @ program ["for 0 <= i < 3:";"  for 0 <= j < 2:";"    t(10·i+3·j+7) @ id()"]
    and written = t @ program (List.concat (List.init 3 (fun i -> List.init 2 (fun j -> Printf.sprintf "t(%d) @ id()" (10*i+3*j+7))))) in
    same "PPM: a loop inside a loop, each trip on its own records" (walk written) [walk nest];
    (* the outer trips differ in their work: walked trip by trip, the inner loop one loop *)
    let v = ["gadget v(n):";"  for 0 <= g < n:";"    measure Z q[2] Z q[3] -> m[g]"] in
    let varying = t @ v @ program ["for 0 <= i < 3:";"  v(i) @ id()";"  for 0 <= j < 2:";"    t(10·i+3·j+7) @ id()"]
    and written = t @ v @ program (List.concat (List.init 3 (fun i ->
      Printf.sprintf "v(%d) @ id()" i :: List.init 2 (fun j -> Printf.sprintf "t(%d) @ id()" (10*i+3*j+7))))) in
    same "PPM: a loop inside a loop whose trips differ" (walk written) [walk varying];
    (* A lookup's tree, a call and a record a node, in the inner loop of such a nest, each
       lookup on its own records: the nest against the lookups written out, with the tree a
       unit and with the tree walked through its calls (computed for the first lookup, found
       again at the others). *)
    let tree = ["gadget tree(d, cb):";"  if d != 0:";"    measure Z q[0] -> c[cb+2^(d)-2]";"    when c[cb+2^(d)-2]:";
      "      frame X q[1]";"    tree(d-1, cb) @ id()";"    measure Z q[1] -> m[0]";"    tree(d-1, cb+2^(d-1)-1) @ id()"] in
    let lookups = tree @ v @ program ["for 0 <= i < 2:";"  v(i) @ id()";"  for 0 <= j < 2:";"    tree(2, 7+3·j+6·i) @ id()"]
    and written = tree @ v @ program (List.concat (List.init 2 (fun i ->
      Printf.sprintf "v(%d) @ id()" i :: List.init 2 (fun j -> Printf.sprintf "tree(2, %d) @ id()" (7+3*j+6*i))))) in
    same "PPM: a tree of calls in a nest whose outer trips differ" (walk written) [walk lookups];
    (* ---- REVIEW round 3 (hrs-review-20261204): the PPM layer ---- *)
    let r3_try f = try string_of_int (f ()) with e -> "EXN " ^ Printexc.to_string e in
    let r3_wide ?(timed=[]) ?(decompose=[]) lines = (Layer_runtime.qppm ~lp:(Longest_path.create `Generate) ~services ~timed ~decompose
      ~wide_parity:2 ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] (Qppm_parse.parse_file (String.concat "\n" (lines @ [""])))).ticks in
    let r3_cmp ?(timed=[]) ?(decompose=[]) name lines =
      Printf.printf "REVIEW3P %s: narrow=%s wide=%s\n%!" name (r3_try (fun () -> walk ~timed ~decompose lines))
        (r3_try (fun () -> r3_wide ~timed ~decompose lines)) in
    let gw = ["gadget w():";"  for 0 <= g < 30:";"    measure Z q[1] Z q[0] -> m[g+10]"] in
    let gp = ["gadget p():";"  parity m[0] <- ⊕ k < 4 . (c[3·k + 7] ∧ 1 != 0)";"  when m[0]:";"    frame X q[1]";
      "  for 0 <= g < 20:";"    measure Z q[1] Z q[0] -> m[g+10]"] in
    let gs = ["gadget s(cb):";"  for 0 <= g < 200:";"    measure Z q[2] Z q[3] -> m[g+40]";"  measure Z q[2] -> c[cb]"] in
    let gt = ["gadget t(cb):";"  measure Z q[2] Z q[3] -> m[50]";"  when m[50]:";"    frame X q[3]";"  measure Z q[2] -> c[cb]"] in
    let gt2 = ["gadget t2(cb):";"  for 0 <= g < 30:";"    measure Z q[2] Z q[3] -> m[g+40]";"  measure Z q[2] -> c[cb]"] in
    let all = gw @ gp @ gs @ gt @ gt2 in
    let pr = function l -> all @ program l in
    (* P11: the unit memo (T11 at the PPM layer) *)
    r3_cmp "P11 w; p; s(7); p" (pr ["w() @ id()";"p() @ id()";"s(7) @ id()";"p() @ id()"]);
    (* P5: a guarded wide parity before a relocated loop that stores the cells it reads *)
    let head = ["s(2) @ id()";"when c[2]:";"  parity m[0] <- ⊕ k < 4 . (c[3·k + 7] ∧ 1 != 0)"] in
    r3_cmp "P5 looped" (pr (head @ ["for 0 <= i < 4:";"  t(3·i+7) @ id()"]));
    r3_cmp "P5 written out" (pr (head @ List.init 4 (fun i -> Printf.sprintf "t(%d) @ id()" (3*i+7))));
    (* P9: a wire-bound relocated loop (skipped cycles), then a wide parity over its cells *)
    let tail n = [Printf.sprintf "parity m[0] <- ⊕ k < %d . (c[3·k + 7] ∧ 1 != 0)" n;"when m[0]:";"  frame X q[1]";
      "for 0 <= g < 100:";"  measure Z q[1] Z q[0] -> m[g+10]"] in
    List.iter (fun n ->
      r3_cmp (Printf.sprintf "P9 %d looped" n) (pr (["for 0 <= i < " ^ string_of_int n ^ ":";"  t2(3·i+7) @ id()"] @ tail n));
      r3_cmp (Printf.sprintf "P9 %d written out" n) (pr (List.init n (fun i -> Printf.sprintf "t2(%d) @ id()" (3*i+7)) @ tail n))) [4;40];
    (* P12: a store and a wide parity in two units of one trip *)
    List.iter (fun n ->
      r3_cmp (Printf.sprintf "P12 %d looped" n) (pr ["w() @ id()";"for 0 <= i < " ^ string_of_int n ^ ":";"  s(3·i+7) @ id()";"  p() @ id()"]);
      r3_cmp (Printf.sprintf "P12 %d written out" n) (pr ("w() @ id()" :: List.concat (List.init n (fun i -> [Printf.sprintf "s(%d) @ id()" (3*i+7);"p() @ id()"]))))) [4;12];
    (* P16: a relocated loop inside a gadget walked through its calls, called twice, then a parity *)
    let gm = all @ ["gadget mid(b):";"  for 0 <= i < 4:";"    t2(b+3·i) @ id()"] in
    r3_cmp ~timed:["t2";"w";"p"] "P16 walked mid, looped" (gm @ program ["mid(7) @ id()";"mid(40) @ id()";"p() @ id()"]);
    r3_cmp ~timed:["t2";"w";"p"] "P16 written out" (gm @ program (List.init 4 (fun i -> Printf.sprintf "t2(%d) @ id()" (7+3*i))
      @ List.init 4 (fun i -> Printf.sprintf "t2(%d) @ id()" (40+3*i)) @ ["p() @ id()"]));
    (* P17: a wide parity in the trip of a loop over a walked gadget, many trips *)
    let gq = all @ ["gadget q(b):";"  t2(b) @ id()";"  p() @ id()"] in
    List.iter (fun n ->
      r3_cmp ~timed:["t2";"p"] (Printf.sprintf "P17 %d looped" n) (gq @ program ["for 0 <= i < " ^ string_of_int n ^ ":";"  q(3·i+7) @ id()"]);
      r3_cmp ~timed:["t2";"p"] (Printf.sprintf "P17 %d written out" n) (gq @ program (List.init n (fun i -> Printf.sprintf "q(%d) @ id()" (3*i+7))))) [4;30];
    (* Claim (3) at the PPM layer: no Program_all, the ticks and every certificate *)
    let r3_digest ?(timed=[]) lines =
      let lp=Longest_path.create `Generate in
      let r=Layer_runtime.qppm ~lp ~services ~timed ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[]
        (Qppm_parse.parse_file (String.concat "\n" (lines @ [""]))) in
      let certs=List.sort compare (Hashtbl.fold (fun k v acc -> (k,v)::acc) lp.certificates []) in
      Printf.sprintf "%d/%d/%s" r.ticks (List.length certs) (Digest.to_hex (Digest.string (Marshal.to_string certs []))) in
    List.iteri (fun i (timed,lines) -> Printf.printf "REVIEW3D %d %s\n%!" i (try r3_digest ~timed lines with e -> Printexc.to_string e))
      [[],pr ["w() @ id()";"p() @ id()";"s(7) @ id()";"p() @ id()"];
       [],pr (["for 0 <= i < 40:";"  t2(3·i+7) @ id()"] @ tail 40);
       [],pr ["w() @ id()";"for 0 <= i < 12:";"  s(3·i+7) @ id()";"  p() @ id()"];
       ["t2";"w";"p"],gm @ program ["mid(7) @ id()";"mid(40) @ id()";"p() @ id()"];
       ["t2";"p"],gq @ program ["for 0 <= i < 30:";"  q(3·i+7) @ id()"];
       [],lookups;[],varying;[],nest];
    (* Round 4 at the PPM layer: `walk marks`, `wide-parities`, `free-table-indices` together *)
    let r4_ppm ?(timed=[]) ~pin lines =
      let lp=Longest_path.create `Generate in
      lp.marks_key <- pin;
      (Layer_runtime.qppm ~lp ~services ~timed ?wide_parity:(if pin then Some 2 else None) ~free_table_indices:pin
        ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] (Qppm_parse.parse_file (String.concat "\n" (lines @ [""])))).ticks in
    let r4p ?(timed=[]) name exact_lines lines =
      let exact=r4_ppm ~timed ~pin:false exact_lines in
      let got=try r4_ppm ~timed ~pin:true lines with e -> Printf.printf "EXN %s\n" (Printexc.to_string e); -1 in
      Printf.printf "REVIEW4P %s: exact=%d pinnacle-walk=%d%s\n%!" name exact got (if got < exact then "  <-- BELOW" else "") in
    let wr n f = List.init n f in
    r4p "P11" (pr ["w() @ id()";"p() @ id()";"s(7) @ id()";"p() @ id()"]) (pr ["w() @ id()";"p() @ id()";"s(7) @ id()";"p() @ id()"]);
    r4p "P5" (pr (head @ wr 4 (fun i -> Printf.sprintf "t(%d) @ id()" (3*i+7)))) (pr (head @ ["for 0 <= i < 4:";"  t(3·i+7) @ id()"]));
    List.iter (fun n -> r4p (Printf.sprintf "P9 %d" n) (pr (wr n (fun i -> Printf.sprintf "t2(%d) @ id()" (3*i+7)) @ tail n))
      (pr (["for 0 <= i < " ^ string_of_int n ^ ":";"  t2(3·i+7) @ id()"] @ tail n))) [4;40];
    List.iter (fun n -> r4p (Printf.sprintf "P12 %d" n) (pr ("w() @ id()" :: List.concat (wr n (fun i -> [Printf.sprintf "s(%d) @ id()" (3*i+7);"p() @ id()"]))))
      (pr ["w() @ id()";"for 0 <= i < " ^ string_of_int n ^ ":";"  s(3·i+7) @ id()";"  p() @ id()"])) [4;12];
    r4p ~timed:["t2";"w";"p"] "P16" (gm @ program (wr 4 (fun i -> Printf.sprintf "t2(%d) @ id()" (7+3*i)) @ wr 4 (fun i -> Printf.sprintf "t2(%d) @ id()" (40+3*i)) @ ["p() @ id()"]))
      (gm @ program ["mid(7) @ id()";"mid(40) @ id()";"p() @ id()"]);
    List.iter (fun n -> r4p ~timed:["t2";"p"] (Printf.sprintf "P17 %d" n) (gq @ program (wr n (fun i -> Printf.sprintf "q(%d) @ id()" (3*i+7))))
      (gq @ program ["for 0 <= i < " ^ string_of_int n ^ ":";"  q(3·i+7) @ id()"])) [4;30];
    r4p "P-tree lookups" lookups lookups; r4p "P-varying" varying varying; r4p "P-nest" nest nest;
    same "PPM: the tree walked through its calls, in the nest and written out"
      (walk ~decompose:["tree"] written) [walk ~decompose:["tree"] lookups];
    (* A known over-approximation, pinned: a gadget that calls itself and is walked through
       its calls starts its frame afresh at the inner call, and after that call the outer
       call's records are the inner call's of the same name, so the outer call's measurement
       into m[0] waits for the inner call's. One lookup of depth two takes 32 as a unit (and
       walked through its calls with a record of its own at each depth) and 43 walked through
       its calls. *)
    let one = tree @ program ["tree(2, 7) @ id()"] in
    check (Printf.sprintf "PPM: a gadget that calls itself, as a unit and walked through its calls: 32 and 43 (got %d and %d)"
      (walk one) (walk ~decompose:["tree"] one)) (walk one=32 && walk ~decompose:["tree"] one=43);
    (* A record of the frame on both sides of the gadget's call of itself is refused when the
       gadget is walked through its calls (Longest_path.check_frames): the outer call
       measures into m[0], calls itself (the inner call measures another qubit into m[5]),
       then frames a qubit under m[0] and measures it. A unit, it takes 21; walked, the
       frame would not wait for m[0] and the walk would take 11. The refusal names the
       gadget, the record, the two runs with their statements, and what to do. *)
    let refused name ~mentions lines gadget = match walk ~decompose:[gadget] lines with
      | n -> incr failures; Printf.printf "FAIL %s: walked to %d\n%!" name n
      | exception Invalid_argument m ->
          List.iter (fun part ->
            check (Printf.sprintf "%s: the refusal says `%s` (it says: %s)" name part m)
              (try ignore (Str.search_forward (Str.regexp_string part) m 0); true with Not_found -> false)) mentions in
    let lost = ["gadget tr(d):";"  if d != 0:";"    for 0 <= g < d-1:";"      measure Z q[0] -> m[0]";"    for 0 <= g < 2-d:";
      "      measure Z q[2] -> m[5]";"    tr(d-1) @ id()";"    for 0 <= g < d-1:";"      when m[0]:";"        frame X q[1]";
      "      measure Z q[1] -> m[1]";"program[q: 8, c: 100]:";"  tr(2) @ id()"] in
    check (Printf.sprintf "PPM: a record on both sides of the gadget's call of itself, the gadget a unit: 21 (got %d)" (walk lost))
      (walk lost=21);
    refused "PPM: a record on both sides of the gadget's call of itself, the gadget walked" lost "tr" ~mentions:[
      "tr is walked through its calls and calls itself between two uses of a record of its frame";
      "m[0] as settled";"by tr#1";"by tr#2";"before the call, tr#1:";"measure Z q[0] -> m[0]";
      "after the call, tr#2:";"when m[0]:";"Keep tr as one unit";"or change the stage"];
    (* the same record written again after the call, and a guard on it around the call *)
    refused "PPM: a record written on both sides of the call"
      ["gadget ww(d):";"  if d != 0:";"    measure Z q[0] -> m[0]";"    ww(d-1) @ id()";"    measure Z q[1] -> m[0]";
       "program[q: 4, c: 100]:";"  ww(2) @ id()"] "ww" ~mentions:["m[0]";"by ww#1";"by ww#2"];
    refused "PPM: a guard on a record of the frame around the call"
      ["gadget gd(d):";"  if d != 0:";"    measure Z q[0] -> m[0]";"    when m[0]:";"      gd(d-1) @ id()";
       "program[q: 4, c: 100]:";"  gd(2) @ id()"] "gd" ~mentions:["m[0] as settled";"read by what is under the guard gd#2"];
    (* What is not told apart is refused: m[1], which nothing writes, is read on both sides of
       the call (no dependency), but before the call it is in one run of outcomes with m[0],
       which the run writes, and the walk knows a run as written or not. *)
    refused "PPM: a read on both sides of the call, in a run that is written"
      ["gadget und(d):";"  if d != 0:";"    measure Z q[0] -> m[0]";"    when m[1]:";"      frame X q[1]";"    und(d-1) @ id()";
       "    when m[1]:";"      frame X q[2]";"program[q: 4, c: 100]:";"  und(2) @ id()"] "und"
      ~mentions:["m[1] as settled";"in a run of records written by und#1";"read by und#2"];
    (* A lookup of the installed kind is accepted: its nodes use outcomes before the first call
       of the gadget itself, between the two calls and after the second, each outcome on one
       side of each call, a source cell after both, and its leaves use the outcomes of the
       nodes' names. Walked, it takes what the frame's names add (the fourth rule). *)
    let look = ["gadget look(d, cb):";"  if d != 0:";"    prepare |Y+> -> anc[0]";"    measure Z q[0] Z anc[0] -> m[0]";
      "    measure X anc[0] -> m[1]";"    when m[0]:";"      frame Z q[0]";"    when m[1]:";"      frame Z q[0]";
      "    look(d-1, cb) @ id()";"    prepare |Y+> -> anc[1]";"    measure Z q[1] Z anc[1] -> m[2]";"    measure X anc[1] -> m[3]";
      "    when m[2]:";"      frame Z q[1]";"    when m[3]:";"      frame Z q[1]";"    look(d-1, cb+2^(d-1)-1) @ id()";
      "    measure Z q[1] -> c[cb+2^(d)-2]";"    when c[cb+2^(d)-2]:";"      prepare |Y+> -> anc[2]";
      "      measure Z q[0] Z anc[2] -> m[4]";"      measure X anc[2] -> m[5]";"      when m[4]:";"        frame Z q[0]";
      "  else:";"    measure Z q[2] -> m[0]";"    when m[0]:";"      frame X q[2]";
      "program[q: 4, c: 100]:";"  look(2, 7) @ id()"] in
    check (Printf.sprintf "PPM: a lookup whose outcomes each lie on one side of its calls of itself: 81 a unit, 86 walked (got %d and %d)"
      (walk look) (walk ~decompose:["look"] look)) (walk look=81 && walk ~decompose:["look"] look=86) in

  (* ---- `walk one-record <root>`: the source cells named under the calls of a gadget
     are one record. The merged walk is at least the true longest path (the program as
     one unit, cells exact) and at least the exact walk of the same cut; a program that
     names a merged cell outside the subtree is refused at planning, and a merge that
     leaves one gadget of the subtree out falls below the true longest path (so the
     first check catches it). ---- *)
  let () =
    let services=Runtime_spec.parse_services (String.concat "\n" ["services s";"tick 1 ns";
      "service joint_pauli_product_measurement 3 ns";"service single_qubit_measurement 1 ns";
      "service measured_outcome_reaction 10 ns";"service ccz_state_preparation 21 ns";
      "service t_state_preparation 21 ns";"service y_state_preparation 7 ns";"service rotation_t_step 26 ns";""]) in
    let walk ?(decompose=[]) ?one_record ?one_record_skip ?one_record_keep_cut ?(guard_rule=true) lines =
      let lp=Longest_path.create `Generate in
      lp.guard_writes<-guard_rule;
      (Layer_runtime.qppm ~lp ~services ~timed:[] ~decompose ?one_record ?one_record_skip ?one_record_keep_cut
        ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] (Qppm_parse.parse_file (String.concat "\n" (lines @ [""])))).ticks in
    let indent = List.map (fun l -> "  "^l) in
    (* [a] measures a cell after a chain of products; [b] waits for it under a guard,
       measures another cell; [r] calls both; [top] holds the program, so that the
       program as one unit (no decomposition) is the true longest path *)
    let gadgets = ["gadget a(cb):";"  for 0 <= g < 6:";"    measure Z q[0] Z q[1] -> m[g]";"  measure Z q[0] -> c[cb]";
      "gadget b(cb):";"  when c[cb]:";"    frame X q[2]";"  measure Z q[2] -> m[0]";"  when m[0]:";"    frame X q[3]";
      "  measure Z q[3] -> c[cb+1]";"  when c[cb+1]:";"    frame X q[2]";
      "gadget r(cb):";"  a(cb) @ id()";"  b(cb) @ id()"] in
    let stage body = gadgets @ ("gadget top():" :: indent body) @ ["program[q: 4, c: 100]:";"  top() @ id()"] in
    let base = ["measure Z q[3] -> c[0]";"r(5) @ id()";"for 0 <= i < 2:";"  r(20+10·i) @ id()";"when c[0]:";"  frame X q[1]"] in
    let s=stage base in
    let truth=walk s and exact=walk ~decompose:["top";"r"] s in
    let merged=walk ~decompose:["top";"r"] ~one_record:"r" s and merged_unit=walk ~one_record:"r" s in
    let mid=walk ~decompose:["top"] ~one_record:"r" s in
    check (Printf.sprintf "one-record: the exact walk is the true longest path here (%d, %d)" exact truth) (exact=truth);
    check (Printf.sprintf "one-record: merged walks at least the true longest path %d (got %d walked, %d with r a unit, %d as one unit)"
      truth merged mid merged_unit) (merged >= truth && mid >= truth && merged_unit >= truth);
    (* a cell the merge joins with the earlier calls' cells: the next call's guard waits
       for every merged write, so the merged walk is strictly above here *)
    check (Printf.sprintf "one-record: the merge adds dependencies (%d > %d)" merged truth) (merged > truth);
    (* the merge left out for b: b's cells are exact while a writes the one record, so
       b's guard no longer waits for a, and the walk falls below the true longest path *)
    let broken=walk ~decompose:["top";"r"] ~one_record:"r" ~one_record_skip:"b" s in
    check (Printf.sprintf "one-record: a merge without b falls below the true longest path (%d < %d)" broken truth) (broken < truth);
    (* refusals at planning: a merged cell named outside the subtree, at a guard, at the
       last trip of a loop, as the result of a measurement, as a parity source, at a
       selector; a gadget of the subtree called from outside; an unknown root *)
    let by_check name f = match f () with
      | v -> check (Printf.sprintf "one-record refuses %s: accepted (%d)" name v) false
      | exception Invalid_argument m ->
          check (Printf.sprintf "one-record refuses %s, by its check (got: %s)" name m)
            (String.starts_with ~prefix:"qppm plan: one-record" m) in
    let by_check_lp name truth f = match f () with
      | v -> check (Printf.sprintf "one-record refuses %s: accepted (%d against a true %d)" name v truth) false
      | exception Invalid_argument m ->
          check (Printf.sprintf "one-record refuses %s, by the guard rule (got: %s)" name m)
            (String.starts_with ~prefix:"longest path: a unit under a guard writes a record the guard reads: " m) in
    let refused name body = by_check name (fun () -> walk ~decompose:["top";"r"] ~one_record:"r" (stage body)) in
    refused "a guard on a merged cell" (base @ ["when c[5]:";"  frame X q[1]"]);
    refused "a cell named at the last trip of a loop" (base @ ["for 0 <= i < 3:";"  measure Z q[1] -> c[19+i]"]);
    refused "a measurement into a merged cell" ("measure Z q[1] -> c[31]" :: base);
    refused "a parity over a range that holds a merged cell" (base @ ["parity m[0] <- ⊕ k < 4 . (c[k + 3] ∧ 1 != 0)"]);
    refused "a selector on a merged cell" (base @ ["measure Z q[1]^c[6] -> m[3]"]);
    refused "a call of a subtree gadget from outside" (base @ ["b(50) @ id()"]);
    by_check "an unknown root" (fun () -> walk ~one_record:"nowhere" s);
    (* accepted: cells beside the merged ones, and a parity over cells apart from them *)
    let beside = base @ ["measure Z q[1] -> c[4]";"measure Z q[1] -> c[7]";"parity m[0] <- ⊕ k < 3 . (c[k + 40] ∧ 1 != 0)"] in
    let t2=walk (stage beside) and m2=walk ~decompose:["top";"r"] ~one_record:"r" (stage beside) in
    check (Printf.sprintf "one-record: cells beside the merged ones are kept, at least the true longest path (%d >= %d)" m2 t2) (m2 >= t2);
    (* a loop of more than 64 trips under the root is bound to the span of its trips: the
       cells of its trips, every other one, are held by the span [1000, 1198]; a cell past it
       is accepted, and one inside it is refused, though no trip names it (conservative) *)
    let wl = ["gadget wl(cb):";"  for 0 <= i < 100:";"    measure Z q[0] Z q[1] -> m[0]";"    measure Z q[0] -> c[cb+2·i]";
      "  when c[cb+198]:";"    frame X q[2]"] in
    let wstage extra = wl @ ("gadget top():" :: indent (["wl(1000) @ id()";"wl(2000) @ id()"] @ extra)) @ ["program[q: 4, c: 3000]:";"  top() @ id()"] in
    let past=wstage ["measure Z q[2] -> c[1199]";"when c[1199]:";"  frame X q[3]"] in
    let wt=walk past and wm=walk ~decompose:["top"] ~one_record:"wl" past in
    check (Printf.sprintf "one-record: a looped root, a cell past its span accepted, at least the true longest path (%d >= %d)" wm wt) (wm >= wt);
    by_check "a cell inside a looped root's span that no trip names" (fun () ->
      walk ~decompose:["top"] ~one_record:"wl" (wstage ["measure Z q[2] -> c[1001]"]));
    (* A guard on the one record over a unit that writes it (review, 2026-12-05): a(41)
       writes c[42] under `when c[42]`; the exact walk refuses it by its write marks, and
       with the merge the guard's latest write is the one record's, the end of the loop,
       onto which the zero-duration parity is raised, so the marks tie. The rule by record
       identity refuses it; left to the marks, the merged walk is accepted below the
       true longest path (the program as one unit). *)
    let break_stage = ["gadget a(cb):";"  when m[0]:";"    when m[2]:";"      frame X q[1]";
      "    parity c[cb + (cb mod 4)] <- ⊕ t < 3 . (m[t] ∧ 1 != 0)";"  b(cb+1) @ id()";
      "gadget b(cb):";"  measure Z q[1] Z q[3] -> m[1]";
      "gadget r(cb):";"  for 0 <= i < 62:";"    measure Z q[0] Z q[1] -> m[0]";"    measure Z q[0] -> c[cb + i / 8]";
      "  b(cb+0) @ id()";"  when c[cb+2]:";"    a(cb+1) @ id()";
      "gadget top():";"  r(40) @ id()";"program[q: 4, c: 300]:";"  top() @ id()"] in
    let bt=walk break_stage in
    refuses "one-record: the exact walk refuses a unit under a guard that writes its record"
      (fun () -> walk ~decompose:["top";"r"] break_stage);
    by_check_lp "a unit under a guard on the one record that writes it" bt
      (fun () -> walk ~decompose:["top";"r"] ~one_record:"r" break_stage);
    let marks_only=walk ~decompose:["top";"r"] ~one_record:"r" ~guard_rule:false break_stage in
    check (Printf.sprintf "one-record: left to the write marks, the guard falls below the true longest path (%d < %d)" marks_only bt)
      (marks_only < bt);
    Printf.printf "ONE-RECORD guard: true %d, left to the marks %d\n%!" bt marks_only;
    (* The guard rule holds in every walk, with no option (review, 2026-12-05): r(40)
       calls a(41) under `when c[42]`, and a's zero-duration parity writes c[42] at the
       guard's latest write, so the write marks tie and the walk took it before the
       rule. The rule refuses it; turned off, the walk accepts it. *)
    let by_rule ?(names="") name f = match f () with
      | v -> check (Printf.sprintf "the guard rule refuses %s: accepted (%d)" name v) false
      | exception Invalid_argument m ->
          let prefix="longest path: a unit under a guard writes a record the guard reads: " in
          let has sub = let n=String.length sub and k=String.length m in
            let rec at i = i+n <= k && (String.sub m i n=sub || at (i+1)) in at 0 in
          check (Printf.sprintf "the guard rule refuses %s, naming %S (got: %s)" name names m)
            (String.starts_with ~prefix m && has names) in
    let hole = ["gadget a(cb):";"  frame X q[1]";"  parity c[cb+1] <- ⊕ t < 1 . (m[t] ∧ 1 != 0)";"  measure Z q[1] -> m[1]";
      "gadget r(cb):";"  measure Z q[1] -> m[1]";"  when c[cb+2]:";"    a(cb+1) @ id()";
      "gadget top():";"  r(40) @ id()";"program[q: 4, c: 300]:";"  top() @ id()"] in
    let ht=walk hole in
    by_rule ~names:"program record" "a unit under a guard that writes its cell, with no option"
      (fun () -> walk ~decompose:["top";"r"] hole);
    let hoff=walk ~decompose:["top";"r"] ~guard_rule:false hole in
    Printf.printf "GUARD-RULE hole: true %d, without the rule %d\n%!" ht hoff;
    (* By overlap: `when m[2]` reads the run [2, 3) of r's outcomes, and the parity
       under it writes m[2] in the run [1, 3) of its unit, another record that holds
       the guard's; a write at the guard's latest write, so the marks tie. *)
    let over = ["gadget s():";"  measure Z q[3] -> m[0]";
      "gadget r():";"  for 0 <= g < 4:";"    measure Z q[0] Z q[1] -> m[0]";"  measure Z q[1] -> m[1]";
      "  measure Z q[2] -> m[2]";"  when m[2]:";"    parity m[2] <- ⊕ t < 1 . (m[t + 1] ∧ 1 != 0)";"    s() @ id()";
      "gadget top():";"  r() @ id()";"program[q: 4, c: 300]:";"  top() @ id()"] in
    let ot=walk over in
    by_rule ~names:"run [1, 3)" "a unit under an outcome guard that writes a run over its record"
      (fun () -> walk ~decompose:["top";"r"] over);
    let ooff=walk ~decompose:["top";"r"] ~guard_rule:false over in
    Printf.printf "GUARD-RULE overlap: true %d, without the rule %d\n%!" ot ooff;
    (* The review's case of overlap (run_overlap.qppm): `when m[0]` reads the run [0, 1),
       and the unit under it writes m[0] in its run [0, 2); one unit takes 23, and the
       cut walk without the rule takes 22, below it. *)
    let rover = ["gadget z():";"  frame X q[3]";"gadget w():";"  measure Z q[0] -> m[0]";"  when m[0]:";
      "    measure Z q[1] -> m[3]";"    parity m[0] <- ⊕ t < 1 . (m[t+7] ∧ 1 != 0)";"    parity m[1] <- ⊕ t < 1 . (m[t+7] ∧ 1 != 0)";
      "    measure Z q[2] -> m[4]";"    z() @ id()";"gadget top():";"  w() @ id()";"program[q: 4, c: 300]:";"  top() @ id()"] in
    let rt=walk rover in
    by_rule ~names:"run [0, 2)" "a unit under an outcome guard that writes a run over its record (review)"
      (fun () -> walk ~decompose:["top";"w"] rover);
    by_rule ~names:"run [0, 2)" "the same with w merged as one record"
      (fun () -> walk ~decompose:["top";"w"] ~one_record:"w" rover);
    let roff=walk ~decompose:["top";"w"] ~guard_rule:false rover in
    check (Printf.sprintf "the guard rule: without it, the review's overlap falls below the true longest path (%d < %d)" roff rt)
      (roff < rt);
    Printf.printf "GUARD-RULE run overlap: true %d, without the rule %d\n%!" rt roff;
    (* a gadget of the subtree named program would take the program body's runs in *)
    by_check "a subtree gadget named program" (fun () ->
      walk ~one_record:"r2" ["gadget program(cb):";"  measure Z q[0] -> c[cb]";"gadget r2(cb):";"  program(cb) @ id()";
        "program[q: 4, c: 100]:";"  r2(5) @ id()"]);
    (* the same cut: planned as the exact walk is, the merge alone, at least the exact walk *)
    List.iter (fun (name,decompose) ->
      let kept=walk ~decompose ~one_record:"r" ~one_record_keep_cut:true s and plain=walk ~decompose s in
      check (Printf.sprintf "one-record: at least the exact walk of the same cut, %s (%d >= %d)" name kept plain) (kept >= plain))
      ["r walked",["top";"r"];"r a unit",["top"];"one unit",[]];
    Printf.printf "ONE-RECORD truth=%d exact=%d merged=%d (r a unit %d, one unit %d) without-b=%d beside=%d/%d same-cut=%d/%d\n%!"
      truth exact merged mid merged_unit broken m2 t2
      (walk ~decompose:["top";"r"] ~one_record:"r" ~one_record_keep_cut:true s) exact in

  (* ---- The cut changes nothing at the program layer: a Toffoli of a timed macro takes
     10, nothing else takes time ---- *)
  let () =
    let services=Runtime_spec.parse_services "services s\ntick 1 ns\nservice tof 10 ns\n" in
    let walk macros lines =
      (Layer_runtime.prog ~lp:(Longest_path.create `Generate) ~services ~macros:(List.map (fun m -> m,"tof") macros)
        ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[]
        (Prog.parse_file (String.concat "\n" (("map id()(i) = i" :: "" :: lines) @ [""])))).ticks in
    let same name expected results =
      check (Printf.sprintf "%s: %d in every cut (got %s)" name expected (String.concat ", " (List.map string_of_int results)))
        (List.for_all ((=) expected) results) in
    let t = ["gadget t[q: 6](a):";"  CCX(a, a+1, a+2)";""] in
    let w = ["gadget w[q: 6, c: cb+1](cb):";"  measure (2) ↦ c[cb]";""] in
    let program lines = "program p[q: 6, c: 100]:" :: List.map (fun l -> "  "^l) lines in
    (* A record measured in a gadget through its formal, after a Toffoli on its qubit (10),
       and read by the caller before a second Toffoli (20). *)
    let reader = ["when c[5]:";"  X(3)";"t(3) @ id()"] in
    same "prog: a record measured through a formal and read by the caller" 20 [
      walk ["t"] (t @ program ("t(0) @ id()" :: "measure (2) ↦ c[5]" :: reader));
      walk ["t"] (t @ w @ program ("t(0) @ id()" :: "w(5) @ id()" :: reader));
      walk ["t"] (t @ w @ ["gadget mid[q: 6, c: b+3](b):";"  t(0) @ id()";"  w(b+2) @ id()";""]
        @ program ("mid(3) @ id()" :: reader))];
    (* A timed macro called under a guard waits for the guard's record: one unit of both
       Toffolis and the guard, and the second Toffoli a unit under the guard. *)
    same "prog: a call under a guard" 20 [
      walk ["all"] (["gadget all[q: 6, c: 6]():";"  CCX(0, 1, 2)";"  measure (2) ↦ c[5]";"  when c[5]:";"    CCX(3, 4, 5)";""]
        @ program ["all() @ id()"]);
      walk ["t"] (t @ program ["t(0) @ id()";"measure (2) ↦ c[5]";"when c[5]:";"  t(3) @ id()"])] in

  (* ---- `walk wide-parities` at the program layer: a parity guard over more than
     [wide_parity] records reads every program record (Program_all) instead of each. A
     Toffoli of a timed macro takes 10. Wide against the records read one by one (the exact
     longest path) where the parity reads every record stored, looped against written out. ---- *)
  let () =
    let services=Runtime_spec.parse_services "services s\ntick 1 ns\nservice tof 10 ns\n" in
    let parse lines = Prog.parse_file (String.concat "\n" (("map id()(i) = i" :: "" :: lines) @ [""])) in
    let run ?wide_parity ?(decompose=[]) macros lines =
      let lp=Longest_path.create `Generate in
      let r=Layer_runtime.prog ~lp ?wide_parity ~decompose ~services ~macros:(List.map (fun m -> m,"tof") macros)
        ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] (parse lines) in
      lp,r in
    let walk ?wide_parity ?decompose macros lines = (snd (run ?wide_parity ?decompose macros lines)).ticks in
    let wide ?decompose macros lines = walk ~wide_parity:2 ?decompose macros lines in
    let same name expected results =
      check (Printf.sprintf "prog wide: %s: %d in every walk (got %s)" name expected (String.concat ", " (List.map string_of_int results)))
        (List.for_all ((=) expected) results) in
    let program lines = "program p[q: 9, c: 1000]:" :: List.map (fun l -> "  "^l) lines in
    let gadget head body = head :: List.map (fun l -> "  "^l) body @ [""] in
    let tof k a = List.init k (fun _ -> Printf.sprintf "CCX(%d, %d, %d)" a (a+1) (a+2)) in
    (* s: a store after a Toffoli on 0..2; p n: a parity over n cells guarding a Toffoli
       on 6..8 (a parity guard holds no call at this layer) *)
    let parity n = Printf.sprintf "when ⊕ k < %d . (c[k*3 + 7] ∧ 1 != 0):" n in
    let g_s = gadget "gadget s[q: 9, c: 1000](cb):" (tof 1 0 @ ["measure (2) ↦ c[cb]"]) in
    let g_p n = gadget "gadget p[q: 9, c: 1000]():" (parity n :: List.map (fun l -> "  "^l) (tof 1 6)) in
    let par = ["p() @ id()"] in
    let looped ?(g=[]) n head tail = g @ g_s @ program (head @ [Printf.sprintf "for 0 <= i < %d:" n;"  s(i*3 + 7) @ id()"] @ tail) in
    let unrolled ?(g=[]) n head tail = g @ g_s @ program (head @ List.init n (fun i -> Printf.sprintf "s(%d) @ id()" (i*3+7)) @ tail) in
    let four ?g ?(m=["p";"s"]) name n head tail =
      let exact=walk m (unrolled ?g n head tail) in
      same name exact [wide m (unrolled ?g n head tail);wide m (looped ?g n head tail);walk m (looped ?g n head tail)];
      exact in
    (* T2/T9b: n trips, each store on the chain of the last, then a parity over every cell *)
    List.iter (fun n ->
      let e=four ~g:(g_p n) (Printf.sprintf "T2 %d stores then a parity over all of them" n) n [] par in
      check (Printf.sprintf "prog wide: T2 the parity waits for the last store: %d" e) (e=10*n+10)) [4;40;200];
    (* T5: a guarded parity before the loop, delayed by a guard on a cell stored late (50):
       every store of the loop waits for the parity's read (write after read) *)
    let late = ["h() @ id()";"when c[2]:";"  p() @ id()"] in
    let g_h = gadget "gadget h[q: 9, c: 1000]():" (tof 5 3 @ ["measure (5) ↦ c[2]"]) in
    List.iter (fun n ->
      let e=four ~g:(g_h @ g_p 4) ~m:["h";"p";"s"] (Printf.sprintf "T5 a guarded parity before a %d-trip loop" n) n late [] in
      check (Printf.sprintf "prog wide: T5 the stores wait for the parity's read at 50: %d" e) (e=50+10*n)) [4;24];
    (* T3: a store and a parity in one unit, every trip; the parity of trip i reads its
       own unit's store (at 10i), so the last body ends at 10n+10 *)
    let g_s3 = gadget "gadget s[q: 9, c: 1000](cb):" (tof 1 0 @ ["measure (2) ↦ c[cb]";parity 4] @ List.map (fun l -> "  "^l) (tof 1 6)) in
    let t3 f n = g_s3 @ program (f n) in
    let lp3 n = [Printf.sprintf "for 0 <= i < %d:" n;"  s(i*3 + 7) @ id()"] and up3 n = List.init n (fun i -> Printf.sprintf "s(%d) @ id()" (i*3+7)) in
    List.iter (fun n ->
      let exact=walk ["s"] (t3 up3 n) in
      same (Printf.sprintf "T3 %d trips, a store and a parity in each" n) exact [wide ["s"] (t3 up3 n);wide ["s"] (t3 lp3 n);walk ["s"] (t3 lp3 n)];
      check (Printf.sprintf "prog wide: T3 the last parity waits for its own unit's store: %d" exact) (exact=10*n+10)) [4;16;40];
    refuses "prog wide: a store after a wide parity in one unit"
      (fun () -> wide ["r"] (gadget "gadget r[q: 9, c: 1000]():" ([parity 4] @ List.map (fun l -> "  "^l) (tof 1 6) @ ["measure (2) ↦ c[7]"]) @ program ["r() @ id()"]));
    (* T11: the unit memo. p (a parity unit) is applied twice at the same relative wires,
       before and after a late store on a chain of its own (200) *)
    let g_w = gadget "gadget w[q: 9]():" (tof 5 6) in
    let g_s20 = gadget "gadget s[q: 9, c: 1000](cb):" (tof 20 0 @ ["measure (2) ↦ c[cb]"]) in
    let gs = g_w @ g_p 4 @ g_s20 in
    let t11 = gs @ program ["w() @ id()";"p() @ id()";"s(7) @ id()";"p() @ id()"] in
    let e=walk ["p";"s";"w"] t11 in
    check (Printf.sprintf "prog wide: T11 the second parity waits for the store: 210 (got %d)" e) (e=210);
    same "T11 a parity unit applied before and after a store" e [wide ["p";"s";"w"] t11];
    (* T13: the shared-call memo: mid (walked) calls p; visited before and after the store *)
    let gm = gs @ gadget "gadget mid[q: 9, c: 1000]():" ["p() @ id()"] in
    let t13 = gm @ program ["w() @ id()";"mid() @ id()";"mid() @ id()";"s(7) @ id()";"mid() @ id()"] in
    let e=walk ~decompose:["mid"] ["p";"s";"w"] t13 in
    check (Printf.sprintf "prog wide: T13 the last parity waits for the store: 210 (got %d)" e) (e=210);
    same "T13 a walked call of a parity visited before and after a store" e
      [wide ~decompose:["mid"] ["p";"s";"w"] t13;walk ["p";"s";"w"] t13;wide ["p";"s";"w"] t13];
    (* T13b: visits past the longest unit, long after the last parity read; the store comes
       late (1010) on a chain of its own *)
    let gm2 = gm @ gadget "gadget u[q: 9]():" (tof 20 0) @ gadget "gadget s1[q: 9, c: 1000](cb):" (tof 1 0 @ ["measure (2) ↦ c[cb]"]) in
    let ws = List.init 6 (fun _ -> "w() @ id()") and us = List.init 5 (fun _ -> "u() @ id()") in
    let t13b = gm2 @ program (us @ ws @ ["mid() @ id()"] @ ws @ ["mid() @ id()"] @ ws @ ["s1(7) @ id()";"mid() @ id()"]) in
    let m=["p";"s1";"u";"w"] in
    let e=walk ~decompose:["mid"] m t13b in
    check (Printf.sprintf "prog wide: T13b the last parity waits for the late store: 1020 (got %d)" e) (e=1020);
    same "T13b a walked call visited past the longest unit, before and after a store" e
      [wide ~decompose:["mid"] m t13b;walk m t13b;wide m t13b];
    (* Stages with no wide parity: the ticks and every certificate *)
    let digest ?wide_parity ?decompose macros lines =
      let lp,r=run ?wide_parity ?decompose macros lines in
      let certs=List.sort compare (Hashtbl.fold (fun k v acc -> (k,v)::acc) lp.certificates []) in
      Printf.sprintf "%d/%d/%s" r.ticks (List.length certs) (Digest.to_hex (Digest.string (Marshal.to_string certs []))) in
    List.iteri (fun i (decompose,macros,lines) ->
      Printf.printf "PROGD %d %s\n%!" i (try digest ~decompose macros lines with e -> Printexc.to_string e))
      [[],["p";"s"],unrolled ~g:(g_p 40) 40 [] par;[],["p";"s"],looped ~g:(g_p 40) 40 [] par;[],["h";"p";"s"],looped ~g:(g_h @ g_p 4) 24 late [];
       [],["s"],t3 lp3 16;[],["p";"s";"w"],t11;["mid"],["p";"s";"w"],t13;["mid"],m,t13b] in

  (* ---- REVIEW round 5 (hrs-review-20261204): the prog layer ---- *)
  let () =
    let services=Runtime_spec.parse_services "services s\ntick 1 ns\nservice tof 10 ns\n" in
    let parse lines = Prog.parse_file (String.concat "\n" (("map id()(i) = i" :: "" :: lines) @ [""])) in
    let r5_run ?(decompose=[]) macros lines =
      let lp=Longest_path.create `Generate in
      let r=Layer_runtime.prog ~lp ~decompose ~services ~macros:(List.map (fun m -> m,"tof") macros)
        ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] (parse lines) in
      lp,r in
    let program ?(c="1000") lines = Printf.sprintf "program p[q: 9, c: %s]:" c :: List.map (fun l -> "  "^l) lines in
    let gadget head body = head :: List.map (fun l -> "  "^l) body @ [""] in
    let tof k a = List.init k (fun _ -> Printf.sprintf "CCX(%d, %d, %d)" a (a+1) (a+2)) in
    let parity n = Printf.sprintf "when ⊕ k < %d . (c[k*3 + 7] ∧ 1 != 0):" n in
    let ind l = List.map (fun x -> "  "^x) l in
    let g_s = gadget "gadget s[q: 9, c: 1000](cb):" (tof 1 0 @ ["measure (2) ↦ c[cb]"]) in
    let g_s20 = gadget "gadget s[q: 9, c: 1000](cb):" (tof 20 0 @ ["measure (2) ↦ c[cb]"]) in
    let g_w = gadget "gadget w[q: 9]():" (tof 5 6) in
    let g_pm n = gadget "gadget pm[q: 9, c: 1000]():" (parity n :: ind ["measure (6) ↦ c[500]"]) in
    let g_r = gadget "gadget r[q: 9, c: 1000]():" ["when c[500]:";"  CCX(3, 4, 5)"] in
    let g_pn n = gadget "gadget pn[q: 9, c: 1000]():" (parity n :: ind ("when c[2]:" :: ind (tof 1 6))) in
    let g_np n = gadget "gadget np[q: 9, c: 1000]():" ("when c[2]:" :: ind (parity n :: ind (tof 1 6))) in
    let g_h = gadget "gadget h[q: 9, c: 1000]():" (tof 5 3 @ ["measure (5) ↦ c[2]"]) in
    let g_p n = gadget "gadget p[q: 9, c: 1000]():" (parity n :: ind (tof 1 6)) in
    let big = "4611686018427387899" in
    let g_x = gadget "gadget x[q: 9, c: 4611686018427387900]():" (tof 3 0 @ ["measure (2) ↦ c["^big^"]"]) in
    let g_y = gadget "gadget y[q: 9, c: 4611686018427387900]():" ["when c["^big^"]:";"  CCX(6, 7, 8)"] in
    let g_z = gadget "gadget z[q: 9, c: 4611686018427387900]():" (tof 1 3 @ ["measure (5) ↦ c[9]"]) in
    let cases = [
      (* 0..2: a measurement under a parity guard, read later *)
      "A pm then r",[],["pm";"r";"s"],g_s @ g_pm 4 @ g_r @ program (List.init 4 (fun i -> Printf.sprintf "s(%d) @ id()" (i*3+7)) @ ["pm() @ id()";"r() @ id()"]);
      "A pm then r, looped",[],["pm";"r";"s"],g_s @ g_pm 4 @ g_r @ program ["for 0 <= i < 4:";"  s(i*3 + 7) @ id()";"pm() @ id()";"r() @ id()"];
      (* nested guards *)
      "N parity { record }",[],["h";"pn";"s"],g_s @ g_h @ g_pn 4 @ program ("h() @ id()" :: List.init 4 (fun i -> Printf.sprintf "s(%d) @ id()" (i*3+7)) @ ["pn() @ id()"]);
      "N record { parity }",[],["h";"np";"s"],g_s @ g_h @ g_np 4 @ program ("h() @ id()" :: List.init 4 (fun i -> Printf.sprintf "s(%d) @ id()" (i*3+7)) @ ["np() @ id()"]);
      "N record { parity }, looped",[],["h";"np";"s"],g_s @ g_h @ g_np 4 @ program ["h() @ id()";"for 0 <= i < 4:";"  s(i*3 + 7) @ id()";"np() @ id()"];
      (* a store and a parity in two units of one trip of a relocated loop *)
      "T12 4",[],["p";"s";"w"],g_w @ g_p 4 @ g_s20 @ program ("w() @ id()" :: List.concat (List.init 4 (fun i -> [Printf.sprintf "s(%d) @ id()" (i*3+7);"p() @ id()"])));
      "T12 4 looped",[],["p";"s";"w"],g_w @ g_p 4 @ g_s20 @ program ["w() @ id()";"for 0 <= i < 4:";"  s(i*3 + 7) @ id()";"  p() @ id()"];
      "T12 30",[],["p";"s";"w"],g_w @ g_p 30 @ g_s20 @ program ("w() @ id()" :: List.concat (List.init 30 (fun i -> [Printf.sprintf "s(%d) @ id()" (i*3+7);"p() @ id()"])));
      "T12 30 looped",[],["p";"s";"w"],g_w @ g_p 30 @ g_s20 @ program ["w() @ id()";"for 0 <= i < 30:";"  s(i*3 + 7) @ id()";"  p() @ id()"];
      (* the record whose index is the sentinel's (max_int - 4), and a parity after it *)
      "X sentinel-index record",[],["x";"y";"z"],g_x @ g_y @ g_z @ program ~c:"4611686018427387900" ["x() @ id()";"z() @ id()";"y() @ id()"];
      "X2 sentinel-index record read after a later store of another record",[],["x";"y";"z5"],g_x @ g_y
        @ gadget "gadget z5[q: 9, c: 4611686018427387900]():" (tof 5 3 @ ["measure (5) ↦ c[9]"]) @ program ~c:"4611686018427387900" ["x() @ id()";"z5() @ id()";"y() @ id()"];
      "X3 an index one below the sentinel",[],["x";"y";"z5"],
        gadget "gadget x[q: 9, c: 4611686018427387900]():" (tof 3 0 @ ["measure (2) ↦ c[4611686018427387898]"])
        @ gadget "gadget y[q: 9, c: 4611686018427387900]():" ["when c[4611686018427387898]:";"  CCX(6, 7, 8)"]
        @ gadget "gadget z5[q: 9, c: 4611686018427387900]():" (tof 5 3 @ ["measure (5) ↦ c[9]"]) @ program ~c:"4611686018427387900" ["x() @ id()";"z5() @ id()";"y() @ id()"];
      (* a parity guard around a call of a separate unit that stores *)
      "B parity guard around a storing unit",[],["s";"h"],g_s @ g_h @ program (List.init 4 (fun i -> Printf.sprintf "s(%d) @ id()" (i*3+7)) @ [parity 4;"  h() @ id()"]);
    ] in
    List.iter (fun (name,decompose,macros,lines) ->
      let t f = try string_of_int (f ()) with e -> "EXN "^Printexc.to_string e in
      let w f = t (fun () -> let lp=Longest_path.create `Generate in
        (Layer_runtime.prog ~lp ~wide_parity:2 ~decompose ~services ~macros:(List.map (fun m -> m,"tof") macros)
          ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] (f ())).ticks) in
      Printf.printf "REVIEW5 %s: exact=%s wide=%s\n%!" name (t (fun () -> (snd (r5_run ~decompose macros lines)).ticks)) (w (fun () -> parse lines))) cases;
    List.iteri (fun i (name,decompose,macros,lines) ->
      let d=try let lp,r=r5_run ~decompose macros lines in
        let certs=List.sort compare (Hashtbl.fold (fun k v acc -> (k,v)::acc) lp.Longest_path.certificates []) in
        Printf.sprintf "%d/%d/%s" r.ticks (List.length certs) (Digest.to_hex (Digest.string (Marshal.to_string certs []))) with e -> Printexc.to_string e in
      Printf.printf "REVIEW5D %d %s: %s\n%!" i name d) cases;
    (* X2 as a check: without the option the record of the sentinel's index is a record
       as any other (y reads it at 30 and ends at 40, z5 ends at 50, as at 8abf1c6ba);
       with it, that index is refused *)
    let _,decompose,macros,lines=List.find (fun (n,_,_,_) -> String.length n >= 3 && String.sub n 0 3 = "X2 ") cases in
    let e=(snd (r5_run ~decompose macros lines)).ticks in
    check (Printf.sprintf "prog: the record of the sentinel's index, without wide parities, is a record as any other: 50 (got %d)" e) (e=50);
    refuses "prog wide: a record of the sentinel's index" (fun () ->
      (Layer_runtime.prog ~lp:(Longest_path.create `Generate) ~wide_parity:2 ~decompose ~services ~macros:(List.map (fun m -> m,"tof") macros)
        ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] (parse lines)).ticks) in
  (* A known over-approximation, pinned: the lagging-wire rule. A unit whose wires are
     ready more than its own length apart starts its early wire at the late one less that
     length, so the early wire leaves the unit later than its events need (here at 91 and
     not at 1), and a later unit on that wire alone ends at 121 where the events allow 110. *)
  let lp=Longest_path.create `Generate in
  let before=unit lp [ev "g" [|1|]] [100]
  and split=unit lp [ev "g" [|0|];ev "g" [|1|]] [1;10]
  and after=unit lp [ev "g" [|0|]] [30] in
  check "the lagging-wire rule delays a wire's release: 121" (path lp (seq [charge before;charge split;charge after])=121);

  refuses "two records of one unit named alike" (fun () ->
    unit (Longest_path.create `Generate) ~record_id:(fun _ -> Longest_path.Program 0)
      [ev ~writes:[|1|] "a" [|0|];ev ~writes:[|2|] "b" [|1|]] [1;1]);

  (* A unit placed by a translation is the same form on moved wires. *)
  let lp=Longest_path.create `Generate in
  let u=unit lp [ev "g" [|0|];ev "h" [|0;1|]] [10;2] in
  let moved=Longest_path.translate lp u 2 in
  check "a translated unit on disjoint wires overlaps: 12" (path lp (seq [charge u;charge moved])=12);
  let lp=Longest_path.create `Generate in
  let u=unit lp [ev "g" [|0|];ev "h" [|0;1|]] [10;2] in
  let moved=Longest_path.translate lp u 1 in
  check "a translated unit sharing a wire waits: 24" (path lp (seq [charge u;charge moved])=24);

  (* Unit-local ancillas start at zero and do not link units. *)
  let lp=Longest_path.create `Generate in
  let x=unit lp ~is_local:(fun q -> q=99) [ev "prep" [|99|];ev "use" [|99;0|]] [4;1] in
  check "a fresh ancilla is prepared ahead: 5" (path lp (seq [charge x;charge x])=6);

  (* A unit is reused from its memo once its program wires pass its own alone
     length, whatever the longest unit: the reused result equals a fresh one. *)
  let lp=Longest_path.create `Generate in
  let big=unit lp [ev "slow" [|5|]] [1000] in
  let u=unit lp ~is_local:(fun q -> q=99) [ev "prep" [|99|];ev "cx" [|99;0|]] [50;1] in
  let v=unit lp [ev "g" [|0|]] [100] in
  let t=path lp (seq [charge big;charge v;charge u;charge v;charge u]) in
  check (Printf.sprintf "fresh ancillas ahead of a late entry, beside a longer unit: 1000 and 202 (got %d)" t)
    (t=1000);
  check "the second application is a memo hit" (lp.memo_hits>=1);

  (* An idle zone register far behind the data joins the unit's relative
     frontier: the result is unchanged and the next window's unit is a hit. *)
  let lp=Longest_path.create `Generate in
  let v=unit lp [ev "data" [|0|]] [1000] in
  let window z = unit lp [ev "zone" [|z|];ev "join" [|z;0|]] [3;1] in
  let w6=window 6 and w8=window 8 in
  let t=path lp (seq [charge v;charge w6;charge w8]) in
  check (Printf.sprintf "idle zone wires do not lengthen the path: 1002 (got %d)" t) (t=1002);
  check "the second window is a memo hit" (lp.memo_hits>=1);

  (* `walk marks`: a frame-limited unit, whose record chain runs ahead of its
     wire, gives the same path; with the option its frontier recurs, so its
     repetitions are skipped. *)
  let frame_limited marks n =
    let lp=Longest_path.create `Generate in
    lp.marks_key <- marks;
    let u=unit lp ~is_local:(fun q -> q=99)
        [ev "g" [|0|];ev ~reads:[|1|] "slow" [|99|];ev ~writes:[|1|] "w" [|99|]] [1;10;0] in
    path lp (Layer_walk.Plan_repeat (Z.of_int n,charge u)) in
  let off=frame_limited false 1000 and on=frame_limited true 1000 in
  check (Printf.sprintf "a record chain ahead of its wire: 10,000 with and without marks (got %d, %d)" off on)
    (off=10_000 && on=10_000);
  check "with marks, 10^9 frame-limited repetitions skipped exactly"
    (frame_limited true 1_000_000_000=10_000_000_000);

  (* `walk wide-parities`: Program_all reads the latest write of any program
     record, is never dropped as unwritten, and a later write of a program
     record waits for that read. *)
  let lp=Longest_path.create `Generate in
  let rid r = if r=9 then Longest_path.Program_all else Longest_path.Program r in
  let w=unit lp ~record_id:rid [ev ~writes:[|3|] "measure" [|0|]] [5]
  and p=unit lp ~record_id:rid [ev ~reads:[|9|] "parity" [|7|]] [2]
  and o=unit lp ~record_id:rid [ev ~writes:[|4|] "overwrite" [|8|]] [1] in
  let t=path lp (seq [charge w;charge p;charge o]) in
  check (Printf.sprintf "a wide parity waits for the latest program write, a later write for it: 8 (got %d)" t) (t=8);

  (* Repetition: whole cycles skipped once the relative frontier recurs. *)
  let lp=Longest_path.create `Generate in
  let s=unit lp [ev "g" [|0|];ev "h" [|1|]] [3;2] in
  check "10^9 repetitions skipped exactly"
    (path lp (Layer_walk.Plan_repeat (Z.of_int 1_000_000_000,charge s))=3_000_000_000);
  (* Wires that drift apart (3 and 1 ticks an iteration) recur only once the
     lagging one is held at the lag distance: found after a start-up. *)
  let lp=Longest_path.create `Generate in
  let s=unit lp [ev "g" [|0|]] [3] and r=unit lp [ev "h" [|1|]] [1] in
  check "10^9 repetitions of a drifting body skipped exactly"
    (path lp (Layer_walk.Plan_repeat (Z.of_int 1_000_000_000,seq [charge s;charge r]))=3_000_000_000
     && lp.applied < 1000);
  let lp=Longest_path.create `Generate in
  let s=unit lp [ev "g" [|0|]] [3] in
  let shared=Layer_walk.Plan_shared (1,seq [charge s;charge s]) in
  check "a shared plan reused from each entry: 12" (path lp (seq [shared;shared])=12);
  let lp=Longest_path.create `Generate in
  let s=unit lp [ev "g" [|0|]] [3] in
  let shared=Layer_walk.Plan_shared (1,seq [charge s;charge s]) in
  let t=path lp (seq [shared;shared;shared]) in
  check (Printf.sprintf "a shared plan's third entry, at the second's relative frontier, is a memo hit: 18 (got %d, %d hits)"
    t lp.shared_hits) (t=18 && lp.shared_hits=1);

  (* Certificates: checked, content-addressed, stored compactly. *)
  let v=[|0;1;127;128;-5;1 lsl 40;max_int/2|] in
  check "a stored certificate decodes to its starts" (Runtime_store.decode (Runtime_store.encode v)=v);
  let build mode durations =
    let lp=Longest_path.create mode in
    let u=unit lp [ev ~writes:[|1|] "m" [|0|];ev ~reads:[|1|] "guard" [|1|]] durations in
    lp,charge u in
  let gen,plan=build `Generate [4;1] in
  check "generated: 5" (path gen plan=5);
  let file=Filename.temp_file "runtime_cases" ".cert" in
  Longest_path.save gen file;
  let chk,plan=build `Check [4;1] in
  Longest_path.load chk file;
  check "a stored certificate is checked: 5" (path chk plan=5 && chk.checked=1);
  let stale,plan'=build `Check [6;1] in
  Longest_path.load stale file;
  refuses "edited durations miss the certificate" (fun () -> path stale plan');
  (* A forged certificate that starts the guard before its record is written. *)
  let forged=Hashtbl.fold (fun k _ acc -> (k,Runtime_store.encode [|0;0|])::acc) gen.certificates [] in
  let bad,plan=build `Check [4;1] in
  List.iter (fun (k,v) -> Hashtbl.replace bad.certificates k v) forged;
  refuses "a premature consumer is refused" (fun () -> path bad plan);
  Sys.remove file;
  (* Checked beside the generation: the same path, and every certificate the
     checker took is one the generator stored. *)
  let build () =
    let lp=Longest_path.create `Generate in
    let u=unit lp [ev ~writes:[|1|] "m" [|0|];ev ~reads:[|1|] "guard" [|1|]] [4;1] in
    let v=unit lp [ev "g" [|0|];ev "h" [|1|]] [3;2] in
    let shared=Layer_walk.Plan_shared (7,seq [charge u;charge v]) in
    lp,seq [charge u;Layer_walk.Plan_repeat (Z.of_int 1000,charge v);shared;shared] in
  let plain,plan=build () in
  let expected=path plain plan in
  let lp,plan=build () in
  lp.beside<-true;
  let t=path lp plan in
  check (Printf.sprintf "checked beside the generation: %d as generated alone (%d)" t expected)
    (t=expected && match lp.beside_check with
      | Some (c,Ok (t',_)) -> t'=t && c.checked > 0 &&
          Hashtbl.fold (fun k v ok -> ok && Hashtbl.find_opt lp.certificates k = Some v) c.certificates true
      | _ -> false);

  (* Unresolved inputs never become free work. *)
  let file=Prog.parse_file "map id()(i) = i\n\nprogram p[q: 2]:\n  g(0) @ id()\n" in
  refuses "an unknown gadget is refused" (fun () ->
    Source_events.extract Source_events.unitary_options ~arrays:(fun _ _ -> None) file ~gadget:"g" ~arguments:[]);
  let file=Prog.parse_file "gadget g[q: 4](n):\n  for 0 <= i < T[n]:\n    X(i)\n" in
  refuses "an unavailable loop bound is refused" (fun () ->
    Source_events.extract {Source_events.unitary_options with unknown_tables=["T"]} ~arrays:(fun _ _ -> None)
      file ~gadget:"g" ~arguments:[Source_events.Value 0]);
  (* A record index beyond the machine integers names one merged record. *)
  let file=Prog.parse_file "gadget g[q: 2](w):\n  measure (0) ↦ c[2^w]\n  measure (1) ↦ c[2^(w+1)]\n" in
  let x=Source_events.extract {Source_events.unitary_options with unitary_only=false} ~arrays:(fun _ _ -> None) file ~gadget:"g"
    ~arguments:[Source_events.Value 100] in
  check "overflowing record indices merge into one record"
    (match x.events with
     | [|a;b|] -> a.writes=[|Source_events.merged_record|] && b.writes=[|Source_events.merged_record|]
     | _ -> false);
  refuses "durations must cover the unit" (fun () -> Longest_path.register (Longest_path.create `Generate)
    ~label:"x" ~durations:[|1|] ~is_local:(fun _ -> false) [|ev "a" [|0|];ev "b" [|1|]|]);
  refuses "a negative duration is refused" (fun () -> Longest_path.register (Longest_path.create `Generate)
    ~label:"x" ~durations:[|-1|] ~is_local:(fun _ -> false) [|ev "a" [|0|]|]);
  check "the empty stage takes no time" (path (Longest_path.create `Generate) Layer_walk.Plan_empty=0);

  (* A run too large for one unit walks one loop level at a time: depth 1 gives one
     unit per row of a table write, depth 2 one per cell. *)
  let file=Qppm_parse.parse_file (String.concat "\n" [
    "gadget g(n):";
    "  for 0 <= l < 3:";
    "    for 0 <= j < 4:";
    "      measure Z q[l] Z q[j+10] -> m[4·l+j]";
    "program[q: 20, c: 1]:";
    "  g(0) @ id()";
    ""]) in
  let units depth =
    let calls=ref [] in
    let split=if depth=0 then [] else ["g",depth] in
    ignore (Qppm_plan.plan ~decompose:["g"] ~split ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] ~timed:[] file
      ~register:(fun _ (c:Qppm_plan.unit_call) _ -> calls:=c.arguments :: !calls;
        [{Layer_walk.tag=Unit_keys.id_tag;count=Gexpr.Lit 1}]));
    List.length (List.sort_uniq compare !calls) in
  check (Printf.sprintf "a run is one unit (got %d)" (units 0)) (units 0=1);
  check (Printf.sprintf "one loop level walked: a unit per row (got %d)" (units 1)) (units 1=3);
  check (Printf.sprintf "two loop levels walked: a unit per cell (got %d)" (units 2)) (units 2=12);

  (* `walk free-table-indices`: the census keys no index into an unavailable
     table, and counts every trip as the keyed census does. *)
  let file=Qppm_parse.parse_file (String.concat "\n" [
    "gadget g(n):";
    "  for 0 <= l < 1000:";
    "    measure Z q[T[l]] -> m[l]";
    "program[q: 20, c: 1000]:";
    "  g(0) @ id()";
    ""]) in
  let m1 free = Option.value ~default:Z.zero (List.assoc_opt "M1"
    (Qppm_plan.census ~free_table_indices:free ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:["T"] file)) in
  check (Printf.sprintf "free table indices: the census counts every trip (got %s)" (Z.to_string (m1 true)))
    (Z.equal (m1 true) (Z.of_int 1000));
  check "free table indices: the census equals the keyed census" (Z.equal (m1 true) (m1 false));
  (* A walked call placed by a shift moves every unit inside it, a nested
     placement added to its caller's (the textbook program's `@ shift(m)`). *)
  let file=Qppm_parse.parse_file (String.concat "\n" [
    "gadget u(k):";
    "  measure Z q[k] -> m[0]";
    "gadget w(k):";
    "  u(k) @ id()";
    "  measure Z q[k+1] -> m[1]";
    "  u(k) @ shift(2)";
    "program[q: 20, c: 2]:";
    "  w(1) @ shift(5)";
    ""]) in
  let shifts=ref [] in
  ignore (Qppm_plan.plan ~decompose:["w"] ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:[] ~timed:[] file
    ~register:(fun key (c:Qppm_plan.unit_call) _ -> shifts:=(key,c.shift) :: !shifts;
      [{Layer_walk.tag=Unit_keys.id_tag;count=Gexpr.Lit 1}]));
  check "a shifted walked call moves its units"
    (List.sort compare !shifts=List.sort compare
      [Qppm_plan.Unit_gadget "u",5;Qppm_plan.Unit_gadget "u",7;Qppm_plan.Unit_segment 1,5]);

  (* Written specifications: absent fields, units, limits. *)
  ignore (Runtime_spec.parse_services "services s\ntick 1 ns\nservice a 3 ns\n");
  refuses "missing tick" (fun () -> Runtime_spec.parse_services "services s\nservice a 1 ns\n");
  refuses "wrong unit" (fun () -> Runtime_spec.parse_services "services s\ntick 1 us\nservice a 1 ns\n");
  refuses "negative duration" (fun () -> Runtime_spec.parse_services "services s\ntick 1 ns\nservice a -1 ns\n");
  refuses "duplicate service" (fun () -> Runtime_spec.parse_services "services s\ntick 1 ns\nservice a 1 ns\nservice a 2 ns\n");
  refuses "a duration that is not a whole tick" (fun () -> Runtime_spec.parse_services "services s\ntick 2 ns\nservice a 3 ns\n");
  refuses "a cap is a System assumption" (fun () -> Runtime_spec.parse_services "services s\ntick 1 ns\nservice a 1 ns cap 2\n");
  refuses "a factory is a System assumption" (fun () -> Runtime_spec.parse_services "services s\ntick 1 ns\nservice a 1 ns\nfactory CCZ count 1 period 1 ns\n");
  let spec="runtime x\nlayer prog\nprogram p\ninputs i\nservices s\nbound 5 ns\n" in
  ignore (Runtime_spec.parse_spec spec);
  refuses "missing bound" (fun () -> Runtime_spec.parse_spec "runtime x\nlayer prog\nprogram p\ninputs i\nservices s\n");
  refuses "duplicate bound" (fun () -> Runtime_spec.parse_spec (spec ^ "bound 6 ns\n"));
  refuses "unknown layer" (fun () -> Runtime_spec.parse_spec "runtime x\nlayer sys\nprogram p\ninputs i\nservices s\nbound 5 ns\n");
  refuses "unknown field" (fun () -> Runtime_spec.parse_spec (spec ^ "slack 1 ns\n"));
  (* How a stage is planned is written with it, never known to the tool. *)
  let planned=Runtime_spec.parse_spec (spec ^ "paper p\nsource s.prog\ntimed add toffoli\ntimed lookup\nreserve T\nspecialize a.args\n") in
  check "planning lines are read"
    (planned.paper=Some "p" && planned.source=Some "s.prog" && planned.timed=["add",Some "toffoli";"lookup",None]
     && planned.reserve=["T"] && planned.specialize=["a.args"]);
  check "planning lines are optional" ((Runtime_spec.parse_spec spec).timed=[]);
  refuses "a macro timed twice" (fun () -> Runtime_spec.parse_spec (spec ^ "timed add\ntimed add toffoli\n"));
  refuses "a timed line with three words" (fun () -> Runtime_spec.parse_spec (spec ^ "timed add toffoli extra\n"));
  refuses "two sources" (fun () -> Runtime_spec.parse_spec (spec ^ "source a\nsource b\n"));
  check "a walk option is read" ((Runtime_spec.parse_spec (spec ^ "walk marks\n")).walk=["marks"]
    && (Runtime_spec.parse_spec spec).walk=[]);
  refuses "an unknown walk option" (fun () -> Runtime_spec.parse_spec (spec ^ "walk fast\n"));
  check "two walk options are read" ((Runtime_spec.parse_spec (spec ^ "walk marks\nwalk wide-parities\n")).walk=["marks";"wide-parities"]);
  check "loop-runs is a walk option" ((Runtime_spec.parse_spec (spec ^ "walk loop-runs\n")).walk=["loop-runs"]);
  check "shared-calls is a walk option" ((Runtime_spec.parse_spec (spec ^ "walk shared-calls\n")).walk=["shared-calls"]);
  refuses "a walk option twice" (fun () -> Runtime_spec.parse_spec (spec ^ "walk marks\nwalk marks\n"));
  check "decompose and split are read"
    (let s=Runtime_spec.parse_spec (spec ^ "decompose g\ndecompose h\nsplit g 2\n") in
     s.decompose=["g";"h"] && s.split=["g",2] && (Runtime_spec.parse_spec spec).split=[]);
  refuses "a gadget decomposed twice" (fun () -> Runtime_spec.parse_spec (spec ^ "decompose g\ndecompose g\n"));
  refuses "a split without a depth" (fun () -> Runtime_spec.parse_spec (spec ^ "split g\n"));
  refuses "a split of depth 0" (fun () -> Runtime_spec.parse_spec (spec ^ "split g 0\n"));
  refuses "a gadget split twice" (fun () -> Runtime_spec.parse_spec (spec ^ "split g 1\nsplit g 2\n"));


  (* A small QEC program: a timed Toffoli gadget called in a loop by an
     ancestor gadget, a Clifford gadget with no timed macro inside, and loose
     statements in the program body. Every call and every loose run is one unit. *)
  begin
  let open Qec_ast in
  let b lo hi = {lo=Gexpr.Lit lo;hi=Gexpr.Lit hi} in
  let data q k = {lfam="LogicData";patch=q;logical=Gexpr.Lit 0;lkind=k;bound_depth=0;lsel=None} in
  let anc a k = {(Source_events.qec_logical_ancilla a) with lkind=k} in
  let merge name t out = Stmt (MergeOp (t,Some {mty="Surface";mname=name;manc=b 0 1;
    mcheck_anc=b 1 2;mout=out;mcommuting=true;mfan=None})) in
  let extract name = Stmt (Extract (Gexpr.Lit 27,Some {eblk={fam=name;blk=Gexpr.Lit 0;log=Gexpr.Lit 0};
    edst=b 0 10;eblocks=2;eanc=None;eparents=None;ephase=None;erange=None})) in
  let surgery name t out = [merge name t out;extract name;Stmt (Split (Some {sblk=name;yields=t}))] in
  let seq xs = List.fold_left (fun a x -> if a=Skip then x else Seq (a,x)) Skip xs in
  let totals={t_bits=Gexpr.Lit 0;t_anc=Gexpr.Lit 0;t_qubits=Gexpr.Lit 0} in
  let bases=["rv_database";"rv_ancillabase";"rv_logicalancillabase";"rv_synbase";"rv_recbase"] in
  let gadget gname params gbody={gname;gbody;gtotals=totals;grequires=[];gmagic_in=[];
    gformals=List.map (fun x -> FIdx x) (params @ bases) @ [FFam ("Surface",Gexpr.Lit 8,"LogicData")]} in
  let call ~relocation n xs=Call (n,xs @ relocation @ [Gexpr.Var "LogicData"]) in
  let inner=call ~relocation:(List.map (fun x -> Gexpr.Var x) bases) in
  let q=Gexpr.Var "q" in
  let file n_calls={params=["N"];witness=[];codes=[];merged_decls=[];fsurgery=[];
    gadgets=[
      gadget "tof" ["q"] (seq ([Stmt (Alloc (ALogical,b 0 3));Stmt (Magic (MCczState,Gexpr.Lit 1,Some (b 0 3)))]
        @ surgery "M0" [data q Z;anc 0 Z] (b 0 2) @ [Stmt (Decode (Gexpr.Lit 27,Some (CRec,b 0 2)))]));
      gadget "cliff" ["q"] (seq (surgery "M1" [data q X;data (Gexpr.Add (q,Gexpr.Lit 1)) X] (b 2 4)));
      gadget "outer" ["n"] (seq [ForRange ("i",Gexpr.Lit 0,Gexpr.Var "n",inner "tof" [Gexpr.Var "i"]);
        inner "cliff" [Gexpr.Lit 0]])];
    prog_formals=[];prog_q=None;prog_c=None;prog_anc=None;ftotals=totals;
    body=seq ([call ~relocation:(List.map (fun _ -> Gexpr.Lit 0) bases) "outer" [Gexpr.Lit n_calls]]
      @ surgery "M2" [data (Gexpr.Lit 0) Z;data (Gexpr.Lit 5) Z] (b 4 6))} in
  let registered=Hashtbl.create 8 in
  let register key slots _ _ _ =
    let id=match Hashtbl.find_opt registered (key,slots) with
      | Some id -> id | None -> let id=Hashtbl.length registered+1 in Hashtbl.add registered (key,slots) id; id in
    [{Layer_walk.tag=Unit_keys.id_tag;count=Gexpr.Lit id};
     {tag="qec_toffoli_requests";count=Gexpr.Lit (if key=Qec_plan.Unit_gadget "tof" then 1 else 0)}] in
  let plan=Qec_plan.plan ~point:["N",3] ~arrays:(fun _ _ -> None) ~unknown_tables:[] ~timed:["tof"]
    (file 3) ~register in
  check "QEC plan: unit gadgets" (plan.unit_gadgets=["cliff";"tof"]);
  check "QEC plan: requests summed" (List.assoc_opt "qec_toffoli_requests" plan.interpreted.totals.work=Some (Z.of_int 3));
  let keys=Hashtbl.fold (fun (k,_) _ acc -> k::acc) registered [] in
  check "QEC plan: one unit per data block" (List.length (List.filter ((=) (Qec_plan.Unit_gadget "tof")) keys)=3);
  check "QEC plan: loose program statements are a segment"
    (List.exists (function Qec_plan.Unit_segment _ -> true | _ -> false) keys);
  (* A gadget addressing its blocks from its data base is keyed by that base:
     called at data base 5 it names the program's block 5, the block a program
     statement names as LogicData[5]. *)
  let rv=Gexpr.Add (Gexpr.Var "rv_database",q) in
  let based={(file 1) with
    gadgets=[gadget "far" ["q"] (seq (surgery "M3" [data rv Z;data (Gexpr.Add (rv,Gexpr.Lit 1)) Z] (b 0 2)))];
    body=seq ([call ~relocation:(Gexpr.Lit 5 :: List.map (fun _ -> Gexpr.Lit 0) (List.tl bases)) "far" [Gexpr.Lit 0]]
      @ surgery "M4" [data (Gexpr.Lit 5) Z;data (Gexpr.Lit 7) Z] (b 4 6))} in
  Hashtbl.reset registered;
  ignore (Qec_plan.plan ~point:["N",3] ~arrays:(fun _ _ -> None) ~unknown_tables:[] ~timed:["far"] based ~register);
  check "QEC plan: a unit is keyed by its data base"
    (Hashtbl.fold (fun (k,slots) _ acc -> acc || (k=Qec_plan.Unit_gadget "far"
      && List.mem (Source_events.Known (Source_events.const 5)) slots)) registered false)
  end;
  (* An index into an unavailable table is never evaluated, so it keys nothing. *)
  let e=Gexpr.Add (Gexpr.Var "q",Gexpr.Mod (Gexpr.Arr ("T",Gexpr.Add (Gexpr.Var "i",Gexpr.Var "t")),Gexpr.Lit 2)) in
  check "unavailable table index" (List.sort compare (Unit_keys.key_vars ["T"] e)=["q"]);
  check "available table index" (List.sort compare (Unit_keys.key_vars [] e)=["i";"q";"t"]);
  (* A variable in the bound of a known table's maximum is never bound to the
     relocation base; an unknown table's read is withheld unevaluated. *)
  let e=Gexpr.Add (Gexpr.Var "r",Gexpr.TableMax ("S",Gexpr.Add (Gexpr.Var "n",Gexpr.Lit 2))) in
  check "known table bound" (Qec_plan.table_vars [] e=["n"]);
  check "unknown table bound" (Qec_plan.table_vars ["S"] e=[]);

  (* A paper's success model: its own formula, rounded as it prints it. *)
  let md=Runtime_spec.parse_success
    "success t\nreported 89/100 rounding error up 1/100 source s text x\nidle 100 at 1/1000 by union source s text x\nfactor 99/100 source s text x\n" in
  let raw,printed=Runtime_spec.paper_success md in
  check "union survival times the factors, the error rounded up"
    (Q.equal printed (Q.of_string "89/100") && abs_float (raw -. 0.891) < 1e-12);
  let md=Runtime_spec.parse_success "success t\nidle 1000 at 1/1000 by product rounded nearest 1/100 source s text x\n" in
  check "product survival printed to the nearest step" (Q.equal (snd (Runtime_spec.paper_success md)) (Q.of_string "37/100"));
  refuses "an unknown rule" (fun () -> Runtime_spec.parse_success "success t\nidle 1 at 1/2 by sum source s text x\n");
  refuses "a rate of one" (fun () -> Runtime_spec.parse_success "success t\nidle 1 at 1 by union source s text x\n");
  refuses "a line without its citation" (fun () -> Runtime_spec.parse_success "success t\nfactor 1/2\n");
  refuses "a second reported success" (fun () ->
    Runtime_spec.parse_success "success t\nreported 1/2 source s text x\nreported 1/3 source s text x\n");

  (* The lagging-wire rule's floor without a sort equals its definition by sorting. *)
  Random.init 20261021;
  let agree=ref true in
  for trial=1 to 20000 do
    let n=1+Random.int (if trial mod 10 = 0 then 3000 else 40) in
    let spread=1+Random.full_int (match trial mod 4 with 0 -> 10 | 1 -> 1000 | 2 -> 1_000_000 | _ -> 1 lsl 40) in
    let refs=Array.init n (fun _ ->
      if Random.int 5 = 0 then 0 else Random.full_int spread) in
    let a=match trial mod 5 with 0 -> 0 | 1 -> 1 | _ -> Random.full_int (1+spread/(1+Random.int 50)) in
    let lo=Array.fold_left min max_int refs and hi=Array.fold_left max min_int refs in
    if Longest_path.gap_floor refs ~lo ~hi a <> Longest_path.gap_floor_sorted refs a then agree:=false
  done;
  check "the linear lagging-wire floor equals the sorted one on 20,000 random frontiers" !agree;
  if !failures > 0 then (Printf.printf "%d runtime case(s) failed\n" !failures; exit 1)
  else print_endline "runtime cases: all passed"
