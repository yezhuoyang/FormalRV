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
    refuses "an extract of a surgery that is not open" (fun () ->
      Layer_runtime.qec ~lp:(Longest_path.create `Generate) ~services ~timed:[] ~point:[]
        ~arrays:(fun _ _ -> None) ~unknown_tables:[] {file with body=Stmt (ExtractSurgery ("W",Gexpr.Lit 10,b 1 2,b 20 30))}) in

  (* Covering statements (docs/design/COVER_ACCESS_PROPOSAL.md), read from the text of a small
     stage: two blocks of a toy code with six logical qubits each (family Data) and fresh blocks
     of declared chain codes laid over their logical X rows. A round takes 1 ns, a readout 1 ns
     and a decode 100 ns. *)
  let () =
    let stage ?(gadgets=[]) body = Qec_text_input.parse (String.concat "\n" ([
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
      "    logX[0] X[0]X[1]X[2]X[3]X[4]X[5]X[6]X[7]";"    logZ[0] Z[0]";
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
        ~register:(fun key slots _ _ -> Hashtbl.replace seen (key,slots) ();
          [{Layer_walk.tag=Unit_keys.id_tag;count=Gexpr.Lit (Hashtbl.length seen)}]));
      Hashtbl.length seen in
    check "the index of a fresh block of a declared code keys no unit"
      (keys ["for 0 <= i < 3:";"  lay(i, 0, 0, 0, 0, 0, 0, Data, Aux, LogicalAncilla)"]=1);
    check "the covered row keys the unit"
      (keys ["for 0 <= i < 2:";"  lay(0, i, 0, 0, 0, 0, 0, Data, Aux, LogicalAncilla)"]=2) in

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
      ~register:(fun _ (c:Qppm_plan.unit_call) -> calls:=c.arguments :: !calls;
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
    ~register:(fun key (c:Qppm_plan.unit_call) -> shifts:=(key,c.shift) :: !shifts;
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
  let register key slots _ _ =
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
