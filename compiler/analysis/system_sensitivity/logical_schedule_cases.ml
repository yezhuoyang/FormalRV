open Logical_schedule
open Layer_walk
open Formalrv_compile

let rejects label f = match f () with
  | _ -> failwith(label^": accepted invalid certificate")
  | exception (Invalid_argument _ | Layer_walk.Refused _) -> ()
let service={author_service with capacity=4}
let checked stock widths=check service ~stock widths (propose service ~stock widths)
let expect label ticks batches groups stock (r:receipt) =
  if r.ticks<>Z.of_int ticks || r.batches<>Z.of_int batches ||
     r.groups<>Z.of_int groups || r.stock<>stock then failwith(label^": wrong receipt")

(* Small source bodies exercise the complete source-to-ID-to-inventory path.
   They are test fixtures, not substitute implementations of the paper's gadgets. *)
let source_verification_cases () =
  let open Gexpr in
  let open Prog in
  let require label condition = if not condition then failwith("source verify: "^label) in
  let call name args = CCall(name,List.map(fun n->Lit n)args,map_id) in
  let seq xs = List.fold_left(fun a b->CSeq(a,b))CSkip xs in
  let gadget dname dparams dbody =
    {dname;dparams;dwidth=Lit 80;dcwidth=Lit 80;dbody} in
  let qcla_args=[3;2;0;3;7] and other_qcla_args=[3;2;12;15;19] in
  let qcla=call "qclaPieceAddC" qcla_args in
  let lookup=call "decodedQROMSegCoh" [2;3;32;36;40;1;3;3;44;0;0;64] in
  let declarations=[
    gadget "qclaPieceAddC" ["n";"lg";"acc";"add";"anc"]
      (seq[CCCX(Var "acc",Var "add",Var "anc");
        CCXg(Var "anc",Add(Var "acc",Lit 1));
        CCCX(Add(Var "acc",Lit 1),Add(Var "add",Lit 1),Add(Var "anc",Lit 1))]);
    gadget "relocAdder" ["n";"acc";"add"]
      (CCCX(Var "acc",Var "add",Add(Var "add",Var "n")));
    gadget "powerProduct" ["k";"addr";"pp"]
      (CCCX(Var "addr",Add(Var "addr",Lit 1),Var "pp"));
    gadget "decodedQROMSegCoh"
      ["d";"W";"addr";"flag";"pos";"stride";"segLen";"segStride";
       "ctrl";"tOff";"base";"cb"]
      (seq[CCCX(Var "addr",Var "ctrl",Var "flag");call "decQROMWrite" []]);
    gadget "decQROMWrite" []
      (seq[CCXg(Lit 36,Lit 40);CMeasure(Lit 40,Lit 64);
        CCif(Lit 64,CX_(Lit 40))]);
    gadget "wrapper" [] qcla] in
  let source body={empty_prog_file with fgadgets=declarations;fprograms=[{
    pname="logical_schedule_fixture";pqubits=Lit 80;precords=Lit 80;pbody=body}]} in
  let verify file=Logical_schedule.verify ~point:[] ~arrays:(fun _ _->None)
    ~unknown_tables:["T"] file in
  let field=Yojson.Safe.Util.member in
  let integer json key=field key json |> Yojson.Safe.Util.to_int in
  let natural json key=field key json |> Yojson.Safe.Util.to_string |> Z.of_string in
  let body=seq[qcla;CH(Lit 2);call "qclaPieceAddC" other_qcla_args;qcla;
    call "relocAdder" [3;24;27];lookup;call "powerProduct" [2;48;52]] in
  let receipt=verify(source body) in
  let schedule=field "schedule" receipt in
  require "complete fixture is checked"
    (field "status" receipt=`String "OCAML_CHECKED_CONDITIONAL_LOGICAL_SCHEDULE");
  require "all source macro occurrences retain their Toffolis and calls"
    (natural schedule "toffolis"=Z.of_int 9 && natural schedule "macro_calls"=Z.of_int 6);
  require "global empty stock is carried across all macro names"
    (natural schedule "factory_batches"=Z.one && natural schedule "toffoli_groups"=Z.of_int 9 &&
     integer schedule "final_stock"=1151 &&
     field "exact_ns" (field "runtime" schedule)=`String "600000000");
  require "exact argument tuples create distinct IDs while repeated calls reuse them"
    (integer receipt "checked_macro_specializations"=5);
  let certificates=field "macro_certificates" receipt |> Yojson.Safe.Util.to_list in
  require "IDs are unique and every selected source name is represented"
    (List.map(fun j->integer j "id")certificates=[1;2;3;4;5] &&
     (List.map(fun j->field "macro" j)certificates |> List.sort compare)=
       (List.map(fun s->`String s)["qclaPieceAddC";"qclaPieceAddC";"relocAdder";
         "decodedQROMSegCoh";"powerProduct"] |> List.sort compare));
  let qcla_witnesses=certificates
    |> List.filter(fun j->field "macro" j=`String "qclaPieceAddC")
    |> List.map(fun j->field "arguments" j |> Yojson.Safe.Util.to_list
      |> List.map Yojson.Safe.Util.to_int) |> List.sort compare in
  require "argument-bearing IDs retain their resolved source witnesses"
    (qcla_witnesses=List.sort compare [qcla_args;other_qcla_args]);
  let mutate_gadget name f file={file with fgadgets=List.map(fun g->
    if g.dname=name then {g with dbody=f g.dbody} else g)file.fgadgets} in
  let changed=source body |> mutate_gadget "qclaPieceAddC" (fun old->
    CSeq(old,CCCX(Var "acc",Var "add",Var "anc"))) |> verify in
  require "covered source edits change demand rather than reusing stale macro counts"
    (natural (field "schedule" changed) "toffolis"=Z.of_int 12);
  let reject_body label body=rejects label(fun()->verify(source body)) in
  reject_body "uncovered direct Toffoli" (CSeq(qcla,CCCX(Lit 50,Lit 51,Lit 52)));
  rejects "hidden Toffoli in lookup suffix" (fun()->verify
    (mutate_gadget "decQROMWrite" (fun old->CSeq(old,CCCX(Lit 50,Lit 51,Lit 52))) (source lookup)));
  rejects "aliased event inside source macro" (fun()->verify
    (mutate_gadget "qclaPieceAddC" (fun _->CCCX(Lit 0,Lit 0,Lit 1)) (source qcla)));
  reject_body "reversed selected macro" (call_rev "qclaPieceAddC" (List.map(fun n->Lit n)qcla_args) map_id);
  reject_body "reversed wrapper containing a selected macro" (call_rev "wrapper" [] map_id);
  reject_body "nonidentity selected macro placement"
    (CCall("qclaPieceAddC",List.map(fun n->Lit n)qcla_args,MGen(Add(Var idx_var,Lit 1))));
  reject_body "nonidentity wrapper placement"
    (CCall("wrapper",[],MGen(Add(Var idx_var,Lit 1))));
  reject_body "controlled selected macro" (CCtrl(Lit 50,qcla));
  reject_body "controlled free CX hides a Toffoli" (CSeq(qcla,CCtrl(Lit 50,CCXg(Lit 51,Lit 52))));
  reject_body "multi-controlled rotation lacks a contract"
    (CSeq(qcla,CCtrl(Lit 50,CCtrl(Lit 51,CRz(Lit 52,Lit 3)))));
  reject_body "quantum-controlled measurement lacks a contract"
    (CSeq(qcla,CCtrl(Lit 50,CMeasure(Lit 51,Lit 64))));
  reject_body "overlapping resolved macro registers" (call "qclaPieceAddC" [3;2;0;2;7]);
  reject_body "wrong selected macro arity" (call "qclaPieceAddC" [3]);
  reject_body "record-guarded macro is not an unconditional plan" (CCif(Lit 64,qcla));
  reject_body "parity-guarded macro is not an unconditional plan"
    (CCifPar("j",Lit 2,Var "j",PNonzero(Lit 1),qcla));
  reject_body "unknown table bit cannot select macro repetition"
    (CForRange("i",Lit 0,Mod(Arr("T",Lit 0),Lit 2),qcla));
  reject_body "unknown scalar bit cannot select macro repetition"
    (CForRange("i",Lit 0,Mod(Var "N",Lit 2),qcla));
  let free_guarded=verify(source(CSeq(qcla,CCif(Lit 64,CH(Lit 2))))) in
  require "free guarded suffix does not fabricate charged branch work"
    (natural(field "schedule" free_guarded) "toffolis"=Z.of_int 2)

(* A small QEC program: a timed Toffoli gadget called in a loop by an ancestor
   gadget, a Clifford gadget with no timed macro inside, and loose statements
   in the program body. Every call and every loose run is one checked unit. *)
let qec_program_cases () =
  let open Qec_ast in
  let require label condition = if not condition then failwith("QEC program: "^label) in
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
  (* The plan: one unit per call and per loose run, the requests summed. *)
  let registered=Hashtbl.create 8 in
  let register key slots _ =
    let id=match Hashtbl.find_opt registered (key,slots) with
      | Some id -> id | None -> let id=Hashtbl.length registered+1 in Hashtbl.add registered (key,slots) id; id in
    [{tag=id_tag;count=Gexpr.Lit id};
     {tag="qec_toffoli_requests";count=Gexpr.Lit (if key=Unit_gadget "tof" then 1 else 0)}] in
  let plan=qec_program_plan ~point:["N",3] ~arrays:(fun _ _ -> None) ~unknown_tables:[] ~timed:["tof"]
    (file 3) ~register in
  require "unit gadgets" (plan.unit_gadgets=["cliff";"tof"]);
  require "requests" (List.assoc_opt "qec_toffoli_requests" plan.interpreted.totals.work=Some (Z.of_int 3));
  let keys=Hashtbl.fold (fun (k,_) _ acc -> k::acc) registered [] in
  require "one specialization per data block" (List.length (List.filter ((=) (Unit_gadget "tof")) keys)=3);
  require "loose program statements are a segment" (List.exists (function Unit_segment _ -> true | _ -> false) keys);
  (* The steps: same units and Toffolis throughout, increments add up. *)
  let logical={paper="ge2021";
    contract={tick_ns=Q.of_int 500;
      services=[|Source_events.ideal;{name="toffoli";ticks=20;capacity=None;ccz=true}|];
      factory=Some {factories=1;period=270}};
    macros=[{macro="tof";roles=[Structural];toffoli_service=1}];budgets=[];
    retained_assumptions=[];sources=[]} in
  let machine={merge_round_ns=Q.of_int 1000;data_round_ns=Q.of_int 1000;decoder_latency_ns=Q.of_int 10000;
    magic_latency_ns=Q.of_int 135000;factories=1} in
  let rounds={merge_round=(fun _ _ -> Q.of_int 1000);data_round=(fun _ _ -> Q.of_int 1000)} in
  let verify ?(logical=logical) ?unit_event_limit ?(file=file) n expected = verify_qec_program ?unit_event_limit
    ~point:["N",n] ~arrays:(fun _ _ -> None)
    ~unknown_tables:[] ~machine ~rounds ~expected_toffolis:(Z.of_int expected) ~width:6 logical (file n) in
  let j=verify 3 3 in
  let open Yojson.Safe.Util in
  let schedule s=s |> member "schedule" in
  let runtime s=schedule s |> member "runtime" |> member "exact_ns" |> to_string |> Q.of_string in
  let diagnostic=member "logical_on_qec_program" j in
  let steps=member "steps" j |> to_assoc in
  require "four steps" (List.map fst steps=["ppm_toffoli_requests";"qec_protocol";"qec_machine_rounds";
    "qec_machine_magic_on_demand"]);
  let last=List.fold_left (fun before (_,s) ->
    require "units" (schedule s |> member "units" = (schedule diagnostic |> member "units"));
    require "toffolis" (schedule s |> member "toffolis" = `String "3");
    let inc=s |> member "increment" |> member "exact_ns" |> to_string |> Q.of_string in
    require "increment" (Q.equal inc (Q.sub (runtime s) before));
    runtime s) (runtime diagnostic) steps in
  require "five units" (schedule diagnostic |> member "units" = `String "5");
  require "units equal up to renaming share one checked form"
    (member "units" j |> member "specializations" = `Int 5 && member "units" j |> member "checked_forms" = `Int 3);
  let unit_time s n=schedule s |> member "runtime_by_unit" |> member n |> member "runtime" |> member "exact_ns"
    |> to_string |> Q.of_string in
  require "Clifford gadget free at the requests step"
    (Q.equal (unit_time (List.assoc "ppm_toffoli_requests" steps) "cliff") Q.zero);
  require "Clifford gadget timed at the protocol step"
    (Q.gt (unit_time (List.assoc "qec_protocol" steps) "cliff") Q.zero);
  require "on-demand states take at least their latency each"
    (Q.geq last (Q.of_int (3*135000)));
  rejects "a request outside the timed macros" (fun () -> verify ~logical:{logical with macros=[]} 3 3);
  rejects "Toffoli coverage" (fun () -> verify 3 4);
  (* A gadget with no timed macro that exceeds one unit is checked through its calls. *)
  let wrapped n=let f=file n in
    {f with gadgets=f.gadgets @ [gadget "wrap" ["q"] (seq ([inner "cliff" [q];inner "cliff" [Gexpr.Add (q,Gexpr.Lit 2)];
      inner "cliff" [Gexpr.Add (q,Gexpr.Lit 4)];inner "cliff" [Gexpr.Add (q,Gexpr.Lit 6)]]
      @ surgery "M3" [data q Z;data (Gexpr.Add (q,Gexpr.Lit 8)) Z] (b 6 8)))];
     body=Seq (f.body,call ~relocation:(List.map (fun _ -> Gexpr.Lit 0) bases) "wrap" [Gexpr.Lit 10])} in
  let split=verify ~unit_event_limit:4 ~file:wrapped 3 3 and whole=verify ~file:wrapped 3 3 in
  require "oversized gadget split" (member "units" split |> member "checked_through_their_loops_and_calls"
    = `List [`String "wrap"] && member "units" whole |> member "checked_through_their_loops_and_calls" = `List []);
  require "split keeps the Toffolis" (schedule (member "logical_on_qec_program" split) |> member "toffolis" = `String "3");
  (* An argument beyond the machine integers is an unavailable input: a loop
     bounded by one of its bits keeps its one trip, reserved as taken. *)
  let masked n=let f=file n in
    {f with gadgets=f.gadgets @ [gadget "maskloop" ["m"] (ForRange ("k",Gexpr.Lit 0,Gexpr.Mod (Gexpr.Var "m",Gexpr.Lit 2),
      Stmt (MeasLogical (data (Gexpr.Lit 7) X,b 8 9))))];
     body=Seq (f.body,call ~relocation:(List.map (fun _ -> Gexpr.Lit 0) bases) "maskloop"
       [Gexpr.Sub (Gexpr.Pow (Gexpr.Lit 2,Gexpr.Lit 100),Gexpr.Lit 1)])} in
  let m=verify ~file:masked 3 3 in
  require "an overflowing argument is reserved as taken"
    (Q.gt (unit_time (List.assoc "qec_protocol" (member "steps" m |> to_assoc)) "maskloop") Q.zero);
  (* An index into an unavailable table is never evaluated, so it keys nothing. *)
  let e=Gexpr.Add (Gexpr.Var "q",Gexpr.Mod (Gexpr.Arr ("T",Gexpr.Add (Gexpr.Var "i",Gexpr.Var "t")),Gexpr.Lit 2)) in
  require "unavailable table index" (List.sort compare (key_vars ["T"] e)=["q"]);
  require "available table index" (List.sort compare (key_vars [] e)=["i";"q";"t"])

let () =
  expect "empty" 0 0 0 0 (checked 0 []);
  expect "single width5" 14 2 2 3 (checked 0 [5]);
  let a=checked 0 [3] in
  expect "carry3+3" 15 2 3 2 (append a (checked a.stock [3]));
  let a=checked 0 [2] in
  expect "carry2+2" 8 1 2 0 (append a (checked a.stock [2]));
  expect "zero-width delay" 9 1 2 2 (checked 0 [1;0;1]);
  (* The checker accepts a valid non-greedy trace, independently of propose. *)
  expect "legal partial groups" 8 1 2 1
    (check service ~stock:0 [3] [Produce;Execute(0,1);Execute(0,2)]);
  rejects "consume before supply" (fun()->check service ~stock:0 [1] [Execute(0,1)]);
  rejects "double supply" (fun()->check service ~stock:0 [1] [Produce;Produce;Execute(0,1)]);
  rejects "capacity" (fun()->check service ~stock:0 [5] [Produce;Execute(0,5)]);
  rejects "skip layer" (fun()->check service ~stock:0 [1;1] [Produce;Execute(1,1);Execute(0,1)]);
  rejects "incomplete" (fun()->check service ~stock:0 [3] [Produce;Execute(0,2)]);
  rejects "extra work" (fun()->check service ~stock:0 [3] [Produce;Execute(0,3);Execute(0,1)]);
  rejects "terminal refill" (fun()->check service ~stock:0 [4] [Produce;Execute(0,4);Produce]);
  rejects "false idle" (fun()->check service ~stock:0 [1] [Wait_layer 0]);
  (* Per-layer group durations change time only, never the checked trace. *)
  let trace=propose service ~stock:0 [5;2] in
  let timed=check ~durations:[|8;3|] service ~stock:0 [5;2] trace in
  let unit_time=check service ~stock:0 [5;2] trace in
  assert(timed.groups=unit_time.groups && timed.batches=unit_time.batches && timed.demand=unit_time.demand);
  (* groups: layer 0 split 4+1 (8 each), layer 1 one group (3); two refills of 6 *)
  assert(timed.service_ticks=Z.of_int 19 && timed.ticks=Z.of_int 31 && unit_time.service_ticks=unit_time.groups);
  (* A group of n Toffolis holds n times its layer's template ancillas. *)
  let held=check ~durations:[|8;3|] ~footprints:[|4;10|] service ~stock:0 [5;2] trace in
  assert(held.peak_ancillas=20 && held.ticks=timed.ticks && unit_time.peak_ancillas=0);
  rejects "footprint coverage" (fun()->check ~footprints:[|4|] service ~stock:0 [5;2] trace);
  rejects "negative footprint" (fun()->check ~footprints:[|4;-1|] service ~stock:0 [5;2] trace);
  rejects "duration coverage" (fun()->check ~durations:[|8|] service ~stock:0 [5;2] trace);
  rejects "nonpositive duration" (fun()->check ~durations:[|8;0|] service ~stock:0 [5;2] trace);
  rejects "negative stock" (fun()->checked (-1) [1]);
  rejects "negative width" (fun()->checked 0 [-1]);
  let many=Logical_schedule.repeat (Z.of_string "1000000000000") (fun stock->checked stock [3]) 0 in
  assert(many.demand=Z.of_string "3000000000000");
  assert(many.batches=Z.of_string "750000000000");
  assert(many.groups=Z.of_string "1500000000000");
  assert(many.stock=0 && many.ticks=Z.of_string "6000000000000");
  (* Compare cycle skipping against explicit composition across short periods. *)
  for n=0 to 101 do
    let exact=ref(empty 0) in
    for _i=1 to n do exact:=append !exact (checked !exact.stock [3;1;2]) done;
    assert(Logical_schedule.repeat (Z.of_int n) (fun stock->checked stock [3;1;2]) 0 = !exact)
  done;
  let macro id stock=match id with
    | 1->checked stock [2] | 2->checked stock [3] | _->fail "unregistered test ID" in
  let ticket id=Plan_charges[id_tag,Z.of_int id] in
  expect "ordered serial plan" 15 2 3 3 (run_plan ~macro (Plan_seq(ticket 1,ticket 2)));
  let plan=Plan_repeat(Z.of_int 2,Plan_seq(ticket 1,ticket 2)) in
  let r=run_plan ~macro plan in
  assert(r.demand=Z.of_int 10 && r.calls=Z.of_int 4 && r.batches=Z.of_int 3);
  rejects "unregistered ID" (fun()->run_plan ~macro (ticket 3));
  rejects "duplicate ID" (fun()->run_plan ~macro (Plan_charges[id_tag,Z.one;id_tag,Z.one]));
  rejects "source count with no certificate" (fun()->run_plan ~macro (Plan_charges["source_toffolis",Z.one]));
  rejects "uncovered" (fun()->run_plan ~macro (Plan_charges["uncovered_source_toffolis",Z.one]));
  rejects "parallel" (fun()->run_plan ~macro (Plan_parallel(ticket 1,ticket 2)));
  rejects "branch envelope" (fun()->run_plan ~macro (Plan_envelope(ticket 1,ticket 2)));
  assert(run_plan ~macro (Plan_envelope(Plan_empty,
    Plan_charges["relaxed_source_rotations",Z.of_int 100]))=empty 0);
  source_verification_cases ();
  qec_program_cases ();
  Printf.printf "logical schedule: source order, carried inventory, trace mutations, finite-state repetition and whole-program QEC units passed\n%!"
