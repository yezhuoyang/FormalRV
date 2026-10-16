open Formalrv_compile
open Gexpr
open Prog
open Source_events

let require label condition = if not condition then failwith ("source events: " ^ label)
let rejects label f = match f () with
  | _ -> failwith ("source events accepted invalid input: " ^ label)
  | exception Invalid_argument _ -> ()

let seq xs = List.fold_left (fun a b -> CSeq (a,b)) CSkip xs
let gadget dname dparams dbody = {dname;dparams;dwidth=Lit 64;dcwidth=Lit 64;dbody}
let file gadgets = {empty_prog_file with fgadgets=gadgets}
let options = {unknown_tables=["T"];unitary_only=false;event_limit=10_000;
  classify=(fun ~stack:_ gate -> if gate="CCX" then 1 else 0)}
let extract ?(options=options) gadgets name arguments =
  extract options ~arrays:(fun _ _ -> None) (file gadgets) ~gadget:name ~arguments

(* Two Toffoli services: 2 ticks with two slots, 3 ticks with one slot. *)
let contract ?(factories=4) ?(period=5) () = {tick_ns=Q.of_int 1000;
  services=[|ideal;{name="fast";ticks=2;capacity=Some 2;ccz=true};
    {name="slow";ticks=3;capacity=Some 1;ccz=true}|];
  factory=Some {factories;period}}
let ready n = Array.make n 0
let event ?(reads=[||]) ?(writes=[||]) ?(service=0) gate quantum =
  {gate;quantum=Array.of_list quantum;reads;writes;service}

let extraction_cases () =
  (* measurement, record guard and an undecided table write *)
  let body=seq [CCCX(Lit 0,Lit 1,Lit 2);CMeasure(Lit 2,Add(Var "cb",Lit 3));
    CCif(Add(Var "cb",Lit 3),CX_(Lit 4));
    CIte(PTestBit(Arr("T",Var "off"),Lit 0),CCXg(Lit 5,Lit 6),CSkip)] in
  let x=extract [gadget "m" ["off";"cb"] body] "m" [Withheld_argument;Record_origin] in
  require "events in source order" (List.map (fun e -> e.gate) (Array.to_list x.events)=["CCX";"M";"X";"CX"]);
  require "origin-relative record" (x.relative_records && x.events.(1).writes=[|3|] && x.events.(2).reads=[|3|]);
  require "table envelope counted" (x.envelopes=1 && x.guarded_events=1);
  require "Toffoli class" (x.events.(0).service=1 && x.events.(1).service=0);
  let shifted=extract [gadget "m" ["off";"cb"] body] "m" [Value 9;Record_origin] in
  require "withheld offset does not change the envelope program" (shifted.events=x.events);
  rejects "withheld wire" (fun () -> extract [gadget "m" ["off"] (CX_(Var "off"))] "m" [Withheld_argument]);
  rejects "withheld loop bound" (fun () ->
    extract [gadget "m" ["off"] (CForRange("i",Lit 0,Var "off",CX_(Lit 0)))] "m" [Withheld_argument]);
  rejects "origin on a wire" (fun () -> extract [gadget "m" ["cb"] (CX_(Var "cb"))] "m" [Record_origin]);
  rejects "truncating origin subtraction" (fun () ->
    extract [gadget "m" ["cb"] (CMeasure(Lit 0,Sub(Var "cb",Lit 1)))] "m" [Record_origin]);
  rejects "mixed absolute and relative records" (fun () ->
    extract [gadget "m" ["cb"] (seq [CMeasure(Lit 0,Var "cb");CMeasure(Lit 1,Lit 7)])] "m" [Record_origin]);
  rejects "aliased Toffoli" (fun () -> extract [gadget "m" [] (CCCX(Lit 0,Lit 0,Lit 1))] "m" []);
  rejects "controlled call" (fun () ->
    extract [gadget "m" [] (CCtrl(Lit 0,CCall("n",[],map_id)));gadget "n" [] (CX_(Lit 1))] "m" []);
  (* CZ is a controlled Z rotation; a controlled CX is a Toffoli *)
  let y=extract [gadget "m" [] (seq [CCtrl(Lit 0,CRz(Lit 1,Lit 0));CCtrl(Lit 2,CCXg(Lit 3,Lit 4))])] "m" [] in
  require "CZ and controlled CX" (Array.map (fun e -> e.gate,e.service) y.events=[|"CZ",0;"CCX",1|]);
  (* parity guard reads every addressed record; call placement maps wires *)
  let z=extract [gadget "m" ["cb"] (seq [CCifPar("i",Lit 3,Add(Var "cb",Var "i"),PNonzero(Lit 1),CX_(Lit 0));
      CCall("n",[Lit 2],MGen(Add(Var idx_var,Lit 10)))]);
    gadget "n" ["q"] (CX_(Var "q"))] "m" [Record_origin] in
  require "parity reads" (z.events.(0).reads=[|0;1;2|]);
  require "placed call" (z.events.(1).quantum=[|12|] && z.calls=2);
  rejects "unitary mode refuses measurements" (fun () ->
    extract ~options:unitary_options [gadget "m" [] (CMeasure(Lit 0,Lit 0))] "m" [])

let schedule_cases () =
  let c=contract () in
  (* Two independent Toffolis then a dependent one. *)
  let events=[|event ~service:1 "CCX" [0;1;2];event ~service:1 "CCX" [3;4;5];
    event "CX" [2;6];event ~service:1 "CCX" [6;7;8]|] in
  let start=propose c ~state:(ready 4) events in
  require "greedy starts" (start=[|0;0;2;2|]);
  let r=check c ~state:(ready 4) events start in
  require "makespan and peak" (r.makespan=4 && r.peak.(1)=2 && r.ccz_requests=3 && r.dependency_makespan=4);
  require "exit state" (r.exit_state=[|0;3;3|] |> fun _ -> r.exit_state=[|0;1;1;3|]);
  rejects "start before predecessor" (fun () -> check c ~state:(ready 4) events [|0;0;1;1|]);
  rejects "zero-time Clifford before predecessor" (fun () -> check c ~state:(ready 4) events [|0;0;1;2|]);
  require "legal delayed certificate" ((check c ~state:(ready 4) events [|5;0;7;9|]).makespan=11);
  rejects "coverage" (fun () -> check c ~state:(ready 4) events [|0;0;2|]);
  rejects "negative start" (fun () -> check c ~state:(ready 4) events [|-1;0;2;2|]);
  (* capacity: three independent fast Toffolis, two slots *)
  let three=Array.init 3 (fun i -> event ~service:1 "CCX" [3*i;3*i+1;3*i+2]) in
  rejects "capacity" (fun () -> check c ~state:(ready 4) three [|0;0;0|]);
  require "slot reuse at a finish" ((check c ~state:(ready 4) three [|0;0;2|]).makespan=4);
  require "proposal respects capacity" (propose c ~state:(ready 4) three=[|0;0;2|]);
  (* factory: one factory, period 5 *)
  let one=contract ~factories:1 () in
  rejects "consume before supply" (fun () -> check one ~state:[|5|] three [|0;0;2|]);
  let s=propose one ~state:[|5|] three in
  require "factory-limited proposal" (s=[|5;10;15|]);
  require "factory-limited makespan" ((check one ~state:[|5|] three s).makespan=17);
  rejects "factory state width" (fun () -> check one ~state:[|0;0|] three s);
  (* record hazards: a guard waits for its measurement; a rewrite waits for readers *)
  let recs=[|event ~service:2 "CCX" [0;1;2];event ~writes:[|0|] "M" [2];
    event ~reads:[|0|] "X" [9];event ~writes:[|0|] "M" [8]|] in
  let s=propose c ~state:(ready 4) recs in
  require "record proposal" (s=[|0;3;3;3|]);
  rejects "read before write" (fun () -> check c ~state:(ready 4) recs [|0;3;2;3|]);
  rejects "write before earlier reader" (fun () ->
    check c ~state:(ready 4) [|event ~reads:[|0|] "X" [9];event ~service:1 "CCX" [9;1;2];
      event ~writes:[|0|] "M" [8]|] [|2;2;1|]);
  rejects "write before earlier writer" (fun () -> check c ~state:(ready 4) recs [|0;3;3;2|])

let composition_cases () =
  (* A tiny two-piece adder and a lookup-like macro with a guard; checks the
     whole-program barrier composition and carried factory state. *)
  let piece=seq [CCCX(Var "a",Add(Var "a",Lit 1),Add(Var "a",Lit 2));
    CCCX(Add(Var "a",Lit 2),Add(Var "a",Lit 3),Add(Var "a",Lit 4))] in
  let adder=seq [CCall("piece",[Var "base"],map_id);CCall("piece",[Add(Var "base",Lit 5)],map_id)] in
  let lookup=seq [CCCX(Lit 20,Lit 21,Lit 22);CMeasure(Lit 22,Var "cb");CCif(Var "cb",CX_(Lit 21));
    CIte(PNonzero(Arr("T",Var "off")),CCXg(Lit 21,Lit 23),CSkip)] in
  let body=seq [CForRange("k",Lit 0,Lit 3,seq [CCall("lookup",[Var "k";Mul(Var "k",Lit 2)],map_id);
    CCall("adder",[Lit 0],map_id)])] in
  let source={(file [gadget "piece" ["a"] piece;gadget "adder" ["base"] adder;
    gadget "lookup" ["off";"cb"] lookup]) with
    fprograms=[{pname="fixture";pqubits=Lit 64;precords=Lit 64;pbody=body}]} in
  let paper : Logical_schedule.timed_paper = {paper="fixture";contract=contract ~factories:2 ~period:4 ();
    macros=[{macro="adder";roles=[Structural];toffoli_service=1};
      {macro="lookup";roles=[Withheld_offset;Record_base];toffoli_service=2}];
    budgets=[{operation="adder";select=(fun name _ -> name="adder");instances=1;limit=7};
      {operation="two lookups";select=(fun name _ -> name="lookup");instances=2;limit=10}];
    retained_assumptions=[];sources=[]} in
  let r=Logical_schedule.verify_timed ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:["T"] paper source in
  let field=Yojson.Safe.Util.member in
  let schedule=field "schedule" r in
  let exact j=field "exact_ns" j |> Yojson.Safe.Util.to_string in
  require "status" (field "status" r=`String "OCAML_CHECKED_CONDITIONAL_TIMED_LOGICAL_SCHEDULE");
  require "Toffolis and calls" (field "toffolis" schedule=`String "15" && field "macro_calls" schedule=`String "6");
  require "one specialization per macro shape" (field "checked_macro_specializations" r=`Int 2);
  (* Hand schedule: the first lookup waits for an empty factory (4) and runs 3;
     each adder runs both pieces in parallel but its second Toffolis wait for
     the two factories (7); later lookups find a ready factory (3, finishing at
     4 after the carried offset). 7+7+4+7+4+7 = 36 ticks. *)
  require "exact composed runtime" (exact (field "runtime" schedule)="36000");
  let budgets=field "author_budget_tests" r in
  let within=List.map (fun t -> field "within_budget" t) (Yojson.Safe.Util.to_list (field "tests" budgets)) in
  (* worst adder 7 <= 7; the first lookup waits for supply: 2*7 > 10 *)
  require "budget tests use worst checked entry" (within=[`Bool true;`Bool false] &&
    field "all_within_budget" budgets=`Bool false);
  rejects "stale budget selector" (fun () -> Logical_schedule.verify_timed ~point:[]
    ~arrays:(fun _ _ -> None) ~unknown_tables:["T"]
    {paper with budgets=[{operation="none";select=(fun _ _ -> false);instances=1;limit=1}]} source);
  let reject label src = rejects label (fun () ->
    Logical_schedule.verify_timed ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:["T"] paper src) in
  let with_body b={source with fprograms=[{pname="fixture";pqubits=Lit 64;precords=Lit 64;pbody=b}]} in
  reject "uncovered Toffoli" (with_body (seq [body;CCCX(Lit 40,Lit 41,Lit 42)]));
  let guarded=Logical_schedule.verify_timed ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:["T"] paper
    (with_body (seq [body;CCif(Lit 9,CCall("adder",[Lit 0],map_id))])) in
  require "one-sided guarded macro is reserved as taken"
    (field "macro_calls" (field "schedule" guarded)=`String "7" &&
     field "reserved_one_sided_branch_evaluations" guarded=`Int 1);
  reject "two charged undecided alternatives" (with_body (seq [body;
    CIte(PNonzero(Arr("T",Lit 0)),CCall("adder",[Lit 0],map_id),CCall("lookup",[Lit 0;Lit 0],map_id))]));
  reject "controlled macro" (with_body (CCtrl(Lit 50,CCall("adder",[Lit 0],map_id))));
  reject "reversed macro" (with_body (call_rev "adder" [Lit 0] map_id));
  reject "non-translation placement" (with_body (CCall("adder",[Lit 0],MGen(Mul(Var idx_var,Lit 2)))));
  require "translations in either operand order"
    (Logical_schedule.translation_placement (MGen(Add(Var "b",Var idx_var))) &&
     Logical_schedule.translation_placement (MGen(Add(Var idx_var,Var "b"))) &&
     not (Logical_schedule.translation_placement (MGen(Add(Var idx_var,Var idx_var)))) &&
     not (Logical_schedule.translation_placement (MTable [Lit 1;Lit 0])));
  let shifted=Logical_schedule.verify_timed ~point:[] ~arrays:(fun _ _ -> None) ~unknown_tables:["T"] paper
    (with_body (seq [body;CCall("adder",[Lit 0],MGen(Add(Lit 30,Var idx_var)))])) in
  require "translation-placed macro is admitted"
    (field "macro_calls" (field "schedule" shifted)=`String "7")

let ppm_cases () =
  let open Qppm_ast in
  let q i k = {qubit=i;kind=k;reg=Q;sel=None} and a i k = {qubit=Lit i;kind=k;reg=Anc;sel=None} in
  let m k = {cidx=Lit k;creg=M} in
  (* A rotation-like block on data a, then a frame on b guarded by its outcome,
     then a measurement of b. The frame must not delay the b measurement. *)
  let block=seq_all [PrepMagic(YPlus,Lit 0);MeasP([q (Var "x") Z;a 0 Z],m 0);
    MeasP([a 0 X],m 1);Cond(m 0,FrameP[q (Var "y") Z]);MeasP([q (Var "y") Z],m 2);
    Cond(m 2,MeasP([q (Var "x") X],m 3))] in
  let file={empty_file with gadgets=[{gname="blk";gparams=["x";"y"];gbody=block};
    {gname="two";gparams=[];gbody=App(Call("blk",[Lit 0;Lit 1],MapId),Call("blk",[Lit 2;Lit 3],MapId))};
    {gname="shifted";gparams=[];gbody=App(Call("blk",[Lit 0;Lit 1],MapId),Call("blk",[Lit 0;Lit 1],MapShift (Lit 2)))}]} in
  let c : contract = {tick_ns=Q.of_int 1;services=[|ideal;{name="ppm";ticks=1;capacity=None;ccz=false}|];factory=None} in
  let extract ?skip_guarded g = ppm_extract ?skip_guarded ~unknown_tables:[] ~arrays:(fun _ _ -> None)
    ~classify:(fun gate -> if gate="M" || gate="M1" then 1 else 0) file ~gadget:g ~arguments:[] in
  let schedule (x:extraction) = check c ~state:[||] x.events (propose c ~state:[||] x.events) in
  let one=ppm_extract ~unknown_tables:[] ~arrays:(fun _ _ -> None) ~classify:(fun gate -> if gate="M" || gate="M1" then 1 else 0)
    file ~gadget:"blk" ~arguments:[Value 0;Value 1] in
  let r=schedule one in
  (* m0 [0,1); readout m1 [1,2); m2 on b [0,1) despite the earlier frame on b;
     the guarded m3 on a waits for m2's settled record and for a after m0. *)
  require "frames do not block quantum work" (r.makespan=2 && r.peak.(1)=2);
  let s=propose c ~state:[||] one.events in
  (* the n-th measurement, joint ("M") or single-qubit ("M1") *)
  let index _ n = let rec go i k = if String.length one.events.(i).gate>0 && one.events.(i).gate.[0]='M'
    then (if k=n then i else go (i+1) (k+1)) else go (i+1) k in go 0 0 in
  require "settled record follows its frame inputs" (s.(index "M" 2)=0 && s.(index "M" 3)=1);
  rejects "guarded measurement before its settled record" (fun () ->
    let bad=Array.copy s in bad.(index "M" 3)<-0; check c ~state:[||] one.events bad);
  let skipped=ppm_extract ~skip_guarded:true ~unknown_tables:[] ~arrays:(fun _ _ -> None)
    ~classify:(fun gate -> if gate="M" || gate="M1" then 1 else 0) file ~gadget:"blk" ~arguments:[Value 0;Value 1] in
  require "skipping guards removes guarded work"
    (Array.length skipped.events < Array.length one.events);
  (* fresh ancillas and per-call records: two calls on disjoint data run in parallel *)
  require "fresh ancillas and outcome registers per call" ((schedule (extract "two")).makespan=2);
  require "data shifts but ancillas stay local" ((schedule (extract "shifted")).makespan=2);
  let x=extract "two" in
  let half=Array.length x.events/2 in
  require "signatures are invariant under renaming"
    (signature x.events 0 half=signature x.events half (2*half) && signature x.events 0 half=signature one.events 0 half);
  rejects "unprepared ancilla" (fun () -> ppm_extract ~unknown_tables:[] ~arrays:(fun _ _ -> None)
    ~classify:(fun _ -> 0) {empty_file with gadgets=[{gname="bad";gparams=[];gbody=MeasP([a 7 X],m 0)}]}
    ~gadget:"bad" ~arguments:[]);
  rejects "Clifford frame" (fun () -> ppm_extract ~unknown_tables:[] ~arrays:(fun _ _ -> None)
    ~classify:(fun _ -> 0) {empty_file with gadgets=[{gname="bad";gparams=[];gbody=FrameC [q (Lit 0) X]}]}
    ~gadget:"bad" ~arguments:[])

let () =
  extraction_cases ();
  schedule_cases ();
  ppm_cases ();
  composition_cases ();
  print_endline "source events: extraction envelopes, record hazards, capacity, factory supply and timed composition passed"
