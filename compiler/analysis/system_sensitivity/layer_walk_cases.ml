open Formalrv_compile
open Layer_walk
open Gexpr
open Qppm_ast

let charge n = [{tag="unit";count=n}]
let profile = {name="test";prices=["unit",Q.of_int 2];
  ppm_leaf=(function
    | PrepMagic(_,_) -> charge (Lit 1)
    | PpmRot r -> charge r.pmagic
    | Cond _ | CondNot _ | FrameP _ | FrameC _ -> []
    | _ -> raise (Layer_walk.Refused "test profile unsupported leaf"));
  qec_leaf=(fun _ _ -> function
    | Qec_ast.Extract(n,_) -> charge n
    | _ -> raise (Layer_walk.Refused "test profile unsupported QEC leaf"))}
let prep = PrepMagic(TState,Lit 0)
let ppm ?(gadgets=[]) body = {empty_file with gadgets;prog_body=Some body}
let run ?parallel_rule ?gadget_charges f = run_ppm ?parallel_rule ?gadget_charges ~point:[] ~arrays:(fun _ _->None) ~profile f
let count r = match List.assoc_opt "unit" r.totals.work with Some n -> n | None -> Z.zero
let check label span work r =
  if not (Q.equal r.totals.span_ns (Q.of_string span)) || not (Z.equal (count r) (Z.of_string work)) then
    failwith (label^": incorrect span/work")
let rejects label f = match f () with
  | _ -> failwith (label^": did not refuse")
  | exception Layer_walk.Refused _ -> ()
let gadget n ps b = {gname=n;gparams=ps;gbody=b}
let call n args = Call(n,args,MapId)

let () =
  (* The full CainXu call cache varies late window/iteration fields behind a
     constant prefix. Generic structural hashing collapses these 253308 keys
     into one hash. Exercise distribution and exact lookup, not fixed hashes. *)
  let key e k = "cxLaAt",["W",Some 2048;"addrZone",Some 12519;"anzBase",Some 8346;
    "bits",Some 2086;"eBase",Some 0;"eWin",Some e;"gSep",Some 0;"k",Some k;
    "lg",Some 11;"pieceLen",Some 2086;"srcBase",Some 0;"tgtBase",Some 2086;
    "wExp",Some 5;"wMul",Some 5] in
  let key_count=606*418 in
  let calls=Call_cache.create key_count and hashes=Hashtbl.create key_count in
  for e=0 to 605 do for k=0 to 417 do
    let key=key e k in
    Call_cache.add calls key (e,k);
    let hash=Call_key.hash key in
    Hashtbl.replace hashes hash (1+Option.value ~default:0(Hashtbl.find_opt hashes hash))
  done done;
  assert(Call_cache.length calls=key_count);
  assert(Hashtbl.length hashes>key_count*99/100);
  assert(Hashtbl.fold(fun _ n largest->max n largest)hashes 0<8);
  for e=0 to 605 do for k=0 to 417 do
    assert(Call_cache.find calls (key e k)=(e,k))
  done done;
  let name,args=key 0 0 in
  let missing_late=name,List.map(fun(v,value)->v,if v="k" then None else value)args in
  assert(not(Call_cache.mem calls missing_late));
  Call_cache.add calls missing_late (-1,-1);
  assert(Call_cache.find calls missing_late=(-1,-1));
  assert(Call_cache.find calls (key 0 0)=(0,0));
  Printf.printf "full call-key hashing: %d keys, %d distinct hashes, maximum collision %d\n%!"
    key_count (Hashtbl.length hashes)(Hashtbl.fold(fun _ n largest->max n largest)hashes 0);
  Call_cache.clear calls;Hashtbl.clear hashes;
  let annotated=ppm ~gadgets:[gadget "annotated" ["n"] prep]
    (App(call "annotated" [Lit 3],call "annotated" [Lit 5])) in
  let counted=run ~gadget_charges:(fun g->if g.gname="annotated" then charge(Var "n") else [])annotated in
  check "per-call annotation retains complete body and formal dependencies" "20" "10" counted;
  assert(counted.stats.calls_computed=2);
  check "unannotated body unchanged" "4" "2" (run annotated);
  let annotation_profile={profile with prices=("representation",Q.zero)::profile.prices} in
  let counted=run_ppm ~point:[] ~arrays:(fun _ _->None) ~profile:annotation_profile
    ~gadget_charges:(fun _->[{tag="representation";count=Lit 1}])annotated in
  check "zero-priced annotation preserves emitted-body work" "4" "2" counted;
  assert(List.assoc "representation" counted.totals.work=Z.of_int 2);
  let f=ppm ~gadgets:[gadget "leaf" ["address"] prep]
      (ForRange("i",Lit 0,Lit 1000000000,call "leaf" [Var "i"])) in
  let r=run f in check "billion call composition" "2000000000" "1000000000" r;
  assert(r.stats.calls_computed=1 && r.stats.loops_collapsed=1);
  let variable=PpmRot{pneg=false;paxis=[];pexp=Lit 4;pmagic=Add(Var"i",Lit 1);
    anc_lo=Lit 0;anc_hi=Lit 0;c_lo=Lit 0;c_hi=Lit 0} in
  check "parallel work versus span" "6" "6"
    (run (ppm (ForRange("i__par",Lit 0,Lit 3,
      Qppm_ast.map_exprs (Gexpr.subst_idx ["i",Var"i__par"]) variable))));
  let a=prep and b=App(prep,prep) in
  check "unknown branch upper envelope" "4" "2"
    (run (ppm (Ite(PNonzero(Arr("T",Lit 0)),a,b))));
  let fs=[gadget "g" [] prep;gadget "!rev!g" [] (App(prep,prep))] in
  check "exact reverse name" "4" "2" (run (ppm ~gadgets:fs (call "!rev!g" [])));
  rejects "missing reverse" (fun () -> run (ppm ~gadgets:[gadget "g" [] prep] (call "!rev!g" [])));
  rejects "unknown charged table" (fun () -> run (ppm (match variable with
    | PpmRot r -> PpmRot{r with pmagic=Arr("missing",Lit 0)} | _ -> assert false)));
  rejects "overflow" (fun () -> run (ppm (match variable with
    | PpmRot r -> PpmRot{r with pmagic=Mul(Lit max_int,Lit 2)} | _ -> assert false)));
  let recurse=Ite(PNonzero(Var"n"),App(prep,call "recur" [Sub(Var"n",Lit 1)]),Nop) in
  check "decreasing recursion" "10" "5"
    (run (ppm ~gadgets:[gadget "recur" ["n"] recurse] (call "recur" [Lit 5])));
  rejects "nondecreasing recursion" (fun () -> run
    (ppm ~gadgets:[gadget "bad" [] (call "bad" [])] (call "bad" [])));
  let rule={probe_vars=(fun ~binder:_ _ -> ["base"]);
    probe=(fun ~env ~binder:_ ~lo:_ ~hi:_ ~body:_ ->
      if List.assoc_opt "base" env=Some 7 then Some 2 else None)} in
  let g=gadget "batch" ["base"] (ForRange("i",Lit 0,Lit 5,prep)) in
  check "parallel batch cap and projected probe input" "6" "5"
    (run ~parallel_rule:rule (ppm ~gadgets:[g] (call "batch" [Lit 7])));
  check "failed parallel proof remains serial" "10" "5"
    (run ~parallel_rule:rule (ppm ~gadgets:[g] (call "batch" [Lit 8])));
  let source_call n args=Prog.CCall(n,args,Prog.MGen(Var"i")) in
  let source_gadget={Prog.dname="wrapper";dparams=["n"];dwidth=Lit 1;dcwidth=Lit 1;
    dbody=Prog.CForRange("i",Lit 0,Var"n",source_call "priced" [])} in
  let priced={source_gadget with Prog.dname="priced";dparams=[];dbody=Prog.CSkip} in
  let source body={Prog.empty_prog_file with fgadgets=[source_gadget;priced];
    fprograms=[{Prog.pname="main";pqubits=Lit 1;precords=Lit 1;pbody=body}]} in
  let macro ~controls name _=if name="priced" then Some(charge(Lit(controls+1))) else None in
  let source_run ?(node=(fun _->None)) ?(parallel_loops=[]) f=
    Layer_program.run ~parallel_loops ~point:[] ~arrays:(fun _ _->None) ~profile ~macro ~node f in
  let combined=Prog.CSeq(source_call "wrapper" [Lit 3],
      Prog.CSeq(Prog.CCtrl(Lit 0,source_call "wrapper" [Lit 3]),source_call "!rev!wrapper" [Lit 3])) in
  check "Program controls and symmetric inverse calls" "24" "12" (source_run(source combined));
  let node=function Prog.CForRange("i",_,_,_) -> Some(charge(Lit 5)) | _->None in
  check "Program node replacement has no double charge" "10" "5"
    (source_run ~node (source(source_call "wrapper" [Lit 3])));
  check "Program declared author parallel completion" "2" "3"
    (source_run ~parallel_loops:["wrapper","i"] (source(source_call "wrapper" [Lit 3])));
  rejects "stale Program parallel override" (fun () ->
    source_run ~parallel_loops:["absent","i"] (source(source_call "wrapper" [Lit 3])));
  let qt={Qec_ast.t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 1} in
  let qec body={Qec_ast.params=[];witness=[];codes=[Code.rotated_surface 3];merged_decls=[];
    fsurgery=[];gadgets=[];prog_formals=[Qec_ast.FFam("Surface",Lit 1,"LogicData");
      Qec_ast.FFam("Surface",Lit 1,"LogicalAncilla")];
    prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);body;ftotals=qt} in
  let qbody=Qec_ast.Seq(Stmt(Extract(Lit 7,None)),Stmt(Decode(Lit 7,None))) in
  let qresult=run_qec ~point:[] ~arrays:(fun _ _->None) ~profile:Layer_profiles.ge2021.profile (qec qbody) in
  assert(Q.equal qresult.totals.span_ns (Q.of_int 17000));
  assert(List.assoc "qec_round" qresult.totals.work=Z.of_int 7);
  let factor={Qppm_ast.qubit=Lit 0;kind=Z;reg=Q;sel=None}
  and record={Qppm_ast.cidx=Lit 0;creg=M} in
  let dependency=App(MeasP([factor],record),App(Cond(record,FrameP[factor]),Cond(record,FrameP[factor]))) in
  let result=run_ppm ~point:[] ~arrays:(fun _ _->None) ~profile:Layer_profiles.ge2021.profile (ppm dependency) in
  assert(Q.equal result.totals.span_ns (Q.of_int 11000));
  assert(List.assoc "feedback" result.totals.work=Z.one);
  let joint=MeasP([factor;{factor with qubit=Lit 1}],record) in
  let readiness=App(joint,App(Cond(record,FrameP[factor]),CondNot(record,FrameP[factor]))) in
  let g25=Layer_profiles.gidney2025.profile in
  let grun profile body=run_ppm ~point:[] ~arrays:(fun _ _->None) ~profile (ppm body) in
  let ready=grun g25 readiness in
  assert(Q.equal ready.totals.span_ns (Q.of_int 35000));
  let free_feedback={g25 with prices=("feedback",Q.zero)::List.remove_assoc "feedback" g25.prices} in
  assert(Q.equal (grun free_feedback readiness).totals.span_ns (Q.of_int 25000));
  let magic=grun g25 (PrepMagic(CczState,Lit 0)) in
  assert(Q.equal magic.totals.span_ns Q.zero && List.assoc "ccz" magic.totals.work=Z.one);
  let features=Layer_profiles.synthesis_features Layer_profiles.Gidney2025
      {readout_cycles=1;prepare_in_surgery_periods=0} false [factor] in
  assert(List.assoc "stabilizer_preparation" features.(2)=Z.one);
  assert(List.assoc "joint_ppm" features.(2)=Z.one);
  assert(List.assoc "logical_readout" features.(2)=Z.one);
  assert(List.assoc "feedback" features.(2)=Z.of_int 2);
  let unknown=gadget "masked" ["address"]
      (Ite(PNonzero(Arr("T",Var"address")),prep,App(prep,prep))) in
  let huge=ppm ~gadgets:[unknown] (ForRange("i",Lit 0,Lit 1000000000,call "masked" [Var"i"])) in
  let bounded=run_ppm ~unknown_tables:["T"] ~point:[] ~arrays:(fun _ _->None) ~profile huge in
  check "bounded-table address projection" "4000000000" "2000000000" bounded;
  assert(bounded.stats.calls_computed=1 && bounded.stats.loops_collapsed=1);
  let mask=Loop("mask",Lit 0,Mod(Div(Arr("T",Var"address"),Pow(Lit 2,Lit 2048)),Lit 2),false,charges(charge(Lit 1))) in
  let bounded=Layer_walk.run ~unknown_tables:["T"] ~point:[] ~arrays:(fun _ _->None) ~profile (Hashtbl.create 0) mask in
  check "QEC bounded mask is reserved without inventing table values" "2" "1" bounded;
  let constant_bit=Loop("guard",Lit 0,Mod(Div(Var "cst",Pow(Lit 2,Var "i")),Lit 2),false,charges(charge(Lit 1))) in
  let bound=Layer_walk.run ~point:["i",2048] ~arrays:(fun _ _->None) ~profile (Hashtbl.create 0) constant_bit in
  check "unknown large constant bit uses a proved Boolean envelope" "2" "1" bound;
  let known=Layer_walk.run ~point:["i",2;"cst",0] ~arrays:(fun _ _->None) ~profile (Hashtbl.create 0) constant_bit in
  check "known zero bit remains zero" "0" "0" known;
  rejects "unknown non-Boolean loop does not acquire an invented upper bound" (fun()->
    Layer_walk.run ~point:[] ~arrays:(fun _ _->None) ~profile (Hashtbl.create 0)
      (Loop("j",Lit 0,Var "cst",false,charges(charge(Lit 1)))));
  let table_body=Qec_ast.Stmt(Extract(Add(Lit 1,TableMax("tSynth",Lit 3)),None)) in
  let table_array name i=if name="tSynth" then List.nth_opt [2;5;3] i else None in
  let maximum=run_qec ~point:[] ~arrays:table_array ~profile (qec table_body) in
  check "QEC exact table maximum uses the shared index evaluator" "12" "6" maximum;
  rejects "QEC missing table maximum refuses" (fun () ->
    run_qec ~point:[] ~arrays:(fun _ _->None) ~profile (qec table_body));
  let free=Hashtbl.create 4 in
  add_decl free "free_leaf" ["address"]
    (Loop("j",Lit 0,Arr("unavailable",Var "address"),false,Zero));
  add_decl free "free_helper" ["address"]
    (Choice(PNonzero(Arr("unavailable",Var "address")),
      Invoke("free_leaf",[Var "address"]),Charges []));
  let r=Layer_walk.run ~point:[] ~arrays:(fun _ _->None) ~profile free
    (Loop("i",Lit 0,Lit 1000000000,false,Invoke("free_helper",[Var "i"]))) in
  check "free helper fixed point removes unknown loop and predicate inputs" "0" "0" r;
  assert(r.stats.calls_computed=0 && r.stats.trips_visited=0);
  let demand={profile with prices=["unit",Q.zero]} in
  let r=Layer_walk.run ~point:[] ~arrays:(fun _ _->None) ~profile:demand (Hashtbl.create 0)
    (Loop("i",Lit 0,Lit 1000000000,false,charges(charge(Lit 1)))) in
  check "zero-priced work is retained" "0" "1000000000" r;
  let computed=ref 0 in
  let contract=Computed([Mod(Var "i",Lit 2)],function
    | [n] -> incr computed;charge(Lit(n+1)) | _ -> assert false) in
  let r=Layer_walk.run ~point:[] ~arrays:(fun _ _->None) ~profile (Hashtbl.create 0)
    (Loop("i",Lit 0,Lit 20,false,contract)) in
  check "computed contracts share exact-input memo and charge machinery" "60" "30" r;
  assert(!computed=2);
  rejects "computed contracts require actual inputs" (fun () ->
    Layer_walk.run ~point:[] ~arrays:(fun _ _->None) ~profile (Hashtbl.create 0)
      (Computed([Var "missing"],fun _ -> charge(Lit 1))));
  let table_reads=ref 0 in
  let arrays name i=incr table_reads;table_array name i in
  let r=Layer_walk.run ~point:[] ~arrays ~profile (Hashtbl.create 0)
    (Loop("i",Lit 0,Lit 20,false,charges(charge(Add(Var "i",TableMax("tSynth",Lit 3)))))) in
  check "table prefix maximum memo preserves varying surrounding arithmetic" "580" "290" r;
  assert(!table_reads=3);
  let band={Qec_ast.lo=Lit 0;hi=Lit 0} in
  let merged={Qec_ast.mty="Surface";mname="test_merge";manc=band;mcheck_anc=band;
    mout=band;mcommuting=true;mfan=None} in
  let lf i kind={Qec_ast.lfam="LogicData";patch=Lit i;logical=Lit 0;
    lkind=kind;bound_depth=0;lsel=None} in
  let projected=(Layer_profiles.logical_projection Layer_profiles.gidney2025).profile in
  let instant=(Layer_profiles.reprice ~id:"test-instant-feedback"
      ~changes:["feedback",Q.zero]
      (Layer_profiles.logical_projection Layer_profiles.gidney2025)).profile in
  let qrun profile body=run_qec ~point:[] ~arrays:(fun _ _->None) ~profile (qec body) in
  let request s=Qec_ast.Seq(Stmt s,Seq(Stmt(Extract(Lit 7,None)),Stmt(Decode(Lit 7,None)))) in
  List.iter(fun s ->
    let logical=qrun projected (request s) and concrete=qrun g25 (request s) in
    assert(Q.equal logical.totals.span_ns (Q.of_int 35000));
    assert(Q.equal (qrun instant (request s)).totals.span_ns (Q.of_int 25000));
    assert(Q.equal concrete.totals.span_ns (Q.of_int 17000));
    assert(List.assoc "logical_requests" logical.totals.work=Z.one);
    assert(List.assoc "extraction_events" logical.totals.work=Z.one);
    assert(List.assoc "projected_extraction_rounds" logical.totals.work=Z.of_int 7))
    [Qec_ast.MergeOp([lf 0 Z],Some merged);
     MergeBatch([[lf 0 Z];[lf 1 Z]],Some merged)];
  rejects "logical projection rejects a legacy merge" (fun()->
    qrun projected (Qec_ast.Stmt(MergeOp([lf 0 Z],None))));
  let ancillary=Qec_ast.Seq(Stmt(PrepState(PSPlus,PFresh band)),
    Seq(Stmt(MeasLogical(lf 0 Z,band)),Stmt(Magic(MAutoCczState,Lit 2,Some band)))) in
  assert((qrun projected ancillary).totals=(qrun g25 ancillary).totals);
  let rotation=Qec_ast.Stmt(PpmRot{rneg=false;rcommuting=true;raxis=[lf 0 Z];
    rexp=Lit 2;rmagic=Lit 0;ranc=band;rbits=band;rrounds=Lit 7}) in
  assert(Q.equal (qrun projected rotation).totals.span_ns (Q.of_int 56000));
  assert(Q.equal (qrun g25 rotation).totals.span_ns (Q.of_int 38000));
  let word,_,_=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0)
      (Rotation_synthesis.block_rots 2 false [factor]) in
  let code=Code.rotated_surface 7 in
  let actual_word=Layer_lower.with_options ["dead-port-read"] (fun()->
    let body,_,_=Rules1.with_frame(fun()->
      Rules1.lower_in (Rules1.ctx_of_code ~fam:"LogicData" code) [] [] 0 word) in
    let file={(qec body) with Qec_ast.codes=[code]} in
    run_qec ~point:[] ~arrays:(fun _ _->None) ~profile:g25 file) in
  let opaque_word=qrun g25 rotation in
  if not(Q.equal actual_word.totals.span_ns opaque_word.totals.span_ns) then
    failwith("opaque synthesis versus production: "^Q.to_string opaque_word.totals.span_ns^
      " versus "^Q.to_string actual_word.totals.span_ns);
  List.iter(fun tag->
    assert(List.assoc tag actual_word.totals.work=List.assoc tag opaque_word.totals.work))
    ["feedback";"physical_preparation";"qec_round";"qec_preparation_round";
     "logical_requests";"extraction_events";"logical_readout"];
  (* Request counts are compared to the production template bodies. Decode
     multiplicities are deliberately not equated with one abstract readiness
     period: a QEC joint measurement has syndrome and connection decodes. *)
  let requests={g25 with qec_leaf=(fun _ _->function
    | Qec_ast.Extract _ | ExtractSurgery _ -> [Layer_profiles.one "joint_ppm"]
    | MeasLogical _ -> [Layer_profiles.one "logical_readout"]
    | PrepState _ -> [Layer_profiles.one "stabilizer_preparation"]
    | Magic(MCczState,n,_) -> [Layer_profiles.count "ccz" n]
    | Magic(MAutoCczState,n,_) -> [Layer_profiles.count "autoccz" n]
    | _ -> [])} in
  let pf i kind={factor with qubit=Lit i;kind} in
  let op i kind=Lower_ir.Data(lf i kind,None) in
  let verify options label leaf production=Layer_lower.with_options options (fun()->
    let expected=Layer_walk.run ~point:[] ~arrays:(fun _ _->None) ~profile:g25 (Hashtbl.create 0)
      (Layer_lower.leaf ~profile:g25 ~own_read:true leaf) in
    let actual=qrun requests (production(Rules1.ctx_of_code ~fam:"LogicData" (Code.rotated_surface 3))) in
    List.iter(fun tag->
      let get r=Option.value ~default:Z.zero (List.assoc_opt tag r.totals.work) in
      if not(Z.equal(get expected)(get actual)) then failwith(label^": production request mismatch "^tag))
      ["joint_ppm";"logical_readout";"stabilizer_preparation";"ccz";"autoccz"]) in
  verify [] "fused CX" (Lower_ir.Fused{gate=CX;ctrl=op 0 Z;targ=op 1 X;ports=[];records=[]})
    (fun c->Rules1.lower_fused c (pf 0 Z) (pf 1 X));
  verify [] "fused pair" (Lower_ir.FusedPair{ctrl=op 0 Z;targ=op 1 X;targ2=op 2 X;ports=[];records=[]})
    (fun c->Rules1.lower_fused ~more:[pf 2 X] c (pf 0 Z) (pf 1 X));
  verify [] "fused Hadamard" (Lower_ir.Had{targ=op 0 Z;ports=[];records=[]})
    (fun c->Rules1.lower_h c (pf 0 Z));
  verify [] "fanout" (Lower_ir.Fan{ctrl=op 0 Z;binder="i";lo=Lit 1;hi=Lit 4;mask=Lit 1;targ=op 1 X})
    (fun c->Rules1.lower_fanout c "i" (Lit 1) (Lit 4) (PNonzero(Lit 1))
      (pf 0 Z) {factor with qubit=Var "i";kind=X});
  let ccz=Lower_ir.Ccz{za=op 0 Z;zb=op 1 Z;zc=op 2 Z;ports=[];records=[]} in
  verify [] "CCZ all-taken fixups" ccz
    (fun c->Rules1.lower_ccz c (pf 0 Z) (pf 1 Z) (pf 2 Z));
  verify ["autoccz"] "AutoCCZ all-taken routing bases" ccz
    (fun c->Option.get(Rules1.lower_autoccz c (pf 0 Z) (pf 1 Z) (pf 2 Z)));
  verify [] "unary nondestructive measurement"
    (Lower_ir.Measure{operands=[op 0 Z];dst=record;commuting=true;mixed=false})
    (fun c->fst(Rules1.rv_surgery c [Rules1.of_factor c (pf 0 Z)]));
  (* GE uses production R1's general masked fan-out selection. The chain's
     narrower bit-window rule must not silently substitute a serial CX grid. *)
  let fan_source target=
    let word,_,_=Ppmc.rots_to_ppm_from (Lit 0) (Lit 0)
      (Ppmc.gate_rots_sym_of(Prog.CCXg(Lit 0,target))) in
    {Qppm_ast.empty_file with prog_qubits=Some(Lit 5);prog_bits=Some(Lit 0);
      prog_body=Some(ForRange("i",Lit 1,Lit 4,
        Ite(PNonzero(Arr("T",Var "i")),word,Nop)))} in
  let r1fan source=Layer_lower.run_lower ~trip_limit:100 ~unknown_tables:["T"]
      ~options:["autoccz";"fuse-fanout";"fuse-cx";"dead-port-read"]
      ~code:(Code.rotated_surface 3) ~point:[] ~arrays:(fun _ _->None) ~profile:g25 source in
  let selected=r1fan(fan_source(Var "i")) in
  let production=Layer_lower.with_options ["dead-port-read"] (fun()->
    qrun requests(Rules1.lower_fanout
      (Rules1.ctx_of_code ~fam:"LogicData" (Code.rotated_surface 3))
      "i" (Lit 1) (Lit 4) (PNonzero(Arr("T",Var "i")))
      (pf 0 Z) {factor with qubit=Var "i";kind=X})) in
  List.iter(fun tag->
    assert(List.assoc tag selected.totals.work=List.assoc tag production.totals.work))
    ["joint_ppm";"logical_readout";"stabilizer_preparation"];
  assert(Q.equal selected.totals.span_ns (Q.of_int 81000));
  let unmatched=r1fan(fan_source(Lit 1)) in
  assert(List.assoc "joint_ppm" unmatched.totals.work=Z.of_int 6);
  assert(Q.equal unmatched.totals.span_ns (Q.of_int 243000));
  let ordinary=fan_source(Var "i") in
  let hinted={ordinary with prog_body=Option.map(function
    | ForRange(v,lo,hi,b) -> ForRangeH(v,lo,hi,b) | _ -> assert false)ordinary.prog_body} in
  rejects "R1 fanout cannot silently change source loop form" (fun()->r1fan hinted);
  let bad=gadget "unsupported_unused" [] (FrameC[factor]) in
  let with_bad body={Qppm_ast.empty_file with gadgets=[bad];
    prog_qubits=Some(Lit 1);prog_bits=Some(Lit 0);prog_body=Some body} in
  let selected_source source=Layer_lower.run_lower ~options:[]
    ~code:(Code.rotated_surface 3) ~point:[] ~arrays:(fun _ _->None) ~profile:g25 source in
  let unused=selected_source(with_bad prep) in
  assert(List.assoc "t_state" unused.totals.work=Z.one);
  rejects "unsupported logical source gadget refuses when reached" (fun()->
    selected_source(with_bad(call "unsupported_unused" [])));
  let grid table=Prog.CForRange("S",Lit 0,Lit 4,
    Prog.CForRange("jOut",Lit 0,Lit 3,
      Prog.CIte(PNonzero(Arr(table,Var "S")),Prog.CCXg(Var "S",Var "jOut"),Prog.CSkip))) in
  let hook=Layer_profiles.program_node Layer_profiles.Gidney2025 in
  assert(hook(grid "Tanf")=Some[Layer_profiles.one "program_lookup"]);
  assert(hook(grid "unrelated")=None);
  let lookup={priced with Prog.dname="lookupPP";dbody=grid "Tanf"} in
  let source={Prog.empty_prog_file with fgadgets=[lookup];fprograms=[{
    Prog.pname="main";pqubits=Lit 8;precords=Lit 8;
    pbody=Prog.CSeq(grid "Tanf",source_call "lookupPP" [])}]} in
  let r=Layer_program.run ~point:[] ~arrays:(fun _ _->None) ~profile:g25
    ~macro:Layer_profiles.g25_macro ~node:hook source in
  assert(Q.equal r.totals.span_ns (Q.of_int 4000000));
  assert(List.assoc "program_lookup" r.totals.work=Z.of_int 2);
  let scaled=Mul(Lit 3,IfLt(Var "i",Lit 10,Lit 2,Lit 4)) in
  let r=Layer_walk.run ~point:[] ~arrays:(fun _ _->None) ~profile (Hashtbl.create 0)
    (Loop("i",Lit 0,Lit 20,false,charges(charge scaled))) in
  check "round-scaled conditional charge stays exact without Iverson expansion" "360" "180" r;
  print_endline "layer_walk_cases: serial/parallel/calls/guards/refusals/Program/profile checks passed"
