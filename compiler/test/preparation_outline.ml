open Formalrv_compile
open Gexpr
open Sys_ast

let check label condition = if not condition then failwith ("preparation outline: " ^ label)

let source code : Qec_ast.qec_file =
  let open Qec_ast in
  let block={lo=Lit 0;hi=Lit 1} in
  {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[FFam(code.Code.name,Lit 0,"LogicData");
     FFam(code.Code.name,Lit 1,"LogicalAncilla")];
   prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit code.Code.n);
   ftotals={t_bits=Lit 0;t_anc=Lit code.Code.n;t_qubits=Lit 0};
   body=seq_all [Stmt(Alloc(ALogical,block));Stmt(PrepState(PSYPlus,PFresh block))]}

let machine routing bandwidth decode = Printf.sprintf
  ("machine { qubits: 40 total, factories: 0 total, max_parallel_gates: 2 total, " ^^
   "decoders: 1 total, classical_data_bandwidth: 8 bits/us, " ^^
   "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: %d qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: %d ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n")
   routing bandwidth decode

let specs code routing bandwidth =
  let profile name extra = Printf.sprintf
    ("spec %s:\n  resource { qubits: 40 total, runtime: 1000000 ns, " ^^
     "gates: 2 total, factories: 0 total, decoders: 1 total, " ^^
     "classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: %d qubits/us, " ^^
     "ancilla_bandwidth: %d qubits/us%s }\n") name routing bandwidth extra in
  let n=code.Code.n and records=Code.rounds code * Code.check_count code in
  profile "surfaceRound" "" ^ profile "surfaceRoundLogicalAncilla" "" ^
  profile "prepareYReturn" (Printf.sprintf ", returned_ancilla_qubits: %d total" n) ^
  Printf.sprintf
    ("  resource_interface { borrows: none; private: ancilla[prep_abase:prep_abase+%d]; " ^^
     "returns: ancilla[prep_abase:prep_abase+%d]; private_qubits: 40 total; reads: none; " ^^
     "controls: none; writes: syndrome[prep_sbase:prep_sbase+%d]; pending: none; " ^^
     "decodes: syndrome[prep_sbase:prep_sbase+%d]; routing: local }\n")
    (n+records-1) (n-1) (records-1) (records-1) ^
  "spec program:\n  resource { qubits_min: 0 total, qubits: 40 total, runtime_min: 0 ns, runtime: 1000000 ns }\n"

let mutation_controls () =
  let q={sreg=RAncPatch;sidx=Var "base";shi=Some(Add(Var "base",Lit 1));spauli=None} in
  let record={rreg=CSeam;rbase=Var "record";rlen=Lit 2} in
  let op=mk (DecodeSyndromeInput(Lit 3,Lit 4)) ~at:(Lit 10)
    ~sites:[q] ~work:[q] ~consumes:[q] ~reads:[record] ~writes:[record] in
  let changes=[{op with at=Lit 11};{op with kind=DecodeSyndromeInput(Lit 3,Lit 5)};
    {op with kind=DecodeSyndrome(Lit 3)};{op with sites=[]};{op with work=[]};
    {op with consumes=[]};{op with reads=[]};{op with writes=[]};
    {op with sites=[{q with sreg=RData}]};{op with sites=[{q with shi=None}]};
    {op with sites=[{q with spauli=Some PaZ}]};
    {op with reads=[{record with rlen=Lit 3}]};
    {op with writes=[{record with rreg=CSyn}]}] in
  List.iter (fun changed -> check "changed instruction refused"
    (not(Preparation_outline.op_equal op changed))) changes;
  check "commutative address accepted" (Preparation_outline.site_equal q
    {q with shi=Some(Add(Lit 1,Var "base"))});
  check "no cancellation through monus" (not(Preparation_outline.equal
    (Add(Sub(Var "x",Var "y"),Var "z")) (Sub(Add(Var "x",Var "z"),Var "y"))));
  check "changed loop period refused" (not(Preparation_outline.same
    (ForRange("i",Lit 0,Lit 2,Lit 10,Op op)) (ForRange("i",Lit 0,Lit 2,Lit 11,Op op))));
  check "changed call operand refused" (not(Preparation_outline.same
    (Call("g",[Lit 1],Lit 0)) (Call("g",[Lit 2],Lit 0))));
  check "changed guard refused" (not(Preparation_outline.same
    (Guard([record],Op op)) (Guard([],Op op))));
  let allocation base = Ancilla_prepare.make ~count:(Lit 729) ~base ~at:(Lit 0)
    ~limit:8 ~latency_ns:400 ~binder:"batch" in
  let shifted=shift_pa (Var "base") (allocation (Lit 0)) in
  let rebased=allocation (Var "base") in
  check "allocation translation is domain-aware" (Preparation_outline.same shifted rebased);
  let change f = match rebased with
    | ForRange(v,l,h,p,Op op) -> ForRange(v,l,h,p,Op(f op))
    | _ -> assert false in
  check "wrong inclusive endpoint refused" (not(Preparation_outline.same shifted
    (change (fun op -> {op with sites=List.map (fun q ->
      {q with shi=Option.map (fun hi -> Add(hi,Lit 1)) q.shi}) op.sites}))));
  check "allocation metadata is compared" (not(Preparation_outline.same shifted
    (change (fun op -> {op with writes=[record]}))));
  check "allocation start is compared" (not(Preparation_outline.same shifted
    (change (fun op -> {op with at=Lit 1}))))

let relative_printer_controls () =
  let base=Var "base" and residual=Sub(Var "x",Var "y") in
  check "relative printer retains saturated subtraction"
    (local_index "base" (Add(base,residual))=residual);
  List.iter (fun expression ->
    let refused = try ignore(local_index "base" expression);false with Invalid_argument _ -> true in
    check "relative printer refuses unsupported base placement" refused)
    [Lit 0;Sub(Add(base,Var "x"),Var "y");Mul(base,Lit 2);Add(base,base)];
  let relative=("qbase","sbase") in
  let band count={rreg=CSeam;rbase=Add(Var "sbase",Lit 0);rlen=Lit count} in
  check "empty relative band stays empty at every base"
    (band_pretty ~relative (band 0)="syndrome[(1) + sbase:(0) + sbase]");
  check "singleton relative band stays one bit"
    (band_pretty ~relative (band 1)="syndrome[(0) + sbase]");
  let op=mk Route ~at:(Lit 0)
    ~sites:[site_at RAnc (Add(Var "qbase",Lit 2))]
    ~work:[site_at RAnc (Add(Var "qbase",Lit 5))]
    ~reads:[band 1] ~writes:[band 2] in
  check "relative printing retains workspace and both record directions"
    (op_line ~relative op=
      "@0 ns  syndrome[(0) + sbase] -> ancilla[(2) + qbase] route  with ancilla[(5) + qbase]  -> syndrome[(0) + sbase:(1) + sbase]")

let shared_clock_controls () =
  let rec shared depth term = if depth=0 then term else shared (depth-1) (Add(term,term)) in
  let epoch=shared 32 (Var "clock") in
  (match Preparation_outline.difference (Add(epoch,Var "local")) (Var "local") with
   | Some residual->check "nonzero coordinate cancellation keeps shared multiplicities"
       (Index_equivalence.equal residual epoch)
   | None->failwith "shared nonzero coordinate was not inferred");
  let terms=[Lit 0;Lit 1;Var "x";Add(Var "x",Var "y");
    Sub(Var "x",Var "y");Add(Var "x",Var "x")] in
  List.iter(fun actual->List.iter(fun local->
    match Preparation_outline.difference actual local with None->() | Some residual->
      for x=0 to 4 do for y=0 to 4 do
        let env=function "x"->x | "y"->y | _->assert false in
        check "coordinate proposal preserves total-natural subtraction"
          (idx_eval env actual=idx_eval env residual+idx_eval env local)
      done done)terms)terms;
  let patch=site_at RAncPatch (Lit 0) in
  let body=seq_all [Op(mk(RequestAncilla(Lit 1)) ~sites:[patch]);
    Op(mk(Gate1q "H") ~sites:[patch]);
    Call("surfaceRoundLogicalAncilla",[Lit 0;Lit 1;Lit 0],Lit 0)] in
  let template={gname="template";gformals=[];gspan=Lit 1;
    gtotals={t_data=Lit 0;t_anc=Lit 1;t_c=Lit 0;t_syn=Lit 1};gbody=body} in
  let translated=Preparation_outline.relocate ~shift_clock:Rules2.shift_clock
    ~abase:(Lit 0) ~sbase:(Lit 0) ~epoch:epoch body in
  let result,count=Preparation_outline.rewrite ~shift_clock:Rules2.shift_clock ~template translated in
  check "shared clock outlines without expanding additive occurrences" (count=1);
  (match result with Call(n,[Lit 0;Lit 0],at)->
      check "shared clock is retained exactly" (n=Preparation_outline.name && equal_shared at epoch)
   | _->failwith "shared preparation did not retain its coordinates")

let () =
  mutation_controls ();
  relative_printer_controls ();
  with_physical_fold_cache shared_clock_controls;
  List.iter (fun code -> List.iter (fun (label,routing,bandwidth,decode) ->
    let input=source code in
    let machine=machine routing bandwidth decode and specs=specs code routing bandwidth in
    let fields=Machine_decl.required_of_text machine in
    let contracts=System_contracts.of_text specs in
    let m=Rules2.machine_of_kvs fields in
    let inline_contracts=System_contracts.parse specs |> List.filter_map (fun d ->
      if d.System_contracts.name="prepareYReturn" then None else Some d.text) in
    let ordinary=Rules2.compile ~m ~mkvs:fields ~contracts:inline_contracts code input in
    let outlined=Rules2.compile ~m ~mkvs:fields ~contracts ~outline_preparations:true code input in
    Sys_scope.validate outlined;
    check "one returning helper" (List.length outlined.gadgets=3);
    check "compact caller" (nodes outlined.body < 5);
    check "caller keeps explicit release" (Rules2.has_release outlined.body);
    check "helper returns its block" (not(Rules2.has_release
      (List.find (fun g -> g.gname="prepareYReturn") outlined.gadgets).gbody));
    if Array.length Sys.argv=2 then begin
      let base=Filename.concat Sys.argv.(1) (code.Code.name ^ "_" ^ label) in
      List.iter (fun (suffix,text) -> Artifact_io.write_file (base ^ suffix) text)
        [".qec",Qec_print.render input;".machine",machine;".sysspec",specs;
         ".inline.sysprog",render ordinary;".outlined.sysprog",render outlined;
         ".relative.sysprog",render ~relative_gadgets:["prepareYReturn",("prep_abase","prep_sbase")] outlined];
      let nested file =
        let totals={file.ftotals with t_c=Lit 1} in
        let holder={gname="holder";gformals=["rv_pabase";"rv_synbase"];
          gspan=Lit 1000000;gtotals=totals;
          gbody=Guard([{rreg=CRec;rbase=Lit 0;rlen=Lit 1}],file.body)} in
        let parent=gadget_totals_for_export holder in
        let env=["rv_pabase",Lit 100;"rv_synbase",Lit 200] in
        let totals={t_data=subst_idx env parent.t_data;t_anc=subst_idx env parent.t_anc;
          t_c=subst_idx env parent.t_c;t_syn=subst_idx env parent.t_syn} in
        {file with gadgets=file.gadgets@[holder];body=Call("holder",[Lit 100;Lit 200],Lit 0);
          ftotals=totals;sblock=file.sblock @ ["spec holder:";Printf.sprintf
            "  resource { qubits: 40 total, runtime: 1000000 ns, gates: 2 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: %d qubits/us }" routing bandwidth]} in
      Artifact_io.write_file (base ^ ".nested.inline.sysprog") (render(nested ordinary));
      Artifact_io.write_file (base ^ ".nested.outlined.sysprog") (render(nested outlined))
    end) ["baseline",5,2,2000;"slow_prepare",5,1,2000;
      "slow_route",2,2,2000;"slow_decode",5,2,5000])
    [Code.steane;Code.rotated_surface 3];
  print_endline "preparation outlining: 2 codes x 4 machines, returning ownership, scope, 22 comparison and 8 relative-printer controls, shared coordinates and literal difference comparisons passed"
