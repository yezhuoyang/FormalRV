open Formalrv_compile
open Gexpr
open Sys_ast

let check name ok=if not ok then failwith("public frames: " ^ name)
let zero={t_data=Lit 0;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0}

let field_controls () =
  let controls=ref 0 in
  for offset=0 to 7 do
    for start=0 to 7 do
      for count=0 to 8 do
        List.iter (fun reg ->
          let source={ (site_block reg (Lit start) (Lit count)) with spauli=Some PaY } in
          let reads=List.map (fun rreg -> {rreg;rbase=Lit start;rlen=Lit count})
            [CSyn;CSeam;CScratch;CRec] in
          let body=Op(mk Route ~sites:[source] ~work:[source] ~consumes:[source]
            ~reads ~writes:reads) in
          let gadget={gname="test";gformals=["rv_pabase";"rv_synbase";"rv_recbase"];
            gspan=Lit 1;gtotals=zero;gbody=Guard(reads,body)} in
          let env=function "rv_pabase" -> offset | "rv_synbase" -> offset+3
            | "rv_recbase" -> offset+7 | _ -> 0 in
          match gadget_body_for_export gadget with
          | Guard(guards,Op op) ->
            let translated=List.hd op.sites in
            let delta=match reg with RAnc | RAncPatch | RSurg -> offset | _ -> 0 in
            check "operand lower endpoint" (idx_eval env translated.sidx=
              delta+idx_eval env source.sidx);
            check "operand upper endpoint" (Option.map (idx_eval env) translated.shi=
              Option.map (fun hi -> delta+idx_eval env hi) source.shi);
            check "Pauli and register metadata" (translated.spauli=source.spauli &&
              translated.sreg=source.sreg);
            check "workspace and consumption use identical frames"
              (op.work=op.sites && op.consumes=op.sites);
            check "guard, read and write record groups agree" (guards=op.reads && guards=op.writes);
            List.iter2 (fun before after ->
              let delta=if before.rreg=CRec then offset+7 else offset+3 in
              check "record relocation preserves register and length"
                (before.rreg=after.rreg && before.rlen=after.rlen &&
                 idx_eval env after.rbase=delta+start)) reads guards;
            incr controls
          | _ -> failwith "unexpected frame traversal")
          [RPatch;RData;RAnc;RAncPatch;RSurg;RSyn]
      done
    done
  done;
  Printf.printf "public frames: %d operand and record frame controls passed\n" !controls

let export ?(nested=false) directory machine_path =
  let write name text =
    let channel=open_out_bin (Filename.concat directory name) in
    Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text) in
  let original=Machine_decl.required_of_text (Artifact_io.read_file machine_path) in
  let code=Code.of_name "surface" 1 in
  let source : Qec_ast.qec_file={params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
    prog_formals=[];prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);body=Skip;
    ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 0}} in
  List.iter (fun (name,decoders,decode,runtime) ->
    let runtime=if nested then 2*runtime else runtime in
    let overrides=["qubits",4;"decoders",decoders;"decode_syndrome",decode;"react",decode;
      "classical_data_bandwidth",40;"qubit_routing_bandwidth",8;
      "ancilla_bandwidth",4;"max_parallel_gates",2] in
    let fields=List.map (fun (key,value) -> key,
      Option.value (List.assoc_opt key overrides) ~default:value) original in
    let machine=Rules2.machine_of_kvs fields in
    let span=1800+decode in
    let contracts=System_contracts.of_text (Printf.sprintf
      "spec program:\n  resource { qubits: 4 total, runtime: %d ns }\nspec probe:\n  resource { qubits: 2 total, runtime: %d ns, gates: 1 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 20 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 2 qubits/us }\n"
      runtime span) in
    let program_contract=System_contracts.of_text (Printf.sprintf
      "spec program:\n  resource { qubits: 4 total, runtime: %d ns }\n" runtime) in
    let template=Rules2.compile ~m:machine ~mkvs:fields ~contracts:program_contract code source in
    let operands=[site_at RAnc (Lit 0);site_at RAnc (Lit 1)] in
    let records=[{rreg=CSyn;rbase=Lit 0;rlen=Lit 2}] in
    let probe={gname="probe";gformals=["rv_synbase";"unused";"rv_pabase"];
      gspan=Lit span;gtotals={zero with t_anc=Lit 2;t_syn=Lit 2};
      gbody=seq_all [Op(mk (RequestAncilla(Lit 2)) ~sites:[site_block RAnc (Lit 0) (Lit 2)]);
        Op(mk Route ~at:(Lit 1000) ~sites:operands);
        Op(mk (Gate2q "CNOT") ~at:(Lit 1500) ~sites:operands);
        Op(mk (Measure BZ) ~at:(Lit 1700) ~sites:[List.nth operands 0]
          ~writes:[{rreg=CSyn;rbase=Lit 0;rlen=Lit 1}]);
        Op(mk (Measure BZ) ~at:(Lit 1700) ~sites:[List.nth operands 1]
          ~writes:[{rreg=CSyn;rbase=Lit 1;rlen=Lit 1}]);
        Op(mk (DecodeSyndrome(Lit 1)) ~at:(Lit 1800) ~reads:records);
        Op(mk (ReleaseAncilla(Lit 2)) ~at:(Lit 1800)
          ~sites:[site_block RAnc (Lit 0) (Lit 2)])]} in
    let gadgets,body,contracts=if nested then
      let inner=ForRange("i",Lit 0,Lit 2,Lit span,
        Call("probe",[Mul(Lit 2,Var "i");Lit 99;Mul(Lit 2,Var "i")],Lit 0)) in
      let wrapper={gname="wrapper";gformals=["unused";"rv_pabase";"rv_synbase"];
        gspan=Lit(2*span);gtotals=totals_env [probe] inner;gbody=inner} in
      let extra=System_contracts.of_text (Printf.sprintf
        "spec wrapper:\n  resource { qubits: 2 total, runtime: %d ns, gates: 1 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 20 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 2 qubits/us }\n" (2*span)) in
      [probe;wrapper],seq_all [Call("wrapper",[Lit 99;Lit 0;Lit 0],Lit 0);
        Call("wrapper",[Lit 77;Lit 10;Lit 20],Lit 0)],contracts @ extra
    else [probe],seq_all [Call("probe",[Lit 0;Lit 99;Lit 0],Lit 0);
      Call("probe",[Lit 20;Lit 77;Lit 10],Lit 0)],contracts in
    let file={template with body;gadgets;ftotals=totals_env gadgets body;sblock=contracts;
      mhdr=List.filter
        (fun s -> not(String.starts_with ~prefix:"# resource scheduler:" s)) template.mhdr} in
    let output=Resource_schedule.optimize ~hold:(Rules2.hold_of machine) ~mkvs:fields
      ~factory:None ~envelopes:(System_contracts.envelopes contracts) file in
    write (name ^ ".sysprog") (Sys_ast.render output))
    ["parallel",2,200,2000;"decoder_limited",1,200,4000;"slow_decoder",2,700,2500]

let () =
  field_controls ();
  let read={rreg=CSyn;rbase=Lit 2;rlen=Lit 1} in
  let g={gname="surfaceRound";gformals=["dbase";"abase";"cbase"];gspan=Lit 100;
    gtotals=zero;gbody=Guard([read],Op(mk PauliFrameUpdate ~reads:[read]
      ~sites:[{(site_at RData (Var "dbase")) with spauli=Some PaX}]))} in
  (match extraction_body_for_export g with
   | Guard([guard],Op body) ->
       check "the guard and body must read the same relocated syndrome"
         (guard=List.hd body.reads);
       check "the guard receives the callee's syndrome base"
         (idx_eval (function "cbase" -> 13 | _ -> 0) guard.rbase=15)
   | _ -> failwith "unexpected framed guard structure");
  print_endline "public frames: guarded extraction relocation passed";
  (match Array.to_list Sys.argv with
   | [_;"--export";directory;machine] -> export directory machine
   | [_;"--export-nested";directory;machine] -> export ~nested:true directory machine
   | [_] -> ()
   | _ -> failwith "public_frames [--export directory machine-input]")
