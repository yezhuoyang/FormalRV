open Formalrv_compile
open Gexpr
open Qec_ast

let factor={lfam="LogicData";patch=Lit 0;logical=Lit 0;lkind=Qppm_ast.Z;bound_depth=0; lsel = None}
let code=Code.five_qubit
let named={sblk="Seam";yields=[factor]}
let context () =
  let ctx=Rules2.ctx2_of code in
  ignore(Rules2.merge_circuit ctx [factor]);
  ctx.last_name <- Some "Seam";
  ctx

let band lo hi={lo=Lit lo;hi=Lit hi}
let small_code : Code.block={name="ZZ";n=2;k=1;d=1;
  stabs=[Code.oper_of_word "ZZ"];log_x=[Code.oper_of_word "XX"];
  log_z=[Code.oper_of_word "ZI"]; phases = []; tgates = []}
let merged={mty="ZZMerge";mname="Seam";manc=band 0 1;mcheck_anc=band 1 3;
  mout=band 0 2;mcommuting=true;mfan=None}
let extraction={eblk={fam="Seam";blk=Lit 0;log=Lit 0};edst=band 0 1;
  eblocks=1;eanc=Some(band 3 4);eparents=Some[factor]; ephase = None; erange = None}
let prefix=seq_all [Stmt(Alloc(APhys,merged.manc));Stmt(PrepPlus merged.manc);
  Stmt(Alloc(APhys,merged.mcheck_anc));Stmt(MergeOp([factor],Some merged));
  Stmt(Extract(Lit 1,Some extraction));Stmt(Decode(Lit 1,Some(CSyn,band 0 1)));
  Stmt(Decode(Lit 1,Some(CRec,merged.mout)))]
let source split={params=[];witness=[];codes=[small_code];
  fsurgery = []; merged_decls=["ZZMerge","ZZ",1];gadgets=[];
  prog_formals=[FFam("ZZ",Lit 1,"LogicData")];prog_q=Some(Lit 1);
  prog_c=Some(Lit 2);prog_anc=Some(Lit 4);
  ftotals={t_bits=Lit 2;t_anc=Lit 4;t_qubits=Lit 1};
  body=Seq(prefix,Stmt(Split(Some split)))}
let machine reset decode decoders=Printf.sprintf
  "machine { qubits: 5 total, factories: 1 total, max_parallel_gates: 1 total, decoders: %d total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 6 qubits/us, ancilla_bandwidth: 3 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, reset_ns: %d ns, route_latency_ns: 500 ns, decoder_latency_ns: %d ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 100 ns }\n"
  decoders reset decode
let contracts reset = String.concat "\n" (List.map (fun name -> Printf.sprintf
  "spec %s:\n  resource { qubits: 3 total, runtime: %d ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 6 qubits/us, ancilla_bandwidth: 1 qubits/us }"
  name (reset+1400)) ["surfaceRound";"surfaceRoundLogicalAncilla"]) ^
  "\nspec program:\n  resource { qubits: 5 total, runtime: 30000 ns }\n"
let compile reset decode decoders source =
  let fields=Machine_decl.required_of_text(machine reset decode decoders) in
  Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
    ~contracts:(System_contracts.of_text(contracts reset)) small_code source

let () =
  let check label ok=if not ok then failwith("split binding: " ^ label) in
  let refuse label ctx site =
    let before=(ctx.Rules2.last_name,ctx.last_tgt,ctx.last_out,ctx.last_sa) in
    (match Rules2.lower ctx (Stmt(Split site)) with
     | _ -> failwith("split binding accepted " ^ label)
     | exception Rules2.Refuse2 _ -> ());
    check (label ^ " destroys active binding")
      ((ctx.last_name,ctx.last_tgt,ctx.last_out,ctx.last_sa)=before) in
  refuse "wrong name" (context ()) (Some{named with sblk="Other"});
  List.iter (fun (label,f) ->
    refuse label (context ()) (Some{named with yields=[f]}))
    ["wrong block",{factor with patch=Lit 1};
     "wrong logical",{factor with logical=Lit 1};
     "wrong Pauli",{factor with lkind=Qppm_ast.X};
     "wrong family",{factor with lfam="LogicalAncilla"};
     "wrong allocation origin",{factor with bound_depth=1; lsel = None}];
  refuse "missing yields" (context ()) (Some{named with yields=[]});
  refuse "duplicated yields" (context ()) (Some{named with yields=[factor;factor]});
  refuse "closed scope" (Rules2.ctx2_of code) (Some named);
  List.iter (fun site ->
    let ctx=context () in
    let carrier=ctx.last_sa in
    let output=Rules2.lower ctx (Stmt(Split site)) in
    (match output with
     | Sys_ast.Op op ->
         check "consumes exact carrier" (List.map (fun s -> Some s) op.consumes=[carrier]);
         check "physical Z readout" (op.kind=Sys_ast.Measure Sys_ast.BZ)
     | _ -> failwith "split binding: unexpected split output");
    check "split consumes binding" (ctx.last_name=None && ctx.last_tgt=None &&
      ctx.last_out=None && ctx.last_sa=None);
    refuse "double split" ctx site) [None;Some named];
  List.iter (fun split ->
    match compile 1000 2000 1 (source split) with
    | _ -> failwith "split binding: invalid complete source compiled"
    | exception Rules2.Refuse2 _ -> ())
    [{named with sblk="Other"};{named with yields=[{factor with lkind=Qppm_ast.X}]}];
  List.iter (fun (reset,decode,decoders) ->
    let input=source named in
    let output=compile reset decode decoders input in
    if Array.length Sys.argv=2 then begin
      let name=if reset=2000 && decoders=1 then "split_serial_decoder"
        else "split" ^ string_of_int reset in
      let base=Filename.concat Sys.argv.(1) name in
      List.iter (fun (ext,text) -> Artifact_io.write_file(base^ext) text)
        [".qec",Qec_print.render input;".machine",machine reset decode decoders;
         ".sysspec",contracts reset;".sysprog",Sys_ast.render output]
    end) [1000,2000,1;2000,5000,2;2000,5000,1];
  print_endline "Split binding: names, yields, origins, exact carrier, single consumption and three complete sources passed"
