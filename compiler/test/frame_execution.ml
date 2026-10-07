open Formalrv_compile
open Gexpr

let machine width duration = Machine_decl.required_of_text (Printf.sprintf
  "machine { qubits: %d total, factories: 1 total, max_parallel_gates: 2 total, decoders: 2 total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 2 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 1500 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: %d ns }"
  width duration)

let negative = { Code.steane with name="NegativeLogicalSteane";
  log_x=List.map (fun (row : Code.oper) -> {row with negative=true}) Code.steane.log_x }

let () = List.iter (fun (name,code,axis,duration) ->
  let factor : Qec_ast.lfactor =
    {lfam="LogicData";patch=Lit 0;logical=Lit 0;lkind=axis;bound_depth=0; lsel = None} in
  let input =
    {Qec_ast.params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
     prog_formals=[FFam(code.Code.name,Lit 1,"LogicData")];
     prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);
     body=Stmt(Frame [factor]);ftotals={t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 1}} in
  let fields=machine code.n duration in
  let contracts=System_contracts.of_text (Printf.sprintf
    "spec program:\n  resource { qubits: %d total, runtime: %d ns }\n" code.n duration) in
  let output=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields ~contracts code input in
  Sys_scope.validate output;
  (match Resource_schedule.collect (Rules2.hold_of (Rules2.machine_of_kvs fields))
      None [] [] [] 0 output.body with
   | [{Resource_schedule.body=Sys_ast.Op op;_}] when op.kind=Sys_ast.PauliFrameUpdate -> ()
   | _ -> failwith "frame execution: expected exactly one retained physical frame");
  if Array.length Sys.argv=2 then begin
    let stem=Filename.concat Sys.argv.(1) name in
    Artifact_io.write_file (stem^".qec") (Qec_print.render input);
    Artifact_io.write_file (stem^".sysprog") (Sys_ast.render output)
  end)
  ["steane_x",Code.steane,Qppm_ast.X,50; "steane_y",Code.steane,Qppm_ast.Y,125;
   "five_y",Code.five_qubit,Qppm_ast.Y,80; "negative_x",negative,Qppm_ast.X,75]

let () =
  let factor : Qec_ast.lfactor =
    {lfam="LogicData";patch=Lit 0;logical=Lit 0;lkind=Qppm_ast.X;bound_depth=0; lsel = None} in
  let select lo hi = Qec_ast.SelBits(Qec_ast.CRec,{lo;hi},0) in
  List.iter (fun selectors ->
    let ctx=Rules2.ctx2_of ~m:Rules2.default_machine Code.steane in
    match Rules2.lower ctx (Qec_ast.Stmt(Qec_ast.CondFrame(selectors,[factor]))) with
    | Sys_ast.Seq(_,Sys_ast.Guard(_, _)) -> ()
    | _ -> failwith "unsafe conditional frame did not reuse guarded transfer lowering")
    [[select (Lit 0) (Lit 2);select (Lit 1) (Lit 2)];
     [select (Lit 0) (Lit 1);select (Lit 0) (Lit 1)];
     [select (Lit 0) (Lit 0)];[select (Lit 0) (Var "n")]];
  List.iter (fun selectors ->
    let ctx=Rules2.ctx2_of ~m:Rules2.default_machine Code.steane in
    match Rules2.lower ctx (Qec_ast.Stmt(Qec_ast.CondFrame(selectors,[factor]))) with
    | Sys_ast.Op op when op.kind=Sys_ast.PauliFrameUpdate -> ()
    | _ -> failwith "valid direct conditional frame acquired an unnecessary guard")
    [[];[select (Lit 0) (Lit 1)];[select (Lit 0) (Lit 1);select (Lit 1) (Lit 2)]];
  List.iter (fun (name,duration,capacity) ->
    let fields=List.map (fun (key,value) ->
      if key="classical_data_bandwidth" then (key,capacity)
      else key,value) (machine 7 duration) in
    let timing=Rules2.machine_of_kvs fields in
    let ctx=Rules2.ctx2_of ~m:timing ~scalar_scope:["n"] Code.steane in
    ctx.t <- Lit 3500;
    let source=Qec_ast.Stmt(Qec_ast.CondFrame
      ([select (Lit 0) (Var "n");select (Lit 1) (Lit 2)],[factor])) in
    let target=Rules2.lower ctx source in
    let band base count : Sys_ast.rec_band = {rreg=CRec;rbase=Lit base;rlen=Lit count} in
    let measure q=Sys_ast.Op(Sys_ast.mk (Measure BZ) ~at:(Lit(q*1000))
      ~sites:[Sys_ast.site_at RData (Lit q)] ~writes:[band q 1]) in
    let decoder=Sys_ast.Op(Sys_ast.mk (DecodeSyndrome(Lit 1)) ~at:(Lit 2000)
      ~reads:[band 0 2]) in
    let output : Sys_ast.sys_file =
      {mhdr=Rules2.machine_header 3 timing;mblock=Rules2.machine_block fields;
       sblock=[Printf.sprintf "spec program:\n  resource { qubits: 7 total, runtime: %d ns }"
         (3500+2*duration)];params=["n"];witness=["n",2];gadgets=[];
       body=Sys_ast.seq_all [measure 0;measure 1;decoder;target];
       ftotals={t_data=Lit 7;t_anc=Lit 0;t_c=Lit 2;t_syn=Lit 0}} in
    Sys_scope.validate output;
    if Array.length Sys.argv=2 then begin
      let stem=Filename.concat Sys.argv.(1) name in
      Artifact_io.write_file(stem^".sysprog") (Sys_ast.render output);
      let rec select_path taken = function
        | Sys_ast.Guard(_,body) -> if taken then select_path taken body else Sys_ast.Skip
        | Sys_ast.Seq(a,b) -> Sys_ast.seq_all [select_path taken a;select_path taken b]
        | Sys_ast.ForRange(v,lo,hi,period,body) ->
            Sys_ast.ForRange(v,lo,hi,period,select_path taken body)
        | body -> body in
      List.iter (fun taken ->
        Artifact_io.write_file(stem^(if taken then "_taken" else "_skipped")^".sysprog")
          (Sys_ast.render {output with body=select_path taken output.body})) [false;true];
      Artifact_io.write_file(stem^"_source.lean")
        ("import FormalRV.QParamQEC.Syntax\nnamespace FormalRV.Examples.FrameExecution."^name^
         "\ndef source : FormalRV.QParamQEC.Syntax.Prog :=\n"^
         Lean_export.render(Lean_export.target_prog source)^"\nend FormalRV.Examples.FrameExecution."^
         name^"\n")
    end) ["conditional_slow",2000,2;"conditional_fast",500,6]
