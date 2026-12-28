open Formalrv_compile
open Gexpr

(* Small actual QEC -> R2 fixtures. Expectations below are independently calculated:
   each X row costs reset + H + route + weight*CNOT + measurement;
   each Z row omits H. A final decoder occupies decoder_latency_ns. *)
let fields reset decode = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 16 total, factories: 1 total, max_parallel_gates: 2 total, " ^^
   "decoders: 2 total, classical_data_bandwidth: 64 bits/us, " ^^
   "qubit_routing_bandwidth: 8 qubits/us, ancilla_bandwidth: 2 qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: %d ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: %d ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }") reset decode)

let source (code : Code.block) count : Qec_ast.qec_file =
  let width = Lit (count * Code.check_count code) in
  let band : Qec_ast.band = {lo=Lit 0;hi=width} in
  let parent : Qec_ast.lfactor = {lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let extract : Qec_ast.extract_site =
    {eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;edst=band;
     eanc=Some band;eparents=Some [parent]; ephase = None; erange = None} in
  {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[Qec_ast.FFam(code.name,Lit 1,"LogicData")];
   prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some width;
   ftotals={t_bits=width;t_anc=width;t_qubits=Lit 1};
   body=Qec_ast.seq_all [Qec_ast.Stmt(Qec_ast.Extract(Lit count,Some extract));
     Qec_ast.Stmt(Qec_ast.Decode(Lit count,Some(Qec_ast.CSyn,band)))]}

let write path text =
  let out=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out text)

let () =
  if Array.length Sys.argv <> 2 then failwith "usage: scheduled_extraction <output-directory>";
  let output = Sys.argv.(1) in
  List.iter (fun (name,code,span) ->
    List.iter (fun (suffix,count,reset,decode) ->
      let fs=fields reset decode in
      let machine=Rules2.machine_of_kvs fs in
      let duration=span+(reset-1000)*Code.check_count code in
      let finish=count*duration+decode in
      let gadget_specs = String.concat "\n" (List.map (fun name -> Printf.sprintf
        ("spec %s:\n  resource { qubits: 16 total, runtime: %d ns, " ^^
         "gates: 1 total, factories: 0 total, decoders: 0 total, " ^^
         "classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 5 qubits/us, " ^^
         "ancilla_bandwidth: 1 qubits/us }") name duration)
        [Rules2.extraction_gadget_name;Rules2.lanc_extraction_gadget_name]) in
      let spec = gadget_specs ^
        Printf.sprintf "\nspec program:\n  resource { qubits: %d total, runtime: %d ns }"
          (code.Code.n+1) finish in
      let input=source code count in
      (* The specification is attached after the lowering, so the scheduler gets the helper as it was
         lowered. *)
      let lowered=Rules2.compile ~m:machine ~mkvs:fs code input in
      let artifact=Resource_schedule.optimize ~hold:(Rules2.hold_of machine) ~mkvs:fs ~factory:None
        {lowered with sblock=[spec]} in
      let bits=Ssa_check.check_bits artifact [] in
      let anc=Ssa_check.check_ancillas artifact [] in
      let req=Ssa_check.check_requests artifact [] in
      if not(bits.b_ok && anc.a_ok && req.r_ok) then
        failwith (String.concat "; " (bits.b_notes @ anc.a_notes @ req.r_notes));
      let base=Filename.concat output (name ^ "_" ^ suffix) in
      write (base ^ ".qec") (Qec_print.render input);
      write (base ^ ".machine") (String.concat "\n" (Rules2.machine_block fs) ^ "\n");
      write (base ^ ".spec") (spec ^ "\n");
      write (base ^ ".sysprog") (Sys_ast.render artifact);
      if name="lp2" && suffix="one" then
        List.iter (fun (label,gates,qubits,deadline) ->
          let fs=("max_parallel_gates",gates)::("qubit_routing_bandwidth",10)::
            List.remove_assoc "max_parallel_gates"
              (List.remove_assoc "qubit_routing_bandwidth" fs) in
          let call data anc time = Sys_ast.Call(Rules2.extraction_gadget_name,
            [Lit data;Lit anc;Lit anc],Lit time) in
          let decode base time = Sys_ast.Op(Sys_ast.mk (Sys_ast.DecodeSyndrome(Lit 1))
            ~at:(Lit time) ~reads:[{Sys_ast.rreg=Sys_ast.CSyn;rbase=Lit base;rlen=Lit 4}]) in
          let pair = {artifact with
            mblock=Rules2.machine_block fs;
            sblock=[gadget_specs ^ Printf.sprintf
              "\nspec program:\n  resource { qubits: %d total, runtime: %d ns }"
              qubits deadline];
            ftotals={Sys_ast.t_data=Lit 12;t_anc=Lit 8;t_c=Lit 0;t_syn=Lit 8};
            body=Sys_ast.seq_all [call 0 0 0;call 6 4 duration;
              decode 0 duration;decode 4 (2*duration)]} in
          let inputs=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles pair)
            (Rules2.hold_of machine) None pair.gadgets [] [] 0 pair.body in
          (match inputs with
           | first::second::_ ->
               if List.exists (fun key -> List.mem key second.Resource_schedule.streams)
                    first.Resource_schedule.streams then
                 failwith "disjoint exported extraction calls acquired a shared scheduler stream"
           | _ -> failwith "missing pair scheduler input");
          let scheduled=Resource_schedule.optimize ~hold:(Rules2.hold_of machine)
            ~mkvs:fs ~factory:None pair in
          let nodes=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles scheduled)
            (Rules2.hold_of machine) None scheduled.gadgets [] [] 0 scheduled.body in
          let actual=List.fold_left (fun time (node : Resource_schedule.node) ->
            max time (Resource_schedule.time node.body + node.duration)) 0 nodes in
          if actual<>deadline then failwith (Printf.sprintf
            "pair scheduling regression %s: expected %d ns, got %d ns; %s"
            label deadline actual (String.concat "; " scheduled.mhdr));
          write (Filename.concat output ("lp2_" ^ label ^ ".sysprog"))
            (Sys_ast.render scheduled)) ["parallel",2,14,17400;"serial",1,13,32800];
      Printf.printf "%s_%s: hand upper %d ns, physical peak %d; SSA checks passed\n"
        name suffix finish (code.Code.n+1))
      ["one",1,1000,2000;"two",2,1000,2000;"slow",1,2000,4000];
    write (Filename.concat output (name ^ "Source.lean"))
      ("import FormalRV.QParamQEC.Syntax\n\n" ^
       "namespace FormalRV.Examples.ScheduledExtraction." ^ name ^ "\n" ^
       "def sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=\n  " ^
       Lean_export.render (Lean_export.code_block code) ^
       "\nend FormalRV.Examples.ScheduledExtraction." ^ name ^ "\n"))
    ["lp2",Code.two_logical,15400;"steane",Code.steane,23100]

(* A nonzero exported record base must create the producer -> decoder edge.
   With raw local-zero summaries, the longer decoder was scheduled first. *)
let () =
  let fs=fields 1000 2000 in
  let machine=Rules2.machine_of_kvs fs in
  let sample band time kind sites reads writes = Sys_ast.Op(Sys_ast.mk kind
    ~at:(Lit time) ~sites ~reads:(reads band) ~writes:(writes band)) in
  let band base = {Sys_ast.rreg=Sys_ast.CRec;rbase=Lit base;rlen=Lit 1} in
  let gadget : Sys_ast.gadget =
    {gname="recordProducer";gformals=["rv_recbase"];gspan=Lit 1000;
     gtotals={t_data=Lit 1;t_anc=Lit 0;t_c=Lit 1;t_syn=Lit 0};
     gbody=sample (band 0) 0 (Sys_ast.Measure Sys_ast.BZ)
       [Sys_ast.site_at Sys_ast.RData (Lit 0)] (fun _ -> []) (fun b -> [b])} in
  let input : Sys_ast.sys_file = {
    mhdr=["# schedule d=1 react=2000 factories=1";
      "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 " ^
      "request_magic=5000 decode_syndrome=2000 pauli_frame_update=100"];
    mblock=Rules2.machine_block fs; params=[];witness=[];gadgets=[gadget];
    sblock=["spec recordProducer:\n  resource { qubits: 1 total, runtime: 1000 ns, " ^
      "gates: 0 total, factories: 0 total, decoders: 0 total, " ^
      "classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 0 qubits/us, " ^
      "ancilla_bandwidth: 0 qubits/us }";
      "spec program:\n  resource { qubits: 1 total, runtime: 3000 ns }"];
    ftotals={t_data=Lit 1;t_anc=Lit 0;t_c=Lit 4;t_syn=Lit 0};
    body=Sys_ast.seq_all [Sys_ast.Call(gadget.gname,[Lit 3],Lit 0);
      sample (band 3) 1000 (Sys_ast.DecodeSyndrome(Lit 1)) [] (fun b -> [b]) (fun _ -> [])]} in
  let output=Resource_schedule.optimize ~hold:(Rules2.hold_of machine) ~mkvs:fs ~factory:None input in
  let nodes=Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles output)
    (Rules2.hold_of machine) None output.gadgets [] [] 0 output.body in
  let finish=List.fold_left (fun time (node : Resource_schedule.node) ->
    max time (Resource_schedule.time node.body+node.duration)) 0 nodes in
  if finish<>3000 then failwith "record frame: decoder escaped its actual producer";
  write (Filename.concat Sys.argv.(1) "record_frame.sysprog") (Sys_ast.render output);
  print_endline "record frame: decoder waits for the exported nonzero result base"
