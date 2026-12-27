open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("explicit maintenance: " ^ label)
let code : Code.block = {name="FourTwoTwo";n=4;k=2;d=2;
  stabs=[Code.oper_of_word "XXXX";Code.oper_of_word "ZZZZ"];
  log_x=[Code.oper_of_word "XXII";Code.oper_of_word "XIXI"];
  log_z=[Code.oper_of_word "ZIZI";Code.oper_of_word "ZZII"]; phases = []; tgates = []}
let fields = Machine_decl.required_of_text
  "machine { qubits: 9 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }"
let machine = Rules2.machine_of_kvs fields
let rounds = Var "rounds"
let width = Mul(rounds,Lit 2)
let parent : Qec_ast.lfactor = {lfam="LogicData";patch=Lit 0;logical=Lit 0;
  lkind=Qppm_ast.Z;bound_depth=0; lsel = None}
let source count : Qec_ast.qec_file =
  let band : Qec_ast.band = {lo=Lit 0;hi=width} in
  let extract : Qec_ast.extract_site =
    {eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;edst=band;
      eanc=Some band;eparents=Some [parent]; ephase = None; erange = None} in
  {params=["rounds"];witness=["rounds",count];codes=[code];fsurgery = []; merged_decls=[];
   gadgets=[];prog_formals=[Qec_ast.FFam(code.name,Lit 2,"LogicData")];
   prog_q=Some(Lit 2);prog_c=Some(Lit 0);prog_anc=Some width;
   ftotals={t_bits=width;t_anc=width;t_qubits=Lit 2};
   body=Qec_ast.seq_all [Qec_ast.Stmt(Qec_ast.Extract(rounds,Some extract));
     Qec_ast.Stmt(Qec_ast.Decode(rounds,Some(Qec_ast.CSyn,band)))]}

let compile count =
  let input=source count in
  let output=Rules2.compile ~m:machine ~mkvs:fields code input in
  let specs=List.map (fun g -> Printf.sprintf
    "spec %s:\n  resource { qubits: %d total, runtime: 7700 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us }" g.gname
      (if g.gname=Rules2.lanc_extraction_gadget_name then 6 else 5)) output.gadgets in
  let budget=Printf.sprintf "spec program:\n  resource { qubits: 9 total, runtime: %d ns }"
    (if count=0 then 0 else 15400*count+4000) in
  input,{output with sblock=specs@[budget]}

let write path text =
  let out=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out text)

let () =
  let ctx=Rules2.ctx2_of ~m:machine code in
  let band : Qec_ast.band={lo=Lit 0;hi=Var "blocks"} in
  let allocation=Rules2.lower ctx (Qec_ast.Stmt(Qec_ast.Alloc(Qec_ast.ALogical,band))) in
  let maintenance=Rules2.idle_block ctx (Lit 1) (Lit 0) in
  let body=Rules2.release_at_last_use ~scope_end:ctx.t machine (seq_all [allocation;maintenance]) in
  let _,template=compile 1 in
  let family={template with body;params=["blocks"];witness=[];
    ftotals={ (Rules2.bounds_of ctx (Lit 0)) with t_data=Lit 0 }} in
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then
    List.iter (fun count ->
      let budget=Printf.sprintf "spec program:\n  resource { qubits: %d total, runtime: %d ns }"
        (if count=0 then 0 else 4*count+2) (if count=0 then 0 else 1000+9700*count) in
      let artifact={family with witness=["blocks",count];
        mblock=Rules2.machine_block (("qubits",16)::("ancilla_bandwidth",8)::
          List.remove_assoc "ancilla_bandwidth" (List.remove_assoc "qubits" fields));
        sblock=List.filter(fun s -> not(String.starts_with ~prefix:"spec program:" s))
          template.sblock @ [budget]} in
      Sys_scope.validate artifact;
      write (Filename.concat Sys.argv.(2) (Printf.sprintf "family_%d.sysprog" count))
        (Sys_ast.render artifact)) [0;1;2];
  List.iter (fun count ->
    check "symbolic block-family maintenance has disjoint fresh check ancillas"
      (Ssa_check.check_ancillas family ["blocks",count]).a_ok;
    let bits=Ssa_check.check_bits family ["blocks",count] in
    if count>0 then
      check ("symbolic block-family syndrome records: " ^ String.concat "; " bits.b_notes) bits.b_ok
    else check "an empty execution is not advertised as checked syndrome work" (not bits.b_ok);
    let requested=Ssa_check.check_requests family ["blocks",count] in
    if count>0 then check (Printf.sprintf "block-family %d requests: %s" count
      (String.concat "; " requested.r_notes)) requested.r_ok) [0;1;3;5];
  List.iter (fun count ->
    let _,output=compile count in
    let env=["rounds",count] in
    let bits=Ssa_check.check_bits output env in
    let anc=Ssa_check.check_ancillas output env in
    let req=Ssa_check.check_requests output env in
    if count>0 then begin
      check "fresh record frames at nondefault round counts" bits.b_ok;
      check "fresh ancilla frames at nondefault round counts" anc.a_ok;
      check "all maintenance operands were requested" req.r_ok
    end;
    check "no opaque instruction in actual compiler output" ((Sys_ast.count_file output).idles=0);
    if count>0 then
      Printf.printf "explicit maintenance: rounds=%d, bit/allocation/request checks passed\n" count
    else print_endline "explicit maintenance: zero-round artifact exported for VM/Lean admission";
    if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then (
      let base=Filename.concat Sys.argv.(2) ("rounds_" ^ string_of_int count) in
      write (base ^ ".qec") (Qec_print.render (source count));
      write (base ^ ".sysprog") (Sys_ast.render output);
      write (Filename.concat Sys.argv.(2) "Source.lean")
        ("import FormalRV.QParamQEC.Syntax\n\n" ^
         "/-!\n# Code block of the compiled maintenance example\n\n" ^
         "Generated from the exact code declaration supplied by this QEC input.\n" ^
         "-/\n\n" ^
         "namespace FormalRV.Examples.CompiledMaintenance\n" ^
         "def sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=\n  " ^
         Lean_export.render (Lean_export.code_block code) ^
         "\nend FormalRV.Examples.CompiledMaintenance\n"))) [0;1;3;5];
  let refused action = match action () with
    | _ -> failwith "accepted substituted source code"
    | exception Rules2.Refuse2 _ -> () in
  refused (fun () -> Rules2.compile ~m:machine Code.steane (source 1));
  refused (fun () -> Rules2.compile ~m:machine code {(source 1) with codes=[]});
  print_endline "explicit maintenance: mismatched and absent source-code declarations refused"
