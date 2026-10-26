open Formalrv_compile
open Gexpr
open Sys_ast

let code : Code.block = {name="FourTwoTwo";n=4;k=2;d=2;
  stabs=[Code.oper_of_word "XXXX";Code.oper_of_word "ZZZZ"];
  log_x=[Code.oper_of_word "XXII";Code.oper_of_word "XIXI"];
  log_z=[Code.oper_of_word "ZIZI";Code.oper_of_word "ZZII"]; phases = []; tgates = []}

let source count : Qec_ast.qec_file =
  let width=Mul(Var "rounds",Lit 2) in
  let band : Qec_ast.band={lo=Lit 0;hi=width} in
  let parent : Qec_ast.lfactor={lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let extract : Qec_ast.extract_site={eblk={fam="LogicData";blk=Lit 0;log=Lit 0};
    eblocks=1;edst=band;eanc=Some band;eparents=Some[parent]; ephase = None; erange = None} in
  {params=["rounds"];witness=["rounds",count];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[Qec_ast.FFam(code.name,Lit 2,"LogicData")];prog_q=Some(Lit 2);
   prog_c=Some(Lit 0);prog_anc=Some width;
   ftotals={t_bits=width;t_anc=width;t_qubits=Lit 2};
   body=Qec_ast.seq_all [Qec_ast.Stmt(Qec_ast.Extract(Var "rounds",Some extract));
     Qec_ast.Stmt(Qec_ast.Decode(Var "rounds",Some(Qec_ast.CSyn,band)))]}

let machine bandwidth = Printf.sprintf
  ("machine { qubits: 9 total, factories: 0 total, max_parallel_gates: 1 total, " ^^
   "decoders: 1 total, classical_data_bandwidth: %d bits/us, " ^^
   "qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n") bandwidth

let specs bandwidth =
  let cap=2*bandwidth/2 in
  let profile name = Printf.sprintf
    ("spec %s:\n  resource { qubits: 5 total, runtime: 7700 ns, gates: 1 total, " ^^
     "factories: 0 total, decoders: 0 total, classical_data_bandwidth: 1 bits/us, " ^^
     "qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us }\n") name in
  profile "surfaceRound" ^ profile "surfaceRoundLogicalAncilla" ^ Printf.sprintf
    ("spec program:\n  resource { qubits_min: 8 total, qubits: 9 total, " ^^
     "runtime_min: rounds * 4000 ns, runtime: rounds * 15400 + " ^^
     "(1 - (1 - rounds)) * ((rounds * 2000 + %d) / %d + 4000 + ((rounds - 1) / %d) * 2000) ns }\n")
    (bandwidth-1) bandwidth cap

let rec calls = function
  | Call(name,_,_) -> [name]
  | Seq(a,b) -> calls a @ calls b
  | ForRange(_,_,_,_,body) | Guard(_,body) -> calls body
  | _ -> []

let () =
  List.iter (fun bandwidth ->
    List.iter (fun count ->
      let input=source count in
      let fields=Machine_decl.required_of_text(machine bandwidth) in
      let contracts=System_contracts.of_text(specs bandwidth) in
      let output=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields ~contracts code input in
      assert(calls output.body=["surfaceRound";"surfaceRound"]);
      assert((count_file output).idles=0 && nodes output.body<25);
      if count>0 && count<100 then begin
        assert((Ssa_check.check_bits output ["rounds",count]).b_ok);
        assert((Ssa_check.check_ancillas output ["rounds",count]).a_ok)
      end;
      if Array.length Sys.argv=2 && count<100 then begin
        let base=Filename.concat Sys.argv.(1)(Printf.sprintf "b%d_r%d" bandwidth count) in
        List.iter (fun (suffix,text) -> Artifact_io.write_file (base^suffix) text)
          [".qec",Qec_print.render input;".machine",machine bandwidth;
           ".sysspec",specs bandwidth;".sysprog",render output]
      end) [0;1;3;5;1000000000]) [2;64];
  (* Compiler-owned records move, but source-owned extraction records already
     carry R1's relocation. These call identities distinguish those obligations. *)
  let call=Call("rv_maintenance_ancilla",[Lit 3;Lit 7;Lit 11],Lit 0) in
  let shifted=shift_seam_at (fun n -> if n="rv_maintenance_ancilla" then Some 2 else None)
    (Lit 13) (shift_pa (Lit 17) call) |> erase_maintenance_calls in
  assert(match shifted with Call("surfaceRoundLogicalAncilla",args,_) ->
    List.map fold args=[Lit 20;Lit 24;Lit 24] | _ -> false);
  List.iter (fun name ->
    let input=source 1 in
    let gadget : Qec_ast.gadget={grequires=[]; gmagic_in = [];gname=name;gformals=[];gbody=Qec_ast.Skip;
      gtotals={t_qubits=Lit 0;t_bits=Lit 0;t_anc=Lit 0}} in
    let fields=Machine_decl.required_of_text(machine 64) in
    match Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields code
        {input with gadgets=[gadget]} with
    | exception Rules2.Refuse2 _ -> ()
    | _ -> failwith "source gadget captured compiler maintenance identity")
    ["rv_maintenance_data";"rv_maintenance_ancilla"];
  print_endline "shared maintenance: two fixed machines, 10 widths through 10^9 rounds, exact local frames and two retained extraction calls passed"
