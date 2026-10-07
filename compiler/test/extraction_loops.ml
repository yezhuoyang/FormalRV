open Formalrv_compile
open Gexpr

(* Nested, nonzero lower bounds; four single-round regions with distinct bands. *)
let source code : Qec_ast.qec_file =
  let index = Add (Mul (Sub (Var "i",Lit 2),Lit 2),Sub (Var "j",Lit 3)) in
  let lo = Mul (Lit (Code.check_count code),index) in
  let band : Qec_ast.band = {lo;hi=Add (lo,Lit (Code.check_count code))} in
  let parent : Qec_ast.lfactor = {lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let site : Qec_ast.extract_site =
    {eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;edst=band;
     eanc=Some band;eparents=Some [parent]; ephase = None; erange = None} in
  let pair = Qec_ast.seq_all [Qec_ast.Stmt(Qec_ast.Extract(Lit 1,Some site));
    Qec_ast.Stmt(Qec_ast.Decode(Lit 1,Some(Qec_ast.CSyn,band)))] in
  let count = Lit (4*Code.check_count code) in
  {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[Qec_ast.FFam(code.Code.name,Lit 1,"LogicData")];
   prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some count;
   ftotals={t_bits=count;t_anc=count;t_qubits=Lit 1};
   body=Qec_ast.ForRange("i",Lit 2,Lit 4,Qec_ast.ForRange("j",Lit 3,Lit 5,pair))}

let () =
  if Array.length Sys.argv <> 3 &&
      not (Array.length Sys.argv = 4 && Sys.argv.(3) = "--steane") then
    failwith "extraction_loops <machine> <output-base> [--steane]";
  let machine = Artifact_io.read_file Sys.argv.(1) in
  let fields = Machine_decl.required_of_text machine in
  let m = Rules2.machine_of_kvs fields in
  let steane = Array.length Sys.argv = 4 in
  let code = if steane then Code.steane else Code.five_qubit in
  (* Independent hand counts: six weight-four CSS checks (three X), or four non-CSS checks. *)
  let checks, gates1, gates2 = if steane then 6,3,24 else 4,4,16 in
  let peak = code.Code.n + 1 in
  let round = checks*m.reset_ns + gates1*m.gate1q_ns + gates2*m.gate2q_ns +
    checks*m.route_latency_ns + checks*m.measure_ns in
  let bandwidth count duration = (1000*count + duration-1)/duration in
  let local = String.concat "\n" (List.map (fun name -> Printf.sprintf
    ("spec %s:\n  resource { qubits: %d total, runtime: %d ns, gates: 1 total, " ^^
     "factories: 0 total, decoders: 0 total, classical_data_bandwidth: %d bits/us, " ^^
     "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: %d qubits/us }")
    name peak round (bandwidth 1 m.measure_ns) (bandwidth 5 m.route_latency_ns)
    (bandwidth 1 m.reset_ns))
    [Rules2.extraction_gadget_name;Rules2.lanc_extraction_gadget_name]) in
  let finish = 4*(round + m.decoder_latency_ns) in
  let spec = local ^ Printf.sprintf
    "\nspec program:\n  resource { qubits: %d total, runtime: %d ns }\n" peak finish in
  let input = source code in
  let output = Rules2.compile ~m ~mkvs:fields
    ~contracts:(System_contracts.of_text spec) code input in
  let base = Sys.argv.(2) in
  List.iter (fun (ext,text) -> Artifact_io.write_file (base ^ ext) text)
    [".qec",Qec_print.render input;".sysprog",Sys_ast.render output;
     ".machine",machine;".sysspec",spec];
  Printf.printf "four nested iterations: hand bound %d ns, %d qubits\n" finish peak
