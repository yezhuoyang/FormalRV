open Formalrv_compile
open Gexpr

let source code rounds : Qec_ast.qec_file =
  let count = Lit (rounds * Code.check_count code) in
  let band : Qec_ast.band = {lo=Lit 0;hi=count} in
  let parent : Qec_ast.lfactor = {lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let site : Qec_ast.extract_site =
    {eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;edst=band;
     eanc=Some band;eparents=Some [parent]; ephase = None; erange = None} in
  {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[Qec_ast.FFam(code.Code.name,Lit 1,"LogicData")];
   prog_q=Some(Lit 1);prog_c=Some(Lit 0);prog_anc=Some count;
   ftotals={t_bits=count;t_anc=count;t_qubits=Lit 1};
   body=Qec_ast.seq_all [Qec_ast.Stmt(Qec_ast.Extract(Lit rounds,Some site));
     Qec_ast.Stmt(Qec_ast.Decode(Lit rounds,Some(Qec_ast.CSyn,band)))]}

let () =
  if Array.length Sys.argv < 3 then
    failwith "paper_extraction <machine> <output-directory> [--negative-z | --distance d --inputs-only]";
  let signed_z,distance,inputs_only = match Array.to_list Sys.argv |> List.filteri (fun i _ -> i>=3) with
    | [] -> false,3,false
    | ["--negative-z"] -> true,3,false
    | ["--distance";d;"--inputs-only"] -> false,int_of_string d,true
    | _ -> failwith "unsupported extraction fixture options" in
  if distance<3 || distance mod 2=0 then failwith "surface distance must be odd and at least three";
  let machine = Artifact_io.read_file Sys.argv.(1) in
  let fields = Machine_decl.required_of_text machine in
  let m = Rules2.machine_of_kvs fields in
  (* Rotated planar surface code: d^2-1 checks, half X, total check weight
     4*d*(d-1). This hand formula is independent of the emitted instructions. *)
  let checks=distance*distance-1 and peak=distance*distance+1 in
  let round = checks*m.reset_ns + (checks/2 + if signed_z then 2 else 0)*m.gate1q_ns +
    4*distance*(distance-1)*m.gate2q_ns + checks*m.route_latency_ns + checks*m.measure_ns in
  let bandwidth count duration =
    if duration <= 0 then failwith "paper extraction requires positive service duration";
    (1000*count + duration-1)/duration in
  let classical = bandwidth 1 m.measure_ns
  and routing = bandwidth 5 m.route_latency_ns
  and ancilla = bandwidth 1 m.reset_ns in
  let code = Code.of_name "surface" distance in
  let code = if not signed_z then code else
    {code with Code.name="SurfaceNegZ"; stabs=List.mapi (fun i row ->
      if i=4 then {row with Code.negative=true} else row) code.Code.stabs} in
  let local = String.concat "\n" (List.map (fun name -> Printf.sprintf
    ("spec %s:\n  resource { qubits: %d total, runtime: %d ns, gates: 1 total, " ^^
     "factories: 0 total, decoders: 0 total, classical_data_bandwidth: %d bits/us, " ^^
     "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: %d qubits/us }")
    name peak round classical routing ancilla)
    [Rules2.extraction_gadget_name;Rules2.lanc_extraction_gadget_name]) in
  List.iter (fun (name, rounds) ->
    let spec = local ^ Printf.sprintf
      "\nspec program:\n  resource { qubits_min: %d total, qubits: %d total, runtime_min: %d ns, runtime: %d ns }\n"
      code.Code.n peak (m.measure_ns + m.decoder_latency_ns)
      (rounds * round + m.decoder_latency_ns) in
    let input = source code rounds in
    let output = if inputs_only then None else Some (Rules2.compile ~m ~mkvs:fields
      ~contracts:(System_contracts.of_text spec) code input) in
    let base = Filename.concat Sys.argv.(2) name in
    Artifact_io.write_file (base ^ ".qec") (Qec_print.render input);
    Option.iter (fun output -> Artifact_io.write_file (base ^ ".sysprog")
      (Sys_ast.render output)) output;
    Artifact_io.write_file (base ^ ".machine") machine;
    Artifact_io.write_file (base ^ ".sysspec") spec;
    Printf.printf "%s: d=%d, %d rounds, hand bound %d ns, %d qubits%s\n" name distance rounds
      (rounds*round+m.decoder_latency_ns) peak
      (if inputs_only then " (inputs only; use qec_sys for compilation)" else "")) ["one",1;"two",2]
