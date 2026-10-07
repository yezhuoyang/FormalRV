open Formalrv_compile
open Gexpr
open Sys_ast

let check label condition =
  if not condition then failwith ("shared preparation: " ^ label)

let source code : Qec_ast.qec_file =
  let open Qec_ast in
  let block = {lo=Lit 0; hi=Lit 1} in
  {params=[]; witness=[]; codes=[code]; fsurgery = []; merged_decls=[]; gadgets=[];
   prog_formals=[FFam(code.Code.name,Lit 0,"LogicData");
     FFam(code.Code.name,Lit 1,"LogicalAncilla")];
   prog_q=Some(Lit 0); prog_c=Some(Lit 0); prog_anc=Some(Lit code.Code.n);
   ftotals={t_bits=Lit 0; t_anc=Lit code.Code.n; t_qubits=Lit 0};
   body=seq_all [Stmt(Alloc(ALogical,block)); Stmt(PrepState(PSYPlus,PFresh block))]}

let machine routing bandwidth decode = Printf.sprintf
  ("machine { qubits: 32 total, factories: 0 total, max_parallel_gates: 2 total, " ^^
   "decoders: 1 total, classical_data_bandwidth: 8 bits/us, " ^^
   "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: %d qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: %d ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n")
  routing bandwidth decode

let specs code routing bandwidth =
  let profile name = Printf.sprintf
    ("spec %s:\n  resource { qubits: 17 total, runtime: 100000 ns, gates: 2 total, " ^^
     "factories: 0 total, decoders: 0 total, classical_data_bandwidth: 8 bits/us, " ^^
     "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: %d qubits/us }\n")
    name routing bandwidth in
  (* At bandwidth 5 each weight-2/4 check uses one corridor including its
     syndrome ancilla. At bandwidth 2 each controlled gate uses a two-site
     corridor. Encoder CNOTs always route exactly two sites. *)
  let check_routes=List.fold_left (fun total row ->
    let weight=List.length row.Code.sites in
    total + if routing=2 then 2*weight else weight+1) 0 code.Code.stabs in
  (* The encoder is the compiler's choice: the source says only `prepare |Y+>`.
     Every block qubit lies in a stabilizer of weight >= 2, so any encoder
     applies a two-qubit gate to each of the n qubits, and every two-qubit gate
     is routed: at least n routed sites, whatever the circuit. (R2's encoder
     routes 2 sites per CNOT; the staged compiler routes fan-out corridors.) *)
  let encoder_routes=code.Code.n in
  check "every block qubit lies in a stabilizer of weight >= 2"
    (List.for_all (fun q -> List.exists (fun row ->
       List.length row.Code.sites >= 2 && List.mem q (Code.support row)) code.Code.stabs)
     (List.init code.Code.n Fun.id));
  let routing_floor=(Code.rounds code*check_routes+encoder_routes)*1000/routing in
  profile "surfaceRound" ^ profile "surfaceRoundLogicalAncilla" ^ Printf.sprintf
    "spec program:\n  resource { qubits_min: %d total, qubits: 32 total, runtime_min: %d ns, runtime: 1000000 ns }\n"
    code.n routing_floor

let rec calls = function
  | Call(name,_,_) -> [name]
  | Seq(a,b) -> calls a @ calls b
  | ForRange(_,_,_,_,body) | Guard(_,body) -> calls body
  | _ -> []

let () =
  List.iter (fun code ->
    let input = source code in
    check "preparation needs extraction without an explicit extract"
      (not (Rules2.file_has_extract input) && Rules2.file_needs_extraction input);
    let empty = {input with Qec_ast.body=Qec_ast.Skip} in
    check "no unused extraction for an empty program" (not (Rules2.file_needs_extraction empty));
    let gadget : Qec_ast.gadget = {grequires=[]; gmagic_in = [];gname="prepareY";gformals=[];
      gtotals=input.ftotals;gbody=input.body} in
    check "preparation inside a source gadget is detected"
      (Rules2.file_needs_extraction {empty with gadgets=[gadget]});
    List.iter (fun (name,routing,bandwidth,decode) ->
      let fields=Machine_decl.required_of_text (machine routing bandwidth decode) in
      let contracts=System_contracts.of_text (specs code routing bandwidth) in
      let output=Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
        ~contracts code input in
      if Array.length Sys.argv=2 then begin
        let base=Filename.concat Sys.argv.(1) (code.Code.name ^ "_" ^ name) in
        List.iter (fun (suffix,text) -> Artifact_io.write_file (base ^ suffix) text)
          [".qec",Qec_print.render input;".machine",machine routing bandwidth decode;
           ".sysspec",specs code routing bandwidth;".sysprog",render output]
      end;
      let called = calls output.body in
      check ("retained extraction call sites: " ^ String.concat "," called)
        (called<>[] && List.length called<=2 &&
          List.for_all ((=) "surfaceRoundLogicalAncilla") called);
      check "shared helper emitted once per register"
        (List.map (fun g -> g.gname) output.gadgets =
          ["surfaceRound";"surfaceRoundLogicalAncilla"]);
      check "compact caller" (nodes output.body < 100);
      check "SSA records" (Ssa_check.check_bits output []).b_ok;
      check "SSA ancillas" (Ssa_check.check_ancillas output []).a_ok;
      ()) ["baseline",5,2,2000;"slow_prepare",5,1,2000;
        "slow_route",2,2,2000;"slow_decode",5,2,5000])
    [Code.steane;Code.rotated_surface 3];
  print_endline "shared preparation: 2 codes, 4 machines, compact extraction calls and SSA checks passed"
