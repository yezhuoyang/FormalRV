open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("loop frames: " ^ label)
let code = Code.rotated_surface 1
let fields reset gate bandwidth = Machine_decl.required_of_text (Printf.sprintf
  "machine { qubits: 3 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 2 total, classical_data_bandwidth: 5 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: %d qubits/us, gate1q_ns: %d ns, gate2q_ns: 310 ns, measure_ns: 810 ns, reset_ns: %d ns, route_latency_ns: 1200 ns, decoder_latency_ns: 2300 ns, magic_state_latency_ns: 8700 ns, pauli_frame_update_ns: 410 ns }"
  bandwidth gate reset)

let source () =
  let width = Add (Var "i", Lit 1) in
  let band : Qec_ast.band = {lo=Lit 0; hi=width} in
  { Qec_ast.params=["n"]; witness=["n",3]; codes=[code]; fsurgery = []; merged_decls=[];
    gadgets=[]; prog_formals=[FFam(code.name,Lit 0,"LogicData")];
    prog_q=Some(Lit 0); prog_c=Some(Lit 0); prog_anc=Some(Mul(Var "n",Var "n"));
    body=ForRange("i",Lit 0,Var "n",
      Seq(Stmt(Alloc(APhys,band)),Stmt(PrepPlus band)));
    ftotals={t_bits=Lit 0;t_anc=Mul(Var "n",Var "n");t_qubits=Lit 0} }

let () =
  List.iter (fun (name,reset,gate,bandwidth) ->
    let fields=fields reset gate bandwidth in
    let machine=Rules2.machine_of_kvs fields in
    let input=source () in
    let contracts=System_contracts.of_text (Printf.sprintf
      "spec program:\n  resource { qubits: 3 total, runtime: %d ns }\n"
      (3*(reset+3*gate))) in
    let output=Rules2.compile ~m:machine ~mkvs:fields ~contracts code input in
    let cap=Result.get_ok(Ancilla_prepare.capacity ~qubits_per_us:bandwidth ~latency_ns:reset) in
    Sys_scope.validate output;
    for n=0 to 8 do
      let nodes=Resource_schedule.collect (Rules2.hold_of machine) None [] [] ["n",n] 0 output.body in
      let ops=List.filter_map (fun (node:Resource_schedule.node) -> match node.body with
        | Op op -> Some op | _ -> None) nodes in
      let allocations=List.filter (fun op -> match op.kind with RequestAncilla _ -> true | _ -> false) ops in
      let releases=List.filter (fun op -> match op.kind with ReleaseAncilla _ -> true | _ -> false) ops in
      let gates=List.filter (fun op -> match op.kind with Gate1q _ -> true | _ -> false) ops in
      let batches width=Decode_batch.count width cap in
      let period=batches n*reset+n*gate in
      check "all preparation batches and one retirement per changing iteration"
        (List.length allocations=List.fold_left (+) 0 (List.init n (fun i -> batches(i+1)))
         && List.length releases=n);
      check "triangular work, not rectangular execution" (List.length gates=n*(n+1)/2);
      let expected=List.concat(List.init n (fun i -> List.init (batches(i+1)) (fun j -> i,j))) in
      List.iter2 (fun (i,j) op ->
        check "caller-independent bounded pitch" (Resource_schedule.keys [] 1 op.sites=
          List.init (min cap (i+1-j*cap)) (fun k -> "ancilla:"^string_of_int(i*n+j*cap+k)));
        check "bounded period" (Resource_schedule.value [] op.at=i*period+j*reset)) expected allocations;
      List.iteri (fun i op ->
        check "release original physical identities" (Resource_schedule.keys [] 1 op.sites=
          List.init (i+1) (fun j -> "ancilla:"^string_of_int(i*n+j)));
        check "release after final local H" (Resource_schedule.value [] op.at=
          i*period+batches(i+1)*reset+(i+1)*gate)) releases
    done;
    if Array.length Sys.argv=2 then begin
      let stem=Filename.concat Sys.argv.(1) name in
      Artifact_io.write_file (stem^".qec") (Qec_print.render input);
      Artifact_io.write_file (stem^".sysprog") (Sys_ast.render output)
    end) ["slow",1700,130,2;"fast",900,70,4];
  print_endline "loop frames: 18 changing-width instances, exact gates, pitches and retirement passed"
