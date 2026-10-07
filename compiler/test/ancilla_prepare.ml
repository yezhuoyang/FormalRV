open Formalrv_compile
open Gexpr
open Sys_ast

let check label yes = if not yes then failwith ("ancilla batching: " ^ label)
let machine bandwidth reset qubits = Machine_decl.required_of_text (Printf.sprintf
  "machine { qubits: %d total, factories: 28 total, max_parallel_gates: 96 total, decoders: 12 total, classical_data_bandwidth: 192 bits/us, qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: %d qubits/us, gate1q_ns: 40 ns, gate2q_ns: 80 ns, measure_ns: 700 ns, reset_ns: %d ns, route_latency_ns: 1500 ns, decoder_latency_ns: 12000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 40 ns }"
  qubits bandwidth reset)
let source code count logical use : Qec_ast.qec_file =
  let open Qec_ast in
  let b:Qec_ast.band={lo=Lit 0;hi=count} in
  let width=if logical then fold(Mul(count,Lit code.Code.n)) else count in
  {params=["n"];witness=["n",17];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
   prog_formals=[FFam(code.name,Lit 0,"LogicData");FFam(code.name,count,"LogicalAncilla")];
   prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some width;
   body=Qec_ast.seq_all ([Stmt(Alloc((if logical then ALogical else APhys),b))] @
     if use then [Stmt(PrepPlus b)] else []);
   ftotals={t_qubits=Lit 0;t_bits=Lit 0;t_anc=width}}
let ops machine output n =
  Resource_schedule.collect (Rules2.hold_of machine) None [] [] ["n",n] 0 output.body
  |> List.filter_map (fun (node:Resource_schedule.node) ->
      match node.body with Op op -> Some op | _ -> None)
let keyset op = Resource_schedule.keys [] 1 op.sites

let () =
  let code=Code.rotated_surface 1 in
  let input=source code (Var "n") false true in
  List.iter (fun bandwidth ->
    let mkvs=machine bandwidth 400 1000 in
    let m=Rules2.machine_of_kvs mkvs in
    let limit=Result.get_ok(Ancilla_prepare.capacity ~qubits_per_us:bandwidth ~latency_ns:400) in
    let output=Rules2.compile ~m ~mkvs code input in
    for n=0 to 65 do
      let actual=ops m output n in
      let requests=List.filter (fun o -> match o.kind with RequestAncilla _ -> true | _ -> false) actual in
      let releases=List.filter (fun o -> match o.kind with ReleaseAncilla _ -> true | _ -> false) actual in
      let gates=List.filter (fun o -> match o.kind with Gate1q _ -> true | _ -> false) actual in
      check "batch count" (List.length requests=Decode_batch.count n limit);
      check "all exact identities once" (List.concat_map keyset requests=
        List.init n (fun i -> "ancilla:" ^ string_of_int i));
      check "no premature chunk release" (List.length releases=(if n=0 then 0 else 1));
      List.iter (fun o -> check "whole frame returned" (List.length(keyset o)=n);
        check "release after preparation and final use"
          (Resource_schedule.value [] o.at=Decode_batch.count n limit*400+n*40)) releases;
      List.iteri (fun i o -> check "fixed latency, capacity and consecutive batches"
        (List.length(keyset o)<=limit && Resource_schedule.value [] o.at=i*400)) requests;
      List.iter (fun o -> check "no gate before full readiness"
        (Resource_schedule.value [] o.at>=Decode_batch.count n limit*400)) gates
    done;
    if Array.length Sys.argv=2 then begin
      let contracts=System_contracts.of_text (Printf.sprintf
        "spec program:\n  resource { qubits_min: n total, qubits: n total, runtime_min: (1000*n)/%d ns, runtime: ((n+%d)/%d)*400+n*40 ns }"
        bandwidth (limit-1) limit) in
      let output=Rules2.compile ~m ~mkvs ~contracts code input in
      let base=Filename.concat Sys.argv.(1) ("bandwidth" ^ string_of_int bandwidth) in
      Artifact_io.write_file (base ^ ".qec") (Qec_print.render input);
      Artifact_io.write_file (base ^ ".machine") (String.concat "\n" (Rules2.machine_block mkvs) ^ "\n");
      Artifact_io.write_file (base ^ ".sysspec") (String.concat "\n" contracts ^ "\n");
      Artifact_io.write_file (base ^ ".sysprog") (Sys_ast.render output)
    end) [5;20;40];
  let prepare=Ancilla_prepare.make ~count:(Var "n") ~base:(Lit 4) ~at:(Lit 3)
    ~limit:8 ~latency_ns:400 ~binder:"batch" in
  check "recognized across nested relocations" (Option.is_some(Ancilla_prepare.allocation
    (shift_pa (Var "outer") (shift_pa (Lit 12) prepare))));
  (match prepare with
   | ForRange(v,l,h,p,Op op) ->
       List.iter (fun bad -> check "mutated allocation is not grouped"
         (Ancilla_prepare.allocation(ForRange(v,l,h,p,Op bad))=None))
         [{op with sites=[]};{op with work=op.sites};{op with kind=RequestAncilla(Lit 8)}]
   | _ -> assert false);
  List.iter (fun b -> check "impossible bandwidth refused"
    (Result.is_error(Ancilla_prepare.capacity ~qubits_per_us:b ~latency_ns:400))) [0;1;2];
  check "overflow refused" (Result.is_error(Ancilla_prepare.capacity
    ~qubits_per_us:max_int ~latency_ns:400));
  let large=Ancilla_prepare.make ~count:(Lit 1000000000) ~base:(Lit 0) ~at:(Lit 0)
    ~limit:8 ~latency_ns:400 ~binder:"batch" in
  check "billion-qubit input remains one loop" (Option.is_some(Ancilla_prepare.allocation large));
  if Array.length Sys.argv=2 then begin
    let code=Code.rotated_surface 27 in
    let input=source code (Lit 1) true false in
    let mkvs=machine 20 400 20000000 in
    let m=Rules2.machine_of_kvs mkvs in
    let contracts=System_contracts.of_text
      "spec program:\n  resource { qubits_min: 729 total, qubits: 729 total, runtime_min: 36450 ns, runtime: 36800 ns }" in
    let output=Rules2.compile ~m ~mkvs ~contracts code input in
    let base=Filename.concat Sys.argv.(1) "ge2021_block" in
    Artifact_io.write_file (base ^ ".qec") (Qec_print.render input);
    Artifact_io.write_file (base ^ ".machine") (String.concat "\n" (Rules2.machine_block mkvs) ^ "\n");
    Artifact_io.write_file (base ^ ".sysspec") (String.concat "\n" contracts ^ "\n");
    Artifact_io.write_file (base ^ ".sysprog") (Sys_ast.render output)
  end;
  print_endline "Ancilla batching: 198 parameter/machine cases, full readiness/release, shifted regions, mutation and overflow controls passed"
