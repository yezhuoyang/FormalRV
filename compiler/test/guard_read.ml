open Formalrv_compile
open Gexpr
open Sys_ast

let check label good = if not good then failwith ("guard read: " ^ label)
let fields = Machine_decl.required_of_text
  "machine { qubits: 2 total, factories: 1 total, max_parallel_gates: 1 total, decoders: 1 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 1 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 500 ns }"
let machine = Rules2.machine_of_kvs fields
let source = Qec_ast.Guard
  ([Qec_ast.SelBits (Qec_ast.CRec, {lo=Lit 0;hi=Lit 1}, 0)],
   Qec_ast.Stmt (Qec_ast.Decode (Lit 1,Some(Qec_ast.CRec,{lo=Lit 1;hi=Lit 2}))))
let lowered latency =
  let ctx=Rules2.ctx2_of ~m:{machine with pauli_frame_ns=Some latency}
    ~decoder_bandwidth:2 (Code.of_name "steane" 3) in
  ctx.t <- Lit 4000;
  let body=Rules2.lower ctx source in
  body,ctx.t

let rec select enabled = function
  | Guard (_,body) -> if enabled then select enabled body else Skip
  | Seq (a,b) -> seq_all [select enabled a;select enabled b]
  | node -> node

let () =
  List.iter (fun latency ->
    let body,finish=lowered latency in
    check "clock includes selector and conditional body" (finish=Lit (6000+latency));
    (match body with
     | Seq (Op control,Guard ([selector],Op decode)) ->
       check "unconditional classical read has exact selector and no quantum target"
         (control.kind=PauliFrameUpdate && control.sites=[] && control.work=[] &&
          control.writes=[] && control.reads=[selector] && control.at=Lit 4000);
       check "body starts after authored selector latency"
         (decode.at=Lit (4000+latency) && decode.kind=DecodeSyndrome(Lit 1));
       check "skipped branch still executes selector" (select false body=Op control)
     | _ -> failwith "guard read: missing explicit service before guard")) [100;500;1300;2500];
  let empty_ctx=Rules2.ctx2_of ~m:machine (Code.of_name "steane" 3) in
  (match Rules2.lower empty_ctx (Qec_ast.Guard
      ([Qec_ast.SelBits (Qec_ast.CRec,{lo=Lit 0;hi=Lit 0},0)],Qec_ast.Skip)) with
   | Seq(Op control,Guard([predicate],Skip)) ->
     check "empty parity stays false without inventing a transferred bit"
       (control.kind=PauliFrameUpdate && control.reads=[] && predicate.rlen=Lit 0)
   | _ -> failwith "guard read: empty parity was erased or charged a spurious bit");
  let empty_group = Qec_ast.SelBits (Qec_ast.CRec,{lo=Lit 0;hi=Lit 0},0) in
  let mixed_source = match source with
    | Qec_ast.Guard (selectors,body) -> Qec_ast.Guard (empty_group::selectors,body)
    | _ -> assert false in
  let mixed_ctx=Rules2.ctx2_of ~m:machine ~decoder_bandwidth:2
    (Code.of_name "steane" 3) in
  mixed_ctx.t <- Lit 4000;
  let mixed_guard=Rules2.lower mixed_ctx mixed_source in
  (match mixed_guard with
   | Seq(Op control,Guard(empty::rest,_)) ->
     check "mixed empty predicate keeps its group and transfers every nonempty group"
       (empty.rlen=Lit 0 && control.reads=rest && List.length rest=1)
   | _ -> failwith "guard read: mixed empty predicate changed shape");
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then begin
    let measure index start = Op(mk (Measure BZ) ~at:(Lit start)
      ~sites:[site_at RData (Lit index)]
      ~writes:[{rreg=CRec;rbase=Lit index;rlen=Lit 1}]) in
    let decode=Op(mk (DecodeSyndrome(Lit 1)) ~at:(Lit 2000)
      ~reads:[{rreg=CRec;rbase=Lit 0;rlen=Lit 1}]) in
    let guarded,_=lowered 500 in
    let output : sys_file = {
      mhdr=["# schedule d=3 react=2000 factories=1";
        "# holds gate1q=100 gate2q=200 measure=1000 transit=1000 request_ancilla=1000 request_magic=5000 decode_syndrome=2000 pauli_frame_update=500"];
      mblock=Rules2.machine_block fields;
      sblock=["spec program:\n  resource { qubits: 2 total, runtime: 6500 ns }"];
      params=[];witness=[];gadgets=[];
      body=seq_all [measure 0 0;measure 1 1000;decode;guarded];
      ftotals={t_data=Lit 2;t_anc=Lit 0;t_c=Lit 2;t_syn=Lit 0} } in
    let write path body =
      let channel=open_out_bin path in
      Fun.protect ~finally:(fun () -> close_out channel)
        (fun () -> output_string channel (Sys_ast.render {output with body})) in
    write Sys.argv.(2) output.body;
    let stem=Filename.remove_extension Sys.argv.(2) in
    write (stem^"_taken.sysprog") (select true output.body);
    write (stem^"_skipped.sysprog") (select false output.body);
    write (stem^"_empty_group.sysprog")
      (seq_all [measure 0 0;measure 1 1000;decode;mixed_guard]);
    let channel=open_out_bin (stem^"_empty_group_source.lean") in
    Fun.protect ~finally:(fun () -> close_out channel) (fun () ->
      output_string channel ("import FormalRV.QParamQEC.Syntax\n\n" ^
        "/-! Exact QEC guard passed to Rules2.lower by guard_read.ml.\n" ^
        "The exporter and source/output association remain a trusted boundary. -/\n\n" ^
        "namespace FormalRV.Examples.GuardedInstrument.GuardValidationInput\n\n" ^
        "def source : FormalRV.QParamQEC.Syntax.Prog :=\n  " ^
        Lean_export.render (Lean_export.target_prog mixed_source) ^
        "\n\nend FormalRV.Examples.GuardedInstrument.GuardValidationInput\n"))
  end;
  print_endline "guard read: exact selector, four authored latencies, and skipped-branch cost passed"
