open Formalrv_compile
open Gexpr
open Sys_ast

let totals d = {t_data=Lit d;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0}
let sites a b = [site_at RData (Lit a);site_at RData (Lit b)]
let helper = {gname="internalRoute";gformals=["a";"b"];gspan=Lit 1000;
  gtotals=totals 2;gbody=Op(mk Route
    ~sites:[site_at RData (Var "a");site_at RData (Var "b")])}
let gadget_spec = "spec internalRoute:\n  resource { qubits: 2 total, runtime: 1000 ns, " ^
  "gates: 0 total, factories: 0 total, decoders: 0 total, " ^
  "classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 2 qubits/us, " ^
  "ancilla_bandwidth: 0 qubits/us }"
let machine routing = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 4 total, factories: 0 total, max_parallel_gates: 2 total, " ^^
   "decoders: 1 total, classical_data_bandwidth: 8 bits/us, " ^^
   "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: 2 qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }") routing)
let input routing lower upper =
  let fields=machine routing in
  fields,{mhdr=["# schedule d=1 react=2000 factories=0";
    "# holds gate1q=100 gate2q=200 measure=300 transit=1000 request_ancilla=1000 " ^
    "request_magic=5000 decode_syndrome=2000 pauli_frame_update=50"];
    mblock=Rules2.machine_block fields;
    sblock=[Printf.sprintf
      "spec program:\n  resource { qubits_min: 4 total, qubits: 4 total, runtime_min: %d*n ns, runtime: %d*n ns }"
      lower upper;gadget_spec];params=["n"];witness=["n",3];gadgets=[helper];
    ftotals=totals 4;body=ForRange("i",Lit 0,Var "n",Lit 2200,seq_all [
      Call("internalRoute",[Lit 2;Lit 3],Lit 0);
      Op(mk Route ~at:(Lit 1000) ~sites:(sites 0 1));
      Op(mk (Gate2q "CNOT") ~at:(Lit 2000) ~sites:(sites 0 1))])}
let optimize fields f = Resource_schedule.optimize
  ~hold:(Rules2.hold_of (Rules2.machine_of_kvs fields)) ~mkvs:fields ~factory:None f
let retained output = List.exists (String.starts_with
  ~prefix:"# resource scheduler: retained input schedule") output.mhdr
let () =
  List.iter (fun (name,routing,lower,upper) ->
    let fields,f=input routing lower upper in
    let out=optimize fields f in
    assert(not(retained out));
    (match out.body with
     | ForRange("i",Lit 0,Var "n",Lit period,body) ->
        assert(period=upper);
        assert(List.length (Resource_schedule.sequence_leaves body)=3)
     | _ -> failwith "symbolic trip count or compact loop was lost");
    assert(out.sblock=f.sblock && out.params=f.params && out.gadgets=f.gadgets);
    List.iter (fun count ->
      let result=optimize fields {f with witness=["n",count]} in
      assert(result.body=out.body && result.sblock=out.sblock)) [0;1;1000000000];
    if Array.length Sys.argv=2 then begin
      let oc=open_out_bin (Filename.concat Sys.argv.(1) (name ^ ".sysprog")) in
      output_string oc (Sys_ast.render out); close_out oc
    end) ["fast",4,1000,1200;"slow",2,2000,2000];
  let fields,f=input 4 1000 1200 in
  let replace body={f with body=ForRange("i",Lit 0,Var "n",Lit 2200,body)} in
  let cases=[
    replace (Op(mk (Gate1q "H") ~sites:[site_at RData (Var "i")]));
    replace (Op(mk (Measure BZ) ~sites:[site_at RData (Lit 0)]
      ~writes:[{rreg=CRec;rbase=Lit 0;rlen=Lit 1}]));
    replace (seq_all [Op(mk (RequestAncilla(Lit 1)) ~sites:[site_at RAnc (Lit 0)]);
      Op(mk (ReleaseAncilla(Lit 1)) ~at:(Lit 1000) ~sites:[site_at RAnc (Lit 0)])]);
    replace (Op(mk (Gate2q "CNOT") ~sites:(sites 0 1)));
    snd(input 4 1000 1100)] in
  List.iter (fun source -> let out=optimize fields source in
    assert(retained out && out.body=source.body)) cases;
  Printf.printf "compact routing: two machine-dependent symbolic schedules, billion-trip witnesses, five refusal controls passed\n"
