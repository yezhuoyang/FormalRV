open Formalrv_compile
open Gexpr
open Sys_ast

(* These cases exercise the real scheduler and renderer. The VM and Lean consume
   the emitted files independently; the times below are hand-authored expectations. *)
let totals d = {t_data=Lit d;t_anc=Lit 0;t_c=Lit 0;t_syn=Lit 0}
let site q = site_at RData (Lit q)
let route qs t = Op (mk Route ~at:(Lit t) ~sites:(List.map site qs))
let gate a b t = Op (mk (Gate2q "CNOT") ~at:(Lit t) ~sites:[site a;site b])
let pulse = {gname="pulse";gformals=["q"];gspan=Lit 1000;gtotals=totals 1;
  gbody=seq_all (List.map (fun t -> Op (mk (Gate1q "H") ~at:(Lit t)
    ~sites:[site_at RData (Var "q")])) [0;900])}
let internal_route = {gname="internalRoute";gformals=["a";"b"];gspan=Lit 1000;
  gtotals=totals 2;gbody=Op (mk Route
    ~sites:[site_at RData (Var "a");site_at RData (Var "b")])}
let profile g gates routing = Printf.sprintf
  ("spec %s:\n  resource { qubits: %d total, runtime: 1000 ns, " ^^
   "gates: %d total, factories: 0 total, decoders: 0 total, " ^^
   "classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: %d qubits/us, " ^^
   "ancilla_bandwidth: 0 qubits/us }")
  g.gname (Resource_schedule.value [] g.gtotals.t_data) gates routing
let profiles = [profile pulse 1 0;profile internal_route 0 2]
let machine routing = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 4 total, factories: 0 total, max_parallel_gates: 2 total, " ^^
   "decoders: 1 total, classical_data_bandwidth: 8 bits/us, " ^^
   "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: 2 qubits/us, " ^^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }") routing)
let make routing data lower upper body =
  let fields=machine routing in
  fields,{mhdr=["# schedule d=1 react=2000 factories=0";
    "# holds gate1q=100 gate2q=200 measure=300 transit=1000 request_ancilla=1000 " ^
    "request_magic=5000 decode_syndrome=2000 pauli_frame_update=50"];
    mblock=Rules2.machine_block fields;
    sblock=(Printf.sprintf
      "spec program:\n  resource { qubits: %d total, qubits_min: %d total, runtime: %d ns, runtime_min: %d ns }"
      data data upper lower)::profiles;
    params=[];witness=[];gadgets=[pulse;internal_route];body=seq_all body;ftotals=totals data}
let nodes fields f =
  let timing=Rules2.machine_of_kvs fields in
  Resource_schedule.collect ~profiles:(Resource_schedule.read_profiles f)
    (Rules2.hold_of timing) None f.gadgets [] [] 0 f.body
let call name args t = Call(name,List.map (fun n -> Lit n) args,Lit t)
let cases = [
  "disjoint",4,3,1000,1200,
    [call "pulse" [2] 0;route [0;1] 1000;gate 0 1 2000];
  "shared",4,2,1000,2200,
    [call "pulse" [0] 0;route [0;1] 1000;gate 0 1 2000];
  "routing_parallel",4,4,1000,1200,
    [call "internalRoute" [2;3] 0;route [0;1] 1000;gate 0 1 2000];
  "routing_capacity",2,4,2000,2000,
    [call "internalRoute" [2;3] 0;route [0;1] 1000;gate 0 1 2000];
  "fresh_after_call",4,4,1000,2200,
    [call "internalRoute" [0;3] 0;route [0;1] 1000;gate 0 1 2000];
  "whole_bundle",5,4,1000,2200,
    [route [0;1;2] 0;gate 1 2 1000;call "internalRoute" [0;3] 1200];
  "caller_bundle_survives",4,3,1000,1200,
    [route [0;1] 0;call "pulse" [2] 1000;gate 0 1 2000]]
let () =
  List.iter (fun (name,routing,data,lower,upper,body) ->
    let fields,input=make routing data lower upper body in
    let output=Resource_schedule.optimize
      ~hold:(Rules2.hold_of (Rules2.machine_of_kvs fields)) ~mkvs:fields ~factory:None input in
    if not (List.exists (String.starts_with ~prefix:"# resource scheduler: 3") output.mhdr)
    then failwith (name ^ ": scheduler retained input");
    let before=nodes fields input and after=nodes fields output in
    let finish=List.fold_left (fun t (n : Resource_schedule.node) ->
      max t (Resource_schedule.time n.body + n.duration)) 0 after in
    if finish <> upper then failwith (Printf.sprintf "%s: expected %d, got %d" name upper finish);
    let payload (n : Resource_schedule.node) = Resource_schedule.at 0 n.body in
    assert(List.sort compare (List.map payload before)=List.sort compare (List.map payload after));
    let streams=Resource_schedule.unique
      (List.concat_map (fun (n : Resource_schedule.node) -> n.streams) before) in
    List.iter (fun key ->
      let stream ns=List.filter (fun (n : Resource_schedule.node) -> List.mem key n.streams) ns
        |> List.map payload in
      assert(stream before=stream after)) streams;
    if Array.length Sys.argv=2 then begin
      let oc=open_out_bin (Filename.concat Sys.argv.(1) (name ^ ".sysprog")) in
      output_string oc (Sys_ast.render output); close_out oc
    end) cases;
  List.iter (fun body ->
    let fields,f=make 4 4 1000 5000 body in
    let ns=nodes fields f in
    List.iter (fun mode ->
      match Resource_schedule.search [|2;0;1;8;4;2;4|] 4 ns mode with
      | _ -> failwith "accepted an unexported or invalidated route capability"
      | exception Resource_schedule.Unsupported
          "two-qubit gate needs a caller-owned route across opaque boundaries" -> ()) [0;1;2])
    [[call "internalRoute" [0;1] 0;gate 0 1 1000];
     [route [0;1] 0;call "pulse" [0] 1000;gate 0 1 2000];
     [route [0;1;2] 0;call "internalRoute" [0;3] 1000;gate 1 2 2000]];
  Printf.printf "opaque routing: seven schedules and three boundary refusals checked\n"
