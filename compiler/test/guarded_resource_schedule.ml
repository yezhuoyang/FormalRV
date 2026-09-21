open Formalrv_compile
open Gexpr
open Sys_ast

let band i = {rreg=CRec;rbase=Lit i;rlen=Lit 1}
let q i = site_at RData (Lit i)
let op ?(reads=[]) ?(writes=[]) kind at sites =
  Op(mk kind ~at:(Lit at) ~sites ~reads ~writes)
let selector i at = op ~reads:[band i] PauliFrameUpdate at []
let branch i start = [
  op ~writes:[band i] (Measure BZ) start [q i];
  op ~reads:[band i] (DecodeSyndrome(Lit 1)) (start+300) [];
  selector i (start+1000);
  Guard([band i],op (Gate1q "H") (start+1500) [q (i+2)])]
let machine gates decoders classical = Machine_decl.required_of_text (Printf.sprintf
  ("machine { qubits: 6 total, factories: 0 total, max_parallel_gates: %d total, " ^^
   "decoders: %d total, classical_data_bandwidth: %d bits/us, " ^^
   "qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 2 qubits/us, " ^^
   "gate1q_ns: 1000 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, " ^^
   "route_latency_ns: 1000 ns, decoder_latency_ns: 700 ns, " ^^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 500 ns }") gates decoders classical)
let input fields upper body = {
  mhdr=["# schedule d=1 react=700 factories=0";
    "# holds gate1q=1000 gate2q=200 measure=300 transit=1000 request_ancilla=1000 " ^
    "request_magic=5000 decode_syndrome=700 pauli_frame_update=500"];
  mblock=Rules2.machine_block fields;
  sblock=[Printf.sprintf "spec program:\n  resource { qubits_min: 4 total, qubits: 6 total, runtime_min: 700 ns, runtime: %d ns }" upper];
  params=[];witness=[];gadgets=[];
  ftotals={t_data=Lit 4;t_anc=Lit 2;t_c=Lit 2;t_syn=Lit 0};body}
let hold fields = Rules2.hold_of (Rules2.machine_of_kvs fields)
let optimize fields file = Resource_schedule.optimize ~hold:(hold fields) ~mkvs:fields
  ~factory:None file
let nodes fields file = Resource_schedule.collect (hold fields) None [] [] [] 0 file.body
let retained file = List.exists (String.starts_with
  ~prefix:"# resource scheduler: retained input schedule") file.mhdr
let write name output = if Array.length Sys.argv=2 then begin
  let channel=open_out_bin (Filename.concat Sys.argv.(1) (name ^ ".sysprog")) in
  output_string channel (Sys_ast.render output);close_out channel
end
let check name fields expected body =
  let source=input fields expected body in
  let output=optimize fields source in
  assert(not(retained output));
  let before=nodes fields source and after=nodes fields output in
  let payload (n : Resource_schedule.node) = Resource_schedule.at 0 n.body in
  assert(List.sort compare (List.map payload before)=List.sort compare (List.map payload after));
  let streams=Resource_schedule.unique (List.concat_map
    (fun (n : Resource_schedule.node) -> n.streams) before) in
  List.iter (fun key ->
    let stream nodes=List.filter (fun (n : Resource_schedule.node) -> List.mem key n.streams) nodes
      |> List.map payload in
    assert(stream before=stream after)) streams;
  let finish=List.fold_left (fun t (n : Resource_schedule.node) ->
    max t (Resource_schedule.time n.body+n.duration)) 0 after in
  if finish<>expected then failwith(Printf.sprintf "%s: expected %d, observed %d" name expected finish);
  write name output;
  Printf.printf "%s: %d ns; guarded payloads, selector groups and stream orders preserved\n" name finish;
  output

(* Exercise the calendar independently of physical operation construction. Every
   service axis must detect future conflicts, and capacity two must admit overlap. *)
let check_phase_calendars () =
  for axis=0 to 5 do
    let demand=Array.make 6 0 in demand.(axis)<-1;
    let make i duration windows =
      let original=Resource_schedule.primitive (fun _ -> duration) None
        (mk (Gate1q "H") ~sites:[q i]) in
      {original with demand;windows} in
    let first=make 0 1500 (Some[500,1500,demand]) in
    let second=make 1 1500 (Some[500,1500,demand]) in
    let supply=Array.make 7 2 in supply.(axis)<-1;
    let finish,_,body=Resource_schedule.search supply 2 [first;second] 1 in
    assert(finish=2500);
    let starts=List.map Resource_schedule.time (Resource_schedule.sequence_leaves body) in
    assert(starts=[0;1000]);
    (* An independent integer-time overlap oracle, with half-open endpoints. *)
    for t=0 to finish do
      let occupied=List.fold_left (fun used start ->
        used + if start+500 <= t && t < start+1500 then 1 else 0) 0 starts in
      assert(occupied<=1)
    done;
    supply.(axis)<-2;
    let finish,_,_=Resource_schedule.search supply 2 [first;second] 1 in
    assert(finish=1500);
    supply.(axis)<-1;
    let future=make 0 2000 (Some[1000,2000,demand]) in
    let uniform=make 1 1500 None in
    let finish,_,body=Resource_schedule.search supply 2 [future;uniform] 1 in
    assert(finish=3500);
    assert(List.map Resource_schedule.time (Resource_schedule.sequence_leaves body)=[0;2000]);
    let early=make 0 1000 None and later=make 1 2000 (Some[1000,2000,demand]) in
    let finish,_,body=Resource_schedule.search supply 2 [early;later] 1 in
    assert(finish=2000);
    assert(List.map Resource_schedule.time (Resource_schedule.sequence_leaves body)=[0;0])
  done;
  print_endline "phase calendars: all six axes, future conflicts, endpoint alignment and capacity controls"

let () =
  check_phase_calendars();
  let body=seq_all(branch 0 0 @ branch 1 2500) in
  List.iter (fun (name,gates,decoders,classical,expected) ->
    ignore(check name (machine gates decoders classical) expected body))
    ["fast",2,2,8,2500;"gates_one",1,2,8,3500;
     "decoder_one",2,1,8,3200;"classical_four",2,2,4,2800];
  let fields=machine 2 2 8 in
  let refused body = let source=input fields 100000 body in
    let output=optimize fields source in assert(retained output && source.body=output.body) in
  refused(Guard([band 0],op (Gate1q "H") 1500 [q 2]));
  refused(seq_all [selector 0 1000;Guard([band 0;band 0],op (Gate1q "H") 1500 [q 2])]);
  refused(seq_all [selector 0 1000;Guard([band 0],op (Gate1q "H") 1499 [q 2])]);
  let anc = [site_at RAnc (Lit 0)] in
  refused(seq_all [selector 0 1000;
    Guard([band 0],op (RequestAncilla(Lit 1)) 1500 anc)]);
  refused(seq_all [selector 0 1000;
    Guard([band 0],op (ReleaseAncilla(Lit 1)) 1500 anc)]);
  let duplicate=seq_all [selector 0 1000;selector 0 1000;
    Guard([band 0;band 0],op (Gate1q "H") 1500 [q 2])] in
  let found=nodes fields (input fields 100000 duplicate) in
  assert(List.length found=1 && (List.hd found).demand.(3)=4);
  let closed=seq_all (List.filteri (fun i _ -> i<2) (branch 0 0) @ [selector 0 1000;
    Guard([band 0],seq_all [op (RequestAncilla(Lit 1)) 1500 anc;
      op (Gate1q "H") 2500 anc;op (ReleaseAncilla(Lit 1)) 3500 anc])]) in
  ignore(check "closed_private" fields 3500 closed);
  let nested=seq_all [op ~writes:[band 0] (Measure BZ) 0 [q 0];
    op ~writes:[band 1] (Measure BZ) 300 [q 1];
    op ~reads:[band 0;band 1] (DecodeSyndrome(Lit 1)) 600 [];
    selector 0 1300;Guard([band 0],seq_all [selector 1 1800;
      Guard([band 1],op (Gate1q "H") 2300 [q 2])])] in
  ignore(check "nested" fields 3000 nested);
  let helper={gname="optional";gformals=["q";"base"];gspan=Lit 1500;
    gtotals={t_data=Lit 4;t_anc=Lit 0;t_c=Lit 2;t_syn=Lit 0};
    gbody=seq_all [Op(mk PauliFrameUpdate ~reads:[{(band 0) with rbase=Var "base"}]);
      Guard([{(band 0) with rbase=Var "base"}],
        Op(mk (Gate1q "H") ~at:(Lit 500) ~sites:[site_at RData (Var "q")]))]} in
  let body=seq_all (List.filteri (fun i _ -> i<2) (branch 0 0) @
    List.filteri (fun i _ -> i<2) (branch 1 2500) @
    [Call("optional",[Lit 2;Lit 0],Lit 5000);Call("optional",[Lit 3;Lit 1],Lit 6500)]) in
  let source=input fields 2500 body in
  let source={source with gadgets=[helper];sblock=source.sblock @
    ["spec optional:\n  resource { qubits: 1 total, runtime: 1500 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }"]} in
  let output=optimize fields source in
  assert(not(retained output) && output.gadgets=source.gadgets);
  let profiles=Resource_schedule.read_profiles output in
  let result=Resource_schedule.collect ~profiles (hold fields) None output.gadgets [] [] 0 output.body in
  assert(List.fold_left (fun t (n : Resource_schedule.node) ->
    max t (Resource_schedule.time n.body+n.duration)) 0 result=2500);
  write "opaque" output;
  let one=machine 1 2 8 in
  let source={source with mblock=Rules2.machine_block one;
    sblock=List.map (fun line -> if String.starts_with ~prefix:"spec program:" line then
      "spec program:\n  resource { qubits_min: 4 total, qubits: 6 total, runtime_min: 700 ns, runtime: 4000 ns }"
      else line) source.sblock} in
  let output=optimize one source in
  assert(not(retained output));
  let result=Resource_schedule.collect ~profiles (hold one) None output.gadgets [] [] 0 output.body in
  assert(List.fold_left (fun t (n : Resource_schedule.node) ->
    max t (Resource_schedule.time n.body+n.duration)) 0 result=4000);
  List.iter (fun (n : Resource_schedule.node) -> match n.body with
    | Call _ -> assert(n.windows=None && n.demand.(0)=1 && n.duration=1500)
    | _ -> ()) result;
  print_endline "opaque calls: one gate slot still reserves the full 1500 ns per call";
  let count=100000 in
  let large=seq_all [selector 0 0;Guard([band 0],
    seq_all(List.init count (fun i -> op (Gate1q "H") (500+1000*i) [q 2])))] in
  let large_nodes=nodes fields (input fields (500+1000*count) large) in
  assert(List.length large_nodes=1);
  let large_node=List.hd large_nodes in
  assert(large_node.duration=500+1000*count && large_node.demand.(0)=1);
  assert(List.length(Resource_schedule.service_windows large_node)=2);
  let shifted=Resource_schedule.at 37 large_node.body in
  assert(Resource_schedule.time shifted=37 && Resource_schedule.time large_node.body=0);
  (match Resource_schedule.sequence_leaves shifted with
   | [Op first;Guard(_,body)] ->
     assert(first.at=Lit 37);
     let leaves=Resource_schedule.sequence_leaves body in
     assert(List.length leaves=count);
     List.iteri (fun i -> function
       | Op o -> assert(o.at=Lit(537+1000*i) && o.sites=[q 2])
       | _ -> assert false) leaves
   | _ -> assert false);
  print_endline "guarded scaling: 100000 guarded instructions, one scope, exact relative times";
  print_endline "guarded scheduler: four machine profiles, closed private storage and nested guards passed"
