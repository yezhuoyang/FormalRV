open Formalrv_compile
open Gexpr
open Sys_ast

let fields = Machine_decl.required_of_text
  ("machine { qubits: 8 total, factories: 2 total, max_parallel_gates: 2 total, " ^
   "decoders: 2 total, classical_data_bandwidth: 32 bits/us, " ^
   "qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 10 qubits/us, " ^
   "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, " ^
   "route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, " ^
   "magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }")
let factory_text = "spec factory:\n  resource { output_qubits: 1 total, " ^
  "workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, decoders: 1 total, " ^
  "classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }"
let factory = Factory_decl.of_text factory_text
let totals d a c = {t_data=Lit d;t_anc=Lit a;t_c=Lit c;t_syn=Lit 0}
let site r i = site_at r (Lit i)
let op ?(reads=[]) ?(writes=[]) ?(work=[]) k t sites =
  Op (mk k ~at:(Lit t) ~sites ~reads ~writes ~work)
let h r i t = op (Gate1q "H") t [site r i]
let alloc i n t = op (RequestAncilla (Lit n)) t [site_block RAnc (Lit i) (Lit n)]
let release i n t = op (ReleaseAncilla (Lit n)) t [site_block RAnc (Lit i) (Lit n)]
let program_spec q t = Printf.sprintf "spec program:\n  resource { qubits: %d total, runtime: %d ns }" q t
let gadget_specs gadgets = List.map (fun g ->
  let gates,factories,decoders,classical,routing,ancilla,returned = match g.gname with
    | "pulse" -> 1,0,0,0,0,0,0 | "privatePair" -> 1,0,0,0,0,2,0
    | "prepareReturn" -> 0,0,0,0,0,1,1
    | "recyclePrivate" | "nestedRecycle" -> 0,0,0,0,0,1,0
    | "magicReturn" -> 1,1,1,1,1,1,1
    | name -> failwith ("fixture needs an authored service profile: " ^ name) in
  Printf.sprintf
    ("spec %s:\n  resource { qubits: %d total, runtime: %d ns, " ^^
     "gates: %d total, factories: %d total, decoders: %d total, " ^^
     "classical_data_bandwidth: %d bits/us, qubit_routing_bandwidth: %d qubits/us, " ^^
     "ancilla_bandwidth: %d qubits/us%s }") g.gname
    (Resource_schedule.value [] (Add(g.gtotals.t_data,g.gtotals.t_anc)))
    (Resource_schedule.value [] g.gspan) gates factories decoders classical routing ancilla
    (if returned = 0 then "" else Printf.sprintf ", returned_ancilla_qubits: %d total" returned)) gadgets
let headers fields = [Printf.sprintf "# schedule d=1 react=2000 factories=%d"
  (List.assoc "factories" fields);
  "# holds gate1q=100 gate2q=200 measure=300 transit=1000 request_ancilla=1000 " ^
  "request_magic=5000 decode_syndrome=2000 pauli_frame_update=50"]
let file ?(gadgets=[]) fields totals q t body =
  {mhdr=headers fields;mblock=Rules2.machine_block fields;
   sblock=[factory_text;program_spec q t] @ gadget_specs gadgets;
   params=[];witness=[];gadgets;body;ftotals=totals}
let collect_file m f =
  let transfers = ref [] in
  let profiles = Resource_schedule.read_profiles ~return_counts:transfers f in
  Resource_schedule.collect ~profiles ~transfers:!transfers
    (Rules2.hold_of m) factory f.gadgets [] [] 0 f.body
let finish m f = collect_file m f
  |> List.fold_left (fun t (n : Resource_schedule.node) ->
       max t (Resource_schedule.time n.body + n.duration)) 0
let write name text = if Array.length Sys.argv = 2 then begin
  let path = Filename.concat Sys.argv.(1) name in
  let oc = open_out_bin path in output_string oc text; close_out oc
end
let cases = ref []
let check ?(changes=[]) ?(retained=false) name q t f =
  let supply = List.fold_left (fun fs (k,v) -> (k,v)::List.remove_assoc k fs) fields changes in
  let f = {f with mhdr=headers supply;mblock=Rules2.machine_block supply;
    sblock=[factory_text;program_spec q t] @ gadget_specs f.gadgets} in
  let m = Rules2.machine_of_kvs supply in
  let output = Resource_schedule.optimize ~hold:(Rules2.hold_of m) ~mkvs:supply ~factory f in
  let actual = finish m output in
  if actual <> t then failwith (Printf.sprintf "%s: expected %d ns, got %d" name t actual);
  let prefix = if retained then "# resource scheduler: retained input schedule"
    else "# resource scheduler: 3" in
  if not (List.exists (String.starts_with ~prefix) output.mhdr)
  then failwith (name ^ ": optimizer did not run");
  let occurrences f = collect_file m f in
  let before = occurrences f and after = occurrences output in
  let payload (n : Resource_schedule.node) = Resource_schedule.at 0 n.body in
  if List.sort compare (List.map payload before) <> List.sort compare (List.map payload after)
  then failwith (name ^ ": occurrence multiplicity or payload changed");
  let streams = Resource_schedule.unique
    (List.concat_map (fun (n : Resource_schedule.node) -> n.streams) before) in
  List.iter (fun key ->
    let stream ns = List.filter (fun (n : Resource_schedule.node) -> List.mem key n.streams) ns
      |> List.map payload in
    if stream before <> stream after then failwith (name ^ ": changed stream " ^ key)) streams;
  write (name ^ ".sysprog") (Sys_ast.render output);
  cases := (name,q,t) :: !cases;
  output

let () =
  let f d a c body = file fields (totals d a c) 8 100000 body in
  let gates = seq_all (List.init 4 (fun i -> h RData i (i*100))) in
  ignore (check "parallel_gates" 4 200 (f 4 0 0 gates));
  ignore (check ~changes:["max_parallel_gates",1] "gate_capacity" 4 400 (f 4 0 0 gates));
  ignore (check "dependency_chain" 2 200
    (f 2 0 0 (seq_all [h RData 0 0;h RData 0 100;h RData 1 200])));
  let preparation = seq_all [alloc 0 2 0;h RAnc 0 1000;release 0 2 1100;
    alloc 2 2 1100;h RAnc 2 2100;release 2 2 2200] in
  ignore (check "parallel_preparation" 4 1100 (f 0 4 0 preparation));
  ignore (check ~changes:["ancilla_bandwidth",2] "preparation_bandwidth" 4 2100
    (f 0 4 0 preparation));
  ignore (check ~changes:["qubits",2] "live_qubit_capacity" 2 2200 (f 0 4 0 preparation));
  let routes = seq_all [op Route 0 [site RData 0;site RData 1];
    op (Gate2q "CNOT") 1000 [site RData 0;site RData 1];
    op Route 1200 [site RData 2;site RData 3];
    op (Gate2q "CNOT") 2200 [site RData 2;site RData 3]] in
  ignore (check "parallel_routing" 4 1200 (f 4 0 0 routes));
  ignore (check ~changes:["qubit_routing_bandwidth",2] "routing_bandwidth" 4 2200
    (f 4 0 0 routes));
  let band i = {rreg=CRec;rbase=Lit i;rlen=Lit 1} in
  let readout i t = [op ~writes:[band i] (Measure BZ) t [site RData i];
    op ~reads:[band i] (DecodeSyndrome (Lit 1)) (t+300) []] in
  let readouts = seq_all (readout 0 0 @ readout 1 2300) in
  ignore (check "parallel_readout" 2 2300 (f 2 0 2 readouts));
  ignore (check ~changes:["decoders",1] "decoder_capacity" 2 4300 (f 2 0 2 readouts));
  ignore (check ~changes:["classical_data_bandwidth",4] "classical_bandwidth" 2 2600
    (f 2 0 2 readouts));
  let magic = seq_all [alloc 0 2 0;
    op ~work:[site_block RAnc (Lit 2) (Lit 2)] (RequestMagic 0) 1000 [site RAnc 0];
    release 2 2 6000;
    op ~work:[site_block RAnc (Lit 4) (Lit 2)] (RequestMagic 0) 6000 [site RAnc 1];
    release 4 2 11000; release 0 2 11000] in
  ignore (check "parallel_magic" 6 6000 (f 0 6 0 magic));
  ignore (check ~changes:["factories",1] "factory_capacity" 4 11000 (f 0 6 0 magic));
  let pulse = {gname="pulse";gformals=["q"];gspan=Lit 1000;gtotals=totals 1 0 0;
    gbody=seq_all [Op (mk (Gate1q "H") ~sites:[site_at RData (Var "q")]);
      Op (mk (Gate1q "H") ~at:(Lit 900) ~sites:[site_at RData (Var "q")])]} in
  let calls i = seq_all [Call("pulse",[Lit 0],Lit 0);Call("pulse",[Lit i],Lit 1000)] in
  ignore (check "disjoint_calls" 2 1000
    (file ~gadgets:[pulse] fields (totals 2 0 0) 2 2000 (calls 1)));
  ignore (check "shared_call_exclusion" 1 2000
    (file ~gadgets:[pulse] fields (totals 1 0 0) 1 2000 (calls 0)));
  let declared_profile gates = Printf.sprintf
    "spec pulse:\n  resource { qubits: 1 total, runtime: 1000 ns, gates: %d total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }" gates in
  let profile_input = file ~gadgets:[pulse] fields (totals 2 0 0) 2 2000 (calls 1) in
  let missing_profile = {profile_input with sblock=[factory_text;program_spec 2 2000;
    "spec pulse:\n  resource { qubits: 1 total, runtime: 1000 ns }"]} in
  (try
     ignore (Resource_schedule.optimize ~hold:(Rules2.hold_of (Rules2.machine_of_kvs fields))
       ~mkvs:fields ~factory missing_profile);
     failwith "scheduler accepted a call with no service profile"
   with Machine_decl.Bad _ -> ());
  let profile_input = {profile_input with
    sblock=[factory_text;program_spec 2 2000;declared_profile 2]} in
  let profile_output = Resource_schedule.optimize
    ~hold:(Rules2.hold_of (Rules2.machine_of_kvs fields)) ~mkvs:fields ~factory profile_input in
  if finish (Rules2.machine_of_kvs fields) profile_output <> 2000 then
    failwith "explicit two-slot gadget profile was replaced by its one-slot implementation peak";
  let underdeclared = {profile_input with sblock=[declared_profile 0]} in
  (match Resource_schedule.optimize ~hold:(Rules2.hold_of (Rules2.machine_of_kvs fields))
      ~mkvs:fields ~factory underdeclared with
   | _ -> failwith "underdeclared gadget service profile accepted"
   | exception Machine_decl.Bad _ -> ());
  List.iter (fun sblock ->
    match Resource_schedule.read_profiles {profile_input with sblock} with
    | _ -> failwith "malformed or duplicate resource contract accepted"
    | exception Machine_decl.Bad _ -> ())
    [["spec x"]; ["spec pulse:"]; [declared_profile 2; declared_profile 2];
     ["spec pulse:\nspec other:\n  resource { qubits: 1 total, runtime: 1 ns }"]];
  let private_gadget = {gname="privatePair";gformals=["base"];gspan=Lit 1100;
    gtotals=totals 0 2 0;gbody=seq_all [
      Op (mk (RequestAncilla (Lit 2)) ~sites:[site_block RAnc (Var "base") (Lit 2)]);
      Op (mk (Gate1q "H") ~at:(Lit 1000) ~sites:[site_at RAnc (Var "base")]);
      Op (mk (ReleaseAncilla (Lit 2)) ~at:(Lit 1100)
        ~sites:[site_block RAnc (Var "base") (Lit 2)])]} in
  let private_body = seq_all [Call("privatePair",[Lit 0],Lit 0);
    Call("privatePair",[Lit 2],Lit 1100)] in
  ignore (check "private_calls" 4 1100
    (file ~gadgets:[private_gadget] fields (totals 0 4 0) 4 2200 private_body));
  ignore (check ~changes:["qubits",2] "private_call_capacity" 2 2200
    (file ~gadgets:[private_gadget] fields (totals 0 4 0) 2 2200 private_body));
  let recycle = {gname="recyclePrivate";gformals=["base"];gspan=Lit 2000;
    gtotals=totals 0 2 0;gbody=seq_all [
      Op (mk (RequestAncilla (Lit 1)) ~sites:[site_at RAnc (Var "base")]);
      Op (mk (ReleaseAncilla (Lit 1)) ~at:(Lit 1000) ~sites:[site_at RAnc (Var "base")]);
      Op (mk (RequestAncilla (Lit 1)) ~at:(Lit 1000)
        ~sites:[site_at RAnc (Add(Var "base",Lit 1))]);
      Op (mk (ReleaseAncilla (Lit 1)) ~at:(Lit 2000)
        ~sites:[site_at RAnc (Add(Var "base",Lit 1))])]} in
  let recycled_calls = seq_all [Call("recyclePrivate",[Lit 0],Lit 0);
    Call("recyclePrivate",[Lit 2],Lit 2000)] in
  ignore (check ~changes:["qubits",2] "recycled_private_parallel" 2 2000
    (file ~gadgets:[recycle] fields (totals 0 4 0) 2 4000 recycled_calls));
  ignore (check ~changes:["qubits",1] "recycled_private_capacity" 1 4000
    (file ~gadgets:[recycle] fields (totals 0 4 0) 1 4000 recycled_calls));
  let wrapper = {gname="nestedRecycle";gformals=["base"];gspan=Lit 4000;
    gtotals=totals 0 4 0;gbody=seq_all [Call("recyclePrivate",[Var "base"],Lit 0);
      Call("recyclePrivate",[Add(Var "base",Lit 2)],Lit 2000)]} in
  ignore (check ~changes:["qubits",2] "nested_recycled_private" 2 4000
    (file ~gadgets:[recycle;wrapper] fields (totals 0 8 0) 2 8000
      (seq_all [Call("nestedRecycle",[Lit 0],Lit 0);
        Call("nestedRecycle",[Lit 4],Lit 4000)])));
  let nested = file ~gadgets:[recycle;wrapper] fields (totals 0 4 0) 1 4000
    (Call("nestedRecycle",[Lit 0],Lit 0)) in
  let m = Rules2.machine_of_kvs fields in
  let nested_node = List.hd (collect_file m nested) in
  if nested_node.private_slots <> Some 1 || List.length nested_node.opens <> 4 then
    failwith "nested private reservation counts names rather than reusable capacity";
  let producer = {gname="prepareReturn";gformals=["base"];gspan=Lit 1000;
    gtotals=totals 0 1 0;gbody=Op (mk (RequestAncilla (Lit 1))
      ~sites:[site_at RAnc (Var "base")])} in
  let use_returns name duration stride = seq_all [Call(name,[Lit 0],Lit 0);
    h RAnc 0 duration; release 0 1 (duration+100);
    Call(name,[Lit stride],Lit (duration+100));
    h RAnc stride (2*duration+100); release stride 1 (2*duration+200)] in
  ignore (check "returned_preparation" 2 1100
    (file ~gadgets:[producer] fields (totals 0 2 0) 2 2200
      (use_returns "prepareReturn" 1000 1)));
  ignore (check ~changes:["qubits",1] "returned_capacity" 1 2200
    (file ~gadgets:[producer] fields (totals 0 2 0) 1 2200
      (use_returns "prepareReturn" 1000 1)));
  let m = Rules2.machine_of_kvs fields in
  let producer_input = file ~gadgets:[producer] fields (totals 0 1 0) 1 1000
    (seq_all [Call("prepareReturn",[Lit 0],Lit 0);release 0 1 1000]) in
  let return_spec transfer =
    "spec prepareReturn:\n  resource { qubits: 1 total, runtime: 1000 ns, " ^
    "gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, " ^
    "qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 1 qubits/us" ^ transfer ^ " }" in
  List.iter (fun transfer ->
    let invalid = {producer_input with
      sblock=[factory_text;program_spec 1 1000;return_spec transfer]} in
    match Resource_schedule.optimize ~hold:(Rules2.hold_of m) ~mkvs:fields ~factory invalid with
    | _ -> failwith "missing, incorrect, duplicated or unitless ownership transfer accepted"
    | exception Machine_decl.Bad _ -> ())
    ["";", returned_ancilla_qubits: 2 total";", returned_ancilla_qubits: 1 ns";
     ", returned_ancilla_qubits: 1 total, returned_ancilla_qubits: 1 total"];
  let base = Var "base" in
  let recycled = {producer with gspan=Lit 2000;gbody=seq_all [
    Op (mk (RequestAncilla (Lit 1)) ~sites:[site_at RAnc base]);
    Op (mk (ReleaseAncilla (Lit 1)) ~at:(Lit 1000) ~sites:[site_at RAnc base]);
    Op (mk (RequestAncilla (Lit 1)) ~at:(Lit 1000) ~sites:[site_at RAnc base])]} in
  let recycled_file = file ~gadgets:[recycled] fields (totals 0 1 0) 1 2000
    (seq_all [Call("prepareReturn",[Lit 0],Lit 0);release 0 1 2000]) in
  let recycled_node = List.hd (collect_file m recycled_file) in
  if recycled_node.returns <> [] || List.length recycled_node.opens <> 1 then
    failwith "an allocation reopened after release was implicitly reclaimed at return";
  let bad_borrow = {producer with gbody=seq_all [
    Op (mk (ReleaseAncilla (Lit 1)) ~sites:[site_at RAnc base]);
    Op (mk (RequestAncilla (Lit 1)) ~sites:[site_at RAnc base])]} in
  (match collect_file m {producer_input with gadgets=[bad_borrow]} with
   | _ -> failwith "callee released and reallocated a borrowed identity"
   | exception Machine_decl.Bad _ -> ());
  let wrapper = {producer with gname="wrappedReturn";
    gbody=Call("prepareReturn",[Var "base"],Lit 0)} in
  let wrapper_spec = "spec wrappedReturn:\n  resource { qubits: 1 total, runtime: 1000 ns, " ^
    "gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, " ^
    "qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 1 qubits/us, " ^
    "returned_ancilla_qubits: 1 total }" in
  let wrapped = {producer_input with gadgets=[producer;wrapper];
    sblock=producer_input.sblock @ [wrapper_spec];
    body=seq_all [Call("wrappedReturn",[Lit 0],Lit 0);release 0 1 1000]} in
  let wrapped_node = List.hd (collect_file m wrapped) in
  if wrapped_node.returns <> [] || List.length wrapped_node.opens <> 1 then
    failwith "nested returned allocation disappeared at the parent boundary";
  let base = Var "base" in
  let magic_producer = {gname="magicReturn";gformals=["base"];gspan=Lit 6000;
    gtotals=totals 0 3 0;gbody=seq_all [
      Op (mk (RequestAncilla (Lit 1)) ~sites:[site_at RAnc base]);
      Op (mk (RequestMagic 0) ~at:(Lit 1000) ~sites:[site_at RAnc base]
        ~work:[site_block RAnc (Add(base,Lit 1)) (Lit 2)]);
      Op (mk (ReleaseAncilla (Lit 2)) ~at:(Lit 6000)
        ~sites:[site_block RAnc (Add(base,Lit 1)) (Lit 2)])]} in
  ignore (check "returned_magic" 6 6100
    (file ~gadgets:[magic_producer] fields (totals 0 6 0) 6 12200
      (use_returns "magicReturn" 6000 3)));
  let loop = ForRange("i",Lit 0,Lit 4,Lit 100,
    Op (mk (Gate1q "H") ~sites:[site_at RData (Var "i")])) in
  (* Counter-dependent footprints need a parametric interface before optimization.
     Preserve the loop instead of unrolling it to find a shorter flat schedule. *)
  let bounded = check ~retained:true "bounded_loop" 4 400 (f 4 0 0 loop) in
  assert (bounded.body = loop);
  let symbolic = { (f 4 0 0 loop) with params=["n"]; witness=["n",4];
    body=ForRange("i",Lit 0,Var "n",Lit 100,
      Op (mk (Gate1q "H") ~sites:[site_at RData (Var "i")]))} in
  let kept = Resource_schedule.optimize ~hold:(Rules2.hold_of (Rules2.machine_of_kvs fields))
    ~mkvs:fields ~factory symbolic in
  if kept.body <> symbolic.body then failwith "symbolic source was specialized to its witness";
  let enormous = ForRange("i",Lit 0,Lit 4096,Lit 0,
    ForRange("j",Lit 0,Lit 4096,Lit 0,Skip)) in
  let traversal_budget = ref 40 in
  (match Resource_schedule.collect ~budget:traversal_budget
      (Rules2.hold_of (Rules2.machine_of_kvs fields)) factory [] [] [] 0 enormous with
   | _ -> failwith "nested empty expansion escaped the traversal budget"
   | exception Resource_schedule.Unsupported "node expansion" ->
       if !traversal_budget <> 0 then failwith "expansion did not stop at its bound");
  (* Exercise the real R2 entry point, including allocation, physical lowering, loop expansion
     and release insertion. These QEC programs are not handwritten system instruction lists. *)
  let code : Code.block = {name="Physical";n=1;k=1;d=1;stabs=[];
    log_x=[Code.uniform Code.PX [0]];log_z=[Code.uniform Code.PZ [0]]; phases = []; tgates = []} in
  List.iter (fun (name,width,expected) ->
    let band : Qec_ast.band = {lo=Lit 0;hi=Lit width} in
    let q : Qec_ast.qec_file = {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
      prog_formals=[FFam("Physical",Lit 0,"LogicData")];
      prog_q=Some (Lit 0);prog_c=Some (Lit 0);prog_anc=Some (Lit width);
      body=Qec_ast.Seq(Stmt (Alloc (APhys,band)),Stmt (PrepPlus band));
      ftotals={t_bits=Lit 0;t_anc=Lit width;t_qubits=Lit 0}} in
    let output = Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields ?factory
      ~sline:(Some (program_spec width expected)) code q in
    if finish (Rules2.machine_of_kvs fields) output <> expected then
      failwith (name ^ ": compiler integration failed\n" ^ Sys_ast.render output);
    write (name ^ ".sysprog") (Sys_ast.render output);
    write (name ^ ".machine")
      (String.concat "\n" (Rules2.machine_block fields) ^ "\n" ^ factory_text ^ "\n");
    write (name ^ ".qec") (Printf.sprintf
      "# R2 input fixture, constructed exactly in resource_schedule.ml.\ncodes:\n  Physical [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n\nprogram[LogicData: 0, c: 0, ancilla: %d] (Physical[0] LogicData):\n  alloc ancilla[0,%d)\n  prepare |+> -> ancilla[0,%d)\n" width width width);
    cases := (name,width,expected)::!cases)
    ["compiled_prepare_two",2,1100;"compiled_prepare_five",5,1300];
  let entries = List.rev !cases |> List.map (fun (name,q,t) -> Printf.sprintf
    "  \"%s\": {\"peak_qubits\": %d, \"final_time_ns\": %d}" name q t) in
  write "expected.json" ("{\n" ^ String.concat ",\n" entries ^ "\n}\n");
  Printf.printf "resource scheduler: %d hand-calculated cases and symbolic preservation passed\n"
    (List.length !cases)
