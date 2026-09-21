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
let leaf = seq_all [Call("internalRoute",[Lit 2;Lit 3],Lit 0);
  Op(mk Route ~at:(Lit 1000) ~sites:(sites 0 1));
  Op(mk (Gate2q "CNOT") ~at:(Lit 2000) ~sites:(sites 0 1))]
let wrap dimensions leaf = List.fold_right (fun (binder,count) (body,time) ->
  ForRange(binder,Lit 0,Var count,time,body),fold(Mul(Var count,time)))
  dimensions (leaf,Lit 2200) |> fst
let input routing lower upper dimensions =
  let fields=machine routing in
  let product=String.concat "*" (List.map snd dimensions) in
  fields,{mhdr=["# schedule d=1 react=2000 factories=0";
    "# holds gate1q=100 gate2q=200 measure=300 transit=1000 request_ancilla=1000 " ^
    "request_magic=5000 decode_syndrome=2000 pauli_frame_update=50"];
    mblock=Rules2.machine_block fields;
    sblock=[Printf.sprintf
      "spec program:\n  resource { qubits_min: 4 total, qubits: 4 total, runtime_min: %d*%s ns, runtime: %d*%s ns }"
      lower product upper product;gadget_spec];
    params=List.map snd dimensions;witness=List.map (fun (_,name) -> name,2) dimensions;
    gadgets=[helper];ftotals=totals 4;body=wrap dimensions leaf}
let optimize fields source = Resource_schedule.optimize
  ~hold:(Rules2.hold_of (Rules2.machine_of_kvs fields)) ~mkvs:fields ~factory:None source
let retained source = List.exists (String.starts_with
  ~prefix:"# resource scheduler: retained input schedule") source.mhdr
let product_covers = Resource_schedule.product_covers

let () =
  List.iter (fun (name,routing,lower,upper) ->
    List.iter (fun dimensions ->
      let fields,source=input routing lower upper dimensions in
      let output=optimize fields source in
      assert(not(retained output));
      let rec check dimensions = function
        | ForRange(binder,Lit 0,Var count,period,body) ->
            let wanted,variable=List.hd dimensions in
            assert(binder=wanted && count=variable);
            assert(idx_eval (fun _ -> 3) period=
              List.fold_left (fun time _ -> time*3) upper (List.tl dimensions));
            check (List.tl dimensions) body
        | body -> assert(dimensions=[] && List.length (Resource_schedule.sequence_leaves body)=3) in
      check dimensions output.body;
      List.iter (fun count ->
        let changed=optimize fields {source with witness=List.map (fun name -> name,count) source.params} in
        assert(changed.body=output.body && changed.sblock=output.sblock)) [0;1;1000000000];
      assert(source.gadgets=output.gadgets && source.params=output.params);
      assert(source.sblock=output.sblock);
      if Array.length Sys.argv=2 && List.length dimensions=2 then begin
        let oc=open_out_bin (Filename.concat Sys.argv.(1) (name ^ ".sysprog")) in
        output_string oc (Sys_ast.render output);close_out oc
      end) [["i","n";"j","m"];["i","n";"j","m";"k","r"]])
    ["fast",4,1000,1200;"slow",2,2000,2000];
  List.iter (fun (name,routing,lower,upper) ->
    List.iter (fun counts ->
      let fields,source=input routing lower upper ["i","n";"j","m"] in
      let product=List.fold_left (fun a (_,b) -> a*b) 1 counts in
      let body = List.fold_right (fun (binder,count) (body,time) ->
        ForRange(binder,Lit 0,Lit count,time,body),fold(Mul(Lit count,time)))
        counts (leaf,Lit 2200) |> fst in
      let source = {source with body;params=[];witness=[];sblock=[Printf.sprintf
        "spec program:\n  resource { qubits_min: 4 total, qubits: 4 total, runtime_min: %d ns, runtime: %d ns }"
        (lower*product) (upper*product);gadget_spec]} in
      let output=optimize fields source in
      assert(not(retained output));
      let rec shape counts = function
        | ForRange(binder,Lit 0,Lit count,period,body) ->
          assert(List.hd counts=(binder,count));
          assert(fold period=Lit(List.fold_left (fun a (_,b) -> a*b) upper (List.tl counts)));
          shape (List.tl counts) body
        | body -> assert(counts=[] && List.length(Resource_schedule.sequence_leaves body)=3);
          assert(List.exists (function Call("internalRoute",_,_) -> true | _ -> false)
            (Resource_schedule.sequence_leaves body)) in
      shape counts output.body;
      assert(output.gadgets=source.gadgets && output.sblock=source.sblock);
      assert(String.length(Sys_ast.render output)<4000);
      if Array.length Sys.argv=2 && counts=["i",2;"j",3] then begin
        let oc=open_out_bin(Filename.concat Sys.argv.(1) ("literal_" ^ name ^ ".sysprog")) in
        output_string oc (Sys_ast.render output);close_out oc
      end)
      [["i",0;"j",7];["i",7;"j",0];["i",2;"j",3];
       ["i",1000000000];["i",1000000;"j",1000]])
    ["fast",4,1000,1200;"slow",2,2000,2000];
  assert(product_covers (Mul(Var "n",Mul(Lit 1200,Var "m")))
    (Add(Mul(Lit 1300,Mul(Var "m",Var "n")),Lit 17)));
  assert(not(product_covers (Mul(Lit 1200,Mul(Var "n",Var "n")))
    (Mul(Lit 1200,Var "n"))));
  assert(not(product_covers (Mul(Lit 1200,Var "m")) (Mul(Lit 1200,Var "n"))));
  let fields,source=input 4 1000 1200 ["i","n";"j","m"] in
  let bad bodies = List.iter (fun body ->
    let output=optimize fields {source with body} in assert(retained output && output.body=body)) bodies in
  bad [ForRange("i",Lit 0,Var "n",Mul(Lit 2200,Var "m"),
         ForRange("j",Lit 0,Var "i",Lit 2200,leaf));
       ForRange("i",Lit 0,Var "n",Mul(Lit 1199,Var "m"),
         ForRange("j",Lit 0,Var "m",Lit 2200,leaf));
       wrap ["i","n";"j","m"]
         (Op(mk (Gate1q "H") ~sites:[site_at RData (Var "j")]))];
  let _,too_small=input 4 1000 1199 ["i","n";"j","m"] in
  assert(retained (optimize fields too_small));
  (* Literal bounds also retain structure: an unsupported triangular loop must not
     select the expanding scheduler just because its outer count is concrete. *)
  (match Resource_schedule.compact_spine (ForRange("i",Lit 0,Lit 2,Lit 2200,
    ForRange("j",Lit 0,Var "i",Lit 2200,leaf))) with
   | exception Resource_schedule.Unsupported _ -> ()
   | _ -> failwith "finite triangular loop selected expansion");
  print_endline "nested compact routing: two machines, two/three levels, billion witnesses and rejection controls passed"
