open Formalrv_compile
open Gexpr
open Sys_ast

let failures = ref []
let check name ok = if not ok then failures := name :: !failures

let export directory machine_path =
  let original=Machine_decl.required_of_text (Artifact_io.read_file machine_path) in
  let code=Code.of_name "surface" 1 in
  let write name content =
    let channel=open_out_bin (Filename.concat directory name) in
    Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel content) in
  List.iter (fun (name,n,latency,bandwidth) ->
    let overrides=["qubits",4;"request_ancilla",latency;"ancilla_bandwidth",bandwidth] in
    let fields=List.map (fun (key,value) -> key,
      Option.value (List.assoc_opt key overrides) ~default:value) original in
    let source : Qec_ast.qec_file={params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[];
      prog_formals=[FFam(code.name,Lit 0,"LogicData");FFam(code.name,Lit 0,"LogicalAncilla")];
      prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit n);
      body=Stmt(Alloc(APhys,{lo=Lit 0;hi=Lit n}));
      ftotals={t_bits=Lit 0;t_anc=Lit n;t_qubits=Lit 0}} in
    let m=Rules2.machine_of_kvs fields in
    let contracts=System_contracts.of_text (Printf.sprintf
      "spec program:\n  resource { qubits: %d total, runtime: %d ns }\n"
      n (if n=0 then 0 else latency)) in
    let output=Rules2.compile ~m ~mkvs:fields ~contracts code source in
    write (name ^ ".sysprog") (Sys_ast.render output);
    write (name ^ ".qec") (Qec_print.render source);
    if name="single" then begin
      let destination=site_at RAnc (Lit 0) in
      let body=seq_all [Op(mk (RequestAncilla(Lit 1)) ~sites:[destination]);
        Op(mk (RequestMagic 0) ~at:(Lit m.reset_ns) ~sites:[destination]
          ~work:[site_block RAnc (Lit 1) (Lit 2);site_block RAnc (Lit 7) (Lit 3)])] in
      let body=Rules2.release_at_last_use m body in
      let split={output with body;ftotals=totals_of body;
        mhdr=List.filter (fun s -> not(String.starts_with ~prefix:"# resource scheduler:" s))
          output.mhdr;
        mblock=Rules2.machine_block (List.map (fun (k,v) -> k,if k="qubits" then 6 else v) fields);
        sblock=[Printf.sprintf
          "spec factory:\n  resource { output_qubits: 1 total, workspace_qubits: 5 total, latency: %d ns, gates: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }"
          m.magic_state_latency_ns;
          Printf.sprintf "spec program:\n  resource { qubits: 6 total, runtime: %d ns }"
            (m.reset_ns+m.magic_state_latency_ns)]} in
      write "split_factory.sysprog" (Sys_ast.render split)
    end)
    ["empty",0,1000,4;"single",1,1000,1;"fast",4,1000,4;"slow",4,2000,2]

let () =
  check "empty physical block must name no qubit"
    (site_pretty (site_block RAnc (Lit 0) (Lit 0)) = "ancilla[1:0]");
  let backwards={sreg=RAnc;sidx=Lit 1;shi=Some(Lit 0);spauli=None} in
  check "SSA must reject an empty reached workspace rather than count one qubit"
    (try ignore(Ssa_check.site_width [] backwards);false with Failure _ -> true);
  let span=site_block RData (Lit 10) (Lit 5) in
  check "declaration includes the full inclusive data range"
    ((totals_of (Op(mk Route ~sites:[span]))).t_data = Lit 15);
  let work=site_block RAnc (Lit 10) (Lit 5) in
  check "factory workspace participates in declarations"
    ((totals_of (Op(mk (RequestMagic 0) ~work:[work] ~sites:[]))).t_anc = Lit 15);
  check "counted bare-site allocation extends to base plus count"
    ((totals_of (Op(mk (RequestAncilla(Lit 5)) ~sites:[site_at RAnc (Lit 10)]))).t_anc = Lit 15);
  let machine={Rules2.default_machine with magic_state_latency_ns=19} in
  let work=[site_block RAnc (Lit 1) (Lit 2);site_block RAnc (Lit 7) (Lit 3)] in
  let factory=Op(mk (RequestMagic 0) ~at:(Lit 11) ~sites:[site_at RAnc (Lit 0)] ~work) in
  let released=Rules2.release_at_last_use machine factory |> Rules2.spine_of
    |> List.filter_map (function
      | Op {kind=ReleaseAncilla n;at;sites=[site];_} -> Some(at,n,site)
      | _ -> None) in
  check "all separately named factory workspaces are returned at completion"
    (List.sort compare released = List.sort compare
      [Lit 30,Lit 2,List.nth work 0;Lit 30,Lit 3,List.nth work 1]);
  let cases=ref 0 in
  List.iter (fun reg ->
    List.iter (fun (base,count) ->
      let span=site_block reg base count in
      for b=0 to 7 do for n=0 to 7 do
        let env=function "base" -> b | "count" -> n | _ -> 0 in
        let lower=idx_eval env span.sidx in
        let width=match span.shi with
          | None -> 1
          | Some upper -> max 0 (idx_eval env upper+1-lower) in
        let original=List.init (idx_eval env count) (fun i -> reg,idx_eval env base+i) in
        let printed=List.init width (fun i -> span.sreg,lower+i) in
        check "physical span preserves every address and namespace" (printed=original);
        incr cases
      done done)
      [Var "base",Var "count";Lit 0,Var "count";Var "base",Lit 1;
       Var "base",Sub(Var "count",Var "base")]) [RAnc;RData];
  match List.rev !failures with
  | errors when errors <> [] -> failwith (String.concat "; " errors)
  | _ ->
    Printf.printf "physical ranges: six boundary controls and %d address cases passed\n" !cases;
    match Array.to_list Sys.argv with
    | [_;"--export";directory;machine_path] -> export directory machine_path
    | [_] -> ()
    | _ -> failwith "physical_ranges [--export directory machine-input]"
