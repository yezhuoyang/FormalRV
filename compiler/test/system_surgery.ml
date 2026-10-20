(* A full source -> R1 -> R2 canonical-product fixture. The source declaration,
   merged descriptor and emitted circuit are exported from these same values;
   no target operation is reconstructed to generate either artifact. *)
open Formalrv_compile
open Gexpr
open Sys_ast

let check name ok = if not ok then failwith ("system surgery: " ^ name)
let code = Code.steane
let machine = { Rules2.default_machine with reset_ns=3; gate1q_ns=5;
  gate2q_ns=7; measure_ns=11; route_latency_ns=13; decoder_latency_ns=17;
  magic_state_latency_ns=19; pauli_frame_ns=Some 23 }
let source = { Qppm_ast.empty_file with prog_qubits=Some (Lit 1);
  prog_bits=Some (Lit 1); code_decl=Some ("steane",3);
  prog_body=Some (Qppm_ast.MeasP
    ([{qubit=Lit 0;kind=Qppm_ast.Y;reg=Qppm_ast.Q; sel = None }],
     {cidx=Lit 0;creg=Qppm_ast.C})) }
let compile_source source =
  let target = (Rules1.compile code source).Rules1.file in
  target, Rules2.compile ~m:machine code target
let compile () = compile_source source

(* Inspection only: instantiate the emitted, explicit-address extraction body.
   This is not a second circuit generator or a quantum simulator. *)
let value env e = idx_eval (fun v -> List.assoc v env) e
let materialized (sys : sys_file) =
  let rec walk env shift = function
    | Case (sel,arms) -> (match List.assoc_opt (value env sel) arms with
        | Some b -> walk env shift b | None -> [])
    | Skip -> []
    | Op o ->
        let idx e = Lit (value env e) in
        let site s = {s with sidx=idx s.sidx;shi=Option.map idx s.shi} in
        let band b = {b with rbase=idx b.rbase;rlen=idx b.rlen} in
        let kind = match o.kind with
          | RequestAncilla n -> RequestAncilla (idx n)
          | ReleaseAncilla n -> ReleaseAncilla (idx n)
          | DecodeSyndrome n -> DecodeSyndrome (idx n)
          | k -> k in
        [{kind;at=Lit (shift+value env o.at);sites=List.map site o.sites;
          work=List.map site o.work;consumes=List.map site o.consumes;
          reads=List.map band o.reads;writes=List.map band o.writes;
          stream=Option.map (map_stream idx) o.stream}]
    | Seq (a,b) -> walk env shift a @ walk env shift b
    | Guard _ | GuardNot _ -> failwith "fixture unexpectedly contains a runtime guard"
    | ForRange (v,lo,hi,period,b) ->
        let lo=value env lo and hi=value env hi and period=value env period in
        List.init (max 0 (hi-lo)) (fun j -> walk ((v,lo+j)::env) (shift+j*period) b)
        |> List.concat
    | Call (name,args,at) ->
        let g=List.find (fun g -> g.gname=name) sys.gadgets in
        let at=value env at in
        let args=List.map (value env) args in
        let env=List.combine g.gformals args in
        walk env (shift+at) (Sys_ast.gadget_body_for_export g)
  in walk [] 0 sys.body

let key s = reg_pretty s.sreg,value [] s.sidx
let keys o = List.map key o.sites
let all_unique xs = List.length xs = List.length (List.sort_uniq compare xs)
let routes_ready ops =
  let rec go routes = function
    | [] -> true
    | o::rest ->
        let ks=keys o and at=value [] o.at in
        match o.kind with
        | Route -> all_unique ks && List.length ks >= 2 &&
            go ((at+machine.route_latency_ns,ks)::
                List.filter (fun (_,rs) -> not (List.exists (fun k -> List.mem k rs) ks)) routes) rest
        | Gate2q _ -> all_unique ks && List.length ks=2 &&
            List.exists (fun (ready,rs) -> ready<=at && List.for_all (fun k -> List.mem k rs) ks) routes &&
            go routes rest
        | RequestAncilla _ | ReleaseAncilla _ ->
            go (List.filter (fun (_,rs) -> not (List.exists (fun k -> List.mem k rs) ks)) routes) rest
        | _ -> go routes rest
  in go [] ops

let check_fixture target sys =
  check "the exported code declaration is exactly the code passed to R2" (target.Qec_ast.codes=[code]);
  let ops=materialized sys in
  check "the sole parent has concrete extraction, not an opaque idle operation"
    (not (List.exists (fun o -> match o.kind with IdleExtract _ -> true | _ -> false) ops));
  check "every controlled gate has a completed named route" (routes_ready ops);
  check "deleting routes is detected" (not (routes_ready (List.filter (fun o -> o.kind<>Route) ops)));
  let rec early_gate = function
    | [] -> []
    | o::rest when o.kind=Gate2q "CY" -> {o with at=Lit (value [] o.at-1)}::rest
    | o::rest -> o::early_gate rest in
  check "starting a gate before route completion is detected" (not (routes_ready (early_gate ops)));
  let cy=List.filter (fun o -> o.kind=Gate2q "CY") ops in
  check "Steane logical Y retains three physical CY gates per round" (List.length cy=9);
  check "Steane logical Y retains the negative representative sign per round"
    (List.length (List.filter (fun o -> o.kind=Gate1q "Z") ops)=3);
  let seam_routes=List.filter (fun o -> o.kind=Route &&
      List.exists (fun s -> key s=("ancilla",0)) o.sites) ops in
  check "both canonical checks are routed on every round" (List.length seam_routes=6);
  check "connection routing includes all physical Y operands exactly once"
    (List.for_all (fun o -> let ks=keys o in
      if List.length ks=2 then true else List.length ks=5 &&
        List.for_all (fun k -> List.mem k ks) ["data",0;"data",1;"data",2]) seam_routes);
  let split=List.filter (fun o -> o.kind=Measure BZ && keys o=["ancilla",0]) ops in
  check "the split has one explicit scratch result" (match split with
    | [o] -> (match o.writes with [b] -> creg_pretty b.rreg="c" && value [] b.rlen=1 | _ -> false)
    | _ -> false);
  let bits=Ssa_check.check_bits sys [] in
  check ("classical SSA and bounds: " ^ String.concat "; " bits.Ssa_check.b_notes) bits.b_ok;
  let anc=Ssa_check.check_ancillas sys [] in
  check ("physical allocation SSA: " ^ String.concat "; " anc.Ssa_check.a_notes) anc.a_ok;
  let schedule=Ssa_check.check_schedule sys in
  check ("retained extraction schedule: " ^ String.concat "; " schedule.Ssa_check.s_notes) schedule.s_ok;
  ops

let check_overlapping_factors () =
  let factor : Qppm_ast.pfactor = {qubit=Lit 0;kind=Qppm_ast.Y;reg=Qppm_ast.Q; sel = None } in
  let src={source with prog_body=Some (Qppm_ast.MeasP
    ([factor;factor],{cidx=Lit 0;creg=Qppm_ast.C}))} in
  let _,sys=compile_source src in
  let ops=materialized sys in
  check "overlapping factors use unique route sites" (routes_ready ops);
  check "routing deduplication does not erase repeated controlled factors"
    (List.length (List.filter (fun o -> o.kind=Gate2q "CY") ops)=18);
  check "routing deduplication does not erase either negative factor phase"
    (List.length (List.filter (fun o -> o.kind=Gate1q "Z") ops)=6)

let check_scratch_frames () =
  let body=Option.get source.Qppm_ast.prog_body in
  let r1=Rules1.ctx_of_code code in
  let qec,_=Rules1.lower_measp r1
    [{Qppm_ast.qubit=Lit 0;kind=Qppm_ast.Y;reg=Qppm_ast.Q; sel = None }]
    {Qppm_ast.cidx=Lit 0;creg=Qppm_ast.C} in
  let r2=Rules2.ctx2_of ~m:machine code in
  let direct=Rules2.lower r2 qec in
  let rec scratch_bases = function
    | Case(_,arms) -> List.concat_map (fun (_,b) -> scratch_bases b) arms
    | Skip | Call _ -> []
    | Op o -> List.filter_map (fun b -> if b.rreg=CScratch then Some b.rbase else None) o.writes
    | Seq(a,b) -> scratch_bases a @ scratch_bases b
    | ForRange(_,_,_,_,b) | Guard(_,b) | GuardNot(_,b) -> scratch_bases b in
  check "direct lowering reserves scratch beyond the authored seam outcome"
    (match scratch_bases direct with [b] -> value [] b>=2*code.d | _ -> false);
  let loop_source={source with prog_body=Some
    (Qppm_ast.ForRange ("trip",Lit 2,Lit 4,body))} in
  let gadget : Qppm_ast.gadget = {gname="readY";gparams=[];gbody=body} in
  let call_source={source with gadgets=[gadget];prog_body=Some (Qppm_ast.seq_all
    [Qppm_ast.Call ("readY",[],Qppm_ast.MapId);Qppm_ast.Call ("readY",[],Qppm_ast.MapId)])} in
  List.iter (fun (label,src) ->
    let _,sys=compile_source src in
    let ops=materialized sys in
    let scratch=List.concat_map (fun o -> List.filter_map (fun b ->
      if b.rreg=CScratch then Some (value [] b.rbase) else None) o.writes) ops in
    check (label ^ " gives each split a distinct scratch address")
      (List.length scratch=2 && all_unique scratch);
    check (label ^ " declares all scratch addresses in c")
      (List.for_all (fun i -> i<value [] sys.ftotals.t_c) scratch);
    let bits=Ssa_check.check_bits sys [] in
    check (label ^ " preserves authored c and syndrome SSA: " ^ String.concat "; " bits.b_notes) bits.b_ok;
    if label="loop" then begin
      let authored=List.concat_map (fun o -> List.filter_map (fun b ->
        if b.rreg=CRec then Some (value [] b.rbase) else None) o.writes) ops in
      check "R2 scratch relocation preserves R1-authored per-trip seam addresses"
        (authored=List.init 12 Fun.id)
    end else begin
      let g=List.find (fun g -> g.gname="readY") sys.gadgets in
      check "callee scratch output explicitly names its supplied invented-bit base"
        (match scratch_bases (Sys_ast.gadget_body_for_export g) with
         | [Add (Var base,_)] -> base=Qec_ast.syn_base_formal | _ -> false)
    end) ["loop",loop_source;"call",call_source];
  (* Ownership tags share one printed register and cannot hide a collision. *)
  let b r={rreg=r;rbase=Lit 0;rlen=Lit 1} in
  let _,sys=compile () in
  let write r=Op (mk (Measure BZ) ~sites:[site_at RData (Lit 0)] ~writes:[b r]) in
  let collision={sys with gadgets=[];body=seq_all [write CRec;write CScratch]} in
  check "authored c and invented scratch aliases are rejected by classical SSA"
    (not (Ssa_check.check_bits collision []).b_ok)

let write path text =
  let out=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out text)

let export target sys sys_path lean_path =
  write sys_path ("# Actual Rules1.compile then Rules2.compile: Steane logical Y measurement.\n" ^ Sys_ast.render sys);
  let namespace="FormalRV.Examples.CompilerExport.SurgerySource" in
  let artifact=Lean_export.artifact ~namespace ~source ~target ~qec_text:(Qec_print.render target) in
  let closing="\nend " ^ namespace ^ "\n" in
  check "exporter namespace ending" (String.ends_with ~suffix:closing artifact);
  let prefix=String.sub artifact 0 (String.length artifact-String.length closing) in
  write lean_path (prefix ^ "\ndef sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=\n  " ^
    Lean_export.render (Lean_export.code_block code) ^ "\n" ^ closing)

let () =
  List.iter (fun count ->
    let c = Rules2.ctx2_of ~m:machine code in
    c.data_patches <- Var "idle_count";
    let body = Rules2.idle_block c (Lit 3) (Lit 0) in
    let _, baseline = compile () in
    let body = ForRange ("idle_count", Lit count, Lit (count+1), Lit 0, body) in
    let ops = materialized {baseline with body} in
    let checks=Code.check_count code in
    let round_ops=List.fold_left(fun n row -> n+3+List.length row.Code.sites+
      (if Code.uniform_kind row=Some Code.PZ then 0 else 1)) 0 code.Code.stabs in
    check "symbolic idle count expands all physical check operations"
      (List.length ops=count*(3*round_ops+1));
    let round_ns=List.fold_left(fun n row -> n+machine.reset_ns+machine.route_latency_ns+
      machine.measure_ns+List.length row.Code.sites*machine.gate2q_ns+
      (if Code.uniform_kind row=Some Code.PZ then 0 else machine.gate1q_ns)) 0 code.Code.stabs in
    check "symbolic idle time follows actual code checks and machine latencies"
      (value ["idle_count",count] c.t=count*(3*round_ns+machine.decoder_latency_ns));
    let records=List.concat_map(fun o -> o.writes) ops in
    check "positive symbolic idle extraction retains every distinct syndrome output"
      (List.length records=count*3*checks &&
       List.length(List.sort_uniq compare records)=List.length records)
    ) [0;1;2];
  (* Disjoint parents still share the machine's single gate service. Previously
     both parent extractions started together and the next decode started after
     only one parent's duration. Ground both alias and distinct-parent cases. *)
  List.iter (fun right ->
    let factors = List.map (fun q ->
      {Qppm_ast.qubit=Lit q;kind=Qppm_ast.Z;reg=Qppm_ast.Q; sel = None }) [0;right] in
    let joint = {source with prog_qubits=Some (Lit 2);
      prog_body=Some (Qppm_ast.MeasP (factors,{Qppm_ast.cidx=Lit 0;creg=Qppm_ast.C}))} in
    let _, lowered = compile_source joint in
    let ops = materialized lowered in
    check "no count-only idle instruction survives lowering"
      (List.for_all(fun o -> match o.kind with IdleExtract _ -> false | _ -> true) ops);
    let syndrome_bits=List.fold_left(fun total o -> total+
      List.fold_left(fun n b -> if creg_pretty b.rreg="syndrome" then n+value [] b.rlen else n)
        0 o.writes) 0 ops in
    check (Printf.sprintf "aliased parents cannot hide idle maintenance (%d bits, expected %d)"
      syndrome_bits (2*Code.syndrome_width code))
      (syndrome_bits=2*Code.syndrome_width code);
    let gates = List.filter_map (fun o -> match o.kind with
      | Gate1q _ -> Some (value [] o.at, value [] o.at + machine.gate1q_ns)
      | Gate2q _ -> Some (value [] o.at, value [] o.at + machine.gate2q_ns)
      | _ -> None) ops in
    let rec separated = function
      | [] | [_] -> true
      | (_, finish) :: ((start, _) :: _ as rest) -> finish <= start && separated rest in
    check "parent extraction respects one-gate capacity in emission order" (separated gates);
    let rec decoded_after last_measure = function
      | [] -> true
      | o :: rest ->
        (match o.kind with
         | Measure _ -> decoded_after (max last_measure (value [] o.at + machine.measure_ns)) rest
         | DecodeSyndrome _ -> value [] o.at >= last_measure && decoded_after last_measure rest
         | _ -> decoded_after last_measure rest) in
    check "decode waits for every serialized parent" (decoded_after 0 ops)) [0;1];
  check_overlapping_factors ();
  check_scratch_frames ();
  let target,sys=compile () in
  let ops=check_fixture target sys in
  Printf.printf "system surgery: actual Steane Y pipeline, %d operations, named routes and scratch split result checked\n" (List.length ops);
  if Array.length Sys.argv=4 && Sys.argv.(1)="--write-fixture" then
    export target sys Sys.argv.(2) Sys.argv.(3)
