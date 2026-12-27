(* Complete public rot_to_ppm -> R1 -> R2 evidence for one positive T rotation.
   Inspection expands actual emitted calls/loops and retains runtime guard paths.
   It is neither an execution trace nor a strict resource certificate. *)
open Formalrv_compile
open Gexpr
open Sys_ast

let check name ok = if not ok then failwith ("system injection: " ^ name)
let code = Code.steane
let machine = { Rules2.default_machine with reset_ns=3; gate1q_ns=5;
  gate2q_ns=7; measure_ns=11; route_latency_ns=13; decoder_latency_ns=17;
  magic_state_latency_ns=19; pauli_frame_ns=Some 23 }
let rotation : Qppm_ast.rot_sym = {rneg=false;rexp=Lit 3;
  raxis=[{qubit=Lit 0;kind=Qppm_ast.Z;reg=Qppm_ast.Q; sel = None }]}
let ancilla_base = Lit 0
let record_base = Lit 0
let generated_body = Ppmc.rot_to_ppm ancilla_base record_base rotation
let source = {Qppm_ast.empty_file with prog_qubits=Some (Lit 1);
  prog_bits=Some (Lit 0);code_decl=Some ("steane",code.d);
  prog_body=Some generated_body}

let value env e = idx_eval (fun v -> List.assoc v env) e
let rec source_spine = function
  | Qppm_ast.App(a,b) -> source_spine a @ source_spine b
  | p -> [p]
let rec source_records = function
  | Qppm_ast.App(a,b) -> source_records a @ source_records b
  | Cond(_,b) -> source_records b
  | MeasP(_,dst) -> [dst]
  | _ -> []
let rec target_spine = function
  | Qec_ast.Seq(a,b) -> target_spine a @ target_spine b
  | p -> [p]
let rec target_nodes guards = function
  | Qec_ast.Seq(a,b) -> target_nodes guards a @ target_nodes guards b
  | Qec_ast.Guard(s,b) -> target_nodes (guards @ [s]) b
  | Qec_ast.Stmt s -> [guards,s]
  | Qec_ast.Skip -> []
  | _ -> failwith "unexpected source loop/call in this complete fixed injection"

type occurrence = {guards : rec_band list list; calls : (string * int list) list; op : op}
let materialized (sys : sys_file) =
  let rec walk env shift guards calls = function
    | Case(sel,arms) -> (match List.assoc_opt (value env sel) arms with
        | Some b -> walk env shift guards calls b | None -> [])
    | Skip -> []
    | Op o ->
        let idx e=Lit (value env e) in
        let site s={s with sidx=idx s.sidx;shi=Option.map idx s.shi} in
        let band b={b with rbase=idx b.rbase;rlen=idx b.rlen} in
        let kind=match o.kind with
          | RequestAncilla n -> RequestAncilla (idx n)
          | ReleaseAncilla n -> ReleaseAncilla (idx n)
          | DecodeSyndrome n -> DecodeSyndrome (idx n)
          | IdleExtract(p,r) -> IdleExtract(idx p,idx r)
          | k -> k in
        [{guards;calls;op={kind;at=Lit (shift+value env o.at);
          sites=List.map site o.sites;work=List.map site o.work;
          consumes=List.map site o.consumes;reads=List.map band o.reads;
          writes=List.map band o.writes;stream=Option.map (map_stream idx) o.stream}}]
    | Seq(a,b) -> walk env shift guards calls a @ walk env shift guards calls b
    | Guard(s,b) ->
        let band r={r with rbase=Lit(value env r.rbase);rlen=Lit(value env r.rlen)} in
        walk env shift (guards @ [List.map band s]) calls b
    | GuardNot _ -> failwith "the injection fixture has no negated guard"
    | ForRange(v,lo,hi,period,b) ->
        let lo=value env lo and hi=value env hi and period=value env period in
        List.init (max 0 (hi-lo)) (fun j ->
          walk ((v,lo+j)::env) (shift+j*period) guards calls b) |> List.concat
    | Call(name,args,at) ->
        let g=List.find (fun g -> g.gname=name) sys.gadgets in
        let at=value env at and args=List.map (value env) args in
        walk (List.combine g.gformals args) (shift+at) guards (calls @ [name,args])
          (Sys_ast.gadget_body_for_export g)
  in walk [] 0 [] [] sys.body

let keys sites = List.concat_map (fun s ->
  let first=value [] s.sidx in
  let last=Option.fold ~none:first ~some:(value []) s.shi in
  List.init (max 0 (last-first+1)) (fun i -> reg_pretty s.sreg,first+i)) sites
let at o=value [] o.at
let finish o=value [] (Rules2.op_end machine o)
let rec before_guard = function
  | [] -> []
  | x::xs when x.guards=[] -> x::before_guard xs
  | _ -> []
let merge_nodes target = target_nodes [] target.Qec_ast.body |> List.filter_map
  (fun (g,s) -> match s with Qec_ast.MergeOp(t,Some m) -> Some(g,t,m) | _ -> None)
let records bands = List.concat_map(fun b -> List.init (value [] b.rlen)
  (fun i -> creg_pretty b.rreg,value [] b.rbase+i)) bands
let indexed events = List.mapi(fun i e -> i,e) events
let rec inversions = function
  | (_,a)::((j,b)::_ as rest) ->
      (if at a.op>at b.op then [j-1,j,at a.op,at b.op] else []) @ inversions rest
  | _ -> []
let exactly_one name = function
  | [x] -> x
  | _ -> failwith ("system injection: expected exactly one " ^ name)
let first_two = function a::b::_ -> a,b | _ -> failwith "two surgeries are missing"
let source_shapes target =
  let signature t=List.map(fun (f:Qec_ast.lfactor) ->
    f.lfam,value [] f.patch,value [] f.logical,f.lkind) t in
  match merge_nodes target with
  | ([],a,_)::([],b,_)::(g,c,_)::(h,d,_)::[] ->
      g<>[] && g=h && signature a=
        ["LogicData",0,0,Qppm_ast.Z;"LogicalAncilla",0,0,Qppm_ast.Z] &&
      signature b=["LogicalAncilla",0,0,Qppm_ast.X] &&
      signature c=["LogicData",0,0,Qppm_ast.Z;"LogicalAncilla",1,0,Qppm_ast.Z] &&
      signature d=["LogicalAncilla",1,0,Qppm_ast.X]
  | _ -> false

(* Observe the actual conn/bare check rows by their declared record identities.
   This checks an addressed quantum word; it does not sort it or certify a schedule. *)
let check_rows_valid expected (m:Qec_ast.merged_blk) events =
  let row r =
    let read bit = events |> List.filter(fun e -> e.guards=[] &&
      e.op.kind=Measure BX && records e.op.writes=["c",bit])
      |> exactly_one "recorded X check" in
    let conn=read(value [] m.mout.lo+2*r) in
    let bare=read(value [] m.mout.lo+2*r+1) in
    let controlled e = events |> List.filter(fun x -> x.guards=[] &&
      match x.op.kind,keys x.op.sites with
      | Gate2q _,a::_ -> [a]=keys e.op.sites
      | _ -> false) in
    let conn_gates=controlled conn and bare_gates=controlled bare in
    let signatures xs=List.map(fun e -> e.op.kind,keys e.op.sites,
      List.map(fun s -> s.spauli) e.op.sites) xs in
    match List.rev conn_gates,keys conn.op.sites,keys bare.op.sites with
    | last::_,[control],[bare_control] ->
        (match keys last.op.sites with
         | [_;seam] ->
             signatures conn_gates=List.map(fun(k,target,axis) ->
               k,[control;target],[None;Some axis]) expected @
               [Gate2q "CNOT",[control;seam],[None;None]] &&
             signatures bare_gates=[Gate2q "CNOT",[bare_control;seam],[None;None]]
         | _ -> false)
    | _ -> false
  in try List.for_all row (List.init (Code.rounds code) Fun.id) with Failure _ -> false

let surgery_boundaries target events port =
  let joint,terminal=first_two(merge_nodes target) in
  let expected t=List.concat_map(fun (f:Qec_ast.lfactor) ->
    let kind,axis,ck=match f.lkind with
      | Qppm_ast.X -> Gate2q "CNOT",PaX,Code.PX
      | Z -> Gate2q "CZ",PaZ,Code.PZ
      | Y -> Gate2q "CY",PaY,Code.PY in
    Code.logical_support code ck (value [] f.logical) |> List.map(fun i ->
      let target=if f.lfam="LogicData" then "data",value [] f.patch*code.n+i
        else List.nth port i in kind,target,axis)) t in
  List.map(fun (_,t,m) ->
    let wanted=expected t in
    check (m.Qec_ast.mname ^ " exact controlled word on actual data/T addresses")
      (check_rows_valid wanted m events);
    let mutated=List.map(fun e -> match e.op.kind,e.op.sites with
      | Gate2q _,[control;target] when target.spauli<>None && e.guards=[] ->
          {e with op={e.op with sites=[control;{target with sreg=RData}]}}
      | _ -> e) events in
    check (m.mname ^ " rejects collapsing the physical ancilla/data registers")
      (not(check_rows_valid wanted m mutated));
    let mutated=List.filter(fun e -> not(e.guards=[] && e.op.kind=Gate2q "CZ" &&
      List.exists(fun s -> s.spauli=Some PaZ && reg_pretty s.sreg="ancilla") e.op.sites))
      events in
    if List.length t=2 then check "joint check rejects omitted T logical-Z factor"
      (not(check_rows_valid wanted m mutated));
    let extract=target_nodes [] target.body |> List.filter_map(function
      | [],Qec_ast.Extract(_,Some x) when x.eblk.fam=m.mname -> Some x | _ -> None)
      |> exactly_one "matching parent extraction" in
    let _,parents=Qec_ast.distinct_block_slots t in
    check "actual extraction metadata keeps the complete addressed parents"
      (extract.eparents=Some t && extract.eblocks=List.length t &&
       value [] extract.edst.hi-value [] extract.edst.lo=
         value [] parents*Code.syndrome_width code);
    let call_footprints=events |> List.filter(fun e -> e.guards=[])
      |> List.concat_map(fun e -> e.calls) |> List.filter_map(function
        | name,[dbase;_abase;cbase] when cbase>=value [] extract.edst.lo &&
            cbase<value [] extract.edst.hi -> Some(name,dbase,cbase)
        | _ -> None) |> List.sort_uniq compare in
    let expected_calls=List.mapi(fun j (f:Qec_ast.lfactor) ->
      let name,base=if f.lfam="LogicData" then "surfaceRound",value [] f.patch*code.n
        else "surfaceRoundLogicalAncilla",snd(List.hd port) in
      List.init (Code.rounds code) (fun r -> name,base,value [] extract.edst.lo+
        j*Code.syndrome_width code+r*Code.check_count code)) t |> List.concat in
    check "actual retained calls keep both physical parent bases and every round"
      (call_footprints=List.sort compare expected_calls);
    let conn=events |> List.filter(fun e -> e.guards=[] && e.op.kind=Measure BX &&
      records e.op.writes=["c",value [] m.mout.lo]) |> exactly_one "first conn check" in
    let seam=events |> List.filter_map(fun e -> match e.op.kind,keys e.op.sites with
      | Gate2q "CNOT",[a;b] when [a]=keys conn.op.sites &&
          List.for_all(fun s -> s.spauli=None) e.op.sites -> Some b
      | _ -> None) |> exactly_one "actual seam operand" in
    let start=indexed events |> List.filter_map(fun(i,e) ->
      if e.guards=[] && e.op.kind=RequestAncilla(Lit 1) && keys e.op.sites=[seam]
      then Some i else None) |> exactly_one "actual seam allocation" in
    let split=indexed events |> List.filter_map(fun(i,e) ->
      if e.guards=[] && e.op.kind=Measure BZ && keys e.op.sites=[seam]
      then Some i else None) |> exactly_one "actual seam split" in
    let source_index=target_spine target.body |> List.mapi(fun i p -> i,p)
      |> List.filter_map(function
        | i,Qec_ast.Stmt(Qec_ast.MergeOp(_,Some x)) when x=m -> Some i | _ -> None)
      |> exactly_one "actual source merge index" in
    Printf.printf "%s: source merge %d, syntax occurrences [%d,%d), %d parent calls\n"
      m.mname source_index start (split+1) (List.length call_footprints);
    source_index,start,split+1) [joint;terminal]

let verify target sys events =
  check "same authoritative Steane code is lowered" (code.k=1 && target.Qec_ast.codes=[code]);
  check "positive T rotation keeps the complete correction"
    (match source_spine generated_body with
     | [Qppm_ast.PrepMagic(TState,_);MeasP(joint,_);MeasP(single,_);
        Cond(_,FrameP frame);Cond(_,correction)] ->
         joint=rotation.raxis @ [{qubit=ancilla_base;kind=Z;reg=Anc; sel = None }] &&
         single=[{qubit=ancilla_base;kind=X;reg=Anc; sel = None }] && frame=rotation.raxis &&
         (match source_spine correction with
          | [PrepMagic(YPlus,_);MeasP _;MeasP _;Cond(_,FrameP _);Cond(_,FrameP _)] -> true
          | _ -> false)
     | _ -> false);
  let census=Qppm_ast.census Qppm_ast.census_zero generated_body in
  check "all four nondestructive source measurements survive"
    (census.c_measp=4 && census.c_prep=2 && census.c_cond=4 && census.c_rot=0);
  let generated_records=source_records generated_body in
  check "Ppmc record budget accounts for all generated m[] outcomes"
    (List.map(fun (s:Qppm_ast.csite) -> s.creg,value [] (of_gexpr s.cidx))
      generated_records=List.init (Ppmc.rot_rec_slots rotation)
        (fun i -> Qppm_ast.M,value [] (of_gexpr record_base)+i));
  let nodes=target_nodes [] target.body in
  let logical_allocations=nodes |> List.filter_map(function
    | g,Qec_ast.Alloc(ALogical,b) -> Some(g,b) | _ -> None) in
  check "actual R1 allocates separate T and guarded Y logical bands"
    (match logical_allocations with
     | [([],t);(g,y)] -> g<>[] && t={lo=Lit 0;hi=Lit 1} && y={lo=Lit 1;hi=Lit 2} &&
         List.mem (Qec_ast.FFam(code.name,Lit 2,"LogicalAncilla")) target.prog_formals &&
         List.mem ([],Qec_ast.Magic(MTState,Lit 1,Some t)) nodes &&
         List.mem (g,Qec_ast.PrepState(PSYPlus,Qec_ast.PFresh y)) nodes
     | _ -> false);
  check "no authored destructive MeasLogical shortcut"
    (List.for_all (function _,Qec_ast.MeasLogical _ -> false | _ -> true) nodes);
  let merges=merge_nodes target in
  check "both T surgeries and both guarded correction surgeries remain" (List.length merges=4);
  check "actual joint/singleton addresses retain separate logical families" (source_shapes target);
  check "compound correction retains encoded Y preparation"
    (List.exists (function g,Qec_ast.PrepState(PSYPlus,_) -> g<>[] | _ -> false) nodes);
  check "no opaque protection instruction survives the complete guarded lowering"
    (List.for_all (fun e -> match e.op.kind with IdleExtract _ -> false | _ -> true) events);
  let magic_events=List.filter (fun e -> match e.op.kind with
    | RequestMagic _ -> true | _ -> false) events in
  check "only the T preparation requests a factory" (List.length magic_events=1);
  let magic=(List.hd magic_events).op in
  let port=keys magic.sites and workspace=keys magic.work in
  check "the actual T delivery names its whole encoded port"
    (magic.kind=RequestMagic 0 && List.length port=code.n &&
      List.length(List.sort_uniq compare port)=code.n &&
      List.for_all(fun(r,_) -> r="ancilla") port);
  check "factory workspace is explicit, distinct, and disjoint from output"
    (List.length workspace=2*code.n &&
      List.length(List.sort_uniq compare workspace)=List.length workspace &&
      List.for_all(fun k -> not(List.mem k port)) workspace);
  check "full output allocation precedes the actual delivery"
    (List.exists(fun e -> e.guards=[] && e.op.kind=RequestAncilla(Lit code.n) &&
      keys e.op.sites=port && finish e.op<=at magic) events);
  let release_for ks = List.filter(fun e -> match e.op.kind with
    | ReleaseAncilla n -> value [] n=List.length ks && keys e.op.sites=ks
    | _ -> false) events in
  let output_release=release_for port and work_release=release_for workspace in
  check "T output and factory workspace each have one explicit release"
    (List.length output_release=1 && List.length work_release=1);
  check "factory workspace releases at actual delivery completion"
    ((List.hd work_release).guards=[] && at (List.hd work_release).op=finish magic);
  check "T output stays live beyond delivery for its actual measurements"
    ((List.hd output_release).guards=[] && at (List.hd output_release).op>finish magic);
  let boundaries=surgery_boundaries target events port in
  let (_,_,joint),(_,_,terminal)=first_two merges in
  let final_pair (m:Qec_ast.merged_blk)=
    ["c",value [] m.mout.hi-2;"c",value [] m.mout.hi-1] in
  check "every contextual correction operation retains the joint final-pair guard"
    (List.for_all(fun e -> match e.guards with [] -> true
      | [selector] -> records selector=final_pair joint | _ -> false) events);
  let selector=events |> List.filter(fun e -> e.guards=[] &&
    e.op.kind=PauliFrameUpdate && e.op.sites=[])
    |> exactly_one "unconditional selector evaluation" in
  check "selector service reads the joint pair before deciding the branch"
    (records selector.op.reads=final_pair joint);
  let frame=events |> List.filter(fun e -> e.guards=[] && e.op.kind=PauliFrameUpdate &&
    e.op.sites<>[])
    |> exactly_one "unconditional-scope adaptive frame" in
  check "T X-measurement final pair controls the actual data Z frame"
    (records frame.op.reads=final_pair terminal &&
      keys frame.op.sites=List.map(fun q -> "data",q)(Code.logical_support code Code.PZ 0) &&
      List.for_all(fun s -> s.spauli=Some PaZ) frame.op.sites);
  let yalloc=events |> List.filter(fun e -> e.guards<>[] &&
    e.op.kind=RequestAncilla(Lit code.n)) |> exactly_one "guarded encoded-Y allocation" in
  let yport=keys yalloc.op.sites in
  check "the actual Y correction uses a distinct full physical code block"
    (List.length yport=code.n && List.for_all(fun k -> not(List.mem k port)) yport);
  check "encoded Y growth names exactly its actual allocated physical block"
    (List.exists(fun e -> e.guards=yalloc.guards && e.op.kind=Route &&
      List.exists(fun k -> List.mem k yport) (keys e.op.sites) &&
      List.exists(fun k -> not(List.mem k yport)) (keys e.op.sites)) events);
  let yrelease=release_for yport |> exactly_one "encoded-Y output release" in
  check "current conservative T/Y lifetime overlap is retained"
    (yrelease.guards=yalloc.guards && at yalloc.op<at (List.hd output_release).op &&
      at yrelease.op=at (List.hd output_release).op);
  let bits=Ssa_check.check_bits sys [] in
  let anc=Ssa_check.check_ancillas sys [] in
  let requested=Ssa_check.check_requests sys [] in
  let declared=Ssa_check.check_declared sys [] in
  let schedule=Ssa_check.check_schedule sys in
  check "existing OCaml structural diagnostics pass on the complete emitted file"
    (bits.b_ok && anc.a_ok && requested.r_ok && declared.d_ok && schedule.s_ok);
  let prefix_inversions=inversions(indexed(before_guard events)) in
  check "serialized parent extractions remove the pre-Guard chronology inversion"
    (prefix_inversions=[]);
  List.iter(fun(i,j,from_at,to_at) ->
    Printf.printf "chronology gap: adjacent syntax occurrences %d@%d -> %d@%d\n"
      i from_at j to_at) prefix_inversions;
  Printf.printf "complete injection: %d QEC spine nodes, %d contextual op occurrences, %d before Guard\n"
    (List.length(target_spine target.body)) (List.length events)
    (List.length(before_guard events));
  Printf.printf "diagnostics only: bits=%b allocation=%b requests=%b declared=%b schedule=%b\n"
    bits.b_ok anc.a_ok requested.r_ok declared.d_ok schedule.s_ok;
  List.iter print_endline (bits.b_notes @ anc.a_notes @ requested.r_notes @
    declared.d_notes @ schedule.s_notes);
  List.iteri(fun i e -> match e.op.kind with
    | RequestMagic _ | IdleExtract _ ->
        Printf.printf "occurrence %d guard-depth=%d: %s\n" i (List.length e.guards)
          (Sys_ast.op_line e.op)
    | ReleaseAncilla _ when keys e.op.sites=port || keys e.op.sites=workspace ->
        Printf.printf "occurrence %d guard-depth=%d release @%d: %s\n" i
          (List.length e.guards) (at e.op) (String.concat "," (List.map site_pretty e.op.sites))
    | _ -> ()) events;
  boundaries

let write path content =
  let out=open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out content)
let export target sys events boundaries sys_path lean_path =
  write sys_path ("# Complete public Ppmc.rot_to_ppm -> Rules1 -> Rules2: positive T about Z(data0).\n" ^
    "# Guard and IdleExtract are preserved; this is not a strict resource certificate.\n" ^
    Sys_ast.render sys);
  let namespace="FormalRV.Examples.CompilerExport.InjectionSource" in
  let artifact=Lean_export.artifact ~namespace ~source ~target ~qec_text:(Qec_print.render target) in
  let closing="\nend " ^ namespace ^ "\n" in
  check "production exporter namespace ending" (String.ends_with ~suffix:closing artifact);
  let prefix=String.sub artifact 0 (String.length artifact-String.length closing) in
  let origin={source with prog_body=Some(Qppm_ast.Rot rotation)} in
  let source_spine=target_spine target.body in
  let preparation_source=indexed source_spine |> List.filter_map(function
    | i,Qec_ast.Stmt(Qec_ast.Alloc(ALogical,b)) ->
        (match List.nth_opt source_spine (i+1) with
         | Some(Qec_ast.Stmt(Qec_ast.Magic(MTState,Lit 1,Some b'))) when b=b' -> Some i
         | _ -> None)
    | _ -> None) |> exactly_one "unconditional source preparation pair" in
  let magic_index,magic=indexed events |> List.filter(fun(_,e) ->
    e.guards=[] && e.op.kind=RequestMagic 0) |> exactly_one "actual T delivery index" in
  let allocation_index=indexed events |> List.filter_map(fun(i,e) ->
    if e.guards=[] && e.op.kind=RequestAncilla(Lit code.n) &&
      keys e.op.sites=keys magic.op.sites then Some i else None)
    |> exactly_one "actual T allocation index" in
  check "actual preparation operations are adjacent at the exported boundary"
    (allocation_index+1=magic_index);
  write lean_path (prefix ^
    "\n/- The exact descriptor passed to public Ppmc.rot_to_ppm; no general Prog proof. -/\n" ^
    "def rotationInput : FormalRV.QParamQEC.Syntax.SourceFile :=\n  " ^
    Lean_export.serialize_source origin ^
    "\n\ndef sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=\n  " ^
    Lean_export.render(Lean_export.code_block code) ^
    "\n\n/- Counts from Ppmc helpers; source c[] is empty and generated records use m[]. -/\n" ^
    Printf.sprintf "def reservedAncillaSlots : Nat := %d\ndef generatedRecordSlots : Nat := %d\n"
      (Ppmc.rot_anc_slots rotation) (Ppmc.rot_rec_slots rotation) ^
    Printf.sprintf "def ancillaBase : Nat := %d\ndef recordBase : Nat := %d\n"
      (value [] (of_gexpr ancilla_base)) (value [] (of_gexpr record_base)) ^
    Printf.sprintf "\ndef preparationSourceStart : Nat := %d\n"
      preparation_source ^
    Printf.sprintf "def preparationOperationStart : Nat := %d\n" allocation_index ^
    "\n/- Actual merge spine indices and contextual syntax ranges through their split.\n" ^
    "These are observed boundaries, not source-correctness or scheduling proofs. -/\n" ^
    "def surgeryBoundaries : List (Nat × Nat × Nat) := " ^
    Lean_export.render(Lean_export.list (fun(a,b,c) ->
      Lean_export.tuple [Lean_export.nat a;Lean_export.nat b;Lean_export.nat c]) boundaries) ^
    "\n\n/- Syntax traversal only: the pre-Guard segment includes IdleExtract and is not strict-supported. -/\n" ^
    Printf.sprintf "def beforeGuardOperationCount : Nat := %d\n"
      (List.length(before_guard events)) ^ closing)

let () =
  let target=(Rules1.compile code source).Rules1.file in
  let sys=Rules2.compile ~m:machine ~factory:(Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;"output_qubits",code.n;"workspace_qubits",2*code.n;"gates",0;"decoders",0;"classical_data_bandwidth",0;"qubit_routing_bandwidth",0]) code target in
  let events=materialized sys in
  let boundaries=verify target sys events in
  if Array.length Sys.argv=4 && Sys.argv.(1)="--write-fixture" then
    export target sys events boundaries Sys.argv.(2) Sys.argv.(3)
