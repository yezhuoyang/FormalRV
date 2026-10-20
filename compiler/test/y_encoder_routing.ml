open Formalrv_compile
open Gexpr
open Sys_ast

let check name ok = if not ok then failwith ("Y encoder routing: " ^ name)
let machine = {Rules2.default_machine with reset_ns=3;gate1q_ns=5;gate2q_ns=7;
  measure_ns=11;route_latency_ns=13;decoder_latency_ns=17}
let value env e = idx_eval (fun name -> List.assoc name env) e
let rec events ?(gadgets=[]) ?(depth=0) env shift = function
  | Case(sel,arms) -> (match List.assoc_opt (value env sel) arms with
      | Some b -> events ~gadgets ~depth env shift b | None -> [])
  | Skip -> []
  | Op op ->
      let site s={s with sidx=Lit(value env s.sidx);
        shi=Option.map (fun h -> Lit(value env h)) s.shi} in
      [{op with at=Lit(shift+value env op.at);sites=List.map site op.sites}]
  | Seq(a,b) -> events ~gadgets ~depth env shift a @ events ~gadgets ~depth env shift b
  | ForRange(v,lo,hi,period,body) ->
      let first=value env lo and last=value env hi and period=value env period in
      List.init (max 0 (last-first)) (fun j ->
        events ~gadgets ~depth ((v,first+j)::env) (shift+j*period) body) |> List.concat
  | Call(name,args,start) ->
      if depth>=16 then failwith "local Y encoder test call depth";
      let gadget=List.find (fun g -> g.gname=name) gadgets in
      let local=List.combine gadget.gformals (List.map (value env) args) in
      events ~gadgets ~depth:(depth+1) (local @ env) (shift+value env start) gadget.gbody
  | Guard _ | GuardNot _ -> failwith "local Y encoder test encountered an unresolved guard"

let routes_before_cnots m ops =
  let rec go routes = function
    | [] -> true
    | op::rest ->
        let covered = if op.kind<>Gate2q "CNOT" then true else
          List.length op.sites=2 && List.hd op.sites<>List.nth op.sites 1 &&
          List.exists (fun route ->
            value [] route.at+m.Rules2.route_latency_ns<=value [] op.at &&
            List.for_all (fun q -> List.mem q route.sites) op.sites) routes in
        covered && go (if op.kind=Route then op::routes else routes) rest
  in go [] ops

let round_cost m code =
  List.fold_left (fun total row ->
    let read_x=Code.uniform_kind row<>Some Code.PZ in
    total + m.Rules2.reset_ns + m.route_latency_ns + m.measure_ns +
      List.length row.Code.sites*m.gate2q_ns +
      (if read_x then m.gate1q_ns else 0) +
      (if row.negative then m.gate1q_ns else 0)) 0 code.Code.stabs

let preparation band = Qec_ast.seq_all
  [Qec_ast.Stmt(Qec_ast.Alloc(Qec_ast.ALogical,band));
   Qec_ast.Stmt(Qec_ast.PrepState(Qec_ast.PSYPlus,Qec_ast.PFresh band))]

let local m code =
  let ctx=Rules2.ctx2_of ~m code in
  ctx.Rules2.pa_next <- Lit 17;
  ctx.Rules2.t <- Lit 41;
  let body=Rules2.lower ctx (preparation {lo=Lit 4;hi=Lit 5}) in
  ctx,events [] 0 body

let encoder_cost m code =
  List.fold_left (fun (time,cnots) -> function
    | Css_prep.Cnot _ -> time+m.Rules2.gate2q_ns,cnots+1
    | _ -> time+m.Rules2.gate1q_ns,cnots) (0,0) (Css_prep.y_plus code)

let check_code code =
  let ctx,ops=local machine code in
  let gate_cost,cnots=encoder_cost machine code in
  check (code.Code.name ^ ": actual encoder has a CNOT") (cnots>0);
  check (code.name ^ ": each CNOT has an immediately preceding completed covering route")
    (routes_before_cnots machine ops);
  let all_routes=cnots+Code.rounds code*Code.check_count code in
  check "one route per encoder CNOT and per actual stabilizer check"
    (List.length(List.filter (fun op -> op.kind=Route) ops)=all_routes);
  let old_end=41+machine.reset_ns+gate_cost+
    Code.rounds code*round_cost machine code+
    machine.decoder_latency_ns in
  check "endpoint increases by exactly encoder CNOT count times route latency"
    (value [] ctx.Rules2.t=old_end+cnots*machine.route_latency_ns);
  List.iter (fun op -> if op.kind=Route && List.for_all (fun s -> s.sreg=RAncPatch) op.sites then List.iter (fun site ->
    check "route remains inside the actual nonzero allocated code block"
      (site.sreg=RAncPatch && value [] site.sidx>=17 && value [] site.sidx<17+code.n)) op.sites) ops;
  let slower={machine with route_latency_ns=31} in
  let later,later_ops=local slower code in
  check "machine routing latency changes the full preparation endpoint"
    (value [] later.Rules2.t-value [] ctx.Rules2.t=all_routes*18);
  let quantum xs=List.filter_map (fun op -> match op.kind with
    | Gate1q _ | Gate2q _ -> Some(op.kind,op.sites) | _ -> None) xs in
  check "routing timing preserves the existing encoder quantum word"
    (quantum ops=quantum later_ops);
  check "dropped route mutation is detected"
    (not(routes_before_cnots machine (List.filter(fun op -> op.kind<>Route) ops)));
  check "early CNOT mutation is detected"
    (not(routes_before_cnots machine (List.map(fun op -> if op.kind=Gate2q "CNOT"
      then {op with at=Sub(op.at,Lit 1)} else op) ops)));
  check "wrong routed endpoint mutation is detected"
    (not(routes_before_cnots machine (List.map(fun op -> if op.kind=Route
      then {op with sites=[site_at RAncPatch (Lit 999);List.hd op.sites]} else op) ops)));
  check "no opaque protection opcode is emitted"
    (List.for_all (fun op -> match op.kind with IdleExtract _ -> false | _ -> true) ops);
  let measurements=List.filter(fun op -> match op.kind with Measure _ -> true | _ -> false) ops in
  let last_measure=List.hd(List.rev measurements) in
  let decode=List.find(fun op -> match op.kind with DecodeSyndrome _ -> true | _ -> false) ops in
  check "preparation decode starts after the complete growth window"
    (value [] decode.at=value [] (Rules2.op_end machine last_measure));
  check "preparation final endpoint charges decoder once"
    (value [] ctx.Rules2.t=value [] (Rules2.op_end machine decode));
  let released=Rules2.release_at_last_use machine (seq_all(List.map(fun op -> Op op) ops))
    |> events [] 0 in
  let release=List.find(fun op -> match op.kind with
    | ReleaseAncilla n -> value [] n=code.n | _ -> false) released in
  let last_use=List.fold_left(fun finish op ->
    if List.exists(fun s -> s.sreg=RAncPatch && value [] s.sidx>=17 &&
      value [] s.sidx<17+code.n) op.sites then
      max finish (value [] (Rules2.op_end machine op)) else finish) 0 ops in
  check (Printf.sprintf "prepared output releases after its last physical use (%d >= %d)"
    (value [] release.at) last_use) (value [] release.at>=last_use);
  Printf.printf "%s: %d encoder CNOT routes, endpoint +%d ns\n" code.name cnots
    (cnots*machine.route_latency_ns)

let check_loop () =
  let code=Code.steane in
  let ctx=Rules2.ctx2_of ~m:machine code in
  ctx.Rules2.pa_next <- Lit 17;
  let band : Qec_ast.band={lo=Var "i";hi=Add(Var "i",Lit 1)} in
  let body=Rules2.lower ctx (Qec_ast.ForRange("i",Lit 2,Lit 4,preparation band)) in
  let ops=events [] 0 body in
  check "nonzero-lower-bound loop retains covering routes" (routes_before_cnots machine ops);
  let allocations=List.filter_map (fun op -> match op.kind with
    | RequestAncilla n when value [] n=code.n -> Some(value [] (List.hd op.sites).sidx) | _ -> None) ops in
  check "loop route and gate operands relocate with distinct code-block allocations"
    (allocations=[17;17+code.n+Code.rounds code*Code.check_count code]);
  List.iteri (fun j first ->
    let routed_sites=List.filter(fun op -> op.kind=Route &&
      let q=value [] (List.hd op.sites).sidx in q>=first && q<first+code.n) ops in
    let _,cnots=encoder_cost machine code in
    check ("trip " ^ string_of_int(j+2) ^ " keeps every route in its relocated block")
      (List.length routed_sites=cnots && List.for_all(fun op -> List.for_all(fun s ->
        let q=value [] s.sidx in q>=first && q<first+code.n) op.sites) routed_sites)) allocations

let check_calls () =
  let code=Code.steane in
  let leaf : Qppm_ast.gadget={gname="prepareY";gparams=["slot"];
    gbody=Qppm_ast.PrepMagic(Qppm_ast.YPlus,Var "slot")} in
  let source={Qppm_ast.empty_file with gadgets=[leaf];prog_qubits=Some(Lit 1);
    prog_bits=Some(Lit 0);prog_body=Some(Qppm_ast.App(
      Qppm_ast.PrepMagic(Qppm_ast.YPlus,Lit 7),
      Qppm_ast.ForRange("i",Lit 2,Lit 4,
        Qppm_ast.Call("prepareY",[Var "i"],Qppm_ast.MapId))))} in
  let target=(Rules1.compile code source).Rules1.file in
  let sys=Rules2.compile ~m:machine code target in
  let g=List.find(fun g -> g.gname="prepareY") sys.gadgets in
  let binding=List.map(fun name -> name,0) g.gformals in
  check "retained preparation gadget preserves route-before-CNOT ordering"
    (routes_before_cnots machine (events ~gadgets:sys.gadgets binding 0 g.gbody));
  let bits=Ssa_check.check_bits sys [] in
  check ("call/loop record SSA: " ^ String.concat "; " bits.b_notes) bits.b_ok;
  let anc=Ssa_check.check_ancillas sys [] in
  check ("call/loop physical allocation SSA: " ^ String.concat "; " anc.a_notes) anc.a_ok;
  let requested=Ssa_check.check_requests sys [] in
  check "all relocated route operands belong to requested allocations" requested.r_ok;
  let declared=Ssa_check.check_declared sys [] in
  check "relocated routes fit declared call/loop physical bounds" declared.d_ok;
  let scheduled=Ssa_check.check_schedule sys in
  check ("full preparation call schedule: " ^ String.concat "; " scheduled.s_notes) scheduled.s_ok;
  let slower={machine with route_latency_ns=31} in
  let later=Rules2.compile ~m:slower code target in
  let later_g=List.find(fun g -> g.gname="prepareY") later.gadgets in
  let _,cnots=encoder_cost machine code in
  check "retained preparation call span includes every extra route latency"
    (value binding later_g.gspan-value binding g.gspan= (cnots+Code.rounds code*Code.check_count code)*18)

let check_reencoding () =
  let code=Code.steane in
  let ctx=Rules2.ctx2_of ~m:machine code in
  let factor : Qec_ast.lfactor={lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  let band : Qec_ast.band={lo=Lit 31;hi=Lit 34} in
  let lowered=Rules2.lower ctx (Qec_ast.seq_all
    [Qec_ast.Stmt(Qec_ast.MeasLogical(factor,band));
     Qec_ast.Stmt(Qec_ast.Decode(Lit 3,Some(Qec_ast.CRec,band)))]) in
  let ops=events [] 0 lowered in
  let requests=List.filter(fun op -> match op.kind with RequestAncilla _ -> true | _ -> false) ops in
  let first=List.hd requests in
  let last_measure=List.hd(List.rev(List.filter(fun op -> match op.kind with Measure _ -> true | _ -> false) ops)) in
  let decodes=List.filter(fun op -> match op.kind with DecodeSyndrome _ -> true | _ -> false) ops in
  check "data re-encoding follows its actual transversal logical read"
    (value [] first.at=List.length(Code.logical_support code Code.PZ 0)*machine.measure_ns);
  check "re-encoding's syndrome decoder waits for all actual code rounds"
    (value [] (List.hd decodes).at=value [] (Rules2.op_end machine last_measure));
  check "source logical decoder follows re-encoding decoder completion"
    (List.length decodes=2 && value [] (List.nth decodes 1).at=
      value [] (Rules2.op_end machine (List.hd decodes)));
  check "full data re-encoding endpoint has both unscaled decoder windows"
    (value [] ctx.Rules2.t=value [] first.at+Code.rounds code*round_cost machine code+
      2*machine.decoder_latency_ns)

let check_symbolic_holds () =
  let cycle=4*machine.gate2q_ns+machine.measure_ns+machine.reset_ns in
  let block=site_at RAnc (Lit 0) in
  let alloc=Op(mk (RequestAncilla(Lit 1)) ~at:(Lit 0) ~sites:[block]) in
  let idle=mk (IdleExtract(Lit 1,Var "rounds")) ~at:(Lit 3) ~sites:[block] in
  let body=Seq(alloc,Op idle) in
  let completion=Rules2.completion_bound machine (fun _ _ -> None) body |> Option.get in
  let released=Rules2.release_at_last_use machine body in
  List.iter(fun rounds ->
    let env=["rounds",rounds] in
    let expected=3+max 1 rounds*cycle in
    check "symbolic and zero-round extraction endpoints agree with Lean's max-one rule"
      (value env completion=expected && value env (Rules2.op_end machine idle)=expected);
    let releases=events env 0 released |> List.filter(fun op -> match op.kind with
      | ReleaseAncilla _ -> true | _ -> false) in
    check "symbolic last-use release waits for full extraction"
      (List.length releases=1 && value [] (List.hd releases).at=expected)) [0;1;3;9];
  let hold=Rules2.idle_hold_idx machine (Var "i") in
  let bound=Gexpr.bound_over ~v:"i" ~lo:(Lit 0) ~hi:(Lit 5) hold |> Option.get in
  List.iter(fun i -> check "max-one symbolic hold remains conservatively loop-bounded"
    (value ["i",i] hold<=value [] bound)) [0;1;2;3;4];
  let loop=ForRange("i",Lit 2,Lit 5,Lit(5*cycle),
    Op(mk (IdleExtract(Lit 1,Var "i")) ~at:(Lit 0) ~sites:[block])) in
  let bound=Rules2.completion_bound machine (fun _ _ -> None) loop |> Option.get in
  check "loop completion includes last iteration's round-dependent hold"
    (value [] bound=14*cycle)

let () =
  List.iter check_code [Code.rotated_surface 3;Code.rotated_surface 5;Code.steane;Code.two_logical];
  check_loop ();
  check_calls ();
  check_reencoding ();
  check_symbolic_holds ();
  print_endline "Y encoder routing: full growth/decode/release timing, symbolic rounds, loop/call SSA and 12 mutation controls passed"
