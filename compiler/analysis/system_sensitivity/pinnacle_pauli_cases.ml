open Formalrv_compile
module P = Pinnacle_pauli
module C = Pinnacle_code

let require label ok=if not ok then failwith label
let rejects label f=require label (try f();false with Invalid_argument _->true)
let () =
  let distances=if Array.exists((=)"--full")Sys.argv then [10;16;24] else [10] in
  List.iter(fun distance->
    let c=Pinnacle.code distance in
    let h=c.k/2 in
    let logicals=[
      Code.uniform Code.PX [0]; Code.uniform Code.PY [0];
      {Code.negative=true;sites=[0,Code.PY;h,Code.PY]};
      {Code.negative=false;sites=[0,Code.PX;1,Code.PZ;h,Code.PY]};
      Code.uniform Code.PY(List.init c.k Fun.id)] in
    List.iteri(fun i logical->
      let t=P.make c logical in P.check t;
      let components=List.length t.components in
      require "paper same-block gadget and bridge footprint"
        (t.gadget.physical_qubits=2*c.n+components*c.gadget+(components-1)*c.bridge);
      require "at most four cyclic gadgets" (components<=4);
      let bad={t with logical={logical with negative=not logical.negative}} in
      rejects "wrong logical parity sign rejected" (fun()->P.check bad);
      let bad={t with gadget={t.gadget with gauge_checks=List.tl t.gadget.gauge_checks}} in
      rejects "missing cycle check rejected" (fun()->P.check bad);
      let changed_code={t.gadget.code with log_x=List.rev t.gadget.code.log_x} in
      rejects "logical packing corruption rejected" (fun()->P.check{t with gadget={t.gadget with code=changed_code}});
      if i=2 then begin
        let unit_,checked=P.measurement ~name:("GB"^string_of_int c.n^"MixedPauli") ~rounds:2 t in
        require "C2 checked every physical row" (checked=List.length t.gadget.parent_checks+
          List.length t.gadget.vertex_checks+List.length t.gadget.gauge_checks);
        require "full emitted physical protocol" (List.length(Sysc_ir.ops_of unit_.ubody)>0);
        let changed=Array.copy t.contraction in changed.(0)<-(changed.(0)+1)mod Array.length t.gadget.vertices;
        rejects "wrong contraction rejected" (fun()->P.check{t with contraction=changed})
      end;
      Printf.printf "GB%d arbitrary Pauli %d: %d seed gadgets, %d merged vertices, %d edges, %d physical qubits; signed parity, codespace and spectator recovery passed\n%!"
        c.n i components (Array.length t.gadget.vertices)(List.length t.gadget.edges)t.gadget.physical_qubits)logicals;
    let packed=P.make_packed ~blocks:2 c {Code.negative=false;sites=[0,Code.PY;c.k,Code.PY]} in
    P.check packed;
    require "adjacent packed blocks retain all logical spectators" (packed.gadget.code.k=2*c.k);
    require "cross-block footprint uses one chain bridge per adjacent gadget"
      (packed.gadget.physical_qubits=4*c.n+4*c.gadget+3*c.bridge);
    let width=if distance=24 then 26 else distance in
    let bounds=P.chain_cut_bounds ~width ~components:4 in
    require "full expansion one is not incorrectly claimed for a four-component chain"
      (bounds.(2*width)=width);
    require "the distance-thresholded bound covers the middle chain cut"
      (bounds.(2*width)>=distance);
    let parsed=Qppm_parse.parse_file(Printf.sprintf
      "program[q: 1000, c: 100]:\n  measure Y data[7] Y data[%d] -> c[29]\n"(7+h)) in
    let source=Option.get parsed.prog_body in
    let t,unit_,_=P.lower_measp ~name:"MappedMixedPauli" ~rounds:2
      ~logical_base:7 ~physical_base:103 ~blocks:1 c source in
    let physical=Sysc_ir.ops_of unit_.ubody |> List.concat_map Sysc_ir.op_qubits in
    let canonical=C.seed_measurement ~name:"CanonicalMixedPauli" ~rounds:2 t.gadget in
    let expected=Sysc_ir.ops_of canonical.ubody |> List.concat_map Sysc_ir.op_qubits
      |> List.map(function Sysc_ir.QD(Gexpr.Lit q)->Sysc_ir.QD(Gexpr.Lit(q+103))|q->q) in
    require "physical relocation preserves every operation's exact operands" (physical=expected);
    require "all parent operands are relocated inside their explicit physical block"
      (List.for_all(function Sysc_ir.QD(Gexpr.Lit q)->q>=103&&q<103+t.gadget.code.n|_->true)physical);
    require "existing source record identity survives lowering"
      (List.exists(function Sysc_ir.Parity(_,_,_,_,Sysc_ir.BS(Qppm_ast.C,Gexpr.Lit 29),_)->true|_->false)
        (Sysc_ir.ops_of unit_.ubody));
    let open Qppm_ast in
    let destination={creg=M;cidx=Gexpr.Add(Gexpr.Var "record_base",Gexpr.Var "vertex")} in
    let mixed=MeasP([{qubit=Gexpr.Lit 7;kind=Y;reg=Q;sel=None};
      {qubit=Gexpr.Lit 7;kind=Y;reg=Anc;sel=None}],destination) in
    let placement=[{P.register=Q;index=7;logical=0};{P.register=Anc;index=7;logical=h}] in
    let placed,physical,_=P.lower_measp_placed ~name:"ExplicitEnginePlacement" ~rounds:2
      ~physical_base:103 ~blocks:1 ~placement c mixed in
    require "Q and Anc with equal indices remain distinct source cells"
      (placed.logical={Code.negative=false;sites=[0,Code.PY;h,Code.PY]});
    require "symbolic result expression and M register preserved exactly"
      (List.exists(function Sysc_ir.Parity(_,_,_,_,Sysc_ir.BS(M,e),_)->e=destination.cidx|_->false)
        (Sysc_ir.ops_of physical.ubody));
    require "symbolic result variables are explicit unit formals"
      (physical.uformals=["record_base";"vertex"]);
    let bound=Sysc_opt.subst_prog ["record_base",Gexpr.Lit 11;"vertex",Gexpr.Lit 7]physical.ubody in
    require "helper argument named vertex does not capture the parity-family binder"
      (List.exists(function
        | Sysc_ir.Parity("vertex",_,_,[Sysc_ir.BI(_,e,_)],Sysc_ir.BS(M,Gexpr.Lit 18),_)->
            List.mem "vertex" (Sysc_ir.expr_vars e)
        | _->false)(Sysc_ir.ops_of bound));
    require "explicit placement preserves physical rows"
      (List.concat_map Sysc_ir.op_qubits(Sysc_ir.ops_of physical.ubody)=
        List.concat_map Sysc_ir.op_qubits(Sysc_ir.ops_of unit_.ubody));
    let lower placement ast=ignore(P.lower_measp_placed ~name:"RejectedPlacement" ~rounds:2
      ~physical_base:103 ~blocks:1 ~placement c ast) in
    rejects "missing engine placement fails closed" (fun()->lower [List.hd placement] mixed);
    rejects "two source registers cannot alias one physical logical slot" (fun()->
      lower [{P.register=Q;index=7;logical=0};{P.register=Anc;index=7;logical=0}] mixed);
    rejects "duplicate placement source keys fail closed" (fun()->lower (List.hd placement::placement) mixed);
    rejects "placement outside the declared block fails closed" (fun()->
      lower [{P.register=Q;index=7;logical=0};{P.register=Anc;index=7;logical=c.k}] mixed);
    rejects "record-selected factors are not silently measured unconditionally" (fun()->
      lower placement (MeasP([{qubit=Gexpr.Lit 7;kind=Y;reg=Q;sel=Some destination}],destination)));
    rejects "symbolic quantum operands still need a concrete allocation" (fun()->
      lower placement (MeasP([{qubit=Gexpr.Var "q";kind=Y;reg=Q;sel=None}],destination)));
    require "record-band expressions cannot leak into physical destination indices"
      (try lower placement(MeasP([{qubit=Gexpr.Lit 7;kind=Y;reg=Q;sel=None}],
         {destination with cidx=Gexpr.RecBand(Gexpr.Lit 0,Gexpr.Lit 1,Gexpr.Lit 1)}));false
       with Gexpr.Refused _->true);
    Printf.printf "GB%d packed adjacent blocks and parsed MeasP -> physical placement/record adapter passed\n%!" c.n)distances

let () =
  let open Qppm_ast in
  let open Gexpr in
  let destination={creg=C;cidx=Add(Var "cb",Var "i")} in
  let factor={qubit=Var "i";kind=Z;reg=Anc;sel=Some {creg=M;cidx=Var "m"}} in
  let measure=MeasP([factor],destination) in
  let file={empty_file with
    gadgets=[{gname="reachable";gparams=["cb"];gbody=ForRange("i",Lit 0,Lit 8,
      CondNot(destination,App(measure,Call("leaf",[Var "i"],MapShift(Lit 9)))))};
      {gname="leaf";gparams=["i"];gbody=Ite(PIsZero(Var "i"),measure,Nop)};
      {gname="unused";gparams=[];gbody=measure}];
    prog_body=Some(Call("reachable",[Lit 23],MapId))} in
  let frontier=P.measurement_frontier file in
  require "inventory covers every declaration, not one representative call"
    (List.length frontier.measurements=3 && List.length frontier.calls=2);
  require "inventory matches existing independent AST census"
    (List.length frontier.measurements=(census_file file).c_measp);
  require "static reachability is distinguished from all declaration coverage"
    (frontier.reachable_units=["leaf";"program";"reachable"] && frontier.missing_callees=[]);
  let first=List.hd frontier.measurements in
  require "loop and negated source-record context retained" (List.length first.context=2);
  require "selected quantum operand and exact result destination retained"
    (first.factors=[factor] && first.destination=destination);
  require "all independent missing adapter requirements retained"
    (first.requirements=["symbolic-logical-operands";"record-selected-factors";
      "ancilla-engine-placement-not-supplied"]);
  require "call map and actual arguments retained"
    (List.exists(fun(c:P.call_site)->c.callee="leaf" && c.arguments=[Var "i"] && c.map=MapShift(Lit 9))frontier.calls);
  let missing=P.measurement_frontier {file with prog_body=Some(Call("absent",[],MapId))} in
  require "missing reachable callee is explicit" (missing.missing_callees=["absent"]);
  rejects "duplicate source definitions cannot produce a misleading inventory" (fun()->
    ignore(P.measurement_frontier {file with gadgets=List.hd file.gadgets::file.gadgets}));
  Printf.printf "Whole-stage measurement frontier: source controls, call graph, selectors, record registers and missing dependencies passed\n%!"
