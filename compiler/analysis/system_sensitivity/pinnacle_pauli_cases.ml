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
    Printf.printf "GB%d packed adjacent blocks and parsed MeasP -> physical placement/record adapter passed\n%!" c.n)distances
