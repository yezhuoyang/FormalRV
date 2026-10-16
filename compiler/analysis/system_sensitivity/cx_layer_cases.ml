open Formalrv_compile
open Gexpr
open Qppm_ast
open Cx_layer_profile

let eval env e =
  try Some (Gexpr.idx_eval (fun v -> List.assoc v env) (Gexpr.of_gexpr e))
  with Not_found | Gexpr.Refused _ | Failure _ -> None
let k=Var "k"
let recsite i={creg=M;cidx=i}
let factor ?sel q={qubit=q;kind=Z;reg=Q;sel}
let probe body=disjoint_ppm_loop ~eval ~env:[] ~binder:"k" ~lo:0 ~hi:3 ~body
let require label b=if not b then failwith label

let () =
  require "independent measurement trips" (probe (MeasP([factor k],recsite k))=Some 1160);
  require "shared quantum operand stays serial"
    (probe (MeasP([factor (Lit 0)],recsite k))=None);
  require "shared classical read is allowed"
    (probe (Cond(recsite (Lit 100),MeasP([factor k],recsite k)))=Some 1160);
  require "cross-trip classical feedback stays serial"
    (probe (Cond(recsite (Add(k,Lit 1)),MeasP([factor k],recsite k)))=None);
  require "selector dependency stays serial"
    (probe (MeasP([factor ~sel:(recsite (Add(k,Lit 1))) k],recsite k))=None);
  require "CCZ preparation reserves all three sites"
    (probe (PrepMagic(CczState,k))=None);
  require "disjoint CCZ slots"
    (probe (PrepMagic(CczState,Mul(Lit 3,k)))=Some 1160);
  require "CCZ support expansion refuses native-index overflow"
    (disjoint_ppm_loop ~eval ~env:[] ~binder:"k" ~lo:0 ~hi:1
      ~body:(PrepMagic(CczState,Lit max_int))=None);
  require "unavailable address is never parallelized"
    (probe (MeasP([factor (Add(Var "missing",k))],recsite k))=None);
  require "call requires a separately instantiated support"
    (probe (Call("unknown",[k],MapId))=None);
  require "unsupported call body adds no support memo dependencies"
    (probe_vars (Call("unknown",[Var "varying_address"],MapId))=[]);
  require "dead input branch cannot create a false overlap"
    (probe (Ite(PIsZero(Lit 0),MeasP([factor k],recsite k),
      MeasP([factor (Lit 0)],recsite k)))=Some 1160);
  require "runtime record predicate is not a static mask"
    (probe (Ite(PIsZero(RecBand(k,Add(k,Lit 1),Lit 1)),MeasP([factor k],recsite k),Nop))=None);
  require "selector variables reach memo key"
    (List.mem "selector_base" (probe_vars
      (MeasP([factor ~sel:(recsite (Add(Var "selector_base",k))) k],recsite k))));
  require "negated-guard body variables reach memo key"
    (List.mem "address_base" (probe_vars
      (CondNot(recsite k,MeasP([factor (Add(Var "address_base",k))],recsite k)))));
  require "factory reservoir rounding"
    (Z.equal (factory_batches (Z.of_int 1161)) (Z.of_int 2));
  let translated=MeasP([factor k],{creg=C;cidx=Add(Var "cb",k)}) in
  require "uniform record origin is projected" (not(List.mem "cb" (probe_vars translated)));
  let rule=parallel_rule ~unknown_tables:[] ~eval in
  let logical_rule=logical_parallel_rule ~unknown_tables:[] ~eval in
  let free_body=MeasP([factor(Add(Var "base",k))],recsite k) in
  require "logical zero-price support dependencies are irrelevant"
    (zero_price_logical_body free_body && logical_rule.probe_vars ~binder:"k" free_body=[]);
  require "logical charged CCZ loops retain support admission"
    (not(zero_price_logical_body(PrepMagic(CczState,Mul(Lit 3,k)))) &&
     logical_rule.probe ~env:[] ~binder:"k" ~lo:0 ~hi:3
       ~body:(PrepMagic(CczState,Mul(Lit 3,k)))=Some 1160);
  require "logical unsupported calls are not certified zero-span"
    (not(zero_price_logical_body(Call("unknown",[],MapId))));
  let free_file={empty_file with
    gadgets=[{gname="free";gparams=["base"];
      gbody=ForRange("k",Lit 0,Lit 3,free_body)}];
    prog_body=Some(ForRange("b",Lit 0,Lit 7,Call("free",[Var "b"],MapId)))} in
  let free_run parallel_rule=Layer_walk.run_ppm ~point:[] ~arrays:(fun _ _->None)
    ~parallel_rule ~profile:logical_profile free_file in
  let ordinary=free_run rule and elided=free_run logical_rule in
  require "zero-price probe elision preserves full span and work"
    (Q.equal ordinary.totals.span_ns Q.zero && ordinary.totals=elided.totals &&
     ordinary.stats.calls_computed=7 && elided.stats.calls_computed=1);
  let mixed_file={free_file with prog_body=Some(App(Option.get free_file.prog_body,
    ForRange("k",Lit 0,Lit 3,PrepMagic(CczState,Mul(Lit 3,k)))))} in
  let mixed_run parallel_rule=Layer_walk.run_ppm ~point:[] ~arrays:(fun _ _->None)
    ~parallel_rule ~profile:logical_profile mixed_file in
  require "zero-price elision preserves a charged surrounding circuit"
    ((mixed_run rule).totals=(mixed_run logical_rule).totals);
  let shared=App(MeasP([factor(Var "shared")],recsite k),FrameP[factor k]) in
  require "guaranteed shared operand removes irrelevant address dependencies"
    (rule.probe_vars ~binder:"k" shared=[] &&
     rule.probe ~env:[] ~binder:"k" ~lo:0 ~hi:3 ~body:shared=None);
  let shared_choice=Ite(PIsZero(Var "flag"),shared,FrameP[factor(Var "shared")]) in
  require "both static branches must touch the same operand for the fast path"
    (rule.probe_vars ~binder:"k" shared_choice=[] &&
     rule.probe ~env:[] ~binder:"k" ~lo:0 ~hi:3 ~body:shared_choice=None);
  let optional_shared=Ite(PIsZero(Var "flag"),shared,Nop) in
  require "an absent alternative prevents a false shared-operand certificate"
    (List.mem "flag" (rule.probe_vars ~binder:"k" optional_shared) &&
     rule.probe ~env:["flag",1] ~binder:"k" ~lo:0 ~hi:3 ~body:optional_shared=Some 1160);
  let different_shared=Ite(PIsZero(Var "flag"),FrameP[factor(Var "a")],FrameP[factor(Var "b")]) in
  require "different branch operands are not a syntactic common touch"
    (List.mem "a" (rule.probe_vars ~binder:"k" different_shared) &&
     List.mem "b" (rule.probe_vars ~binder:"k" different_shared));
  require "projected record origin works without an absolute binding"
    (rule.probe ~env:[] ~binder:"k" ~lo:0 ~hi:3 ~body:translated=Some 1160);
  let mixed=App(translated,Cond({creg=C;cidx=Lit 1},Nop)) in
  require "mixed absolute and translated records retain their origin"
    (List.mem "cb" (probe_vars mixed));
  require "mixed-origin conflicts depend on actual cb"
    (rule.probe ~env:["cb",0] ~binder:"k" ~lo:0 ~hi:3 ~body:mixed=None &&
     rule.probe ~env:["cb",100] ~binder:"k" ~lo:0 ~hi:3 ~body:mixed=Some 1160);
  let saturating=MeasP([factor k],{creg=C;cidx=Sub(Var "cb",k)}) in
  require "saturating subtraction cannot be projected"
    (List.mem "cb" (probe_vars saturating));
  require "saturating subtraction retains actual conflicts"
    (rule.probe ~env:["cb",0] ~binder:"k" ~lo:0 ~hi:3 ~body:saturating=None &&
     rule.probe ~env:["cb",100] ~binder:"k" ~lo:0 ~hi:3 ~body:saturating=Some 1160);
  let checked_subtract=MeasP([factor k],
    {creg=C;cidx=Sub(Add(Var "cb",Add(k,Lit 4)),Lit 3)}) in
  require "proved non-saturating additive subtraction projects its origin"
    (not(List.mem "cb" (probe_vars checked_subtract)) &&
     rule.probe ~env:[] ~binder:"k" ~lo:0 ~hi:3 ~body:checked_subtract=Some 1160);
  let possibly_saturating=MeasP([factor k],
    {creg=C;cidx=Sub(Add(Var "cb",Lit 0),k)}) in
  require "failed zero-origin proof conservatively refuses every origin"
    (not(List.mem "cb" (probe_vars possibly_saturating)) &&
     rule.probe ~env:["cb",0] ~binder:"k" ~lo:0 ~hi:3 ~body:possibly_saturating=None &&
     rule.probe ~env:["cb",100] ~binder:"k" ~lo:0 ~hi:3 ~body:possibly_saturating=None);
  let unknown_subtract=MeasP([factor k],
    {creg=C;cidx=Sub(Add(Var "cb",Var "offset"),k)}) in
  require "subtraction proof keeps its non-origin dependencies"
    (List.mem "offset" (probe_vars unknown_subtract) &&
     rule.probe ~env:[] ~binder:"k" ~lo:0 ~hi:3 ~body:unknown_subtract=None);
  let quantum_origin=MeasP([factor(Add(Var "cb",k))],{creg=C;cidx=Add(Var "cb",k)}) in
  require "a quantum use prevents record-origin projection"
    (List.mem "cb" (probe_vars quantum_origin));
  let bounded=parallel_rule ~unknown_tables:["T"] ~eval in
  let table_branch=Ite(PIsZero(Arr("T",Var "table_offset")),
    MeasP([factor k],recsite k),Nop) in
  require "declared unavailable table offsets leave support memo keys"
    (not(List.mem "table_offset" (bounded.probe_vars ~binder:"k" table_branch)));
  require "available table offsets remain dependencies"
    (List.mem "table_offset" (rule.probe_vars ~binder:"k" table_branch));
  require "unavailable table support includes the nonempty branch"
    (bounded.probe ~env:[] ~binder:"k" ~lo:0 ~hi:3 ~body:table_branch=Some 1160);
  let table_conflict=Ite(PIsZero(Arr("T",Var "table_offset")),
    MeasP([factor k],recsite k),MeasP([factor(Lit 0)],recsite k)) in
  require "both unavailable table branches contribute conflicts"
    (bounded.probe ~env:[] ~binder:"k" ~lo:0 ~hi:3 ~body:table_conflict=None);
  let offset_operand=App(table_branch,FrameP[factor(Add(Var "table_offset",k))]) in
  require "nonpredicate uses of a table offset remain dependencies"
    (List.mem "table_offset" (bounded.probe_vars ~binder:"k" offset_operand));
  let gadget body : Prog.gadget_decl =
    {dname="example";dparams=[];dwidth=Lit 8;dcwidth=Lit 0;dbody=body} in
  let source body = {Prog.empty_prog_file with fgadgets=[gadget body]} in
  let gate a b c=Prog.CCCX(Lit a,Lit b,Lit c) in
  let independent=source_dag (source (Prog.CSeq(gate 0 1 2,gate 3 4 5)))
    ~gadget:"example" ~arguments:[] in
  require "independent source gates share a layer" (independent.widths=[2]);
  let bridged=source_dag (source
    (Prog.CSeq(gate 0 1 2,Prog.CSeq(Prog.CCXg(Lit 2,Lit 3),gate 3 4 5))))
    ~gadget:"example" ~arguments:[] in
  require "zero-duration Clifford propagates dependence" (bridged.widths=[1;1]);
  let bad=try ignore(source_dag (source (gate 0 0 1)) ~gadget:"example" ~arguments:[]);false
    with Invalid_argument _ -> true in
  require "source operand alias is refused" bad;
  print_endline "CainXu parallel support and factory contract cases passed";
  if Array.length Sys.argv=2 then begin
    let file=Prog.parse_file (Progc.load_prog Sys.argv.(1)) in
    let ppm_path=Filename.chop_extension Sys.argv.(1)^".qppm" in
    let ppm=Qppm_parse.parse_file(Artifact_io.read_file ppm_path) in
    certify_uma ~source:file ~ppm;
    let small_ripple={ppm with prog_body=Some(Call("relocAdder",[Lit 3;Lit 0;Lit 4],MapId))} in
    let priced=Layer_walk.run_ppm ~point:[] ~arrays:(fun _ _->None)
      ~profile:logical_profile ~gadget_charges:uma_gadget_charges
      ~parallel_rule:logical_rule small_ripple in
    let count name=Option.value ~default:Z.zero(List.assoc_opt name priced.totals.work) in
    require "actual ripple preserves both selected Toffoli representations"
      (Q.equal priced.totals.span_ns(Q.of_int 240_000_000) &&
       Z.equal(count "ccz_requests")(Z.of_int 3) &&
       Z.equal(count "seven_t_toffolis")(Z.of_int 3) &&
       Z.equal(count "unpriced_t_requests")(Z.of_int 21));
    let changed={ppm with gadgets=List.map(fun(g:Qppm_ast.gadget)->
      if g.gname="cuccaroUMA" then {g with gbody=App(g.gbody,FrameP[factor(Lit 100)])} else g)ppm.gadgets} in
    require "UMA correspondence checks full body even with unchanged magic counts"
      (try certify_uma ~source:file ~ppm:changed;false with Invalid_argument _->true);
    let first=qcla_source_dag file ~width:2086 ~log_width:11 ~data_base:0 ~ancilla_base:8346 in
    let second=qcla_source_dag file ~width:2086 ~log_width:11 ~data_base:4173 ~ancilla_base:8346 in
    require "both actual full-program data placements have the same profile" (first.widths=second.widths);
    require "actual full-width source count" (first.toffolis=20758);
    let contiguous=source_dag file ~gadget:"qclaPieceAddC" ~arguments:[2086;11;0;2086;8346] in
    let contiguous_second=source_dag file ~gadget:"qclaPieceAddC" ~arguments:[2086;11;4173;6259;8346] in
    require "actual contiguous QCLA has the same wire DAG" (first.widths=contiguous.widths);
    require "second contiguous QCLA placement has the same wire DAG" (first.widths=contiguous_second.widths);
    let replay=replay_source_dag first in
    let json=`Assoc ["width",`Int 2086;"toffolis",`Int first.toffolis;
      "cliffords",`Int first.cliffords;"layers",`Int(List.length first.widths);
      "widths",`List(List.map (fun w->`Int w) first.widths);
      "factory_batches",`Int replay.factory_batches;"ppm_layers",`Int replay.ppm_layers;
      "consumption_steps",`Int replay.consumption_steps;
      "exact_ns",`String(Q.to_string(source_dag_time_ns first));
      "seconds",`Float replay.seconds] in
    print_endline (Yojson.Safe.pretty_to_string json);
    let _,macros,records=source_contract file in
    let probe name args = match macros ~controls:0 name (List.map (fun i->Lit i) args) with
      | Some(inputs,resolve) ->
          ignore(resolve (List.map (fun e->match e with Lit n->n|_->assert false) inputs))
      | None -> failwith "macro unexpectedly omitted" in
    probe "qclaPieceAddC" [2086;11;0;2086;8346];
    probe "relocAdder" [2086;47631;49717];
    let ripple=source_dag file ~gadget:"relocAdder" ~arguments:[2086;47631;49717] in
    require "actual ripple source counts every UMA invocation" (ripple.uma_calls=2086);
    probe "decodedQROMSegCoh" [10;2048;12519;8346;2086;1;2086;2087;57864;0;0;54834];
    probe "powerProduct" [5;12519;12539];
    let hidden_toffoli={file with Prog.fgadgets=List.map(fun (g:Prog.gadget_decl)->
      if g.dname="decQROMWrite" then {g with dbody=Prog.CCCX(Lit 0,Lit 1,Lit 2)} else g)file.fgadgets} in
    require "a new Toffoli in the skipped lookup suffix is refused"
      (try ignore(source_contract hidden_toffoli);false with Invalid_argument _->true);
    let summaries=List.map (fun m->
      let d=m.source_profile and r=replay_source_dag m.source_profile in
      `Assoc ["name",`String m.macro_name;"arguments",`List(List.map(fun n->`Int n)m.source_arguments);
        "toffolis",`Int d.toffolis;"cliffords",`Int d.cliffords;
        "layers",`Int(List.length d.widths);
        "factory_batches",`Int r.factory_batches;"ppm_layers",`Int r.ppm_layers;
        "exact_ns",`String(Q.to_string(source_dag_time_ns d));"seconds",`Float r.seconds]) (records()) in
    print_endline(Yojson.Safe.pretty_to_string(`List summaries))
  end
