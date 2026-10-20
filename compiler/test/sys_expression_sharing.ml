open Formalrv_compile
open Gexpr
open Sys_ast

let check name result = if not result then failwith name
let totals={t_data=Lit 100;t_anc=Lit 100;t_c=Lit 100;t_syn=Lit 100}
let file body={mhdr=[];mblock=[];sblock=[];params=["x";"y";"rv_text0";"trips"];
  witness=[];gadgets=[{gname="f";gformals=["a";"b";"c"];gspan=Lit 0;
    gbody=Skip;gtotals=totals}];body;ftotals=totals}

(* A literal execution oracle checks every numeric instruction field and the
   actual time shift, independently of the sharing implementation. *)
let trace enabled env body =
  let rec walk env shift = function
    | Skip->[]
    | Seq(a,b)->walk env shift a @ walk env shift b
    | Guard(bs,b)->if enabled && List.for_all(fun band->idx_eval env band.rlen>0)bs
        then map_indices(fun e->Lit(idx_eval env e))(Guard(bs,Skip)) :: walk env shift b else []
    | ForRange(v,l,h,p,b)->
        let l=idx_eval env l and h=idx_eval env h and p=idx_eval env p in
        List.init(max 0 (h-l))(fun i->walk (fun n->if n=v then l+i else env n)
          (shift+i*p)b) |> List.concat
    | p->let p=map_indices(fun e->Lit(idx_eval env e))p in
        [match p with
        | Op op->Op{op with at=Lit(shift+idx_eval env op.at)}
        | Call(n,args,t)->Call(n,args,Lit(shift+idx_eval env t))
        | _->assert false] in
  walk env 0 body

(* Call arguments are an implementation detail; compare the executed body and
   reservation duration with independent lexical call environments instead. *)
let call_trace global file =
  let rec walk env shift = function
    | Case(sel,arms)->(match List.assoc_opt(idx_eval env sel)arms with
        | Some b->walk env shift b | None->[])
    | Skip->[]
    | Seq(a,b)->walk env shift a @ walk env shift b
    | ForRange(v,l,h,p,b)->
        let lo=idx_eval env l and hi=idx_eval env h and period=idx_eval env p in
        List.init(max 0 (hi-lo))(fun i->walk(fun n->if n=v then lo+i else env n)
          (shift+i*period)b) |> List.concat
    | Call(name,args,at)->
        let gadget=List.find(fun g->g.gname=name)file.gadgets in
        let values=List.combine gadget.gformals (List.map(idx_eval env)args) in
        let local n=match List.assoc_opt n values with Some value->value|None->global n in
        let start=shift+idx_eval env at in
        (name,start,idx_eval local gadget.gspan)::walk local start gadget.gbody
    | Op op->["operation",shift+idx_eval env op.at,0]
    | Guard _ | GuardNot _->failwith "unexpected guard in call oracle" in
  walk global 0 file.body

let () =
  let x=Var "x" and y=Var "y" in
  let rec grow depth e=if depth=0 then e else grow(depth-1)(Add(e,Sub(e,y))) in
  let e=grow 5 x in
  let q={sreg=RAnc;sidx=e;shi=Some(Add(e,Lit 1));spauli=Some PaZ} in
  let band={rreg=CSeam;rbase=e;rlen=Add(e,Lit 1)} in
  let op=Op(mk(DecodeSyndromeInput(e,Add(e,Lit 1))) ~at:e ~sites:[q]
    ~work:[q] ~consumes:[q] ~reads:[band] ~writes:[band]) in
  let repeated=seq_all[op;op;op;Call("f",[e;e;e],e)] in
  let original=file(seq_all[repeated;
    ForRange("j",Lit 1,Lit 3,Lit 17,map_indices(subst_idx ["x",Var "j"])repeated);
    ForRange("i",Lit 0,Var "trips",Lit 19,Guard([band],repeated));
    Guard([band],repeated)]) in
  let compact f=Sys_expression_sharing.compact ~minimum_size:8 f in
  let changed=compact original in
  for a=0 to 4 do for b=0 to 4 do for trips=0 to 3 do
    List.iter(fun enabled->
      let env=function "x"->a|"y"->b|"trips"->trips|"rv_text0"->7|s->failwith s in
      check "literal instruction fields/order/timestamps changed"
        (trace enabled env original.body=trace enabled env changed.body)) [false;true]
  done done done;
  check "totals changed" (changed.ftotals=original.ftotals);
  let rec binders=function
    | Seq(a,b)->binders a @ binders b
    | ForRange(v,_,_,_,b)->v::binders b
    | Guard(_,b)->binders b | _->[] in
  let names=binders changed.body in
  check "no expression selected" (List.length names>2);
  check "fresh name captured existing parameter" (not(List.mem "rv_text0" names));
  let shadowed=file(ForRange("x",Lit 0,Lit 2,Lit 0,repeated)) in
  check "shadowing must be refused before replacements" (try ignore(compact shadowed);false
    with Sys_scope.Invalid _->true);
  check "nondeterministic output" (Sys_ast.render changed=Sys_ast.render(compact original));
  (* Large symbolic expressions remain compact when serialized. *)
  let huge=grow 11 x in
  let raw=file(seq_all(List.init 100(fun _->Op(mk(Gate1q "H") ~at:huge)))) in
  let packed=Sys_expression_sharing.compact raw in
  let before=String.length(Sys_ast.render raw) and after=String.length(Sys_ast.render packed) in
  check "sharing did not reduce repeated expression text" (after*5<before);
  let overlapping=file(seq_all(List.init 8(fun _->Op(mk(Gate1q "H") ~at:(grow 20 x))))) in
  let bounded=Sys_expression_sharing.compact ~minimum_size:8 ~max_bindings:8 overlapping in
  check "sharing budget spent on redundant outer expressions"
    (String.length(Sys_ast.render bounded)<20000);
  let early=List.init 30(fun n->let small=Add(grow 3 x,Lit n) in
    Op(mk(Gate1q "H") ~at:(Add(small,small)))) in
  let late=file(seq_all(early @ [Op(mk(Gate1q "H") ~at:(grow 20 x))])) in
  let limited=Sys_expression_sharing.compact ~minimum_size:8 ~max_bindings:8 late in
  check "late large expression starved by the regional sharing budget"
    (String.length(Sys_ast.render limited)<20000);
  check "adaptive threshold changed the late expression's value"
    (trace true (fun _->2) late.body=trace true (fun _->2) limited.body);
  let rec clone=function
    | Add(a,b)->Add(clone a,clone b)|Sub(a,b)->Sub(clone a,clone b)
    | Var n->Var(String.sub n 0 (String.length n))|e->e in
  let copies=file(seq_all(List.init 10(fun _->Op(mk(Gate1q "H") ~at:(clone huge))))) in
  let copies=Sys_expression_sharing.compact copies in
  check "equal syntax from distinct lowering paths was not shared"
    (String.length(Sys_ast.render copies)<after);
  (* A skipped region must never acquire eager reads from its body. *)
  let lazy_file=file(ForRange("empty",Lit 0,Lit 0,Lit 0,repeated)) in
  check "empty-loop laziness" (trace true (fun _->failwith "eager read") (compact lazy_file).body=[]);
  let lazy_file=file(Guard([{band with rbase=Lit 0;rlen=Lit 1}],repeated)) in
  check "guard laziness" (trace false (fun _->failwith "eager read") (compact lazy_file).body=[]);
  let gadget={gname="relative";gformals=[];gspan=e;gbody=repeated;gtotals=totals} in
  let excluded=Sys_expression_sharing.compact ~minimum_size:8 ~exclude:["relative"]
    {original with gadgets=gadget::original.gadgets} in
  check "relative-coordinate helper changed" ((List.hd excluded.gadgets).gbody==repeated);
  let span=Add(huge,Lit 100) in
  let leaf={gname="leaf";gformals=["x"];gspan=span;
    gbody=Op(mk(Gate1q "H") ~at:huge);gtotals=totals} in
  let wrapper={gname="wrapper";gformals=["x"];gspan=Add(span,Lit 20);
    gbody=ForRange("j",Lit 0,Lit 2,Lit 10,
      Call("leaf",[Add(Var "x",Var "j")],Lit 0));gtotals=totals} in
  let calls={raw with gadgets=[leaf;wrapper];body=Call("wrapper",[Var "x"],Lit 7)} in
  let packed_calls=Sys_expression_sharing.compact calls in
  check "large header span was not lifted"
    (List.for_all(fun g->List.length g.gformals=2)packed_calls.gadgets);
  for a=2 to 4 do for b=0 to 2 do
    let env=function "x"->a|"y"->b|"rv_text0"->7|"trips"->2|s->failwith s in
    check "call reservation or execution changed"
      (call_trace env calls=call_trace env packed_calls)
  done done;
  (* x belongs to the callee's global environment but the caller shadows it.
     Moving that expression to the call site would silently change its value. *)
  let global_leaf={leaf with gformals=[]} in
  let shadow_wrapper={wrapper with gspan=Lit 100;gbody=Call("leaf",[],Lit 0)} in
  let capture={calls with gadgets=[global_leaf;shadow_wrapper];
    body=Call("wrapper",[Lit 99],Lit 0)} in
  let protected=Sys_expression_sharing.compact capture in
  check "callee-global span captured by caller formal"
    ((List.hd protected.gadgets).gformals=[] &&
     call_trace (fun _->2) capture=call_trace (fun _->2) protected);
  let disabled=Sys_expression_sharing.compact ~max_bindings:0 calls in
  check "disabled sharing changed signatures" (List.map(fun g->g.gformals)disabled.gadgets=
    List.map(fun g->g.gformals)calls.gadgets);
  List.iter(fun frame->
    let dependent={leaf with gformals=[frame];gspan=subst_idx ["x",Var frame] span;gbody=Skip} in
    let original={raw with gadgets=[dependent];body=Call("leaf",[Lit 0],Lit 0)} in
    let result=Sys_expression_sharing.compact original in
    check "relocated frame dependency moved into caller"
      ((List.hd result.gadgets).gformals=[frame]))
    ["rv_pabase";Qec_ast.syn_base_formal;Qec_ast.rec_base_formal];
  Printf.printf "expression sharing: 200 literal comparisons, scope/laziness controls; %d -> %d bytes\n%!" before after
