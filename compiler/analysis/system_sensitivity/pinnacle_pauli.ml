(* Webster--Smith--Cohen (2511.15989v1), II.2.2: bridge the cyclic
   seed gadgets first, then merge same-site X pairs, Z pairs, and the
   remaining X/Z pair. Parallel edges and loops remain physical edges.
   The resulting ideal instrument is checked separately from distance,
   circuit fault tolerance, decoding, and the paper's timing claims. *)
open Formalrv_compile
module A = Surgery_algebra
module C = Pinnacle_code

type component = { sector : string; shift : int; gadget : C.seed_gadget }
type t = { family : Pinnacle.code; logical : Code.oper; components : component list;
           contraction : int array; gadget : C.seed_gadget }

let oper_of_pauli n p =
  let sites=List.filter_map(fun q->match Surgery_generator.letter_at p q with
    | None->None | Some axis->Some(q,A.code_pauli axis)) (List.init n Fun.id) in
  let canonical=A.of_oper n {Code.negative=false;sites} in
  let delta=(p.A.e-canonical.A.e) land 3 in
  if delta land 1<>0 then invalid_arg "Pinnacle Pauli is not Hermitian";
  {Code.negative=delta=2;sites}

let logical_target (code:Code.block) (logical:Code.oper) =
  let ops=List.map(fun(q,p)->(match p with Code.PX->Qppm_ast.X|Code.PY->Qppm_ast.Y|Code.PZ->Qppm_ast.Z),q)logical.sites in
  let target=A.product_of_rows code.n code ops in
  if logical.negative then target.A.e<-(target.A.e+2) land 3;
  target

let same_on_codespace (code:Code.block) left right =
  let delta=A.copy left in A.mul_into delta right;
  let row=oper_of_pauli code.n delta in
  let rank,positive=Code.symplectic_analysis code.n (row::code.stabs) in
  positive && rank=code.n-code.k

(* Expensive expansion search is per published seed, not per logical
   product. A cyclic permutation transports the checked graph exactly. *)
let cache : ((int*string),C.seed_gadget) Hashtbl.t = Hashtbl.create 12
let codes : (int,Code.block) Hashtbl.t = Hashtbl.create 3
let packed_code ~blocks c =
  if c<>Pinnacle.code c.Pinnacle.distance then invalid_arg "Pinnacle family differs from Table I";
  let base=match Hashtbl.find_opt codes c.distance with Some b->b
    | None->let b=C.make c in Hashtbl.add codes c.distance b;b in
  let lift rows=List.init blocks(fun i->List.map(C.shifted_operator(i*c.n))rows) |> List.concat in
  if blocks=1 then base else {base with name=base.name^"Packed"^string_of_int blocks;
    n=blocks*c.n;k=blocks*c.k;stabs=lift base.stabs;log_x=lift base.log_x;log_z=lift base.log_z}

let shifted_gadget c code sector seed shift =
  let base=match Hashtbl.find_opt cache (c.Pinnacle.distance,sector) with
    | Some g->g
    | None->let g=C.make_seed_gadget c code seed in C.check_seed_gadget g;
        Hashtbl.add cache (c.distance,sector) g;g in
  let shifted=C.cyclic_shift c shift seed in
  let vertices,base_edges=C.seed_graph code shifted in
  let index=Hashtbl.create(Array.length vertices) in
  Array.iteri(fun v q->Hashtbl.add index q v)vertices;
  let perm v=let q=base.vertices.(v) in
    Hashtbl.find index (c.lift*(q/c.lift)+(q mod c.lift+shift) mod c.lift) in
  let extra=List.map(fun(a,b)->let a=perm a and b=perm b in min a b,max a b)base.extra_edges in
  let g=C.gadget_from_edges code shifted vertices base_edges extra in
  C.check_gadget_algebra g;g

let select c (code:Code.block) logical =
  if List.exists(fun(q,_)->q<0 || q>=code.k)logical.Code.sites then invalid_arg "logical Pauli outside block";
  let canonical=A.of_oper code.Code.k logical in
  let seeds=Option.get(C.sparse_seeds c) and half=code.k/2 in
  ["XL",true,false,seeds.xl;"ZL",false,false,seeds.zl;
   "XR",true,true,seeds.xr;"ZR",false,true,seeds.zr]
  |> List.filter_map(fun(sector,x_axis,right,seed)->
    let bits=if x_axis then canonical.A.x else canonical.A.z in
    let mask=List.fold_left(fun m i->if A.get bits (i+(if right then half else 0)) then m lor (1 lsl i) else m)0(List.init half Fun.id) in
    match C.sector_representative c code ~x_axis ~right ~mask with
    | None->None | Some(shift,_)->Some{sector;shift;gadget=shifted_gadget c code sector seed shift})

let construct family (code:Code.block) logical (components:component list) =
  if components=[] then invalid_arg "identity Pauli needs no measurement gadget";
  let width=Array.length(List.hd components).gadget.vertices in
  let total=width*List.length components in
  let original=Array.of_list(List.concat_map(fun (c:component)->Array.to_list c.gadget.vertex_data)components) in
  let origins=Array.map(fun(op:Code.oper)->fst(List.hd op.sites))original in
  let parents=Array.init total Fun.id in
  let rec root v=if parents.(v)=v then v else root parents.(v) in
  let join a b=parents.(root b)<-root a in
  (* Pair same-axis occurrences before merging the remaining X and Z. *)
  for q=0 to code.n-1 do
    let occurrences p=List.init total Fun.id |> List.filter(fun v->Code.letter_at original.(v) q=Some p) in
    let rec pairs=function a::b::rest->join a b;pairs rest|rest->rest in
    match pairs(occurrences Code.PX),pairs(occurrences Code.PZ) with
    | [a],[b]->join a b | _->()
  done;
  let roots=List.init total Fun.id |> List.map root |> List.sort_uniq compare in
  let indices=Hashtbl.create(List.length roots) in List.iteri(fun i r->Hashtbl.add indices r i)roots;
  let contraction=Array.init total(fun v->Hashtbl.find indices(root v)) in
  let vertices=Array.of_list(List.map(fun r->origins.(r))roots) in
  let vertex_data=Array.init(Array.length vertices)(fun v->
    let p=A.mk code.n in Array.iteri(fun j op->if contraction.(j)=v then A.mul_into p(A.of_oper code.n op))original;
    p.A.e<-A.popcount_and p.A.x p.A.z land 3;oper_of_pauli code.n p) in
  let uncontracted=List.mapi(fun i (c:component)->List.map(fun(a,b)->a+i*width,b+i*width)c.gadget.edges)components |> List.concat in
  let bridges=List.init(List.length components-1)(fun i->List.init width(fun v->i*width+v,(i+1)*width+v)) |> List.concat in
  let edges=List.map(fun(a,b)->contraction.(a),contraction.(b))(uncontracted@bridges) in
  let edge_count=List.length edges in
  let base_edges=List.mapi(fun i (c:component)->List.map(fun(j,(a,b))->j,(contraction.(i*width+a),contraction.(i*width+b)))c.gadget.base_edges)components |> List.concat in
  let parent_checks=List.mapi(fun j(op:Code.oper)->
    let offset=ref 0 in
    let added=List.concat_map(fun (c:component)->let here= !offset in offset:=here+List.length c.gadget.edges;
      List.mapi(fun e (check,_)->e,check)c.gadget.base_edges |> List.filter_map(fun(e,check)->
        if j=check then Some(code.n+here+e,Code.PZ) else None))components in
    {op with sites=op.sites@added})code.stabs in
  let incidence=List.init(Array.length vertices)(fun v->A.bits_of edge_count
    (List.mapi(fun e(a,b)->e,(a=v)<>(b=v))edges |> List.filter_map(fun(e,yes)->if yes then Some e else None))) in
  let seed_product=A.mk code.n in Array.iter(fun op->A.mul_into seed_product(A.of_oper code.n op))vertex_data;
  let target=logical_target code logical in
  if not(same_on_codespace code seed_product target) then begin
    seed_product.A.e<-(seed_product.A.e+2) land 3;
    if not(same_on_codespace code seed_product target) then failwith "cyclic seeds have wrong logical class";
    vertex_data.(0)<-{vertex_data.(0) with negative=not vertex_data.(0).negative}
  end;
  let seed=oper_of_pauli code.n seed_product in
  let vertex_checks=List.mapi(fun v row->let op=vertex_data.(v) in
    {op with sites=op.sites@List.map(fun e->code.n+e,Code.PX)(A.ones edge_count row)})incidence in
  let gauge_checks=List.map(fun row->Code.uniform Code.PZ(List.map((+)code.n)(A.ones edge_count row)))(A.null_space edge_count incidence) in
  let gadget={C.code;seed;vertices;vertex_data;base_edges;extra_edges=[];edges;parent_checks;vertex_checks;gauge_checks;
    data_qubits=code.n+edge_count;
    physical_qubits=code.n+edge_count+List.length parent_checks+Array.length vertices+List.length gauge_checks} in
  {family;logical;components;contraction;gadget}

(* Contiguous active blocks are packed in the paper's L-then-R basis.
   No undeclared cross-gap memory transport is synthesized. *)
let make_packed ~blocks c (logical:Code.oper) =
  if blocks<1 then invalid_arg "Pinnacle needs a positive processing block count";
  ignore(packed_code ~blocks:1 c);
  if List.exists(fun(q,_)->q<0 || q>=blocks*c.Pinnacle.k)logical.sites then
    invalid_arg "Pinnacle packed logical index out of range";
  let sites=List.map fst logical.sites in
  if List.length sites<>List.length(List.sort_uniq compare sites) then
    invalid_arg "Pinnacle logical Pauli repeats a site";
  let base=packed_code ~blocks:1 c and code=packed_code ~blocks c in
  let components=List.init blocks(fun i->
    let local={Code.negative=false;sites=List.filter_map(fun(q,p)->if q/c.k=i then Some(q mod c.k,p)else None)logical.sites} in
    if local.sites=[] then invalid_arg "Pinnacle packed bridge requires each intervening block to be active";
    select c base local |> List.map(fun (component:component)->
      if blocks=1 then component else
      let seed=C.shifted_operator(i*c.n) component.gadget.seed in
      let vertices,base_edges=C.seed_graph code seed in
      let gadget=C.gadget_from_edges code seed vertices base_edges component.gadget.extra_edges in
      {component with sector=Printf.sprintf "B%d%s" i component.sector;gadget})) |> List.concat in
  construct c code logical components

let make c logical=make_packed ~blocks:1 c logical

(* Exact finite lower bound for cuts in a chain of h>=1 components.
   A perfect matching contributes at least |a-b| crossing edges when
   adjacent components contain a and b cut vertices. Dynamic programming
   minimizes this lower bound for each total cut size, without sampling. *)
let chain_cut_bounds ~width ~components =
  if width<1 || components<1 then invalid_arg "Pinnacle cut dimensions";
  let infinity=max_int/4 in
  let dp=ref(Array.make_matrix (width+1)(width+1)infinity) in
  for a=0 to width do (!dp).(a).(a)<-min a(width-a) done;
  for count=2 to components do
    let next=Array.make_matrix(count*width+1)(width+1)infinity in
    Array.iteri(fun total endings->Array.iteri(fun last cost->
      if cost<infinity then for a=0 to width do
        let candidate=cost+min a(width-a)+abs(last-a) in
        next.(total+a).(a)<-min next.(total+a).(a)candidate
      done)endings)!dp;
    dp:=next
  done;
  Array.map(Array.fold_left min infinity)!dp

let check_component_expansion family (component:component) =
  let g=component.gadget in
  let offset=(List.hd g.seed.sites |> fst)/family.Pinnacle.n*family.n in
  let local_seed=C.shifted_operator(-offset)g.seed in
  if List.exists(fun(q,_)->q<0 || q>=family.n)local_seed.sites then
    invalid_arg "Pinnacle seed crosses its processing block";
  let seeds=Option.get(C.sparse_seeds family) in
  let name,seed=match List.find_opt(fun(_,seed)->C.cyclic_shift family component.shift seed=local_seed)
    ["XL",seeds.xl;"ZL",seeds.zl;"XR",seeds.xr;"ZR",seeds.zr] with
    | Some x->x|None->invalid_arg "Pinnacle component is not its declared cyclic seed" in
  let base=match Hashtbl.find_opt cache(family.distance,name) with Some g->g
    | None->shifted_gadget family (packed_code ~blocks:1 family)name seed 0 in
  let indices=Hashtbl.create(Array.length base.vertices) in
  Array.iteri(fun i q->Hashtbl.add indices q i)base.vertices;
  let inverse q=let q=q-offset in family.lift*(q/family.lift)+
    (q mod family.lift+family.lift-component.shift)mod family.lift in
  let permutation=Array.map(fun q->match Hashtbl.find_opt indices(inverse q) with
    | Some v->v|None->invalid_arg "Pinnacle expansion transport has a missing vertex")g.vertices in
  if List.length(List.sort_uniq compare(Array.to_list permutation))<>Array.length base.vertices then
    invalid_arg "Pinnacle expansion transport is not bijective";
  let normalize(a,b)=min a b,max a b in
  let transported=List.map(fun(a,b)->normalize(permutation.(a),permutation.(b)))g.edges |> List.sort compare in
  if transported<>List.sort compare(List.map normalize base.edges) then
    invalid_arg "Pinnacle expansion transport changed graph edges"

let check t =
  let g=t.gadget in
  ignore(packed_code ~blocks:1 t.family);
  if g.code.n mod t.family.n<>0 || g.code<>packed_code ~blocks:(g.code.n/t.family.n) t.family then
    invalid_arg "Pinnacle measurement uses a different parent code or logical packing";
  if List.length t.components>4*(g.code.n/t.family.n) || t.components=[] then invalid_arg "Pinnacle Pauli component count";
  List.iter(fun (c:component)->C.check_gadget_algebra c.gadget;
    if c.gadget.code<>g.code then invalid_arg "Pinnacle Pauli component code mismatch";
    check_component_expansion t.family c)t.components;
  let expected=construct t.family g.code t.logical t.components in
  if expected<>t then invalid_arg "Pinnacle Pauli contraction descriptor mismatch";
  if not(same_on_codespace g.code (A.of_oper g.code.n g.seed)(logical_target g.code t.logical)) then
    invalid_arg "Pinnacle Pauli logical parity mismatch";
  C.check_measurement_algebra g;
  C.check_split_frame g (C.split_frame g);
  let width=Array.length(List.hd t.components).gadget.vertices in
  let total=width*List.length t.components in
  Array.iteri(fun size lower->
    if lower<min t.family.distance(min size(total-size)) then
      invalid_arg "Pinnacle chain fails distance-thresholded expansion")
    (chain_cut_bounds ~width ~components:(List.length t.components))

let measurement ~name ~rounds t =
  check t;
  let unit_=C.seed_measurement ~name ~rounds t.gadget in
  let checked_rows=C.check_seed_measurement ~rounds t.gadget unit_ in
  unit_,checked_rows

(* A supplied allocation binds distinct source-register cells to distinct
   logical labels of the packed GB blocks. This checks the allocation, not
   whether its codespace/state preparation is provided by the paper's engine. *)
type operand_placement = { register : Qppm_ast.preg; index : int; logical : int }

let lower_measp_placed ~name ~rounds ~physical_base ~blocks ~placement family ast =
  let open Qppm_ast in
  let factors,destination=match ast with MeasP(factors,destination)->factors,destination
    | _->invalid_arg "Pinnacle lower_measp requires an existing MeasP AST node" in
  let literal e=match Gexpr.fold(Gexpr.of_gexpr e) with Gexpr.Lit n->n
    | _->invalid_arg "Pinnacle physical measurement requires grounded logical operands" in
  if physical_base<0 || blocks<1 then invalid_arg "invalid Pinnacle physical allocation";
  let logical_width=Gexpr.checked_mul blocks family.Pinnacle.k in
  ignore(Gexpr.checked_add physical_base (Gexpr.checked_mul blocks family.n));
  let keys=List.map(fun p->p.register,p.index)placement
  and labels=List.map(fun p->p.logical)placement in
  if List.length keys<>List.length(List.sort_uniq compare keys) then
    invalid_arg "Pinnacle placement repeats a source register cell";
  if List.length labels<>List.length(List.sort_uniq compare labels) then
    invalid_arg "Pinnacle placement aliases distinct source register cells";
  if List.exists(fun p->p.index<0 || p.logical<0 || p.logical>=logical_width)placement then
    invalid_arg "Pinnacle placement is outside its declared logical allocation";
  let logical={Code.negative=false;sites=List.map(fun factor->
    if factor.sel<>None then invalid_arg "Pinnacle record-selected measurement is not lowered";
    let index=literal factor.qubit in
    let placed=match List.find_opt(fun p->p.register=factor.reg && p.index=index)placement with
      | Some p->p.logical | None->invalid_arg "Pinnacle operand has no explicit placement" in
    placed,A.code_pauli factor.kind)factors} in
  let result_index=Gexpr.fold(Gexpr.of_gexpr destination.cidx) in
  (match result_index with Gexpr.Lit n when n<0->invalid_arg "negative Pinnacle source record index"|_->());
  let t=make_packed ~blocks family logical in
  let unit_,checked=measurement ~name ~rounds t in
  let open Sysc_ir in
  let q=function QD(Gexpr.Lit i)->QD(Gexpr.Lit(physical_base+i))|x->x in
  let rec relocate=function
    | Seq(a,b)->Seq(relocate a,relocate b)
    | For(v,lo,hi,p)->For(v,lo,hi,relocate p)
    | IDef("pinnacle_result",_,_)->Skip
    | Op(G1(g,a))->Op(G1(g,q a))
    | Op(G2(g,a,b))->Op(G2(g,q a,q b))
    | Op(Meas(b,a,d))->Op(Meas(b,q a,d))
    | Op(Frame(bs,sites))->Op(Frame(bs,List.map(fun(a,p)->q a,p)sites))
    | Op(Parity(v,n,m,bs,BI("pinnacle_result",Gexpr.Lit 0,Gexpr.Lit 1),bits))->
        Op(Parity(v,n,m,bs,BS(destination.creg,result_index),bits))
    | (Skip|Def _|IDef _|Op(Decode _)) as p->p
    | _->invalid_arg "unexpected operation in checked Pinnacle unit relocation" in
  t,{unit_ with ubody=relocate unit_.ubody;
    uformals=List.sort_uniq compare(Sysc_ir.expr_vars result_index)},checked

(* Compatibility adapter: data cells in one contiguous allocation only.
   Symbolic destination indices retain their exact C/M register and become
   explicit helper formals; they are not grounded at an arbitrary record. *)
let lower_measp ~name ~rounds ~logical_base ~physical_base ~blocks family ast =
  if logical_base<0 then invalid_arg "negative Pinnacle logical allocation base";
  let placement=List.init (Gexpr.checked_mul blocks family.Pinnacle.k)(fun logical->
    {register=Qppm_ast.Q;index=Gexpr.checked_add logical_base logical;logical}) in
  lower_measp_placed ~name ~rounds ~physical_base ~blocks ~placement family ast

(* A structural inventory of the entire parsed stage. Each source node is
   visited once, including unreachable declarations and both parameter arms.
   It is not an execution count or a physical compilation. Calls retain their
   actual arguments/maps; no representative trip substitutes for a loop. *)
type measurement_site =
  { owner : string; ordinal : int; context : string list;
    factors : Qppm_ast.pfactor list; destination : Qppm_ast.csite;
    requirements : string list }
type call_site =
  { caller : string; call_ordinal : int; call_context : string list;
    callee : string; arguments : Gexpr.gexpr list; map : Qppm_ast.map_expr }
type measurement_frontier =
  { measurements : measurement_site list; calls : call_site list;
    nodes : (string * int) list; reachable_units : string list;
    missing_callees : string list }

let measurement_frontier (file:Qppm_ast.qppm_file) =
  let open Qppm_ast in
  (match duplicate_gadget file.gadgets with
   | Some name->invalid_arg("Pinnacle frontier has duplicate gadget "^name)|None->());
  if List.exists(fun g->g.gname="program")file.gadgets then
    invalid_arg "Pinnacle frontier gadget uses reserved report unit name program";
  let measurements=ref [] and calls=ref [] and counts=Hashtbl.create 24 in
  let bump kind=Hashtbl.replace counts kind (1+Option.value ~default:0(Hashtbl.find_opt counts kind)) in
  let record s=creg_pretty s.creg^"["^Prog.pretty s.cidx^"]" in
  let literal e=try match Gexpr.fold(Gexpr.of_gexpr e) with Gexpr.Lit n when n>=0->true|_->false
    with Gexpr.Refused _->false in
  let walk owner body =
    let rec go ordinal = function
      | []->()
      | (p,context)::rest->
        let next children=go (ordinal+1)(children@rest) in
        let under text child=child,context@[text] in
        match p with
        | Nop->bump "Nop";next []
        | App(a,b)->bump "App";next[a,context;b,context]
        | ForRange(v,lo,hi,b)->bump "ForRange";
            next[under(Pass_ir.loop_head Pass_ir.Asc v lo hi)b]
        | ForRangeH(v,lo,hi,b)->bump "ForRangeH";
            next[under(Pass_ir.loop_head Pass_ir.Head v lo hi)b]
        | ForRangeDown(v,hi,b)->bump "ForRangeDown";
            next[under(Pass_ir.loop_head Pass_ir.Desc v (Gexpr.Lit 0) hi)b]
        | Ite(pred,a,b)->bump "Ite";
            next[under("if "^Prog.pred_of pred)a;under("else "^Prog.pred_of pred)b]
        | Cond(s,b)->bump "Cond";next[under("when "^record s)b]
        | CondNot(s,b)->bump "CondNot";next[under("when !"^record s)b]
        | Embed(e,b)->bump "Embed";next[under("embed "^Prog.pretty e)b]
        | Call(callee,arguments,map)->bump "Call";
            calls:={caller=owner;call_ordinal=ordinal;call_context=context;callee;arguments;map}::!calls;
            next []
        | MeasP(factors,destination)->bump "MeasP";
            let requirement yes text=if yes then[text]else[] in
            let cells=List.map(fun f->f.reg,(try Gexpr.fold(Gexpr.of_gexpr f.qubit)
              with Gexpr.Refused _->f.qubit))factors in
            let requirements=
              requirement(List.exists(fun f->not(literal f.qubit))factors) "symbolic-logical-operands"
              @ requirement(List.exists(fun f->f.sel<>None)factors) "record-selected-factors"
              @ requirement(List.length cells<>List.length(List.sort_uniq compare cells)) "repeated-source-operand"
              @ requirement(List.exists(fun f->f.reg=Q)factors) "data-placement-not-supplied"
              @ requirement(List.exists(fun f->f.reg=Anc)factors) "ancilla-engine-placement-not-supplied"
              @ (try ignore(Gexpr.of_gexpr destination.cidx);[] with Gexpr.Refused _->["record-destination-has-no-index-image"])
              @ requirement(factors=[]) "identity-measurement-not-lowered" in
            measurements:={owner;ordinal;context;factors;destination;requirements}::!measurements;
            next []
        | ParityC _->bump "ParityC";next []
        | Meas _->bump "Meas";next []
        | PrepMagic(YPlus,_)->bump "PrepYPlus";next []
        | PrepMagic(TState,_)->bump "PrepT";next []
        | PrepMagic(CczState,_)->bump "PrepCCZ";next []
        | PrepMagic(AutoCczState,_)->bump "PrepAutoCCZ";next []
        | PpmRot _->bump "PpmRot";next []
        | FrameP _->bump "FrameP";next []
        | FrameC _->bump "FrameC";next []
        | Gate _->bump "Gate";next []
        | Rot _->bump "Rot";next [] in
    go 0 [body,[]] in
  List.iter(fun g->walk g.gname g.gbody)file.gadgets;
  Option.iter(walk "program")file.prog_body;
  let calls=List.rev !calls in
  let rec closure seen = function
    | []->List.sort_uniq compare seen
    | name::rest when List.mem name seen->closure seen rest
    | name::rest->let children=List.filter_map(fun c->if c.caller=name then Some c.callee else None)calls in
        closure(name::seen)(children@rest) in
  let reachable_units=closure [] (if file.prog_body=None then[]else["program"]) in
  let missing_callees=List.filter(fun name->name<>"program" && find_gadget file name=None)reachable_units in
  {measurements=List.rev !measurements;calls;
   nodes=Hashtbl.fold(fun k n acc->(k,n)::acc)counts[] |> List.sort compare;
   reachable_units;missing_callees}
