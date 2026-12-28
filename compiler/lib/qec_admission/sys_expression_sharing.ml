(* Exact expression sharing using existing singleton loops. A loop
   e <= v < e+1 with period zero executes its body once with v=e. No time,
   physical operation, call, record or allocation is introduced. Definitions
   stay inside their original loop/guard scope; generated names are fresh. *)
open Gexpr
open Sys_ast

(* Every lexical region is interned before reuse counting. Equal compound
   syntax then shares identity; leaf copies still compare by their values. *)
module Nodes = Gexpr.IndexNodes
module Names = Set.Make(String)
type info = { expression : idx; size : int; symbolic : bool;
  mutable references : int; ordinal : int }

let children = function
  | Lit _ | Var _ | Sum _ | IfLt _ | RecBand _ -> []
  | Arr(_,a) | TableMax(_,a) -> [a]
  | Add(a,b) | Sub(a,b) | Mul(a,b) | Pow(a,b) | Div(a,b) | Mod(a,b) -> [a;b]

let rebuild f original =
  let binary make a b=let x=f a and y=f b in
    if x==a && y==b then original else make x y in
  let unary make a=let x=f a in if x==a then original else make x in
  match original with
  | Add(a,b)->binary(fun x y->Add(x,y))a b
  | Sub(a,b)->binary(fun x y->Sub(x,y))a b
  | Mul(a,b)->binary(fun x y->Mul(x,y))a b
  | Pow(a,b)->binary(fun x y->Pow(x,y))a b
  | Div(a,b)->binary(fun x y->Div(x,y))a b
  | Mod(a,b)->binary(fun x y->Mod(x,y))a b
  | Arr(n,a)->unary(fun x->Arr(n,x))a
  | TableMax(n,a)->unary(fun x->TableMax(n,x))a
  | e->e

(* Distinct lowering paths can build equal expressions with different physical
   identities. Intern exact syntax by integer child IDs before counting reuse.
   This does no arithmetic rewriting or witness evaluation. *)
type syntax = Number of int | Name of string | Binary of int * int * int
  | Lookup of bool * string * int | Summed of string * int * int

let canonical_body body =
  let memo=BoundedIndexMemo.create 256 and interned=Hashtbl.create 256 in
  let rec visit expression=match BoundedIndexMemo.find_opt memo expression with
    | Some result->result
    | None->
        let binary tag make a b=let i,a=visit a and j,b=visit b in
          Binary(tag,i,j),make a b in
        let key,expression'=match expression with
          | Lit n->Number n,expression | Var v->Name v,expression
          | Add(a,b)->binary 0 (fun a b->Add(a,b))a b
          | Sub(a,b)->binary 1 (fun a b->Sub(a,b))a b
          | Mul(a,b)->binary 2 (fun a b->Mul(a,b))a b
          | Pow(a,b)->binary 3 (fun a b->Pow(a,b))a b
          | Div(a,b)->binary 4 (fun a b->Div(a,b))a b
          | Mod(a,b)->binary 5 (fun a b->Mod(a,b))a b
          | Arr(n,a)->let i,a=visit a in Lookup(false,n,i),Arr(n,a)
          | TableMax(n,a)->let i,a=visit a in Lookup(true,n,i),TableMax(n,a)
          | Sum(w,a,b)->let i,a=visit a and j,b=visit b in Summed(w,i,j),Sum(w,a,b)
          | IfLt _|RecBand _->Gexpr.no_index_image expression in
        let result=match Hashtbl.find_opt interned key with
          | Some result->result
          | None->let result=Hashtbl.length interned,expression' in
              Hashtbl.add interned key result;result in
        BoundedIndexMemo.add memo expression result;result in
  map_indices(fun e->snd(visit e))body

(* Visit only expressions evaluated in this lexical region. Inner bodies have
   their own definitions, so a skipped guard/empty loop gains no eager reads. *)
let local_indices visit body =
  let rec walk = function
    | []->()
    | Skip::rest->walk rest
    | Seq(a,b)::rest->walk(a::b::rest)
    | (Op _ | Call _) as p::rest ->
        ignore(map_indices(fun e->visit e;e)p);walk rest
    (* A declared step belongs to its loop's scope: nothing in it is lifted outward. *)
    | ForRange(v,lo,hi,period,_)::rest->
        List.iter visit (if mentions v period then [lo;hi] else [lo;hi;period]);walk rest
    | (Guard(bs,_) | GuardNot(bs,_))::rest->List.iter(fun b->visit b.rbase;visit b.rlen)bs;walk rest
    | Case(sel,_)::rest->visit sel;walk rest in
  walk[body]

let compact ?(minimum_size=64) ?(max_bindings=4096) ?(exclude=[]) file =
  if minimum_size<1 || max_bindings<0 then invalid_arg "expression sharing limits";
  (* Admission prohibits shadowing active scalar names. A definition selected
     from this region may therefore replace the same expression inside nested
     bodies without capturing or changing any of its free variables. *)
  Sys_scope.validate file;
  let names=ref(Names.of_list file.params) and seen=BoundedIndexMemo.create 128 in
  let rec index e = if not(BoundedIndexMemo.mem seen e) then begin
    BoundedIndexMemo.add seen e ();
    (match e with Var name|Arr(name,_)|TableMax(name,_)->
      names:=Names.add name !names | _->());
    List.iter index(children e)
  end in
  let rec body_names=function
    | []->()
    | Skip::rest->body_names rest
    | Seq(a,b)::rest->body_names(a::b::rest)
    | ForRange(v,l,h,p,b)::rest->names:=Names.add v !names;
        List.iter index[l;h;p];body_names(b::rest)
    | (Guard(bs,b) | GuardNot(bs,b))::rest->List.iter(fun x->index x.rbase;index x.rlen)bs;body_names(b::rest)
    | p::rest->ignore(map_indices(fun e->index e;e)p);body_names rest in
  let totals t=List.iter index[t.t_data;t.t_anc;t.t_c;t.t_syn] in
  totals file.ftotals;body_names[file.body];
  Compile_profile.stage "sharing scalar names" (fun ()->
    List.iter(fun g->BoundedIndexMemo.clear seen;
      names:=List.fold_left(fun s n->Names.add n s)!names g.gformals;
      totals g.gtotals;index g.gspan;body_names[g.gbody])file.gadgets);
  let serial=ref 0 in
  let rec fresh()=
    let name="rv_text" ^ string_of_int !serial in incr serial;
    if Names.mem name !names then fresh() else (names:=Names.add name !names;name) in
  (* A gadget header cannot contain a local expression binding. Pass a large
     span as an additional ordinary scalar argument, computed from the original
     formals at each call. The VM still checks the body against this duration.
     Do not lift a callee-global name into a caller that shadows it. Loops cannot
     shadow global parameters after the initial scope admission above. *)
  let spans=Hashtbl.create 32 in
  List.iter(fun g->
    if max_bindings>0 && not(List.mem g.gname exclude) && extraction_role g.gname=None then begin
      let memo=BoundedIndexMemo.create 128 in
      let rec inspect e=match BoundedIndexMemo.find_opt memo e with
        | Some info->info
        | None->
            let n,vars=List.fold_left(fun(n,vars) child->let m,required=inspect child in
              min 1000000000 (n+m),Names.union vars required)
              (1,(match e with Var n->Names.singleton n|_->Names.empty))(children e) in
            BoundedIndexMemo.add memo e (n,vars);n,vars in
      let size,vars=inspect g.gspan in
      (* The text exporter relocates these call arguments after this pass. A
         duration depending on them must still be evaluated in the callee's
         relocated frame, so retain that header instead of moving it outward. *)
      let relocated=Names.of_list ["rv_pabase";Qec_ast.syn_base_formal;Qec_ast.rec_base_formal] in
      if size>=minimum_size && not(Names.is_empty vars) &&
         Names.is_empty(Names.inter vars (Names.inter relocated (Names.of_list g.gformals))) then
        Hashtbl.add spans g.gname (g,Names.diff vars (Names.of_list g.gformals))
    end)file.gadgets;
  let rec check_captures locals=function
    | Seq(a,b)->check_captures locals a;check_captures locals b
    | ForRange(_,_,_,_,b)|Guard(_,b) | GuardNot(_,b)->check_captures locals b
    | Case(_,arms)->List.iter (fun (_,b) -> check_captures locals b) arms
    | Call(name,_,_)->(match Hashtbl.find_opt spans name with
        | Some(_,globals) when not(Names.is_empty(Names.inter locals globals))->Hashtbl.remove spans name
        | _->())
    | _->() in
  List.iter(fun g->check_captures (Names.of_list g.gformals) g.gbody)file.gadgets;
  let lifted=Hashtbl.create 32 in
  List.iter(fun g->if Hashtbl.mem spans g.gname then
    Hashtbl.add lifted g.gname (fresh(),g))file.gadgets;
  let rec calls original=match original with
    | Seq(a,b)->let x=calls a and y=calls b in
        if x==a && y==b then original else Seq(x,y)
    | ForRange(v,l,h,p,b)->let body=calls b in
        if body==b then original else preserve_loop_end original (ForRange(v,l,h,p,body))
    | Guard(bs,b)->let body=calls b in if body==b then original else Guard(bs,body)
    | GuardNot(bs,b)->let body=calls b in if body==b then original else GuardNot(bs,body)
    | Case(sel,arms)->Case(sel,List.map (fun (k,b) -> k,calls b) arms)
    | Call(name,args,at)->(match Hashtbl.find_opt lifted name with
        | None->original
        | Some(_,g)->Call(name,args @ [subst_idx (List.combine g.gformals args) g.gspan],at))
    | _->original in
  let file={file with body=calls file.body;gadgets=List.map(fun g->
    let body=calls g.gbody in match Hashtbl.find_opt lifted g.gname with
    | None->{g with gbody=body}
    | Some(name,_)->{g with gbody=body;gformals=g.gformals @ [name];gspan=Var name})file.gadgets} in
  if Sys.getenv_opt "FORMALRV_PROFILE"=Some "1" then
    Printf.eprintf "Shared system header spans: %d scalar arguments\n%!" (Hashtbl.length lifted);
  let definitions=ref 0 and regions=ref 0 in
  let rec region body =
    (* Parent replacements introduce fresh scalar leaves. Re-intern the child
       region before counting, so lookup never needs a deep syntax comparison. *)
    let body=canonical_body body in
    let region_id= !regions in incr regions;
    let started=Sys.time() in
    let note label=if Sys.getenv_opt "FORMALRV_SHARING_PROFILE"=Some "1" then
      Printf.eprintf "sharing region %d %s cpu=%.3fs\n%!" region_id label (Sys.time()-.started) in
    note "begin";
    let rec inner = function
      | Seq(a,b)->Seq(inner a,inner b)
      | ForRange(v,l,h,p,b) as original->
          preserve_loop_end original (ForRange(v,l,h,p,region b))
      | Guard(bs,b)->Guard(bs,region b)
      | GuardNot(bs,b)->GuardNot(bs,region b)
      | Case(sel,arms)->Case(sel,List.map (fun (k,b) -> k,region b) arms)
      | p->p in
    let table=Nodes.create 128 and ordinal=ref 0 in
    let rec record e = match Nodes.find_opt table e with
      | Some entry->entry.references<-min 1000000 (entry.references+1);entry
      | None->
          let child_info=List.map record (children e) in
          let size=List.fold_left(fun n child->min 1000000000 (n+child.size))1 child_info in
          let symbolic=match e with Var _|Arr _|TableMax _->true
            | _->List.exists(fun child->child.symbolic)child_info in
          let entry={expression=e;size;symbolic;references=1;ordinal= !ordinal} in incr ordinal;
          Nodes.add table e entry;entry in
    local_indices(fun e->ignore(record e))body;
    note (Printf.sprintf "counted %d expressions" (Nodes.length table));
    (* Measure a parent after sharing its children. Ranking only original
       expanded sizes spends the budget on overlapping outer clocks and leaves
       their repeated inner expressions large in every binding definition. *)
    let entries=Nodes.fold(fun _ entry xs->entry::xs)table[] |> List.sort(fun a b->compare a.ordinal b.ordinal) in
    let rec select threshold =
      let cost=Nodes.create 128 in
      let candidates=List.filter(fun entry->
        let size=List.fold_left(fun n e->min 1000000000(n+Nodes.find cost e))1(children entry.expression) in
        let choose=entry.references>=2 && entry.symbolic && size>=threshold in
        Nodes.add cost entry.expression (if choose then 1 else size); choose)entries in
      if List.length candidates<=max_bindings then candidates
      else if threshold>=1000000000 then []
      else select(min 1000000000 (threshold*2)) in
    (* Raise the threshold for the whole region if it exceeds the budget.
       Truncating the dependency walk otherwise leaves late call arguments
       completely unshared after spending every binding on earlier details. *)
    let candidates=if max_bindings=0 then [] else select minimum_size in
    if candidates=[] then inner body else begin
      let selected=Nodes.create 32 in
      List.iter(fun entry->Nodes.add selected entry.expression (fresh()))candidates;
      let ordered=ref [] and visited=Nodes.create 128 in
      let rec order e=if not(Nodes.mem visited e) then begin
        Nodes.add visited e ();List.iter order(children e);
        match Nodes.find_opt selected e with Some name->ordered:=(name,e)::!ordered | None->()
      end in
      List.iter(fun entry->order entry.expression)candidates;
      note (Printf.sprintf "ordered %d bindings" (List.length candidates));
      let memo=Nodes.create 128 in
      let rec replace e=match Nodes.find_opt selected e with
        | Some name->Var name
        | None->match Nodes.find_opt memo e with
          | Some result->result
          | None->let result=rebuild replace e in Nodes.add memo e result;result in
      let bindings=List.rev !ordered |> List.map(fun(name,e)->name,rebuild replace e) in
      note "definitions";
      definitions:= !definitions+List.length bindings;
      let body=map_indices replace body in note "replaced";
      (* Share the enclosing clock before analyzing child regions. Otherwise
         each extraction loop repeatedly analyzes the same large prefix and
         creates its own aliases for it. Child-only expressions remain local. *)
      let body=inner body in note "children";
      List.fold_right(fun(name,e) body->ForRange(name,e,Add(e,Lit 1),Lit 0,body)) bindings body
    end in
  let body=Compile_profile.stage "sharing program" (fun ()->region file.body) in
  let result={file with body;gadgets=List.map(fun g->
    if List.mem g.gname exclude then g else {g with gbody=
      Compile_profile.stage ("sharing "^g.gname) (fun ()->region g.gbody)})file.gadgets} in
  Sys_scope.validate result;
  if Sys.getenv_opt "FORMALRV_PROFILE"=Some "1" then
    Printf.eprintf "Shared system expressions: %d singleton bindings\n%!" !definitions;
  result
