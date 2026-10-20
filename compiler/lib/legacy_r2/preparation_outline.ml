(* Share a generated returning preparation only after exact symbolic matching.
   This pass runs after release placement: the caller's return-port releases stay
   outside the new call. No witness evaluation, loop expansion or rescheduling is
   used to select a region. Resource/interface admission is still required. *)
open Gexpr
open Sys_ast

let name = "prepareYReturn"
let formals = ["prep_abase"; "prep_sbase"]

let equal a b = equal_shared a b || Index_equivalence.equal a b
let list_equal f a b = List.length a = List.length b && List.for_all2 f a b
let option_equal f a b = match a,b with
  | None,None -> true | Some a,Some b -> f a b | _ -> false

let site_equal a b = a.sreg=b.sreg && a.spauli=b.spauli &&
  equal a.sidx b.sidx && option_equal equal a.shi b.shi
let band_equal a b = a.rreg=b.rreg && equal a.rbase b.rbase && equal a.rlen b.rlen

let kind_equal a b = match a,b with
  | RequestAncilla a,RequestAncilla b | ReleaseAncilla a,ReleaseAncilla b
  | DecodeSyndrome a,DecodeSyndrome b -> equal a b
  | DecodeSyndromeInput(a,t),DecodeSyndromeInput(b,u)
  | IdleExtract(a,t),IdleExtract(b,u) -> equal a b && equal t u
  | PpmRotate a,PpmRotate b -> a.pneg=b.pneg && equal a.pexp b.pexp &&
      equal a.pmagic b.pmagic && equal a.prounds b.prounds && equal a.pbits b.pbits
  | _ -> a=b

let op_equal a b = kind_equal a.kind b.kind && equal a.at b.at &&
  list_equal site_equal a.sites b.sites && list_equal site_equal a.work b.work &&
  list_equal site_equal a.consumes b.consumes &&
  list_equal band_equal a.reads b.reads && list_equal band_equal a.writes b.writes

(* A recognized nonempty allocation batch may spell its inclusive endpoint as
   base + (offset + size - 1) or (base + offset + size) - 1. These are equal on
   every emitted trip; they are not equal at an arbitrary zero-sized request.
   Ancilla_prepare.allocation checks the complete constructor, including all
   metadata. PreparationAllocationTranslation.lean proves this rebasing law. *)
let allocation_equal left right = match left,right with
  | ForRange(v,l,h,p,Op a),ForRange(w,k,j,q,Op b) when
      v=w && equal l k && equal h j && equal p q && equal a.at b.at ->
      (match Ancilla_prepare.allocation left,Ancilla_prepare.allocation right with
       | Some(present,n,port),Some(other,m,target) ->
           equal present other && equal n m && site_equal port target
       | _ -> false)
  | _ -> false

let rec same a b = match a,b with
  | Skip,Skip -> true
  | Op a,Op b -> op_equal a b
  | Seq(a,b),Seq(c,d) -> same a c && same b d
  | ForRange(v,l,h,p,a),ForRange(w,k,j,q,b) ->
      (v=w && equal l k && equal h j && equal p q && same a b) || allocation_equal
        (ForRange(v,l,h,p,a)) (ForRange(w,k,j,q,b))
  | Guard(xs,a),Guard(ys,b) | GuardNot(xs,a),GuardNot(ys,b) -> list_equal band_equal xs ys && same a b
  | Call(n,x,t),Call(m,y,u) -> n=m && list_equal equal x y && equal t u
  | _ -> false

let spine body =
  let rec go pending acc = match pending with
    | [] -> List.rev acc
    | Seq(a,b)::rest -> go (a::b::rest) acc
    | node::rest -> go rest (node::acc) in
  go [body] []

let sequence nodes = match List.rev nodes with
  | [] -> Skip
  | node::rest -> List.fold_left (fun tail head -> Seq(head,tail)) node rest

(* Infer a candidate coordinate only by removing whole common sum terms.
   The subsequent complete-region comparison checks the proposal independently.
   Refuse residual inner-loop variables before making a caller-scope argument. *)
module Counts = Map.Make(Int)

let difference actual local =
  let actual=fold actual and local=fold local in
  (* Templates normally start at zero. Preserve the caller's shared coordinate
     directly; flattening its complete clock into addends can expand a DAG into
     exponentially many occurrences before the exact region check even starts. *)
  if local=Lit 0 then Some actual else
  (* Most coordinates differ by one literal or one whole local term. Remove it
     without rebuilding the unrelated shared prefix. Apart from saving work,
     retaining that prefix makes the later full-region comparison inexpensive. *)
  let removed=IndexNodes.create 64 in
  let rec remove_whole expression = match IndexNodes.find_opt removed expression with
    | Some result->result
    | None->let result=if equal_shared expression local then Some(Lit 0) else
        match expression,local with
        | Lit a,Lit b when a>=b->Some(Lit(a-b))
        | Add(a,b),_->(match remove_whole b with
            | Some b->Some(add_normalized a b)
            | None->Option.map(fun a->add_normalized a b)(remove_whole a))
        | _->None in
      IndexNodes.add removed expression result;result in
  match remove_whole actual with Some _ as result->result | None->
  (* Keep multiplicities compressed when the same additive child is shared.
     This is exactly the old whole-term cancellation, without materializing
     one list entry per occurrence in the expanded expression tree. *)
  let memo=IndexNodes.create 64 and ids=FoldMemo.create 64 and atoms=Hashtbl.create 64 in
  let atom term = match FoldMemo.find_opt ids term with
    | Some id->id
    | None->let id=Hashtbl.length atoms in
        FoldMemo.add ids term id;Hashtbl.add atoms id term;id in
  let rec terms expression = match IndexNodes.find_opt memo expression with
    | Some summary->summary
    | None->let summary=match expression with
      | Add(a,b)->let an,at=terms a and bn,bt=terms b in
          checked_add an bn,Counts.union(fun _ x y->Some(checked_add x y))at bt
      | Lit n->n,Counts.empty
      | term->0,Counts.singleton(atom term)1 in
      IndexNodes.add memo expression summary;summary in
  let an,at=terms actual and bn,bt=terms local in
  let remove id count items =
    let term=Hashtbl.find atoms id in
    let rest,left=Counts.fold(fun other available (items,left)->
      if left=0 || not(equal term(Hashtbl.find atoms other)) then items,left else
      let removed=min left available in
      (if removed=available then Counts.remove other items else Counts.add other (available-removed) items),
        left-removed)items(items,count) in
    if left=0 then Some rest else None in
  let remaining=Counts.fold(fun id count items->Option.bind items(remove id count))bt(Some at) in
  let rec repeated count term = if count=1 then term else
    let half=repeated(count/2)term in
    let twice=Add(half,half) in if count mod 2=0 then twice else Add(term,twice) in
  if an<bn then None else Option.map(fun rest->
    fold(Counts.fold(fun id count value->
      Add(value,repeated count(Hashtbl.find atoms id)))
      rest(Lit(an-bn))))remaining

let relocate ~shift_clock ~abase ~sbase ~epoch body =
  body |> shift_pa abase
    |> shift_seam_at (fun callee ->
      if canonical_extraction_call callee="surfaceRoundLogicalAncilla" then Some 2 else None) sbase
    |> shift_clock epoch

let coordinates expected actual =
  let rec first_pair select = function
    | [] -> None
    | (left,right)::rest -> match select left right with
      | Some result -> Some result
      | None -> match left,right with
        | Seq(a,b),Seq(c,d) -> first_pair select ((a,c)::(b,d)::rest)
        | ForRange(_,_,_,_,a),ForRange(_,_,_,_,b)
        | Guard(_,a),Guard(_,b) | GuardNot(_,a),GuardNot(_,b) -> first_pair select ((a,b)::rest)
        | _ -> first_pair select rest in
  let start = first_pair (fun a b -> match a,b with
    | Op a,Op b -> difference b.at a.at | _ -> None) [expected,actual] in
  let quantum = first_pair (fun a b -> match a,b with
    | Op {kind=Gate1q _;sites=[a];_},Op {sites=[b];_}
      when a.sreg=RAncPatch -> difference b.sidx a.sidx
    | _ -> None) [expected,actual] in
  let records = first_pair (fun a b -> match a,b with
    | Call(n,[_;_;a],_),Call(m,[_;_;b],_)
      when n="surfaceRoundLogicalAncilla" && m=n -> difference b a
    | _ -> None) [expected,actual] in
  match quantum,records,start with
  | Some a,Some s,Some t -> Some(a,s,t) | _ -> None

let bound_names body =
  let rec go acc = function
    | [] -> acc
    | ForRange(v,_,_,_,b)::rest -> go (v::acc) (b::rest)
    | Seq(a,b)::rest -> go acc (a::b::rest)
    | (Guard(_,b) | GuardNot(_,b))::rest -> go acc (b::rest)
    | _::rest -> go acc rest in
  go [] [body]

let rewrite ~shift_clock ~(template:gadget) body =
  with_physical_fold_cache(fun () -> with_normalization_cache(fun () ->
  with_fold_cache(fun () -> Index_equivalence.with_cache(fun () ->
  let pattern=spine template.gbody in
  let count=List.length pattern and binders=bound_names template.gbody in
  let rec take n acc = function
    | rest when n=0 -> Some(List.rev acc,rest)
    | [] -> None
    | node::rest -> take (n-1) (node::acc) rest in
  let resembles a b = match a,b with
    | ForRange(v,l,h,p,_),ForRange(w,k,j,q,_) ->
        v=w && equal l k && equal h j && equal p q
    | Op {kind=RequestAncilla n;_},Op {kind=RequestAncilla m;_} -> equal n m
    | _ -> false in
  let matches candidate =
    let actual=sequence candidate in
    Option.bind (Compile_profile.stage "preparation coordinates" (fun () ->
      coordinates (sequence pattern) actual)) (fun (a,s,t) ->
      if List.exists (fun binder -> List.exists (mentions binder) [a;s;t]) binders then None
      else let expected=Compile_profile.stage "preparation relocation" (fun () ->
        relocate ~shift_clock ~abase:a ~sbase:s ~epoch:t (sequence pattern)) in
        if Compile_profile.stage "preparation complete comparison" (fun () -> same expected actual)
        then Some(Call(name,[a;s],t)) else begin
          Compile_profile.snapshot "FORMALRV_PREPARATION_MISMATCH" (expected,actual);
          None
        end) in
  let rec walk body =
    let rec scan acc calls = function
      | [] -> sequence (List.rev acc),calls
      | node::rest as nodes ->
        let replacement = if resembles (List.hd pattern) node then
          Option.bind (take count [] nodes) (fun (candidate,tail) ->
            Option.map (fun call -> call,tail) (matches candidate)) else None in
        match replacement with
        | Some(call,tail) -> scan (call::acc) (calls+1) tail
        | None ->
          let child,n = match node with
            | ForRange(v,l,h,p,b) -> let b,n=walk b in ForRange(v,l,h,p,b),n
            | Guard(reads,b) -> let b,n=walk b in Guard(reads,b),n
            | GuardNot(reads,b) -> let b,n=walk b in GuardNot(reads,b),n
            | _ -> node,0 in
          scan (child::acc) (calls+n) rest in
    scan [] 0 (spine body) in
  if count=0 || pattern=[Skip] then invalid_arg "empty preparation template";
  walk body))))

let apply ~shift_clock ~(template:gadget) (file:sys_file) =
  if List.exists (fun g -> g.gname=name) file.gadgets then
    invalid_arg "preparation helper name collides with a source gadget";
  if List.exists (fun formal -> List.mem formal (bound_names template.gbody)) formals then
    invalid_arg "preparation helper formal captures an internal loop binder";
  let rewritten=List.map (fun g ->
    let body,count=rewrite ~shift_clock ~template g.gbody in {g with gbody=body},count) file.gadgets in
  let body,count=rewrite ~shift_clock ~template file.body in
  let count=count+List.fold_left (fun n (_,k) -> n+k) 0 rewritten in
  if count=0 then invalid_arg "no complete preparation region matched the generated template";
  let abase=Var(List.nth formals 0) and sbase=Var(List.nth formals 1) in
  let helper={template with gname=name;gformals=formals;
    gbody=relocate ~shift_clock ~abase ~sbase ~epoch:(Lit 0) template.gbody;
    gtotals={template.gtotals with t_anc=Add(abase,template.gtotals.t_anc);
      t_syn=Add(sbase,template.gtotals.t_syn)}} in
  (* The helper depends only on extraction, so place it after that library and
     before any source caller. Definitions remain acyclic. *)
  let extraction,callers=List.partition (fun g ->
    List.mem g.gname ["surfaceRound";"surfaceRoundLogicalAncilla"]) (List.map fst rewritten) in
  {file with body;gadgets=extraction @ (helper::callers);
    mhdr=file.mhdr @ [Printf.sprintf "# preparation outlining: %d symbolic regions share %s" count name]},count
