open Gexpr
open Qec_ast

let band lo width = {lo; hi=fold(Add(lo,width))}

type measurement_protocol =
  { target : ltarget; rounds : idx; parent_width : idx; reserved : idx
  ; outcome_width : idx; commuting : bool; merged_type : string }

let measurement_protocol ~code ~commuting target =
  let k = List.length target in
  let rounds = Lit (Code.rounds code) in
  let _, parents = distinct_block_slots ~separate_logical_scopes:true target in
  let parent_width = Code.syndrome_width code in
  let width = fold(Mul(parents,Lit parent_width)) in
  (* Actual bands deduplicate parent blocks; reservation remains operand-independent
     when aliasing is symbolic. Unused reserved gaps are not allocations. Check the
     literal product too: a wrapped upper bound can be smaller than the actual band. *)
  let reserved = match fold parents with Lit _ -> width
    | _ -> Lit(checked_mul k parent_width) in
  let outcome_width = Lit(checked_mul 2 (Code.rounds code)) in
  {target;rounds;parent_width=width;reserved;outcome_width;commuting;
   merged_type=Code.merged_type_name code k}

let measurement_protocol_for_families ~code_of ~commuting target =
  let rounds=Lit(Qec_families.rounds code_of target) in
  let _,checks=Qec_families.weighted_slots code_of target in
  let width=fold(Mul(rounds,checks)) in
  let reserved=match fold checks with Lit _ -> width | _ ->
    Lit(checked_mul (match rounds with Lit n->n|_->assert false)
      (List.fold_left(fun n f->checked_add n (Code.check_count(code_of f.lfam))) 0 target)) in
  {target;rounds;parent_width=width;reserved;outcome_width=fold(Mul(Lit 2,rounds));
   commuting;merged_type=Qec_families.merged_name(List.length target)}

let measurement_resources p : Resource_frame.t =
  {syndrome=p.reserved;physical=fold(Add(Add(Lit 1,p.outcome_width),p.reserved));
   logical=Lit 0;records=p.outcome_width}

type measurement =
  { protocol : measurement_protocol; finish : Resource_frame.t; merged : merged_blk
  ; syndrome : band; parent : band; destination : Qppm_ast.csite }

let place_measurement ~(start:Resource_frame.t) ~block_name ~destination protocol =
  let helper = band start.physical (Lit 1) in
  let checks = band helper.hi protocol.outcome_width in
  let outcome = band start.records protocol.outcome_width in
  let finish = Resource_frame.advance ~start (measurement_resources protocol) in
  {protocol;finish;destination;syndrome=band start.syndrome protocol.parent_width;
   parent=band checks.hi protocol.parent_width;
   merged={mty=protocol.merged_type;
     mname=block_name;manc=helper;
     mcheck_anc=checks;mout=outcome;mcommuting=protocol.commuting}}

let measurement_finish p = p.finish

let measurement_binding ~depth p =
  p.destination,SelBits(CRec,{lo=fold(Sub(p.merged.mout.hi,Lit 2));hi=p.merged.mout.hi},depth)

let measurement_body p =
  let m = p.merged in
  let target = p.protocol.target and rounds = p.protocol.rounds in
  let extraction =
    {eblk={fam=m.mname;blk=Lit 0;log=Lit 0};edst=p.syndrome;
     eblocks=List.length target;eanc=Some p.parent;eparents=Some target; ephase = None} in
  let inner = seq_all [Stmt(MergeOp(target,Some m));
    Stmt(Extract(rounds,Some extraction));Stmt(Decode(rounds,Some(CSyn,p.syndrome)));
    Stmt(Decode(rounds,Some(CRec,m.mout)));
    Stmt(Split(Some{sblk=m.mname;yields=target}))] in
  seq_all [Stmt(Alloc(APhys,m.manc));Stmt(PrepPlus m.manc);
    Stmt(Alloc(APhys,m.mcheck_anc));inner]

type preparation =
  { start : Resource_frame.t; species : Qppm_ast.magic_species
  ; destination : band; bindings : (idx * idx) list }

let preparation ~(start:Resource_frame.t) ~source species =
  let width = match species with Qppm_ast.CczState -> 3 | TState | YPlus -> 1 in
  (* Advance one block at a time, preserving the compiler's existing expression
     shape as well as CCZ's ordered, individually addressable logical ports. *)
  let rec ports i next =
    if i=width then [],next else
    let src = if i=0 then fold source else fold(Add(source,Lit i)) in
    let rest,finish = ports (i+1) (fold(Add(next,Lit 1))) in
    (src,next)::rest,finish in
  let bindings,finish = ports 0 start.logical in
  {start;species;bindings;destination={lo=start.logical;hi=finish}}

let preparation_finish p : Resource_frame.t = {p.start with logical=p.destination.hi}
let preparation_bindings p = p.bindings

let preparation_body p =
  let state = match p.species with
    | Qppm_ast.TState -> Magic(MTState,Lit 1,Some p.destination)
    | CczState -> Magic(MCczState,Lit 1,Some p.destination)
    | YPlus -> PrepState(PSYPlus,p.destination) in
  seq_all [Stmt(Alloc(ALogical,p.destination));Stmt state]
