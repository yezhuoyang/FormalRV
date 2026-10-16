(* Logical protocol-request cutoff. Reuse the production QPPM preprocessing,
   instruction selection, fusion and destructive-readout passes. Interpretation
   stops before syndrome extraction, allocation and physical services. This is
   a conditional contract model, not an admission or semantic certificate. *)
open Formalrv_compile
open Gexpr
open Layer_walk
module V = Lower_ir

let one tag = {tag;count=Lit 1}
let n tag count = {tag;count=Lit count}
let refuse why = raise (Layer_walk.Refused ("logical protocol cutoff: "^why))

let with_options names f =
  let before=List.map (fun (o:Optional_passes.t)->o,!(o.cell)) Optional_passes.all in
  Fun.protect ~finally:(fun ()->List.iter(fun(o,v)->o.Optional_passes.cell:=v)before)
    (fun () ->
      List.iter(fun(o,_)->o.Optional_passes.cell:=false)before;
      List.iter(fun name -> match Optional_passes.select name with
        | Ok () -> () | Error why -> refuse why)names;
      f ())

let operand_kind = function
  | V.Data(f,_) -> f.Qec_ast.lkind | Port(_,k,_) -> k
  | Unmapped(why,_) | Bad why -> refuse ("unmapped operand: "^why)

(* A fused CX/CZ, paired-target CX, or arbitrary-arity fanout has two
   nondestructive products, one final ancilla readout, and one preparation.
   These are logical protocol stages; physical code support never sets their
   multiplicity. The all-taken guard policy is inherited from Layer_walk. *)
let fused ~own_read =
  [n "joint_ppm" (if own_read then 2 else 3);
   n "logical_readout" (if own_read then 1 else 0);
   n "feedback" 3;one "stabilizer_preparation"]

let leaf ~profile ~own_read leaf =
  let ppm=profile.ppm_leaf in
  let factor i op={Qppm_ast.qubit=Lit i;kind=operand_kind op;reg=Qppm_ast.Q;sel=None} in
  let operands=match leaf with
    | V.Measure r -> r.operands | Rotate r -> r.axis
    | Frame ops | CondFrame(_,ops) | CondFrameNot(_,ops) -> ops
    | Readout r -> [r.operand] | Fused r -> [r.ctrl;r.targ]
    | FusedPair r -> [r.ctrl;r.targ;r.targ2] | Fan r -> [r.ctrl;r.targ]
    | Had r -> [r.targ] | Ccz r -> [r.za;r.zb;r.zc]
    | Refused r -> r.after | Prepare _ | Parity _ -> [] in
  List.iter(fun op->ignore(operand_kind op))operands;
  match leaf with
  | V.Measure {operands=[];_} -> Zero
  | Measure _ -> charges [one "joint_ppm";one "feedback"]
  | Prepare {species;_} -> charges(ppm(Qppm_ast.PrepMagic(species,Lit 0)))
  | Rotate r ->
      charges(ppm(Qppm_ast.PpmRot {pneg=r.neg;paxis=List.mapi factor r.axis;
        pexp=r.exp;pmagic=r.magic;anc_lo=r.anc_lo;anc_hi=r.anc_hi;
        c_lo=r.c_lo;c_hi=r.c_hi}))
  | Frame _ | CondFrame _ | CondFrameNot _ -> charges [one "frame"]
  | Readout {reset;_} -> charges ([one "logical_readout";one "feedback"] @
      if reset then [one "stabilizer_preparation"] else [])
  | Fused _ | FusedPair _ | Fan _ -> charges(fused ~own_read)
  | Had _ -> charges [n "joint_ppm" (if own_read then 3 else 4);
      n "logical_readout" (if own_read then 1 else 0);n "feedback" 4;
      one "stabilizer_preparation"]
  | Ccz _ when !(Optional_passes.autoccz.cell) ->
      (* R1 lower_autoccz reserves both guarded bases of each routing read:
         3 state readouts + 2 alternatives * 6 routing blocks. *)
      charges [one "autoccz";n "joint_ppm" (if own_read then 3 else 6);
        n "logical_readout" (if own_read then 15 else 12);n "feedback" 18]
  | Ccz _ ->
      if List.exists(fun(o:Optional_passes.t)-> !(o.cell))
          Optional_passes.[ccz_twist;batch;parallel_toffoli;uniform_fixups] then
        refuse "CCZ timing completion does not support twist/batch/parallel/uniform fixups";
      charges ([one "ccz";n "joint_ppm" (if own_read then 3 else 6);
        n "logical_readout" (if own_read then 3 else 0);n "feedback" 6] @
        List.concat(List.init 3 (fun _->fused ~own_read)))
  | Parity _ -> charges [one "parity"]
  | Refused r -> refuse r.message

let rec body ~profile ~own_read = function
  | V.Skip | Dead -> Zero
  | Leaf l -> leaf ~profile ~own_read l
  | Seq(a,b) -> Sequence(body ~profile ~own_read a,body ~profile ~own_read b)
  | For(v,a,b,p,_) -> Loop(v,norm a,norm b,par_name v,body ~profile ~own_read p)
  | ForDown(v,b,p,_) -> Loop(v,Lit 0,norm b,par_name v,body ~profile ~own_read p)
  | If(c,a,b) -> Choice(PNonzero c,body ~profile ~own_read a,body ~profile ~own_read b)
  | When(_,p) | WhenNot(_,p) -> body ~profile ~own_read p
  | Call(name,args,_) -> Invoke(name,args)
  | Stop why -> refuse why

(* R1 selects an arbitrary-mask fanout before its loop rule. The chain has a
   narrower selected-trip guard, so using that chain rule for an R1-selected
   paper would silently restore one surgery per target. Reuse R1's source
   recognizer and the existing selected-factor matcher, without allocating or
   expanding any code operations. Empty selections retain R1's protocol cost;
   this is a reproduction of that construction, not a new semantic claim. *)
let rec r1_fanouts ~family_ok ~matched p =
  let walk=r1_fanouts ~family_ok ~matched in
  match p with
  | V.For(v,lo,hi,b,(Qppm_ast.Ite(_,source_body,Qppm_ast.Nop) as src))
      when Lower_fuse.enabled_fan () && Rules1.fanout_target v source_body<>None ->
      (match Lower_fuse.match_fan ~family_ok v lo hi b src with
       | Some (V.Fan _ as fan) -> incr matched; V.Leaf fan
       | _ -> refuse "R1 source fanout did not map to a supported logical-family request")
  | V.Seq(a,b) -> V.Seq(walk a,walk b)
  | For(v,lo,hi,b,src) -> For(v,lo,hi,walk b,src)
  | ForDown(v,hi,b,src) -> ForDown(v,hi,walk b,src)
  | If(g,a,b) -> If(g,walk a,walk b)
  | When(s,b) -> When(s,walk b)
  | WhenNot(s,b) -> WhenNot(s,walk b)
  | Skip | Leaf _ | Dead | Call _ | Stop _ -> p

(* Desugaring erases the H-loop constructor, but R1's fan rule accepts only
   ordinary ForRange. Refuse that unsupported origin instead of accidentally
   attributing an ordinary-loop optimization to the other constructor. *)
let rec check_r1_loop_origins = function
  | Qppm_ast.ForRangeH(v,_,_,Qppm_ast.Ite(_,b,Qppm_ast.Nop))
      when Lower_fuse.enabled_fan () && Rules1.fanout_target v b<>None ->
      refuse "R1 fan-eligible ForRangeH origin is unsupported at the logical cutoff"
  | Qppm_ast.App(a,b) | Ite(_,a,b) -> check_r1_loop_origins a; check_r1_loop_origins b
  | ForRange(_,_,_,b) | ForRangeH(_,_,_,b) | ForRangeDown(_,_,b)
  | Cond(_,b) | CondNot(_,b) | Embed(_,b) -> check_r1_loop_origins b
  | _ -> ()

let run_lower ?trip_limit ?(unknown_tables=[]) ?(parallel_loops=[])
    ?(bindings=[]) ?layout ?(streams=[]) ?source_text
    ~options ~code ~point ~arrays ~profile (source:Qppm_ast.qppm_file) =
  with_options options (fun () ->
    let source,report=Qppm_specialize.apply ~bindings source in
    let source=if Rotation_synthesis.enabled () then fst(Rotation_synthesis.apply source) else source in
    let source=if Grid_layers.enabled () then fst(Grid_layers.apply source) else source in
    let layout=Option.map(Code_layout.specialize report.specialized)layout in
    let old_requires= !Code_layout.requires_source in
    Fun.protect ~finally:(fun()->Code_layout.requires_source:=old_requires) (fun()->
      (match layout,source_text with
      | Some _,Some text ->
          let specs=Requires.of_qppm_text text and formals=Qec_requires.source_formals text in
          Code_layout.requires_source:=Code_layout.requires_hook
            ~gadget_bind:(fun g->List.map(fun(n,v)->n,Lit v)
              (Option.value ~default:[] (List.assoc_opt g report.specialized_calls)))
            ~params:source.params ~formals_of:(fun g->Option.value ~default:[] (List.assoc_opt g formals))
            ~bind:(List.map(fun(n,v)->n,Lit v)report.specialized) specs
      | Some _,None -> refuse "family layout requires the original source specifications"
      | None,_ -> ());
      let source=if Stream_z.enabled () then
        fst(Stream_z.apply ~bindings:report.specialized ~layout ~streams source) else source in
      let source=match layout with Some fs->fst(Clone_by_family.apply fs source) | None->source in
      let selected=Qppm_admission.select code (Qppm_admission.prepare source) in
      let code=Qppm_admission.selected_code selected in
      if code.Code.k<>1 || Rules1.autoccz_supports code=None then
        refuse "this logical protocol completion requires a one-logical code with positive uniform X/Z representatives";
      let source=Qppm_admission.source(Qppm_admission.selected_source selected) in
      Option.iter(fun fs->Site_facts.compute fs source)layout;
      let fam=match layout with Some(f::_)->f.Code_layout.name | _->"LogicData" in
      let context={(Rules1.ctx_of_code ~fam code) with Rules1.layout=layout} in
      let placements=match layout with None->(fun _->Data_footprint.Global)
        | Some fs->Data_footprint.assign fs source.gadgets source.prog_body in
      let family_code family=match layout with None->Some code | Some fs->
        (try Some(Code_layout.code_for fs ~ancilla:code family) with Code_layout.Invalid _->None) in
      let family_ok family=family_code family=Some code in
      let lowering=Qec_lowering.lowering_of ~layout in
      let r1_fans=ref 0 in
      let r1=match lowering with
        | Qec_lowering.Chain -> false
        | R1 _ ->
            let unsupported=List.filter(fun(o:Optional_passes.t)->
              !(o.cell) && o.name<>"autoccz") Qec_lowering.r1_only in
            if unsupported<>[] || not !(Optional_passes.autoccz.cell) then
              refuse ("unsupported R1-only logical-cut dispatch: "^
                String.concat ", " (List.map(fun(o:Optional_passes.t)->o.name)unsupported));
            true in
      let optimize name p =
        Lower_fuse.current_unit:=name;
        let p=if r1 then r1_fanouts ~family_ok ~matched:r1_fans p else p in
        let p=Lower_fuse.apply ~family_ok ~reset_code:family_code p in
        if Lower_readout.enabled ~layout then Lower_readout.apply ~code p else p in
      Lower_fuse.reset_counts ();
      let own_read=Optional_passes.own_block_read ~layout in
      let decls=Hashtbl.create(List.length source.gadgets) in
      List.iter(fun g->
        let declaration=try
          if r1 then check_r1_loop_origins g.Qppm_ast.gbody;
          let selected=Lower_passes.select_gadget ~placements context g in
          body ~profile ~own_read (optimize selected.name selected.body)
        with Refused why ->
          (* Production lowering retains a generic gadget's refusal until a
             reachable call needs it. Keep the same failure here, rather than
             rejecting an otherwise unused generic declaration eagerly. *)
          Computed([],fun _->raise(Refused(g.Qppm_ast.gname^": "^why))) in
        add_decl decls g.Qppm_ast.gname g.gparams declaration)source.gadgets;
      mark_parallel_loops decls parallel_loops;
      let root=match source.prog_body with None->refuse "program body absent" | Some p ->
        if r1 then check_r1_loop_origins p;
        let env=Lower_passes.selection_env ~placements context ~gadget:false in
        Code_layout.with_facts (Code_layout.facts_of_unit None) (fun()->
          Lower_select.select env (Lower_desugar.desugar p))
        |> optimize "program" |> body ~profile ~own_read in
      let result=Layer_walk.run ?trip_limit ~unknown_tables ~point ~arrays ~profile decls root in
      {result with diagnostics=result.diagnostics @
        ["Optimized logical protocol requests: production specialization/synthesis/grid/stream passes, Lower_select, Lower_fuse, and Lower_readout; stopped before code-round expansion.";
         "Selected compiler options: "^String.concat ", " options;
         "Production lowering dispatch: "^Qec_lowering.describe ~layout lowering;
         "R1-compatible arbitrary-mask logical fanouts selected: "^string_of_int !r1_fans;
         "Static fusion census: "^String.concat ", " (List.map(fun(name,value)->
           name^"="^string_of_int !value)Lower_fuse.counts);
         "Logical measurement readiness is synchronous; all runtime-guard bodies are reserved, including mutually exclusive AutoCCZ readout bases.";
         "QEC-only carry pipelining and subsequent system scheduling are not inferred at this cutoff."]}))

let path ?trip_limit ?unknown_tables ?parallel_loops ?bindings ?layout ?streams
    ~options ~code ~point ~arrays ~profile path =
  let text=Artifact_io.read_file path in
  run_lower ?trip_limit ?unknown_tables ?parallel_loops ?bindings ?layout ?streams
    ~source_text:text ~options ~code ~point ~arrays ~profile (Qppm_parse.parse_file text)
