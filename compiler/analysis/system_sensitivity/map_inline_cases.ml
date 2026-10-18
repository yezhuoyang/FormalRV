open Formalrv_compile
open Gexpr
open Prog

let require label b = if not b then failwith ("map-inline: " ^ label)
let v x = Var x
let gadget name params body =
  {dname=name;dparams=params;dwidth=Lit 1000;dcwidth=Lit 1000;dbody=body}
let bank_map =
  let rail=Mod(v idx_var,Lit 3) and bit=Div(v idx_var,Lit 3) in
  MGen(Add(Mul(Sub(Lit 1,rail),Add(v "a",bit)),
    Add(Mul(Mod(rail,Lit 2),Add(v "b",bit)),Mul(Div(rail,Lit 2),Add(v "c",bit)))))
let mapped = gadget "mapped" ["n";"a";"b";"c";"rec"]
  (CCall("inner",[v "n";v "rec"],bank_map))
let inner = gadget "inner" ["n";"rec"]
  (CForRange("i",Lit 0,v "n",
    CSeq(CCCX(Mul(Lit 3,v "i"),Add(Mul(Lit 3,v "i"),Lit 1),
      Add(Mul(Lit 3,v "i"),Lit 2)),
      CSeq(CMeasure(Add(Mul(Lit 3,v "i"),Lit 2),Add(v "rec",v "i")),
        CCif(Add(v "rec",v "i"),CX_(Mul(Lit 3,v "i")))))))
let extract file args =
  let options={Source_events.unitary_options with unitary_only=false} in
  let out=Source_events.extract options ~arrays:(fun _ _ -> None) file
    ~gadget:"mapped" ~arguments:(List.map (fun n -> Source_events.Value n) args) in
  Array.map (fun (e:Source_events.event) -> e.gate,e.quantum,e.reads,e.writes) out.events
let refuses label f =
  match f () with _ -> failwith ("map-inline: did not refuse " ^ label)
  | exception Map_inline.Refused _ -> ()

let () =
  let original={empty_prog_file with fgadgets=[mapped;inner]} in
  let normalized,r=Map_inline.apply original in
  require "mapped call was expanded" (r.inlined_calls=1);
  for n=1 to 12 do
    let args=[n;0;50;100;200] in
    require "three banks and record addresses agree" (extract original args=extract normalized args)
  done;
  (* The caller's i is frozen in the actual and map, while the callee binds i. *)
  let inner=gadget "inner" ["n";"rec"]
    (CForRange("i",Lit 0,Lit 3,CX_(Add(v "n",v "i")))) in
  let mapped=gadget "mapped" ["n";"a";"b";"c";"rec"]
    (CForRange("i",Lit 1,v "n",CCall("inner",[v "i";v "rec"],
      MGen(Add(Mul(v idx_var,Lit 2),v "i"))))) in
  let capture={empty_prog_file with fgadgets=[mapped;inner]} in
  let normalized,_=Map_inline.apply capture in
  for n=2 to 12 do require "caller and callee binder capture"
    (extract capture [n;0;0;0;0]=extract normalized [n;0;0;0;0]) done;
  let inner=gadget "inner" ["n";"rec"]
    (CEmbed(Lit 7,CX_(Sum("i",Lit 2,Add(v "n",v "i"))))) in
  let sums={capture with fgadgets=[mapped;inner]} in
  let normalized,_=Map_inline.apply sums in
  for n=2 to 9 do require "sum binder and nested embedding"
    (extract sums [n;0;0;0;0]=extract normalized [n;0;0;0;0]) done;
  (* Lean Circ.instantiate retains the caller loop environment. For global_n=3,
     a two-trip loop shadowing global_n followed by this mapped H(global_n)
     elaborates to H(0);H(2), not H(6);H(6). Refuse the ambiguous scope instead
     of treating the callee's implicit read as a lexical global. *)
  let global_inner=gadget "global_inner" [] (CH(v "global_n")) in
  let global_caller=gadget "global_caller" ["global_n"]
    (CForRange("global_n",Lit 0,Lit 2,
      CCall("global_inner",[],MGen(Mul(v idx_var,Lit 2))))) in
  let global_file={empty_prog_file with fparams=["global_n"];
    fgadgets=[global_caller;global_inner]} in
  refuses "callee ambient read captured by caller binder"
    (fun () -> Map_inline.apply global_file);
  let formal_caller={global_caller with dbody=
    CCall("global_inner",[],MGen(Mul(v idx_var,Lit 2)))} in
  refuses "callee ambient read captured by caller formal"
    (fun () -> Map_inline.apply {global_file with fgadgets=[formal_caller;global_inner]});
  let transit=gadget "transit" [] (CCall("global_inner",[],map_id)) in
  let transitive={global_caller with dbody=CForRange("global_n",Lit 0,Lit 2,
    CCall("transit",[],MGen(Mul(v idx_var,Lit 2))))} in
  refuses "transitive callee ambient read"
    (fun () -> Map_inline.apply {global_file with fgadgets=[transitive;transit;global_inner]});
  let affine_shadow={global_caller with dbody=CForRange("global_n",Lit 0,Lit 2,
    CCall("global_inner",[],map_id))} in
  let trigger=gadget "trigger" [] (CCall("global_inner",[],MGen(Mul(v idx_var,Lit 2)))) in
  refuses "retained affine call after unrelated normalization"
    (fun () -> Map_inline.apply {global_file with fgadgets=[affine_shadow;trigger;global_inner]});
  let explicit_inner=gadget "explicit_inner" ["global_n"] (CH(v "global_n")) in
  let explicit_caller={global_caller with dbody=CForRange("global_n",Lit 0,Lit 2,
    CCall("explicit_inner",[v "global_n"],MGen(Mul(v idx_var,Lit 2))))} in
  ignore(Map_inline.apply {global_file with fgadgets=[explicit_caller;explicit_inner]});
  (* Negative control: the production fallback formerly treating a non-affine
     index expression as an offset cannot pass this source-event comparison. *)
  let bad={original with fgadgets=[{(List.hd original.fgadgets) with
    dbody=CCall("inner",[v "n";v "rec"],MGen(Add(v idx_var,v "a")))};
    List.nth original.fgadgets 1]} in
  require "bad affine surrogate detected"
    (extract original [3;0;50;100;200] <> extract bad [3;0;50;100;200]);
  let affine_file={empty_prog_file with fgadgets=[gadget "plain" [] (CX_(Lit 2))]} in
  require "affine file byte-level AST identity" (fst(Map_inline.apply affine_file)=affine_file);
  refuses "table map" (fun () -> Map_inline.apply {original with fgadgets=
    [{(List.hd original.fgadgets) with dbody=CCall("inner",[Lit 1;Lit 0],MTable [Lit 0])};
     List.nth original.fgadgets 1]});
  refuses "mapped recursion" (fun () -> Map_inline.apply {empty_prog_file with fgadgets=
    [gadget "recursive" [] (CCall("recursive",[],MGen(Mul(v idx_var,Lit 2))))]});
  refuses "node limit" (fun () -> Map_inline.apply ~node_limit:1 original);
  (* Literal-depth expansion changes only an admitted program entry. The
     recursive fixture has two children, measurements, conditional corrections,
     a symbolic leaf loop, and a retained shifted call. Its finite event rows
     compare actual quantum/record addresses; they are not a full-paper proof. *)
  let leaf=gadget "leaf" ["q"] (CH(v "q")) in
  let child recbase=CCall("tree",[Sub(v "d",Lit 1);recbase;v "q"],map_id) in
  let tree=gadget "tree" ["d";"rec";"q"]
    (CIte(PNonzero(v "d"),
      CSeq(CH(v "q"),CSeq(child(v "rec"),
      CSeq(CCXg(v "q",Add(v "q",Lit 1)),
      CSeq(child(Add(v "rec",Sub(Pow(Lit 2,Sub(v "d",Lit 1)),Lit 1))),
      CSeq(CMeasure(Add(v "q",Lit 1),Add(v "rec",Sub(Pow(Lit 2,v "d"),Lit 2))),
        CCif(Add(v "rec",Sub(Pow(Lit 2,v "d"),Lit 2)),CX_(v "q"))))))),
      CForRange("i",Lit 0,Lit 2,
        CCall("leaf",[Add(v "q",v "i")],MGen(Add(v idx_var,Lit 3)))))) in
  let outer=gadget "outer" ["n";"base"]
    (CForRange("i",Lit 0,Lit 2,
      CCall("tree",[v "n";Add(v "base",Mul(v "i",Pow(Lit 2,v "n")));
        Mul(Lit 4,v "i")],MGen(Add(v idx_var,v "i"))))) in
  let program={pname="entry";pqubits=Lit 1000;precords=Lit 1000;
    pbody=CCall("outer",[v "fixed";Lit 100],map_id)} in
  let entry_file={empty_prog_file with fparams=["fixed"];
    fgadgets=[leaf;tree;outer];fprograms=[program]} in
  let plan n=Map_inline.{entry="entry";bindings=["fixed",n];
    inline=["outer"];ranked=["tree","d",10]} in
  let requirements n=Requires.of_qppm_text(Printf.sprintf
    "spec entry:\n  requires fixed = %d\n" n) in
  let entry_events file n =
    let p=List.hd file.fprograms in
    let wrapper=gadget "entry_events" ["fixed"] p.pbody in
    let options={Source_events.unitary_options with unitary_only=false} in
    let out=Source_events.extract options ~arrays:(fun _ _->None)
      {file with fgadgets=wrapper::file.fgadgets} ~gadget:"entry_events"
      ~arguments:[Source_events.Value n] in
    Array.map(fun(e:Source_events.event)->e.gate,e.quantum,e.reads,e.writes)out.events in
  for depth=0 to 5 do
    let expanded,r=Map_inline.apply ~entry_plan:(plan depth)
      ~preconditions:(requirements depth)entry_file in
    require "generic declarations preserved" (expanded.fgadgets=entry_file.fgadgets);
    require "entry recursion and record event identity"
      (entry_events entry_file depth=entry_events expanded depth);
    require "closed rank guards pruned before recursion"
      (r.pruned_guards=(1 lsl (depth+1))-1);
    let p=(List.hd expanded.fprograms).pbody |> Passes.to_ppm in
    let allocation=Ppm_ssa.check [] p in
    require ("fresh P6 private records: "^Ppm_ssa.describe allocation)(Ppm_ssa.ok allocation)
  done;
  let expanded,_=Map_inline.apply ~entry_plan:(plan 2)
    ~preconditions:(requirements 2)entry_file in
  require "entry restriction is semantically necessary"
    (entry_events entry_file 3<>entry_events expanded 3);
  refuses "unproved entry equality" (fun()->Map_inline.apply ~entry_plan:(plan 2)
    ~preconditions:(requirements 3)entry_file);
  refuses "conditional equality is not an entry binding" (fun()->Map_inline.apply
    ~entry_plan:(plan 2) ~preconditions:(Requires.of_qppm_text
      "spec entry:\n  requires 0 < fixed -> fixed = 2\n")entry_file);
  refuses "expanded node cap" (fun()->Map_inline.apply ~node_limit:12
    ~entry_plan:(plan 3) ~preconditions:(requirements 3)entry_file);
  refuses "literal rank ceiling" (fun()->Map_inline.apply ~entry_plan:(plan 11)
    ~preconditions:(requirements 11)entry_file);
  refuses "symbolic rank is not guessed" (fun()->Map_inline.apply
    ~entry_plan:{(plan 2) with bindings=[]} entry_file);
  let nondecreasing={tree with dbody=CCall("tree",[v "d";v "rec";v "q"],map_id)} in
  refuses "nondecreasing recursion" (fun()->Map_inline.apply ~entry_plan:(plan 2)
    ~preconditions:(requirements 2){entry_file with fgadgets=[leaf;nondecreasing;outer]});
  let shadow_program={program with pbody=CForRange("fixed",Lit 0,Lit 2,
    CCall("outer",[v "fixed";Lit 100],map_id))} in
  refuses "entry equality does not override a loop binder" (fun()->Map_inline.apply
    ~entry_plan:(plan 2) ~preconditions:(requirements 2)
    {entry_file with fprograms=[shadow_program]});
  let captured=gadget "implicit" [] (CH(v "fixed")) in
  let capture_entry={program with pbody=CForRange("fixed",Lit 0,Lit 2,
    CCall("implicit",[],map_id))} in
  refuses "retained entry call ambient capture" (fun()->Map_inline.apply
    ~entry_plan:(plan 2) ~preconditions:(requirements 2)
    {entry_file with fgadgets=captured::entry_file.fgadgets;fprograms=[capture_entry]});
  (* P6's empty-arm join changes only the reserved cursor. Keep the conditional
     node, branch body, private outcome addresses and retained calls exactly. *)
  let incoming=Pass_alloc.{anc=v "abase";recd=v "rbase"} in
  let branch=Pass_select.run(Pass_merge.run(Pass_dict.run
    (CSeq(CH(Lit 0),CCall("leaf",[Lit 1],map_id))))) in
  let branch_ppm,branch_cursor=Pass_alloc.body incoming branch in
  let empty_ppm,_=Pass_alloc.body incoming [] in
  let predicate=PNonzero(v "choice") in
  let left,c_left=Pass_alloc.barrier incoming(Pass_ir.Ite(predicate,branch,[])) in
  let right,c_right=Pass_alloc.barrier incoming(Pass_ir.Ite(predicate,[],branch)) in
  require "empty else preserves emitted branch and private records"
    (left=Qppm_ast.Ite(predicate,branch_ppm,empty_ppm) && c_left=branch_cursor);
  require "empty then preserves emitted branch and private records"
    (right=Qppm_ast.Ite(predicate,empty_ppm,branch_ppm) && c_right=branch_cursor);
  let _,both=Pass_alloc.barrier incoming(Pass_ir.Ite(predicate,branch,branch)) in
  require "nonempty join retains original rule"
    (both=Pass_alloc.{anc=Add(branch_cursor.anc,Sub(branch_cursor.anc,incoming.anc));
      recd=Prog.fold_e(Add(branch_cursor.recd,Sub(branch_cursor.recd,incoming.recd)))});
  let repeated=List.init 64(fun i->if i mod 2=0 then
    CIte(predicate,CH(Lit 0),CSkip) else CIte(predicate,CSkip,CH(Lit 1))) in
  let sequence=List.fold_right(fun a b->CSeq(a,b))repeated(CH(Lit 2)) in
  let repeated=CSeq(CForRange("trip",Lit 0,v "n",CH(Lit 3)),sequence) in
  let allocated=Passes.to_ppm repeated in
  List.iter(fun n->List.iter(fun choice->
    let env=["n",n;"choice",choice] in
    let allocation=Ppm_ssa.check env allocated in
    require ("repeated symbolic empty-arm joins: "^Ppm_ssa.describe allocation)
      (Ppm_ssa.ok allocation);
    require "both guard choices retain all selected preparations"
      (List.length allocation.anc=3*(n+33));
    require "private-scope reuse negative control"
      (not(Ppm_ssa.ok(Ppm_ssa.check env(Qppm_ast.App(allocated,allocated)))))
    ) [0;1]) [0;1;3];
  (* The actual imported arithmetic is checked through the shared stage reader;
     this test checks placements and record wiring, not its semantic theorem. *)
  let rec find_root dir =
    let p=Filename.concat dir "FormalRV/Audit/Gidney2025/Gidney2025.prog" in
    if Sys.file_exists p then p else
    let parent=Filename.dirname dir in
    if parent=dir then failwith "cannot locate Gidney source" else find_root parent in
  let source=Progc.load_prog(find_root(Sys.getcwd())) |> Prog.parse_file in
  let wrapper=gadget "mapped" ["n";"a";"b";"c";"rec"]
    (CCall("gidneyAddNoCarry",[v "n";v "rec"],bank_map)) in
  let source={source with fgadgets=wrapper::source.fgadgets} in
  let source=Progc.elaborate source in
  let normalized,_=Map_inline.apply source in
  for n=2 to 24 do require "shared measured adder placement"
    (extract source [n;0;50;100;200]=extract normalized [n;0;50;100;200]) done;
  (* Pinnacle keeps the address above its product workspace. Its ordered
     shared helper is called on local [0,k),[k,k+2^k) and then placed by the
     authored pnProduct map. Compare physical source events, not contracts
     asserted by the formerly invalid direct calls. Runtime guards are
     all-taken, so these rows also retain every correction's record read. *)
  let pinnacle_path=Filename.concat
    (Filename.dirname(Filename.dirname(find_root(Sys.getcwd()))))
    "Pinnacle/Pinnacle.prog" in
  let pinnacle=Progc.load_prog pinnacle_path |> Prog.parse_file |> Progc.elaborate in
  let leaves=List.filter(fun g->List.mem g.dname
    ["pnPhase";"powerProduct";"powerProductRelease"])pinnacle.fgadgets in
  let phase_file={pinnacle with fgadgets=leaves;fprograms=[]} in
  let rows file name arguments =
    let result=Source_events.extract
      {Source_events.unitary_options with unitary_only=false}
      ~arrays:(fun _ _->None)file ~gadget:name
      ~arguments:(List.map(fun n->Source_events.Value n)arguments) in
    Array.map(fun(e:Source_events.event)->e.gate,e.quantum,e.reads,e.writes)result.events in
  let low=Div(v "w",Lit 2) and high=Sub(v "w",Div(v "w",Lit 2)) in
  let reference=gadget "phase_reference" ["w";"addr";"pp"]
    (CSeq(CCall("powerProduct",[low;v "addr";v "pp"],map_id),
      CCall("powerProduct",[high;Add(v "addr",low);Add(v "pp",Pow(Lit 2,low))],map_id))) in
  let phase_file={phase_file with fgadgets=reference::phase_file.fgadgets} in
  let phase_normalized,_=Map_inline.apply phase_file in
  for w=2 to 12 do
    List.iter(fun(pp,gap)->
      let addr=pp+(1 lsl (w/2))+(1 lsl (w-w/2))+gap in
      let args=[w;addr;pp] in
      let expected=rows phase_file "phase_reference" args in
      require "Pinnacle phase local widths preserve physical events"
        (rows phase_file "pnPhase" args=expected &&
         rows phase_normalized "pnPhase" args=expected)
      ) [0,0;17,7]
  done;
  List.iter(fun unit_name->
    let text=Artifact_io.read_file(Filename.concat pinnacle_path(unit_name^".prog")) in
    let releases=String.split_on_char '\n' text |> List.map String.trim
      |> List.filter(fun line->Prog.starts_with "powerProductRelease(" line) in
    require "two actual Pinnacle release calls" (List.length releases=2);
    List.iteri(fun half line->
      let call,rest=Prog.parse_block pinnacle.fmaps 0 [line] in
      require "complete release call parse" (rest=[]);
      let wrapper=gadget "release_actual"
        ["w3";"w4";"pnB";"ell";"pnA";"cb";"pnStep";"W3a";"W3b"] call in
      let release_file={phase_file with fgadgets=wrapper::phase_file.fgadgets} in
      let release_normalized,_=Map_inline.apply release_file in
      List.iter(fun(w3,w4,ell,d)->
        let pp=100 and cb=10000 and step=100000 and wa=3 and wb=4 in
        let bank=pp+d in
        let width=if unit_name="pnAccumulate" then w4 else 2*w3 in
        let l=width/2 and h=width-width/2 in
        let k=if half=0 then l else h in
        let addr=bank+(if unit_name="pnAccumulate" then 0 else ell+1)
          +(if half=0 then 0 else l) in
        let product=pp+(if half=0 then 0 else 1 lsl l) in
        let record=cb+(if unit_name="pnResidueReverse" then (2*wa*wb+1)*step
          else step-(1 lsl l)-(1 lsl h))
          +(if half=0 then 0 else (1 lsl l)-l-1) in
        let expected=rows phase_file "powerProductRelease" [k;addr;product;record] in
        let args=[w3;w4;bank;ell;pp;cb;step;wa;wb] in
        require "Pinnacle actual release preserves quantum events and every record"
          (rows release_file "release_actual" args=expected &&
           rows release_normalized "release_actual" args=expected);
        let wrong_record=rows phase_file "powerProductRelease" [k;addr;product;record+1] in
        if k>1 then require "release record displacement is observable" (expected<>wrong_record)
        ) [2,2,18,30;3,3,18,30;4,6,25,50]
      ) releases
    ) ["pnReverseStep";"pnResidueReverse";"pnAccumulate"];
  Printf.printf "Pinnacle product placement: 22 phase cases and 18 actual release cases preserve physical events and record reads/writes.\n";
  Printf.printf "Map normalization: finite source-event, record, capture and refusal checks passed.\n";
  (match Array.to_list Sys.argv with
   | [_] -> ()
   | [_;"--check-source";path] ->
       let file=Progc.load_prog path |> Prog.parse_file |> Progc.elaborate in
       let _,report=Map_inline.apply file in
       Printf.printf "Source scope accepted: %s; %d mapped calls, %d visited nodes.\n"
         path report.inlined_calls report.visited_nodes
   | _ -> failwith "usage: map_inline_cases [--check-source SOURCE.prog]")
