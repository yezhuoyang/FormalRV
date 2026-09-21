open Formalrv_compile
open Gexpr
open Sys_ast

let check label ok = if not ok then failwith ("borrowed maintenance: " ^ label)
let () =
  let c=Rules2.ctx2_of ~scalar_scope:["rv_borrowed_patch"] Code.steane in
  c.maintained_blocks <- [Lit 200,Lit 1];
  c.maintained_ranges <- [Lit 500,Lit 2,[Lit 507]];
  let source=Qec_ast.ForRange("rv_borrowed_patch_1",Lit 0,Lit 2,Qec_ast.Skip) in
  let blocks,ranges,names,fixed,restore=Rules2.borrow_maintenance c "outer" source in
  check "private names avoid source parameters and nested binders"
    (List.for_all(fun n->n<>"rv_borrowed_patch" && n<>"rv_borrowed_patch_1") names);
  let borrowed=fst(List.hd blocks) in
  let site=site_block RAncPatch borrowed (Lit 7) in
  let local=site_block RAnc (Lit 1) (Lit 2) in
  let body=seq_all [
    Op(mk (Gate1q "H") ~at:(Lit 9) ~sites:[site;local] ~work:[site;local] ~consumes:[site;local]);
    Call(Rules2.lanc_extraction_gadget_name,[borrowed;Lit 3;Lit 70],Lit 10)] in
  let shifted=shift_pa_regs ~fixed [RAnc;RSurg;RAncPatch] (Lit 1000) body
    |> map_indices restore in
  let env _=failwith "private variable escaped" in
  let rec inspect = function
    | Seq(a,b)->inspect a;inspect b
    | Op op->List.iter(fun sites->match sites with
      | [a;b]->
          check "outer block keeps both endpoints" (idx_eval env a.sidx=200 && Option.map(idx_eval env)a.shi=Some 206);
          check "new scratch shifts both endpoints" (idx_eval env b.sidx=1001 && Option.map(idx_eval env)b.shi=Some 1002)
      | _->assert false) [op.sites;op.work;op.consumes]
    | Call(_,args,_)->check "helper target fixed and scratch moved independently"
        (List.map(idx_eval env)args=[200;1003;70])
    | Skip->() | _->assert false in inspect shifted;
  check "all private names eliminated" (List.for_all(fun n->not(Sys_scope.mentions_name n shifted))names);
  let child={c with maintained_blocks=blocks;maintained_ranges=ranges;scalar_scope=names @ c.scalar_scope} in
  let inner,_,_,inner_fixed,inner_restore=Rules2.borrow_maintenance child "inner" Qec_ast.Skip in
  let twice=Op(mk (Gate1q "H") ~sites:[site_at RAncPatch (fst(List.hd inner))])
    |> shift_pa_regs ~fixed:inner_fixed [RAncPatch] (Lit 3000)
    |> map_indices inner_restore
    |> shift_pa_regs ~fixed [RAncPatch] (Lit 1000)
    |> map_indices restore in
  (match twice with Op op->check "nested borrowing never rebases the outer block"
      (idx_eval env (List.hd op.sites).sidx=200) | _->assert false);
  let range,count,retired=List.hd ranges in
  check "family count and retired addresses preserved"
    (restore range=Lit 500 && count=Lit 2 && retired=[Lit 507]);
  let context=Rules2.ctx2_of Code.steane in
  context.t <- Lit 37;
  let loop=Rules2.lower context (Qec_ast.ForRange("trip",Lit 0,Lit 3,
    Qec_ast.Seq(Stmt(Alloc(APhys,{lo=Lit 0;hi=Lit 2})),
      Stmt(PrepPlus{lo=Lit 0;hi=Lit 2})))) in
  let before=Option.get(known_loop_end loop) in
  let translated=loop |> shift_pa (Lit 1000) |> shift_seam_at (fun _->None) (Lit 2000)
    |> Rules2.shift_clock (Lit 500) |> map_indices (subst_idx []) in
  Gc.full_major();
  check "known body clock survives allocation, record and time relocation"
    (idx_eval env (Option.get(known_loop_end translated))=500+idx_eval env before);
  (match translated with ForRange(_,_,_,_,body)->
    let nodes=Resource_schedule.collect (Rules2.hold_of context.m) None [] [] ["trip",2] 0 body in
    List.iter(fun(n:Resource_schedule.node)->
      check "known clock bounds every original operation"
        (Resource_schedule.time n.body+n.duration<=idx_eval env(Option.get(known_loop_end translated)))) nodes
   | _->assert false);
  check "arbitrary public schedules have no compiler timing metadata"
    (known_loop_end(ForRange("trip",Lit 0,Lit 3,Lit 1,Op(mk(Gate1q "H") ~at:(Lit 99))))=None);
  print_endline "borrowed maintenance: nested ownership, helper arguments, all site fields and name hygiene passed"
