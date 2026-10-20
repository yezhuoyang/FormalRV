open Formalrv_compile
open Gexpr

let check_invariant_bounds () =
  let rec eval env = function
    | Lit n->n | Var name->env name
    | Add(a,b)->eval env a+eval env b | Mul(a,b)->eval env a*eval env b
    | Sub(a,b)->max 0 (eval env a-eval env b)
    | Div(a,b)->let b=eval env b in if b=0 then 0 else eval env a/b
    | Mod(a,b)->let b=eval env b in if b=0 then eval env a else eval env a mod b
    | Pow(a,b)->let a=eval env a in let rec power n=if n=0 then 1 else a*power(n-1) in power(eval env b)
    | Arr(_,i)->(eval env i*3+1) mod 7
    | TableMax(_,n)->let best=ref 0 in for i=0 to eval env n-1 do best:=max !best ((i*3+1) mod 7) done;!best
    | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e in
  let x=Var "x" and y=Var "y" and v=Var "v" in
  let atoms=[Lit 0;Lit 1;v;x;y;Div(x,y);Mod(x,y);Pow(Lit 2,x);Pow(Lit 0,v);Arr("table",x)] in
  let terms=atoms @ List.concat_map(fun a->List.concat_map(fun b->[Add(a,b);Sub(a,b);Mul(a,b);Div(a,b);Mod(a,b)]) atoms) atoms in
  let cases=ref 0 in
  List.iter(fun term->for lo=0 to 2 do for hi=lo to 4 do
    match extremes ~preserve_invariants:true ~v:"v" ~lo:(Lit lo) ~hi:(Lit hi) term with
    | None->()
    | Some(l,h)->
      assert(not(mentions "v" l || mentions "v" h));
      for x=0 to 3 do for y=0 to 3 do for value=lo to hi-1 do
        let env=function "v"->value|"x"->x|_->y in
        assert(eval env l<=eval env term && eval env term<=eval env h);incr cases
      done done done
  done done) terms;
  let term=Add(Div(x,y),v) in
  let old=Option.get(bound_over ~v:"v" ~lo:(Lit 0) ~hi:(Lit 4) term) in
  let tighter=Option.get(bound_over ~preserve_invariants:true ~v:"v" ~lo:(Lit 0) ~hi:(Lit 4) term) in
  let env=function "x"->8|"y"->2|_->0 in
  assert(eval env old=11 && eval env tighter=7);
  Printf.printf "invariant clock bounds: %d independent total-natural evaluations; default R1 bounds unchanged\n%!" !cases

let regressions () =
  check_invariant_bounds ();
  let open Sys_ast in
  let machine={Rules2.default_machine with gate1q_ns=7} in
  let gate at=Op(mk (Gate1q "H") ~at) in
  let start=Add(Var "epoch",Lit 13) in
  let flag=Sub(Lit 1,Sub(Lit 1,Var "enabled")) in
  let times=[Lit 0;Lit 3;Var "x";Sub(Var "x",Var "y");
    Add(Var "x",Var "y");Mul(flag,Var "x")] in
  let checked=ref 0 in
  (* Independent literal traversal: no symbolic bound or maximum helper. *)
  let rec literal env shift = function
    | Case(sel,arms) -> (match List.assoc_opt (idx_eval env sel) arms with
      | Some b -> literal env shift b | None -> 0)
    | Skip -> 0
    | Op op -> shift+idx_eval env op.at+Rules2.hold_of machine op.kind
    | Call _ -> failwith "unexpected test call"
    | Guard(_,body) | GuardNot(_,body) -> literal env shift body
    | Seq(a,b) -> max(literal env shift a)(literal env shift b)
    | ForRange(v,lo,hi,period,body) ->
        let lo=idx_eval env lo and hi=idx_eval env hi and period=idx_eval env period in
        let result=ref 0 in
        for i=lo to hi-1 do
          result:=max !result (literal (fun name->if name=v then i else env name)
            (shift+(i-lo)*period) body)
        done; !result in
  List.iter(fun a->List.iter(fun b->
    let body=seq_all[
      ForRange("optional",Lit 0,flag,Lit 0,gate start);
      Guard([],gate(Add(start,a)));
      ForRange("trip",Lit 0,Var "trips",Lit 19,gate(Add(start,b)));
      gate(Add(start,Add(a,b)))] in
    let bound=Option.get(Rules2.local_completion_bound machine (fun _ _->None) body) in
    for epoch=0 to 2 do for enabled=0 to 2 do for trips=0 to 3 do
      for x=0 to 3 do for y=0 to 3 do
        let env=function "epoch"->epoch*100 | "enabled"->enabled | "trips"->trips
          | "x"->x | "y"->y | _->0 in
        assert(idx_eval env bound=literal env 0 body); incr checked
      done done
    done done done) times) times;
  (* A timestamp depending on an inner binder cannot become a free origin. *)
  let captured=seq_all[ForRange("i",Lit 0,Var "trips",Lit 9,gate(Var "i")); gate(Lit 50)] in
  let bound=Option.get(Rules2.local_completion_bound machine (fun _ _->None) captured) in
  assert(not(mentions "i" bound));
  assert(Rules2.local_completion_bound machine (fun _ _->None)
    (seq_all[Call("unknown",[],start);gate(Add(start,Lit 1))])=None);
  (* A cache must preserve the uncached normal form and restore nested owners. *)
  let terms=List.concat_map(fun a->List.concat_map(fun b->[Add(a,b);Sub(a,b);Mul(a,b)]) times) times in
  with_fold_cache(fun()->with_normalization_cache(fun()->
    List.iter(fun term->assert(norm term=norm_tree term)) terms;
    (try with_normalization_cache(fun()->raise Exit) with Exit->());
    List.iter(fun term->assert(norm term=norm_tree term)) terms));
  (* Guard multipliers and encoded maxima exercise the new dominance rules. *)
  let terms=times @ List.concat_map(fun a->List.map(fun b->Add(a,Sub(b,a))) times) times in
  List.iter(fun a->List.iter(fun b->if Rules2.additive_clock_le a b then
    for x=0 to 4 do for y=0 to 4 do for enabled=0 to 3 do
      let env=function "x"->x|"y"->y|_->enabled in
      assert(idx_eval env a<=idx_eval env b)
    done done done) terms) terms;
  (* Exceed optional dominance search with an unprovable unrelated prefix.
     Exhaustion must retain the exact maximum, including its larger endpoint. *)
  let long=List.fold_left(fun term i->Add(term,Var("p" ^ string_of_int i)))
    (Var "start") (List.init 600 Fun.id) in
  assert(not(Rules2.additive_clock_le (Var "unrelated") long));
  let maximum=Rules2.max_time (Var "unrelated") long in
  List.iter(fun large->
    let env=function "unrelated"->large | _->1 in
    assert(idx_eval env maximum=max large 601)) [0;500;1000];
  (* Identical release times may be independently allocated syntax trees. *)
  let released=seq_all(List.init 30(fun _->Op(mk (ReleaseAncilla(Lit 1))
    ~at:(Add(Var "finish",Lit 9))))) in
  let finish=Rules2.include_release_completion machine (Lit 3) released in
  for value=0 to 5 do assert(idx_eval(fun _->value) finish=value+9) done;
  Printf.printf "release scopes: %d exact literal completions; captured origins, missing calls, normalizer cache, duplicate endpoints, bounded dominance controls passed\n%!" !checked

let diagnose_clock expression =
  with_physical_fold_cache(fun () -> with_normalization_cache(fun () -> with_fold_cache(fun () ->
  let positive=Rules2.positive_depth "d" expression in
  Printf.printf "positive-depth independent=%b affine=%b\n%!" (not(mentions "d" positive))
    (Option.is_some(Rules2.affine_cost "rv_probe_cost" positive));
  (match Rules2.affine_cost "rv_probe_cost" positive with
   | None -> ()
   | Some(a,k) ->
       let a=norm(fold a) and k=norm(fold k) in
       Printf.printf "normalized coefficient=%s constant-depth-dependence=%b\n%!"
         (pp k) (mentions "d" a);
       let out=open_out_bin (Sys.argv.(1)^".coefficients") in
       Marshal.to_channel out (a,k) [];close_out out;
       let seen=IndexNodes.create 32 and count=ref 0 in
       let rec see expression = if !count<8 && not(IndexNodes.mem seen expression) then begin
         IndexNodes.add seen expression ();
         match expression with
         | Var "d" -> ()
         | Lit _ | Var _ -> ()
         | Add(a,b)|Sub(a,b)|Mul(a,b)|Div(a,b)|Mod(a,b)|Pow(a,b) ->
             if a=Var "d" || b=Var "d" then begin
               incr count;let str=pp expression in
               Printf.printf "rank neighborhood=%s\n%!" (String.sub str 0 (min 250(String.length str)))
             end else (see a;see b)
         | Arr(_,a)|TableMax(_,a) -> see a
         | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e
       end in see a);
  let seen=IndexNodes.create 128 and count=ref 0 in
  let rec compact depth = function
    | _ when depth=0 -> "..."
    | Lit n -> string_of_int n | Var v -> v
    | Add(a,b) -> "("^compact(depth-1)a^" + "^compact(depth-1)b^")"
    | Sub(a,b) -> "("^compact(depth-1)a^" - "^compact(depth-1)b^")"
    | Mul(a,b) -> "("^compact(depth-1)a^" * "^compact(depth-1)b^")"
    | _ -> "non-polynomial" in
  let rec visit e = if !count<8 && not(IndexNodes.mem seen e) then begin
    IndexNodes.add seen e ();
    if mentions "rv_probe_cost" e then match e with
      | Var _ -> () | Add(a,b) -> visit a;visit b
      | Mul(a,b) when not(mentions "rv_probe_cost" a) -> visit b
      | Mul(a,b) when not(mentions "rv_probe_cost" b) -> visit a
      | _ -> incr count; Printf.printf "non-affine node: %s\n%!" (compact 4 e)
  end in visit positive)))

let () = if Array.length Sys.argv=1 then regressions ()
else if Array.length Sys.argv>2 && Sys.argv.(2)="hash" then begin
  let ch=open_in_bin Sys.argv.(1) in
  let a,b=Marshal.from_channel ch in close_in ch;
  let seen=IndexNodes.create 1024 in
  let rec visit e=if not(IndexNodes.mem seen e) then begin
    IndexNodes.add seen e ();
    match e with
    | Lit _|Var _->()
    | Arr(_,x)|TableMax(_,x)->visit x
    | Add(a,b)|Sub(a,b)|Mul(a,b)|Pow(a,b)|Div(a,b)|Mod(a,b)->visit a;visit b
    | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e
  end in visit a;visit b;
  List.iter(fun count->
    let buckets=Hashtbl.create 1024 in
    IndexNodes.iter(fun e ()->let key=Hashtbl.hash_param count (count*4) e in
      Hashtbl.replace buckets key (1+Option.value ~default:0(Hashtbl.find_opt buckets key)))seen;
    let maximum=Hashtbl.fold(fun _ n best->max n best)buckets 0 in
    Printf.printf "hash depth=%d: %d nodes, %d keys, largest collision group=%d\n%!"
      count (IndexNodes.length seen) (Hashtbl.length buckets) maximum) [10;64;256]
end
else if Array.length Sys.argv>2 && Sys.argv.(2)="clock" then begin
  let ch=open_in_bin Sys.argv.(1) in
  let expression=Marshal.from_channel ch in close_in ch;diagnose_clock expression
end
else if Array.length Sys.argv>4 && Sys.argv.(2)="solve-horizon" then begin
  let ch=open_in_bin Sys.argv.(1) in
  let (_machine,original,body : Rules2.machine * idx * Sys_ast.prog)=Marshal.from_channel ch in close_in ch;
  let source=Qec_text_input.parse(Artifact_io.read_file Sys.argv.(3)) in
  let gadget=List.find(fun(g:Qec_ast.gadget)->g.gname=Sys.argv.(4)) source.gadgets in
  let depth=Option.get(Rules2.depth_formal gadget) in
  let started=Sys.time() in
  with_physical_fold_cache(fun()->with_normalization_cache(fun()->with_fold_cache(fun()->
    let clocks=original::Rules2.recursive_release_endpoints body in
    Printf.printf "collected %d recursive endpoints in %.3fs\n%!" (List.length clocks) (Sys.time()-.started);
    let result=Rules2.solve_bounded_self_spans ~gname:gadget.gname ~dv:depth
      ~unstable:(Rules2.changing_self_parameters gadget) (fun variable ->
        if variable=Var "rv_recursive_bound0" then clocks else
          List.map(subst_idx["rv_recursive_bound0",variable]) clocks) in
    let out=open_out_bin(Sys.argv.(1)^".solved") in Marshal.to_channel out result [];close_out out;
    let text=pp result in
    Printf.printf "recursive endpoint bound: %.3fs, %d endpoints, %s\n%!"
      (Sys.time()-.started) (List.length clocks) (String.sub text 0 (min 500(String.length text))))))
end
else if Array.length Sys.argv>2 && Sys.argv.(2)="probe" then begin
  let ch=open_in_bin Sys.argv.(1) in
  let context,body,pa,solved,spans,widths,positions,formals,source_formals,records=
    Marshal.from_channel ch in close_in ch;
  let restore table saved=Hashtbl.reset table;Hashtbl.iter(Hashtbl.replace table) saved in
  restore Rules2.pa_width pa; Rules2.solved_widths:=solved;
  restore Rules2.g_span spans; restore Rules2.syn_width widths;
  restore Rules2.syn_pos positions; restore Rules2.formals_of formals;
  restore Rules2.source_formals_of source_formals; restore Rules2.source_records_of records;
  if Array.length Sys.argv>3 then
    Hashtbl.replace Rules2.g_span Sys.argv.(3) (Var "rv_probe_cost");
  let started=Sys.time() in
  ignore(with_physical_fold_cache(fun()->with_normalization_cache(fun()->
    with_fold_cache(fun()->Rules2.lower context body))));
  Printf.printf "recursive probe: %.3fs, clock expanded size=%d\n%!"
    (Sys.time()-.started) (Rules2.time_expr_size context.Rules2.t);
  let out=open_out_bin (Sys.argv.(1)^".clock") in
  Marshal.to_channel out context.Rules2.t []; close_out out;
  if Array.length Sys.argv>3 then diagnose_clock context.Rules2.t
end
else if Array.length Sys.argv>2 && Sys.argv.(2)="horizon" then begin
  let ch=open_in_bin Sys.argv.(1) in
  let machine,original,body=Marshal.from_channel ch in close_in ch;
  let started=Sys.time() in
  ignore(Rules2.include_release_completion machine original body);
  Printf.printf "release horizon: %.3fs\n%!" (Sys.time()-.started)
end
else if Array.length Sys.argv>2 && Sys.argv.(2)="max" then begin
  let ch=open_in_bin Sys.argv.(1) in
  let a,b=Marshal.from_channel ch in close_in ch;
  Printf.printf "max expanded sizes: %d %d\n%!" (Rules2.time_expr_size a) (Rules2.time_expr_size b);
  let stage name f=Compile_profile.stage name f in
  Gexpr.with_physical_fold_cache(fun()->Gexpr.with_fold_cache(fun()->
    ignore(stage "guard max a b" (fun()->Rules2.guarded_clock_max a b));
    ignore(stage "guard max b a" (fun()->Rules2.guarded_clock_max b a));
    ignore(stage "additive a b" (fun()->Rules2.additive_clock_le a b));
    ignore(stage "additive b a" (fun()->Rules2.additive_clock_le b a));
    ignore(stage "norm a" (fun()->Gexpr.fold(Gexpr.norm(Gexpr.fold a))));
    ignore(stage "norm b" (fun()->Gexpr.fold(Gexpr.norm(Gexpr.fold b))));
    ignore(stage "complete max" (fun()->Rules2.max_time a b))))
end else if Array.length Sys.argv>1 then begin
  let ch=open_in_bin Sys.argv.(1) in
  let (machine,body,spans : Rules2.machine * Sys_ast.prog *
    (string * Gexpr.idx list * Gexpr.idx option) list) = Marshal.from_channel ch in
  close_in ch;
  let call_span name args=List.find_map (fun(n,a,s)->if n=name && a=args then Some s else None) spans
    |> Option.join in
  let started=Sys.time() in
  let result=Rules2.local_completion_bound machine call_span body in
  Printf.printf "scope completion: %.3fs, bound=%b\n%!" (Sys.time()-.started) (Option.is_some result)
end
