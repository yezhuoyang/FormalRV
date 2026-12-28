open Formalrv_compile
open Gexpr

let check_loop_clocks () =
  let code = Code.rotated_surface 1 in
  let machine = {Rules2.default_machine with pauli_frame_ns=Some 23} in
  let frame patch = Qec_ast.Stmt (Qec_ast.Frame
    [{Qec_ast.lfam="LogicData";patch;logical=Lit 0;lkind=Qppm_ast.X;bound_depth=0; lsel = None}]) in
  let inner = Qec_ast.ForRange("j",Lit 0,Add(Var "i",Lit 1),frame (Var "j")) in
  let loop = Qec_ast.ForRange("i",Lit 0,Var "n",Qec_ast.Seq(frame (Var "i"),inner)) in
  let source = Qec_ast.Seq(loop,frame (Lit 0)) in
  let lower start =
    let c={ (Rules2.ctx2_of ~m:machine code) with scalar_scope=["origin";"n"] } in
    c.t <- start;
    let result=Rules2.lower c source in c,result in
  let first,body=lower (Lit 0) and later,shifted=lower (Var "origin") in
  for n=0 to 7 do for origin=0 to 4 do
    let origin=origin*177 in
    let env=["n",n;"origin",origin] in
    let eval=idx_eval (fun v -> List.assoc v env) in
    let collect=Resource_schedule.collect (Rules2.hold_of machine) None [] [] env 0 in
    let a=collect body and b=collect shifted in
    let expected=List.concat (List.init n (fun i ->
      let start=i*(n+1)*23 in
      start :: List.init (i+1) (fun j -> start+23+j*23))) @ [n*(n+1)*23] in
    assert (List.map (fun (x:Resource_schedule.node) ->
      Resource_schedule.time x.body) a = expected);
    assert (eval first.t=n*(n+1)*23+23);
    assert (eval later.t=origin+eval first.t);
    List.iter2 (fun (x:Resource_schedule.node) (y:Resource_schedule.node) ->
      assert (Resource_schedule.time y.body=origin+Resource_schedule.time x.body);
      assert (Resource_schedule.at 0 x.body=Resource_schedule.at 0 y.body);
      assert (x.duration=y.duration && x.demand=y.demand)) a b
  done done;
  (* Periods must be local durations even when the caller has a large symbolic
     clock. A subtraction of that inherited clock regresses both assertions. *)
  let origin=List.fold_left (fun t i -> Add(t,Var ("p" ^ string_of_int i)))
    (Lit 0) (List.init 100 Fun.id) in
  let c=Rules2.ctx2_of ~m:machine code in
  c.t <- origin;
  let count=40 in
  for k=1 to count do
    let bound=Var ("n" ^ string_of_int k) in
    let p=Rules2.lower c (Qec_ast.ForRange("i",Lit 0,bound,
      Qec_ast.Seq(frame (Lit 0),frame (Lit 0)))) in
    match p with
    | Sys_ast.ForRange(_,_,_,period,_) -> assert (period=Lit 46)
    | _ -> failwith "loop structure was lost"
  done;
  assert (Rules2.time_expr_size c.t <= 201+6*count)

let check_local_completion () =
  let expressions=[Lit 0;Lit 3;Var "x";Var "y";Add(Var "x",Lit 3);
    Add(Var "x",Lit 7);Add(Var "x",Var "y");
    Add(Add(Var "x",Var "y"),Lit 3);Sub(Var "x",Var "y");
    Mul(Var "x",Var "y")] in
  List.iter (fun origin -> List.iter (fun time ->
    match Rules2.clock_residual origin time with
    | None -> ()
    | Some local -> for x=0 to 8 do for y=0 to 8 do
        let env = function "x" -> x | "y" -> y | _ -> 0 in
        assert (idx_eval env time=idx_eval env origin+idx_eval env local)
      done done) expressions) expressions;
  let open Sys_ast in
  let machine={Rules2.default_machine with gate1q_ns=11} in
  let gate at=Op(mk (Gate1q "H") ~at) in
  let origin=Add(Var "origin",Lit 3) in
  let present=Sub(Lit 1,Sub(Lit 1,Var "enabled")) in
  let p=seq_all [gate origin;
    ForRange("i",Lit 0,present,Lit 17,gate(Add(origin,Lit 20)));
    ForRange("j",Lit 0,Var "n",Lit 37,gate(Add(origin,Lit 41)))] in
  let original=Option.get (Rules2.completion_bound machine (fun _ _ -> None) p) in
  let local=Option.get (Rules2.local_completion_bound machine (fun _ _ -> None) p) in
  for start=0 to 4 do for enabled=0 to 3 do for n=0 to 5 do
    let env=function "origin" -> start*101 | "enabled" -> enabled | "n" -> n | _ -> 0 in
    assert (idx_eval env original=idx_eval env local)
  done done done;
  List.iter (fun span ->
    let calls=seq_all [Call("empty",[],origin);
      ForRange("i",Lit 0,present,Lit 17,gate(Add(origin,Lit 20)))] in
    let call_span _ _=Some (Lit span) in
    let before=Option.get (Rules2.completion_bound machine call_span calls) in
    let after=Option.get (Rules2.local_completion_bound machine call_span calls) in
    for enabled=0 to 2 do
      let env=function "origin" -> 1700 | "enabled" -> enabled | _ -> 0 in
      assert (idx_eval env before=idx_eval env after)
    done;
    assert (Rules2.local_completion_bound machine (fun _ _ -> None) calls=None)) [0;29];
  (* Out-of-order clocks and capture of the common origin use the original path. *)
  List.iter (fun p ->
    assert (Rules2.local_completion_bound machine (fun _ _ -> None) p =
      Rules2.completion_bound machine (fun _ _ -> None) p))
    [seq_all [gate (Lit 9);gate (Lit 2)];
     seq_all [gate (Var "i");ForRange("i",Lit 0,Lit 2,Lit 37,gate (Var "i"))];
     ForRange("i",Lit 0,Lit 0,Lit 37,gate origin)];
  (* A large inherited epoch must occur only once in the final endpoint. *)
  let huge=List.fold_left (fun t i -> Add(t,Var ("p" ^ string_of_int i)))
    (Lit 0) (List.init 100 Fun.id) in
  let later=Rules2.shift_clock huge p in
  let endpoint=Option.get (Rules2.local_completion_bound machine (fun _ _ -> None) later) in
  assert (Rules2.time_expr_size endpoint < Rules2.time_expr_size local+220)

let check_guarded_clock_max () =
  let base=Add(Var "start",Lit 3) in
  let enabled=Sub(Lit 1,Sub(Lit 1,Var "enabled")) in
  let later=Mul(enabled,Add(base,Var "duration")) in
  let forward=Rules2.max_time base later and backward=Rules2.max_time later base in
  for start=0 to 6 do for count=0 to 4 do for duration=0 to 7 do
    let env=function "start" -> start | "enabled" -> count | "duration" -> duration | _ -> 0 in
    let expected=max (idx_eval env base) (idx_eval env later) in
    assert (idx_eval env forward=expected && idx_eval env backward=expected)
  done done done;
  assert (Rules2.guarded_clock_max base (Mul(Var "enabled",Add(base,Lit 3)))=None);
  let clock=ref (Lit 13) in
  with_fold_cache (fun () -> for i=0 to 255 do
    let enabled=Sub(Lit 1,Sub(Lit 1,Var ("guard" ^ string_of_int i))) in
    let next=Rules2.max_time !clock (Mul(enabled,Add(!clock,Lit 11))) in
    assert (next=Add(!clock,Mul(enabled,Lit 11)));
    clock:=next
  done);
  assert (Rules2.time_expr_size !clock <= 1+256*9)

let check_release_horizon () =
  let open Sys_ast in
  let machine=Rules2.default_machine in
  let release at=Op(mk (ReleaseAncilla (Lit 1)) ~at) in
  let origin=Add(Var "x",Lit 20) in
  let cases=[Skip; release (Var "x"); release (Add(origin,Var "y"));
    seq_all [release (Add(origin,Var "y"));release (Var "x")];
    Guard([],seq_all [release (Var "x");release (Add(origin,Var "y"))]);
    ForRange("i",Lit 0,Var "n",Lit 7,
      seq_all [release (Add(origin,Var "i"));release (Var "x")]);
    seq_all [release (Add(origin,Var "y"));
      ForRange("i",Lit 0,Var "n",Lit 7,release (Add(origin,Var "i")))]] in
  List.iteri (fun case body ->
    let old=with_fold_cache (fun () ->
      Rules2.max_time origin (Option.get (Rules2.release_completion_bound machine body))) in
    let fresh=Rules2.include_release_completion machine origin body in
    (* Reassociation can change the maximum's syntax; its value must be exact. *)
    for x=0 to 4 do for y=0 to 4 do for n=0 to 5 do
      let env=function "x" -> x | "y" -> y | "n" -> n | _ -> 0 in
      let extra=match case with
        | 0 | 1 -> 0
        | 2 | 3 | 4 -> y
        | 5 -> 8 * max 0 (n-1)
        | _ -> max y (8 * max 0 (n-1)) in
      assert (idx_eval env old=idx_eval env fresh);
      assert (idx_eval env fresh=x+20+extra)
  done done done) cases;
  let endpoints=[Var "x";Var "y";Add(origin,Var "y");
    Sub(Var "x",Var "y");Mul(Var "x",Var "y")] in
  List.iter (fun a -> List.iter (fun b -> List.iter (fun c ->
    let body=seq_all [release a;Guard([],release b);
      ForRange("i",Lit 0,Var "n",Lit 7,release (Add(c,Var "i")))] in
    let old=Rules2.max_time origin
      (Option.get (Rules2.release_completion_bound machine body)) in
    let fresh=Rules2.include_release_completion machine origin body in
    for x=0 to 4 do for y=0 to 4 do for n=0 to 5 do
      let env=function "x" -> x | "y" -> y | "n" -> n | _ -> 0 in
      assert (idx_eval env old=idx_eval env fresh)
    done done done) endpoints) endpoints) endpoints;
  (* Many earlier releases must not inflate the reported final clock. *)
  let clocks=List.init 128 (fun i -> Add(Var "origin",Lit (i*11))) in
  let finish=Add(Var "origin",Lit (128*11)) in
  let body=seq_all (List.map release clocks) in
  assert (Rules2.include_release_completion machine finish body=finish)

let export_clock path =
  let terms=[Lit 0;Lit 3;Var "x";Var "y";Add(Var "x",Lit 3);
    Add(Var "x",Lit 7);Add(Var "x",Var "y");Add(Var "y",Var "x");
    Add(Add(Var "x",Var "y"),Lit 3);Sub(Var "x",Var "y");
    Mul(Var "x",Var "y");Arr("synth",Var "x");TableMax("synth",Var "y")] in
  let cases=List.concat_map (fun origin -> List.map (fun time ->
    origin,time,Rules2.clock_residual origin time) terms) terms in
  let emit expression = let b=Buffer.create 64 in
    Lean_export.idx expression b; Buffer.contents b in
  let rows=List.map (fun (origin,time,result) ->
    Printf.sprintf "  (%s, %s, %s)" (emit origin) (emit time)
      (match result with None -> "none" | Some rest -> "some (" ^ emit rest ^ ")")) cases in
  let text="import FormalRV.QParamSpecSys.Core.ClockResidual\n\n" ^
    "/-!\n# Clock decomposition outputs\n\n" ^
    "Generated from actual native clock decomposition, including refusals.\n" ^
    "-/\n\n" ^
    "namespace FormalRV.Examples.LocalGadgetScaling.ClockOutputs\n" ^
    "open FormalRV.QEC.Parametric FormalRV.QParamSpecSys.ClockResidual\n\n" ^
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n" ^
    "def cases : List (IdxExpr × IdxExpr × Option IdxExpr) := [\n" ^
    String.concat ",\n" rows ^ "]\n\n" ^
    "def agrees (entry : IdxExpr × IdxExpr × Option IdxExpr) : Bool :=\n" ^
    "  residual entry.1 entry.2.1 == entry.2.2\n\n" ^
    "theorem outputs_match : cases.all agrees = true := by decide +kernel\n\n" ^
    "theorem output_exact (origin time rest : IdxExpr)\n" ^
    "    (member : (origin,time,some rest) ∈ cases)\n" ^
    "    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :\n" ^
    "    time.eval env arrays = origin.eval env arrays + rest.eval env arrays := by\n" ^
    "  have accepted := List.all_eq_true.mp outputs_match _ member\n" ^
    "  exact residual_eval origin time rest (by simpa [agrees] using! accepted) env arrays\n\n" ^
    "#verify_clean outputs_match\n#verify_clean output_exact\n" ^
    "end FormalRV.Examples.LocalGadgetScaling.ClockOutputs\n" in
  Artifact_io.write_file path text

let () =
  check_loop_clocks ();
  check_local_completion ();
  check_guarded_clock_max ();
  check_release_horizon ();
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export-clock" then
    export_clock Sys.argv.(2);
  (* Paper-sized spines must not need a recursive call stack or quadratic append. *)
  let nodes=List.init 100001 (fun i -> Sys_ast.Call("leaf",[],Lit i)) in
  let left=List.fold_left (fun p x -> Sys_ast.Seq(p,x)) Sys_ast.Skip nodes in
  assert (Rules2.spine_of left=nodes);
  assert (Rules2.spine_of (Rules2.unspine nodes)=nodes);
  assert (Rules2.spine_of (Sys_ast.Seq(Sys_ast.Skip,
    Sys_ast.Seq(Sys_ast.Call("leaf",[],Lit 0),Sys_ast.Skip)))=[List.hd nodes]);
  (* Exhaust every use pattern up to ten suffix instructions and compare with
     the original forward scan. Include nonzero allocation positions. *)
  for first=0 to 3 do for count=0 to 10 do
    for mask=0 to (1 lsl count)-1 do
      let uses j = mask land (1 lsl (j-first-1)) <> 0 in
      let expected=ref first in
      for j=first+1 to first+count do if uses j then expected:=j done;
      let visits=ref [] in
      let actual=Rules2.last_use_index ~first ~past_last:(first+count+1)
        (fun j -> visits:=j :: !visits; uses j) in
      assert (actual = !expected);
      List.iter (fun j -> assert (first < j && j <= first+count)) !visits;
      assert (List.length !visits =
        if actual=first then count else first+count-actual+1)
    done
  done done;
  let probes=ref 0 in
  assert (Rules2.last_use_index ~first:0 ~past_last:100001
    (fun _ -> incr probes; true) = 100000);
  assert (!probes=1);
  let expressions = [Lit 0;Lit 1;Var "x";Var "y";
    Add(Var "x",Lit 3);Add(Var "x",Lit 7);Add(Var "x",Var "y");
    Add(Add(Var "x",Var "y"),Lit 3);Sub(Var "x",Var "y");
    Mul(Var "x",Var "y")] in
  List.iter (fun a -> List.iter (fun b ->
    for x=0 to 8 do for y=0 to 8 do
      let env = function "x" -> x | "y" -> y | _ -> 0 in
      if Rules2.additive_clock_le a b then assert (idx_eval env a <= idx_eval env b);
      assert (idx_eval env (Rules2.max_time a b)=max (idx_eval env a) (idx_eval env b))
    done done) expressions) expressions;
  let prefix = List.fold_left (fun clock i -> Add(clock,Var ("p" ^ string_of_int i)))
    (Lit 0) (List.init 1000 Fun.id) in
  let early = Add(prefix,Lit 10) and late = Add(prefix,Lit 20) in
  assert (Rules2.max_time early late == late);
  let rec shared n = if n=0 then Var "x" else
    let child=shared (n-1) in Add(child,child) in
  let huge=shared 70 in
  assert (Rules2.time_expr_size huge=max_int);
  assert (Rules2.time_expr_size (shared 20)=(1 lsl 21)-1);
  assert (not (Rules2.additive_clock_le (Var "missing") huge));
  assert (Rules2.additive_clock_le (Var "x") huge);
  assert (Rules2.shift_clock (Add(Lit max_int,Lit 1)) Sys_ast.Skip = Sys_ast.Skip);
  with_fold_cache (fun () ->
    let origin=shared 20 in
    let body=Sys_ast.seq_all (List.init 1000 (fun i ->
      Sys_ast.Op (Sys_ast.mk (Sys_ast.Gate1q "H") ~at:(Lit i)))) in
    let shifted=Rules2.shift_clock origin body in
    let expected_origin=fold origin in
    let count=ref 0 in
    let rec check = function
      | Sys_ast.Skip -> ()
      | Sys_ast.Seq(a,b) -> check a; check b
      | Sys_ast.Op o ->
        (match o.at with
         | Add(base,Lit local) -> assert (base==expected_origin && local = !count)
         | base -> assert (base==expected_origin && !count=0));
        incr count
      | _ -> failwith "clock translation changed program structure" in
    check shifted;
    assert (!count=1000);
    assert (idx_eval (fun _ -> 1) expected_origin = 1 lsl 20));
  for width=1 to 4 do for start=0 to 8 do for q=0 to 12 do for used=1 to 3 do
    let site i n = Sys_ast.site_block Sys_ast.RAnc (Add(Var "origin",Lit i)) (Lit n) in
    let operation = Sys_ast.Op (Sys_ast.mk (Sys_ast.Gate1q "H") ~sites:[site q used]) in
    assert (Rules2.mentions_band (site start width) (Lit width) operation =
      (start < q+used && q < start+width))
  done done done done;
  let unknown = Sys_ast.Op (Sys_ast.mk (Sys_ast.Gate1q "H")
    ~sites:[Sys_ast.site_at Sys_ast.RAnc (Var "other")]) in
  assert (Rules2.mentions_band (Sys_ast.site_at Sys_ast.RAnc (Var "origin")) (Lit 1) unknown);
  let machine = {Rules2.default_machine with reset_ns=1000;gate1q_ns=100} in
  let many_calls=Rules2.release_at_last_use ~scope_end:(Lit 100001) machine
    (Rules2.unspine nodes) in
  assert (Rules2.spine_of many_calls=nodes);
  (* Structural scalability control only: the opaque call deliberately forces
     every allocation to remain live to the supplied enclosing endpoint. *)
  let allocations=List.init 100000 (fun i -> Sys_ast.Op (Sys_ast.mk
    (Sys_ast.RequestAncilla (Lit 1)) ~sites:[Sys_ast.site_at Sys_ast.RAnc (Lit i)])) in
  let large_source=Rules2.unspine
    (List.rev_append (List.rev allocations) [Sys_ast.Call("opaque",[],Lit 1000)]) in
  let large_returned=Rules2.release_at_last_use ~scope_end:(Lit 2000) machine large_source in
  let releases=ref 0 in
  List.iter (function
    | Sys_ast.Op {kind=Sys_ast.ReleaseAncilla (Lit 1);at=Lit 2000;sites=[s];_} ->
        assert (s.sidx=Lit (99999 - !releases)); incr releases
    | Sys_ast.Op {kind=Sys_ast.ReleaseAncilla _;_} -> failwith "large release changed endpoint"
    | _ -> ()) (Rules2.spine_of large_returned);
  assert (!releases=100000);
  let local = Sys_ast.site_at Sys_ast.RAnc (Lit 0) in
  let allocate = Sys_ast.Op (Sys_ast.mk (Sys_ast.RequestAncilla (Lit 1)) ~sites:[local]) in
  let use = Sys_ast.Op (Sys_ast.mk (Sys_ast.Gate1q "H") ~at:(Lit 1000) ~sites:[local]) in
  let calls = ref 0 in
  let span _ _ = incr calls; Some (Lit 4000) in
  let primitive_last = Sys_ast.ForRange("i",Lit 0,Lit 2,Lit 2000,
    Sys_ast.seq_all [Sys_ast.Call("callee",[],Lit 0);allocate;use]) in
  ignore (Rules2.release_at_last_use ~call_span:span machine primitive_last);
  assert (!calls=0);
  let call_last = Sys_ast.seq_all [allocate;Sys_ast.Call("callee",[],Lit 2000)] in
  let returned = Rules2.release_at_last_use ~call_span:span machine call_last in
  assert (!calls=1);
  (match List.rev (Rules2.spine_of returned) with
   | Sys_ast.Op {kind=Sys_ast.ReleaseAncilla _;at=Lit 6000;_}::_ -> ()
   | _ -> failwith "a call last-use lost its whole-scope release bound");
  let local1=Sys_ast.site_at Sys_ast.RAnc (Lit 1) in
  let allocate1=Sys_ast.Op (Sys_ast.mk (Sys_ast.RequestAncilla (Lit 1)) ~sites:[local1]) in
  let shared_last=Rules2.release_at_last_use ~call_span:span machine
    (Sys_ast.seq_all [allocate;allocate1;Sys_ast.Call("callee",[],Lit 2000)]) in
  (match List.rev (Rules2.spine_of shared_last) with
   | Sys_ast.Op {kind=Sys_ast.ReleaseAncilla _;sites=[a];at=Lit 6000;_} ::
     Sys_ast.Op {kind=Sys_ast.ReleaseAncilla _;sites=[b];at=Lit 6000;_} :: _ ->
       assert (a=local && b=local1)
   | _ -> failwith "release buckets changed the order of coincident returns");
  let code = Code.of_name "surface" 3 in
  let first = Rules2.ctx2_of code and later = Rules2.ctx2_of code in
  later.t <- Var "start";
  let a = Rules2.maintain_block first Sys_ast.RData (Lit 0) (Var "rounds") in
  let b = Rules2.maintain_block later Sys_ast.RData (Lit 0) (Var "rounds") in
  for rounds=0 to 3 do
    let env=["start",1700;"rounds",rounds] in
    let collect p = Resource_schedule.collect (Rules2.hold_of first.m) None [] [] env 0 p in
    let earlier=collect a and shifted=collect b in
    assert (List.length earlier=List.length shifted);
    List.iter2 (fun (x:Resource_schedule.node) (y:Resource_schedule.node) ->
      assert (Resource_schedule.time y.body=1700+Resource_schedule.time x.body);
      assert (Resource_schedule.at 0 x.body=Resource_schedule.at 0 y.body);
      assert (x.duration=y.duration && x.demand=y.demand)) earlier shifted
  done;
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then begin
    let cases=List.concat_map (fun first -> List.init 32 (fun mask ->
      let count=5 in
      let used=List.filter (fun j -> mask land (1 lsl (j-first-1)) <> 0)
        (List.init count (fun j -> first+j+1)) in
      let result=Rules2.last_use_index ~first ~past_last:(first+count+1)
        (fun j -> List.mem j used) in first,count,used,result)) [0;3] in
    let rows=List.map (fun (first,count,used,result) -> Printf.sprintf
      "  (%d, %d, [%s], %d)" first count
      (String.concat ", " (List.map string_of_int used)) result) cases in
    let text="import FormalRV.QParamSpecSys.Materialize.LastUse\n\n" ^
      "/-!\n# Last-use search outputs\n\n" ^
      "Generated by compiler/test/local_clock_scaling.ml from actual search outputs.\n" ^
      "-/\n\n" ^
      "namespace FormalRV.Examples.LocalGadgetScaling.LastUseOutputs\n" ^
      "open FormalRV.QParamSpecSys.LastUse\n" ^
      "def cases : List (Nat × Nat × List Nat × Nat) := [\n" ^
      String.concat ",\n" rows ^ "]\n\n" ^
      "def agrees (entry : Nat × Nat × List Nat × Nat) : Bool :=\n" ^
      "  search entry.1 (fun j ↦ entry.2.2.1.contains j) entry.2.1 == entry.2.2.2\n\n" ^
      "theorem outputs_match : cases.all agrees = true := by decide +kernel\n\n" ^
      "theorem all_uses_before (first count result : Nat) (used : List Nat)\n" ^
      "    (member : (first,count,used,result) ∈ cases)\n" ^
      "    (j : Nat) (hj : first ≤ j) (hb : j ≤ first + count) (hu : j ∈ used) :\n" ^
      "    j ≤ result := by\n" ^
      "  have h := List.all_eq_true.mp outputs_match (first,count,used,result) member\n" ^
      "  have he : search first (fun k ↦ used.contains k) count = result := by\n" ^
      "    simpa [agrees] using! h\n" ^
      "  rw [← he]\n" ^
      "  exact actual_use_before first count (fun k ↦ used.contains k)\n" ^
      "    (fun k ↦ k ∈ used) (fun k _ _ hk ↦ by simpa using! hk) j hj hb hu\n\n" ^
      "#verify_clean outputs_match\n#verify_clean all_uses_before\n" ^
      "end FormalRV.Examples.LocalGadgetScaling.LastUseOutputs\n" in
    Artifact_io.write_file Sys.argv.(2) text
  end;
  print_endline "local clocks: nested/empty loops, exact local completion, 18750 release-horizon comparisons, 100001-node spines, 100000 explicit returns, 8188 last-use patterns, 8100 exact max controls, and translated maintenance preserve operands, time, all services"
