open Formalrv_compile
open Gexpr

let rec natural env = function
  | Lit n -> n | Var v -> env v
  | Add(a,b) -> natural env a+natural env b
  | Sub(a,b) -> max 0(natural env a-natural env b)
  | Mul(a,b) -> natural env a*natural env b
  | Pow(a,b) -> let rec power a n=if n=0 then 1 else a*power a (n-1) in
      power (natural env a) (natural env b)
  | Div(a,b) -> let a=natural env a and b=natural env b in if b=0 then 0 else a/b
  | Mod(a,b) -> let a=natural env a and b=natural env b in if b=0 then a else a mod b
  | Arr _ | TableMax _ -> failwith "unexpected table in independent evaluator"
  | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e

let source varying : Qec_ast.qec_file =
  let code = Code.steane in
  let zero : Qec_ast.totals = {t_bits=Lit 0;t_anc=Lit 0;t_qubits=Lit 0} in
  let alloc width = Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.APhys,
    {lo=Lit 0;hi=width})) in
  let positive = Sub (Lit 1, Sub (Lit 1, Var "depth")) in
  let width = if varying then Add (Var "depth",Lit 1) else Lit 1 in
  let gadget : Qec_ast.gadget =
    {grequires=[]; gmagic_in = [];gname="tree";gformals=[Qec_ast.FIdx "depth"];
     gtotals=zero;
     gbody=Qec_ast.Seq (alloc width,
       Qec_ast.ForRange ("recur",Lit 0,positive,
         Qec_ast.Call ("tree",[Sub (Var "depth",Lit 1)])))} in
  {params=[];witness=[];codes=[code];fsurgery = []; merged_decls=[];gadgets=[gadget];
   prog_formals=[];prog_q=Some(Lit 0);prog_c=Some(Lit 0);prog_anc=Some(Lit 0);
   ftotals=zero;
   body=Qec_ast.Seq (Qec_ast.Call ("tree",[Lit 3]),alloc (Lit 1))}

let () =
  let checks=ref 0 in
  let variable=Var "child" and moving=Var "moving" and fixed=Var "fixed" in
  let terms=[Lit 0;Lit 1;Lit 7;variable;fixed;Sub(variable,Lit 3);
    Add(variable,Sub(fixed,variable)); Mul(Lit 2,variable);
    Sub(Add(Lit 1,variable),Add(Lit 4,Mul(Lit 2,variable)))] in
  let expressions=List.concat_map(fun a->List.concat_map(fun b->
    [Add(a,b);Sub(a,b);Mul(a,b)]) terms) terms in
  List.iter(fun expression -> match Rules2.affine_envelope "child" expression with
    | None -> ()
    | Some(a,k) -> for child=0 to 10 do for fixed=0 to 6 do
        let env=function "child"->child|_->fixed in
        assert(natural env expression<=natural env a+k*child);incr checks
      done done) expressions;
  let dynamic=[Sub(Lit 1,moving);Mod(moving,Lit 5);Sub(fixed,moving);
    Div(fixed,moving);Mod(fixed,moving);Pow(Sub(Lit 1,moving),Lit 0);
    Mul(Sub(Lit 1,Sub(Lit 1,moving)),fixed)] in
  List.iter(fun expression ->
    let upper=Rules2.bound_dynamic ~who:"controls" ~unstable:["moving"] expression in
    assert(not(mentions "moving" upper));
    for moving=0 to 10 do for fixed=0 to 8 do
      let env=function "moving"->moving|_->fixed in
      assert(natural env expression<=natural env upper);incr checks
    done done) dynamic;
  let zero=Sub(Lit 1,Var "depth") in
  let positive=Sub(Lit 1,zero) in
  let rank_terms=[Var "depth";Sub(Lit 4,Var "depth");Div(fixed,Var "depth");
    Mod(fixed,Var "depth");Pow(Lit 0,Var "depth");Pow(Lit 2,Sub(Lit 4,Var "depth"));
    Pow(Sub(Lit 4,Var "depth"),Var "depth")] in
  List.iter(fun term ->
    let upper=Rules2.monotone_rank_bound "depth" term in
    for fixed=0 to 5 do
      let previous=ref 0 in
      for depth=0 to 4 do
        let env=function "depth"->depth|_->fixed in
        let value=natural env upper in
        assert(natural env term<=value && !previous<=value);
        previous:=value;incr checks
      done
    done) rank_terms;
  List.iter(fun children ->
    let bound=Rules2.solve_bounded_self_span ~allow_rank:true ~gname:"rank_cost" ~dv:"depth"
      ~unstable:["depth"] (fun child->Add(Lit 3,
        Add(Var "depth",Mul(positive, Mul(Lit children,child))))) in
    let rec tree depth=3+depth+(if depth=0 then 0 else children*tree(depth-1)) in
    for depth=0 to 8 do
      assert(tree depth<=natural(fun _->depth) bound);incr checks
    done) [0;1;2];
  let bound=Rules2.solve_bounded_self_spans ~gname:"two_endpoints" ~dv:"depth" ~unstable:[]
    (fun child -> [Add(Mul(zero,Lit 4),Mul(positive,Add(Lit 20,child)));
                   Add(Mul(zero,Lit 7),Mul(positive,Add(Lit 10,Mul(Lit 2,child))))]) in
  let rec completion depth=if depth=0 then 7 else
    max(20+completion(depth-1))(10+2*completion(depth-1)) in
  for depth=0 to 10 do assert(completion depth<=natural(fun _->depth) bound);incr checks done;
  List.iter(fun children ->
    let recurrence x=Add(Mul(zero,Add(Lit 3,Mod(moving,Lit 4))),
      Mul(positive,Add(Add(fixed,Mul(Lit 7,Sub(Lit 1,moving))),Mul(Lit children,x)))) in
    let bound=Rules2.solve_bounded_self_span ~gname:"changing_selector" ~dv:"depth"
      ~unstable:["moving"] recurrence in
    let rec tree depth addr fixed = if depth=0 then 3+addr mod 4 else
      fixed+7*(max 0 (1-addr)) +
      List.fold_left(fun total i->total+tree(depth-1)(addr*3+i+1)fixed) 0
        (List.init children Fun.id) in
    for depth=0 to 6 do for address=0 to 4 do for fixed=0 to 5 do
      let env=function "depth"->depth|"fixed"->fixed|_->address in
      assert(tree depth address fixed<=natural env bound);incr checks
    done done done) [0;1;2];
  List.iter(fun expression ->
    match Rules2.solve_bounded_self_span ~gname:"unsupported" ~dv:"depth"
      ~unstable:["moving"] (fun x->Mul(positive,Add(expression x,x))) with
    | _ -> failwith "unbounded or nonlinear recursive cost accepted"
    | exception Rules2.Refuse2 _ -> ())
    [ (fun _->moving);(fun _->Var "depth");(fun x->Mul(x,x));
      (fun _->Pow(Lit 2,moving));(fun _->Arr("T",moving)) ];
  let changed=source false in
  let gadget=List.hd changed.gadgets in
  assert(Rules2.changing_self_parameters gadget=["depth"]);
  Printf.printf "recursive bounds: %d independent comparisons; unbounded and nonlinear controls refused\n%!" !checks;
  let tablebit = Mod(Arr("T",Lit 0),Lit 2) in
  let bound expr = fold (Rules2.bound_arr ~who:"table_control" expr) in
  assert (bound (Sub(Lit 10,tablebit)) = Lit 10);
  assert (bound (Div(Lit 10,Add(tablebit,Lit 1))) = Lit 10);
  assert (bound (Mod(Lit 10,Add(tablebit,Lit 1))) = Lit 10);
  (match bound (Pow(Lit 0,tablebit)) with
   | _ -> failwith "nonmonotone table exponent was accepted"
   | exception Rules2.Refuse2 _ -> ());
  let solve f = Rules2.solve_self_span ~gname:"cost_control" ~dv:"depth" f in
  let guarded x = Mul(Sub(Lit 1,Sub(Lit 1,Var "depth")),x) in
  let refuse_cost name f =
    match solve f with
    | _ -> failwith ("finite probes accepted " ^ name)
    | exception Rules2.Refuse2 _ -> () in
  (* Each agrees with the old samples and fails outside them. *)
  refuse_cost "late depth growth" (fun x ->
    guarded (Add(Add(Lit 25,Mul(Sub(Var "depth",Lit 2),Lit 25)),x)));
  refuse_cost "nonlinear child cost" (fun x ->
    guarded (Add(Lit 25,Add(x,Mul(x,Mul(Sub(x,Lit 1),Sub(x,Lit 2)))))));
  refuse_cost "recursive base case" (fun x -> Add(Lit 25,x));
  let accepted = solve (fun x ->
    Add(Mul(Sub(Lit 1,Var "depth"),Lit 7),guarded(Add(Lit 25,Mul(Lit 2,x))))) in
  let rec expected = function 0 -> 7 | n -> 25+2*expected(n-1) in
  for depth=0 to 10 do
    assert (Ssa_check.ev ["depth",depth] accepted = expected depth)
  done;
  (* Reset latency is independent of request size, so the time recurrence is
     constant-cost while the physical identity recurrence is depth-dependent. *)
  let compile changing =
    Rules2.compile ~m:Rules2.default_machine Code.steane (source changing) in
  let changing_parameter=source true in
  let g=List.hd changing_parameter.gadgets in
  let width_parameter={g with Qec_ast.gformals=g.gformals@[Qec_ast.FIdx "width"];
    gbody=Qec_ast.Seq(Qec_ast.Stmt(Qec_ast.Alloc(Qec_ast.APhys,{lo=Lit 0;hi=Var "width"})),
      Qec_ast.ForRange("recur",Lit 0,Sub(Lit 1,Sub(Lit 1,Var "depth")),
        Qec_ast.Call("tree",[Sub(Var "depth",Lit 1);Add(Var "width",Lit 1)])))} in
  (match Rules2.compile ~m:Rules2.default_machine Code.steane
     {changing_parameter with Qec_ast.gadgets=[width_parameter];
       body=Qec_ast.Call("tree",[Lit 3;Lit 1])} with
   | _ -> failwith "unbounded changing non-rank width was accepted"
   | exception Rules2.Refuse2 reason ->
       if not (String.starts_with ~prefix:
         "gadget `tree`: cannot establish recursive physical-ancilla SSA frame" reason)
       then failwith reason;
       print_endline reason);
  List.iter(fun changing -> let supported = compile changing in
  let result = Ssa_check.check_ancillas supported [] in
  if not result.a_ok then failwith (String.concat "; " result.a_notes);
  let requests = Ssa_check.check_requests supported [] in
  if not requests.r_ok then failwith (String.concat "; " requests.r_notes)) [false;true];
  print_endline "recursive frames: unbounded changing parameters refused; fixed/rank-varying trees remain fresh"
