open Formalrv_compile
open Gexpr

let check name value = if not value then failwith ("index equivalence: " ^ name)
let nonzero a = Sub(Lit 1,Sub(Lit 1,a))
let distance a b = Add(Sub(a,b),Sub(b,a))

let () =
  let a,b,i,base = Var "a",Var "b",Var "i",Var "base" in
  let local = nonzero (distance (Add(b,i)) a) in
  let moved = nonzero (distance (Add(base,a)) (Add(Add(base,b),i))) in
  let expected = Mul(Add(local,Lit 2),Lit 19656) in
  let actual = Mul(Add(Add(Lit 1,moved),Lit 1),Lit 19656) in
  check "translated GE2021 parent count" (Rules2.allocation_count_equal expected actual);
  check "off-by-one count rejected"
    (not (Rules2.allocation_count_equal expected (Add(actual,Lit 1))));
  check "different parent offset rejected"
    (not (Index_equivalence.equal (Sub(Add(base,a),Add(base,b))) (Sub(a,Add(b,Lit 1)))));
  check "monus cannot reassociate"
    (not (Index_equivalence.equal (Sub(Sub(a,b),i)) (Sub(a,Sub(b,i)))));
  check "monus cannot commute" (not (Index_equivalence.equal (Sub(a,b)) (Sub(b,a))));
  check "zero factors do not justify cancellation"
    (not (Index_equivalence.equal (Mul(a,b)) b));
  check "multiplicative residuals are retained"
    (not (Index_equivalence.equal (Sub(Mul(a,b),Mul(a,i))) (Sub(b,i))));
  let rng = Random.State.make [|2021;27;19656|] in
  let rec term depth = if depth=0 then
      [|a;b;i;Lit 0;Lit 1;Lit 3|].(Random.State.int rng 6)
    else let x=term (depth-1) and y=term (depth-1) in
      match Random.State.int rng 5 with
      | 0 -> Add(x,y) | 1 -> Sub(x,y) | 2 -> Mul(x,y)
      | 3 -> Div(x,Add(Lit 1,y)) | _ -> Mod(x,Add(Lit 1,y)) in
  let samples = List.init 100 (fun _ -> term 2) in
  let uncached=List.map(fun x->List.map(Index_equivalence.equal x)samples)samples in
  Index_equivalence.with_cache(fun ()->
    List.iter2(fun x expected->List.iter2(fun y expected->
      check "scoped canonical cache agrees with fresh checker"
        (Index_equivalence.equal x y=expected))samples expected)samples uncached);
  (try Index_equivalence.with_cache(fun ()->raise Exit) with Exit->());
  check "cache owner restored after exception" (!Index_equivalence.active_checker=None);
  let environments = List.init 64 (fun k -> function
    | "a" -> k mod 4 | "b" -> k/4 mod 4 | "i" -> k/16
    | _ -> failwith "undeclared test variable") in
  List.iter (fun x -> List.iter (fun y ->
    if Index_equivalence.equal x y then List.iter (fun env ->
      check "accepted pair agrees at every test valuation" (idx_eval env x = idx_eval env y))
      environments;
    check "common-offset cancellation" (Index_equivalence.equal
      (Sub(Add(base,x),Add(y,base))) (Sub(x,y)))) samples) samples;
  (* Thirty shared doublings are represented by 31 nodes, not a billion terms. *)
  let rec double n x = if n=0 then x else double (n-1) (Add(x,x)) in
  check "compressed repeated sum" (Index_equivalence.equal
    (Sub(Add(double 30 a,b),double 30 a)) b);
  (* A zero-duration return at 9 ns in a 5-ns-period loop finishes at 19 ns,
     not the pre-release clock's 15 ns. No iterations need to be expanded. *)
  let open Sys_ast in
  let m = Rules2.default_machine in
  let release = Op (mk (ReleaseAncilla (Lit 1)) ~at:(Lit 9)
    ~sites:[site_block RAnc (Lit 0) (Lit 1)]) in
  let loop = ForRange("j",Lit 0,Lit 3,Lit 5,release) in
  check "release horizon extends public call span"
    (fold (Rules2.include_release_completion m (Lit 15) loop) = Lit 19);
  check "empty loop does not extend public span"
    (fold (Rules2.include_release_completion m (Lit 15)
      (ForRange("j",Lit 0,Lit 0,Lit 5,release))) = Lit 15);
  print_endline "Index equivalence: GE2021 relocation, refusals, 10000 pairs, shared DAG and release horizons passed"
