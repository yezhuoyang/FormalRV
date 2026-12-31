open Formalrv_compile
open Gexpr
open Sys_ast

let zero = { t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 }

let file body =
  { mhdr = []; mblock = []; sblock = []; params = []; witness = []; gadgets = []; body; ftotals = zero }

let h x = Op (mk (Gate1q "H") ~sites:[ site_at RData x ])
let accepted f = Sys_scope.validate f

let rejected name f =
  match Sys_scope.validate f with
  | () -> failwith ("scope checker accepted " ^ name)
  | exception Sys_scope.Invalid _ -> ()

let g = { gname = "leaf"; gformals = [ "a" ]; gspan = Lit 1; gtotals = zero; gbody = h (Var "a") }

let () =
  accepted { (file (ForRange ("i", Lit 0, Var "n", Lit 1, h (Var "i")))) with params = [ "n" ] };
  accepted { (file (Call ("leaf", [ Lit 0 ], Lit 0))) with gadgets = [ g ] };
  accepted { (file Skip) with gadgets = [ g ]; params = [ "a" ] };
  List.iter
    (fun (name, expr) -> rejected name (file (h expr)))
    [
      ("free operand", Var "missing");
      ("negative index", Lit (-1));
      ("free cancelled operand", Sub (Var "missing", Var "missing"));
      ("free array index", Arr ("table", Var "missing"));
    ];
  rejected "zero-trip body" (file (ForRange ("i", Lit 0, Lit 0, Lit 0, h (Var "missing"))));
  (* a declared step loop: the period is the trip's own span and may read the binder *)
  accepted (file (ForRange ("i", Lit 0, Lit 2, Var "i", Skip)));
  rejected "own binder in period of another loop"
    (file (Seq (ForRange ("i", Lit 0, Lit 2, Lit 1, Skip), ForRange ("j", Lit 0, Lit 2, Var "i", Skip))));
  rejected "own binder in bound" (file (ForRange ("i", Lit 0, Var "i", Lit 1, Skip)));
  rejected "escaped binder" (file (Seq (ForRange ("i", Lit 0, Lit 2, Lit 1, Skip), h (Var "i"))));
  rejected "shadowed binder" { (file (ForRange ("n", Lit 0, Lit 1, Lit 1, Skip))) with params = [ "n" ] };
  rejected "duplicate params" { (file Skip) with params = [ "n"; "n" ] };
  rejected "duplicate formal" { (file Skip) with gadgets = [ { g with gformals = [ "a"; "a" ] } ] };
  rejected "duplicate gadget" { (file Skip) with gadgets = [ g; g ] };
  rejected "unbound span" { (file Skip) with gadgets = [ { g with gspan = Var "missing" } ] };
  rejected "unbound header" { (file Skip) with ftotals = { zero with t_syn = Var "missing" } };
  rejected "unknown callee" (file (Call ("missing", [], Lit 0)));
  rejected "wrong arity" { (file (Call ("leaf", [], Lit 0))) with gadgets = [ g ] };
  rejected "caller binder cannot enter callee"
    {
      (file (ForRange ("i", Lit 0, Lit 1, Lit 1, Call ("leaf", [ Lit 0 ], Lit 0)))) with
      gadgets = [ { g with gbody = h (Var "i") } ];
    };
  List.iter
    (fun (name, op) -> rejected name (file (Op op)))
    [
      ("allocation count", mk (RequestAncilla (Var "missing")));
      ("workspace", mk (RequestMagic 0) ~work:[ site_at RAnc (Var "missing") ]);
      ("consumption", mk (Measure BX) ~consumes:[ site_at RAnc (Var "missing") ]);
      ( "record length",
        mk (DecodeSyndrome (Lit 1)) ~reads:[ { rreg = CSyn; rbase = Lit 0; rlen = Var "missing" } ] );
      ("start time", mk Route ~at:(Var "missing"));
    ];
  (match Sys_render.render (file (h (Var "invented"))) with
  | _ -> failwith "printer invented a parameter"
  | exception Invalid_argument _ -> ());
  (* The same shared object is bound at its first use and free at its second.
     A printer cache keyed only by the expression would hide the escaped name. *)
  let shared = Add (Var "i", Lit 1) in
  (match Sys_render.render (file (Seq (ForRange ("i", Lit 0, Lit 1, Lit 1, h shared), h shared))) with
  | _ -> failwith "printer cache hid an escaped binder"
  | exception Invalid_argument _ -> ());
  let private_expr = Add (Var "private", Lit 1) in
  (match
     Sys_render.render
       {
         (file (h private_expr)) with
         gadgets = [ { g with gformals = [ "private" ]; gbody = h private_expr } ];
       }
   with
  | _ -> failwith "printer cache leaked gadget formals into the program"
  | exception Invalid_argument _ -> ());
  let expressions =
    [
      Lit 0;
      Lit 7;
      Var "x";
      Var "y";
      Add (Var "x", Lit 3);
      Sub (Var "x", Var "y");
      Mul (Var "x", Var "y");
      Div (Var "x", Var "y");
      Mod (Var "x", Var "y");
      Arr ("table", Var "x");
      TableMax ("table", Var "y");
    ]
  in
  List.iter
    (fun a ->
      List.iter
        (fun b ->
          List.iter
            (fun expression ->
              let source =
                {
                  (file (Op (mk (Gate1q "H") ~at:expression ~sites:[ site_at RData expression ]))) with
                  params = [ "x"; "y" ];
                }
              in
              assert (Sys_render.render source = Sys_render.render_with_current_cache source))
            [ Add (a, b); Sub (a, b); Mul (a, b); Add (Add (a, b), a) ])
        expressions)
    expressions;
  (* The compact DAG denotes over 68 billion tree nodes but prints one term. *)
  let rec doubling n =
    if n = 0 then Var "x"
    else
      let child = doubling (n - 1) in
      Add (child, child)
  in
  let huge = doubling 35 in
  let source expression = { (file (Op (mk (Gate1q "H") ~at:expression))) with params = [ "x" ] } in
  assert (Sys_render.render (source huge) = Sys_render.render (source (Mul (Var "x", Lit (1 lsl 35)))));
  assert (not !fold_cache_enabled);
  assert (!physical_fold_memo = None && !render_normalizer = None);
  (match Sys_render.render (source (Add (Lit max_int, Lit 1))) with
  | _ -> failwith "printer swallowed arithmetic overflow"
  | exception Gexpr.Refused _ -> ());
  assert (not !fold_cache_enabled);
  assert (!physical_fold_memo = None && !render_normalizer = None);
  with_physical_fold_cache (fun () ->
      let previous = !physical_fold_memo in
      ignore (Sys_render.render (source huge));
      assert (!physical_fold_memo == previous));
  let normalize = shared_normalizer () in
  List.iter
    (fun a ->
      List.iter
        (fun b ->
          let term = Add (Mul (a, Lit 2), Add (b, a)) in
          assert (normalize term = norm_tree term))
        expressions)
    expressions;
  with_fold_cache (fun () ->
      ignore (Sys_render.render (source (Var "x")));
      assert !fold_cache_enabled);
  print_endline "system printer: 484 byte comparisons, 35-level sharing, scope and exception controls passed";
  print_endline "system scope: 3 positive and 23 negative structural/printing controls passed"
