open Formalrv_compile
open Gexpr

let () =
  let random = Random.State.make [| 2026; 9; 20; 728 |] in
  let atoms =
    [ Lit 0; Lit 1; Lit 3; Var "x"; Var "y"; Arr ("table", Var "x"); TableMax ("table", Var "y") ]
  in
  let rec term depth =
    if depth = 0 then List.nth atoms (Random.State.int random (List.length atoms))
    else
      let a = term (depth - 1) and b = term (depth - 1) in
      match Random.State.int random 9 with
      | 0 -> Add (a, b)
      | 1 -> Sub (a, b)
      | 2 -> Mul (a, b)
      | 3 -> Div (a, b)
      | 4 -> Mod (a, b)
      | 5 -> Pow (a, b)
      | 6 -> Add (a, a)
      | 7 -> Add (Mul (a, Lit 3), Add (b, a))
      | _ -> Add (b, Add (a, b))
  in
  let print_shared = shared_printer () in
  for _ = 1 to 400 do
    let expression = term 5 in
    assert (print_shared expression = pp expression);
    assert (print_shared (subst_idx [] expression) = pp expression)
  done;
  for n = 0 to 499 do
    let expression = Var (String.make 40000 'x' ^ string_of_int n) in
    assert (print_shared expression = pp expression)
  done;
  List.iter (fun expression -> assert (print_shared expression = pp expression)) atoms;
  Sys_render.with_render_cache (fun () ->
      let normalizer = !Sys_ast.render_normalizer and printer = !Sys_ast.render_printer in
      let expression = Add (Var "x", Lit 9) in
      let expected = Sys_ast.pp (Sys_ast.fold_pr expression) in
      for n = 0 to 50 do
        Sys_render.with_render_cache (fun () ->
            assert (Sys_ast.pp (Sys_ast.fold_pr (Add (expression, Lit n))) = pp (Add (Var "x", Lit (9 + n)))));
        assert (!Sys_ast.render_normalizer == normalizer);
        assert (!Sys_ast.render_printer == printer)
      done;
      (try Sys_render.with_render_cache (fun () -> raise Exit) with Exit -> ());
      assert (!Sys_ast.render_normalizer == normalizer);
      assert (!Sys_ast.render_printer == printer);
      assert (Sys_ast.pp (Sys_ast.fold_pr expression) = expected));
  with_fold_cache (fun () ->
      for _ = 1 to 400 do
        let expression = term 5 in
        let reference = norm_tree expression in
        assert (equal_shared (norm expression) reference);
        (* A separately allocated copy must canonicalize to the same exact form. *)
        let copied = subst_idx [] expression in
        assert (equal_shared (norm copied) reference)
      done;
      let expression = ref (Add (Sub (Var "x", Var "y"), Lit 3)) in
      for _ = 1 to 18 do
        expression := Add (!expression, !expression)
      done;
      assert (equal_shared (norm !expression) (Add (Mul (Sub (Var "x", Var "y"), Lit 262144), Lit 786432))));
  print_endline
    "normalization sharing: 800 tree-form comparisons, a depth-18 shared DAG, 800 exact printer comparisons, \
     500 cache-turnover and nested renderer restoration controls passed"
