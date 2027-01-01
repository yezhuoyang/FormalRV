open Formalrv_compile
open Gexpr

let () =
  with_fold_cache (fun () ->
      let rec shared n =
        if n = 0 then Var "x"
        else
          let child = shared (n - 1) in
          Add (child, child)
      in
      let expression = shared 25 in
      let allocated = Gc.allocated_bytes () in
      let normalized = fold expression in
      let words = (Gc.allocated_bytes () -. allocated) /. 8. in
      assert (words < 100000.);
      assert (fold expression == normalized);
      (* Sharing must survive normalization: otherwise a subsequent caller expands the tree. *)
      let rec compact n = function
        | Var "x" when n = 0 -> ()
        | Add (a, b) when n > 0 && a == b -> compact (n - 1) a
        | _ -> failwith "normalization duplicated a shared subtree"
      in
      compact 25 normalized;
      (* Two separately built DAGs need exact equality without expanding their shared children.
     The right-hand mutation must be found after comparing an enormous equal prefix. *)
      let independent = shared 35 and independent_again = shared 35 in
      assert (not (mentions "missing" independent));
      assert (mentions "x" independent);
      assert (subst_idx [ ("x", Var "x") ] independent |> equal_shared independent);
      let replaced = subst_idx [ ("x", Var "y"); ("y", Lit 0) ] independent in
      (* Substitution is simultaneous, even when a replacement is itself an env key. *)
      assert ((not (mentions "x" replaced)) && mentions "y" replaced);
      let rec check_shared n = function
        | Var "y" when n = 0 -> ()
        | Add (a, b) when n > 0 && a == b -> check_shared (n - 1) a
        | _ -> failwith "substitution expanded the shared expression"
      in
      check_shared 35 replaced;
      (match bound_over ~v:"missing" ~lo:(Lit 0) ~hi:(Lit 3) independent with
      | Some result -> assert (result == independent)
      | None -> failwith "binder-free bound was refused");
      assert (bound_over ~v:"x" ~lo:(Lit 0) ~hi:(Lit 3) independent = Some (Lit (1 lsl 36)));
      assert (independent != independent_again);
      assert (equal_shared independent independent_again);
      assert (not (equal_shared (Sub (independent, Var "x")) (Sub (independent_again, Var "y"))));
      assert (fold (Sub (Add (independent, Lit 7), independent_again)) = Lit 7);
      assert (fold (Sub (Add (independent, Lit 3), Add (independent_again, Lit 7))) = Lit 0);
      assert (norm independent = Mul (Var "x", Lit (1 lsl 35)));
      assert (
        norm (Sub (independent, independent_again))
        = Sub (Mul (Var "x", Lit (1 lsl 35)), Mul (Var "x", Lit (1 lsl 35))));
      let atoms = [ Lit 0; Lit 7; Var "x"; Var "y" ] in
      let terms =
        atoms
        @ List.concat_map
            (fun a ->
              List.concat_map
                (fun b -> [ Add (a, b); Sub (a, b); Mul (a, b); Pow (a, b); Div (a, b); Mod (a, b) ])
                atoms)
            atoms
        @ List.concat_map (fun a -> [ Arr ("t", a); TableMax ("t", a); Arr ("u", a) ]) atoms
      in
      List.iter (fun a -> List.iter (fun b -> assert (equal_shared a b = (a = b))) terms) terms;
      let random = Random.State.make [| 9739; 1160; 2026 |] in
      let rec sample depth =
        if depth = 0 then List.nth atoms (Random.State.int random (List.length atoms))
        else
          let a = sample (depth - 1) and b = sample (depth - 1) in
          match Random.State.int random 9 with
          | 0 | 1 -> Add (a, b)
          | 2 -> Sub (a, b)
          | 3 -> Mul (a, b)
          | 4 -> Div (a, b)
          | 5 -> Mod (a, b)
          | 6 -> Pow (a, b)
          | 7 -> Arr ("t", a)
          | _ -> TableMax ("t", a)
      in
      for _ = 1 to 1000 do
        let term = sample 5 in
        assert (norm term = norm_tree term)
      done;
      let ordered = Add (Mul (Var "x", Lit 0), Add (Var "y", Var "x")) in
      assert (norm ordered = Add (Var "x", Var "y"));
      (match norm (Add (Mul (Var "x", Lit max_int), Var "x")) with
      | _ -> failwith "normalization hid coefficient overflow"
      | exception Refused _ -> ());
      let prefix = Mul (independent, independent) in
      assert (cancel_equal_addends (Add (prefix, Var "x")) (Add (prefix, Var "y")) = (Var "x", Var "y"));
      assert (Qec_ast.idx_equal (Add (prefix, Lit 7)) (Add (prefix, Lit 8)) = Lit 0);
      let pairs =
        [
          (Add (Var "x", Var "y"), Add (Var "x", Lit 3));
          (Add (Var "x", Var "y"), Add (Lit 3, Var "x"));
          (Add (Var "x", Var "y"), Add (Var "y", Lit 3));
          (Add (Var "x", Var "y"), Add (Lit 3, Var "y"));
          (Add (Var "x", Var "y"), Var "x");
          (Var "x", Add (Var "y", Var "x"));
          (Sub (Var "x", Var "y"), Sub (Var "x", Lit 3));
          (Mul (Var "x", Var "y"), Mul (Var "x", Lit 3));
        ]
      in
      for x = 0 to 8 do
        for y = 0 to 8 do
          let env = function "x" -> x | "y" -> y | _ -> 0 in
          List.iter
            (fun (a, b) ->
              let c, d = cancel_equal_addends a b in
              assert (idx_eval env a = idx_eval env b = (idx_eval env c = idx_eval env d));
              assert (idx_eval env (Qec_ast.idx_equal a b) = if idx_eval env a = idx_eval env b then 1 else 0))
            pairs
        done
      done;
      (match Qec_ast.idx_equal (Add (Lit max_int, Lit 1)) (Add (Lit max_int, Lit 1)) with
      | _ -> failwith "alias cancellation hid original overflow"
      | exception Refused _ -> ());
      for x = 0 to 8 do
        for y = 0 to 8 do
          let env = function "x" -> x | "y" -> y | _ -> 0 in
          let terms =
            [
              Sub (Add (Var "x", Lit 3), Var "y");
              Mul (Add (Var "x", Lit 1), Sub (Var "y", Lit 3));
              Sub (Add (Var "x", Var "y"), Var "x");
              Div (Add (Var "x", Lit 9), Add (Var "y", Lit 1));
            ]
          in
          List.iter
            (fun term ->
              assert (idx_eval env (fold term) = idx_eval env term);
              assert (fold term = fold_uncached term))
            terms
        done
      done;
      let overflow = Add (Lit max_int, Lit 1) in
      for _ = 1 to 2 do
        match fold overflow with
        | _ -> failwith "overflow became an accepted cached value"
        | exception Refused _ -> ()
      done;
      Printf.printf
        "local index scaling: 26 shared levels represent 33554432 leaves; %.0f allocated words; arithmetic \
         and overflow controls passed\n"
        words)
