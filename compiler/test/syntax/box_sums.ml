(* Sysc_box: a sum met again inside `with_sums` is not evaluated again.

   - `inputs`: the subterms of a sum's body that mention no binder, the sum's own or one bound
     inside it; controls: a term that mentions a binder is entered, a literal is no input.
   - 300 random indices with nested sums over tables, each at 12 environments (points and
     intervals): the interval inside `with_sums`, where the sums of one index are met again at the
     next environment and the sums of an earlier index in a later one, is the interval outside it.
   - the memo is used: a value put in its place comes back; SYSC_BOX_CHECK=1 stops on it. *)
open Formalrv_compile
open Gexpr
module B = Sysc_box

let check label ok = if not ok then failwith ("box sums: " ^ label)
let v x = Var x

let () =
  Sys_ast.register_table "boxT" [| 3; 0; 5; 1; 4; 2; 6; 0; 2; 7; 1; 3; 5; 0; 4; 2 |];
  Sys_ast.register_table "boxS" [| 0; 2; 1; 4; 3; 6; 5; 8; 7; 9; 2; 0; 1; 3; 5; 4 |];
  (* the inputs *)
  let same a b = List.length a = List.length b && List.for_all2 (fun x y -> x = y) a b in
  let x = Add (v "a", v "b") in
  check "a body that reads the environment through one closed term has that input"
    (same (B.inputs "k" (Arr ("boxT", Add (v "k", Arr ("boxS", x))))) [ Arr ("boxS", x) ]);
  check "a closed body is its own input" (same (B.inputs "k" (Mul (x, Lit 2))) [ Mul (x, Lit 2) ]);
  check "a body of binders and literals has none" (B.inputs "k" (Mul (v "k", Lit 2)) = []);
  check "a term under an inner binder is no input; what it reads beside the binder is"
    (same (B.inputs "k" (Sum ("j", v "a", Add (v "j", Mul (v "k", v "b"))))) [ v "a"; v "b" ]);
  check "an inner sum that mentions no binder outside its own is one input"
    (same
       (B.inputs "k" (Add (v "k", Sum ("j", v "a", Add (v "j", v "b")))))
       [ Sum ("j", v "a", Add (v "j", v "b")) ]);
  check "a name an inner sum binds again is that sum's binder"
    (same (B.inputs "k" (Sum ("k", v "a", v "k"))) [ Sum ("k", v "a", v "k") ]);
  (* random indices *)
  let rng = Random.State.make [| 20261010 |] in
  let pick l = List.nth l (Random.State.int rng (List.length l)) in
  let rec term binders depth =
    let leaf () =
      match Random.State.int rng 4 with
      | 0 -> Lit (Random.State.int rng 4)
      | 1 -> v (pick [ "a"; "b" ])
      | _ -> if binders = [] then v (pick [ "a"; "b" ]) else v (pick binders)
    in
    if depth = 0 then leaf ()
    else
      match Random.State.int rng 9 with
      | 0 -> Add (term binders (depth - 1), term binders (depth - 1))
      | 1 -> Mul (term binders (depth - 1), leaf ())
      | 2 -> Sub (term binders (depth - 1), leaf ())
      | 3 -> Arr (pick [ "boxT"; "boxS" ], term binders (depth - 1))
      | 4 -> Div (term binders (depth - 1), Lit (1 + Random.State.int rng 3))
      | 5 -> Sub (Lit 1, Sub (Lit 1, term binders (depth - 1)))
      | 6 | 7 ->
          let w = Printf.sprintf "k%d" (List.length binders) in
          let bound =
            match Random.State.int rng 3 with
            | 0 -> Lit (Random.State.int rng 5)
            | 1 -> Arr ("boxT", term binders 1)
            | _ -> term binders 1
          in
          Sum (w, bound, term (w :: binders) (depth - 1))
      | _ -> leaf ()
  in
  let envs =
    List.init 12 (fun i ->
        let a = B.point (i mod 5) in
        let b =
          if i mod 4 = 3 then (i mod 3, Some ((i mod 3) + 2))
          else if i = 10 then (1, None)
          else B.point (i / 2 mod 4)
        in
        [ ("a", a); ("b", b) ])
  in
  let indices = List.init 300 (fun _ -> Sum ("k", term [] 1, term [ "k" ] 3)) in
  let plain = List.map (fun e -> List.map (fun env -> B.eval env e) envs) indices in
  let met = B.with_sums (fun () -> List.map (fun e -> List.map (fun env -> B.eval env e) envs) indices) in
  check "inside `with_sums` every interval is the interval outside it" (plain = met);
  check "the memo is closed again" (!B.sums = None);
  let terms =
    List.fold_left (fun n l -> n + List.length (List.filter (fun (_, h) -> h <> Some 0) l)) 0 plain
  in
  check "the random sums are not all empty" (terms > 1000);
  (* the memo is used, and the check sees a value that is not the sum's *)
  let e = Sum ("k", Lit 4, Arr ("boxT", Add (v "k", v "a"))) in
  let env = [ ("a", B.point 1) ] in
  let truth = B.eval env e in
  check "the sum of four table entries" (truth = B.point (0 + 5 + 1 + 4));
  let spoil () =
    match !B.sums with
    | Some m ->
        B.SumNode.iter
          (fun _ (_, values) ->
            Hashtbl.filter_map_inplace
              (fun _ (lo, hi) -> Some (lo + 1, Option.map (fun h -> h + 1) hi))
              values)
          m.B.met
    | None -> failwith "box sums: the memo is not open"
  in
  check "a sum met again has the value kept for it"
    (B.with_sums (fun () ->
         ignore (B.eval env e);
         spoil ();
         B.eval env e)
    = B.point 11);
  Unix.putenv "SYSC_BOX_CHECK" "1";
  check "with the check the same intervals"
    (B.with_sums (fun () -> List.map (fun e -> List.map (fun env -> B.eval env e) envs) indices) = plain);
  check "the check stops on a kept value that is not the sum's"
    (match
       B.with_sums (fun () ->
           ignore (B.eval env e);
           spoil ();
           B.eval env e)
     with
    | _ -> false
    | exception Failure _ -> true);
  check "the memo is closed after a failure" (!B.sums = None);
  Unix.putenv "SYSC_BOX_CHECK" "0";
  print_endline
    "ok   box sums: inputs; 300 random nested sums at 12 environments; the memo is used; the check"
