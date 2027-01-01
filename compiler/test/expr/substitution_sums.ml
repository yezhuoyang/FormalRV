(* Substitution under sums: the value of an expression after it is the value of the expression where the variables
   have the substituted values.  The variables of the sums, the free variables and the variables in the values have
   the same few names, so a substitution that captures one changes a value. *)

open Formalrv_compile
open Gexpr

let names = [ "i"; "j"; "rv_i" ]

let rec random state depth =
  let sub () = random state (depth - 1) in
  match Random.State.int state (if depth = 0 then 2 else 7) with
  | 0 -> Lit (Random.State.int state 4)
  | 1 | 2 -> Var (List.nth names (Random.State.int state 3))
  | 3 ->
      let a = sub () in
      Add (a, sub ())
  | 4 ->
      let a = sub () in
      Mul (a, sub ())
  | _ ->
      let v = List.nth names (Random.State.int state 3) in
      (* a range of at most three trips keeps the values small *)
      Sum (v, Mod (sub (), Lit 4), sub ())

let () =
  let state = Random.State.make [| 20270101 |] in
  let renamed = ref 0 in
  let rec sums = function
    | Sum (v, n, b) -> (v :: sums n) @ sums b
    | Add (a, b) | Mul (a, b) | Mod (a, b) -> sums a @ sums b
    | _ -> []
  in
  for _ = 1 to 20_000 do
    let e = random state 4 in
    let env = List.map (fun v -> (v, random state 1)) names in
    let point = List.mapi (fun k v -> (v, k + Random.State.int state 2)) names in
    let wanted = Prog.eval_e (List.map (fun (v, value) -> (v, Prog.eval_e point value)) env) e in
    List.iter
      (fun (which, result) ->
        if sums result <> sums e then incr renamed;
        if Prog.eval_e point result <> wanted then begin
          Printf.printf "%s: %s\nbecomes %s\n" which (Prog.pretty e) (Prog.pretty result);
          List.iter (fun (v, value) -> Printf.printf "  %s := %s\n" v (Prog.pretty value)) env;
          failwith "a substitution changed the value"
        end)
      [ ("subst_e", Prog.subst_e env e); ("subst_idx", subst_idx env e) ]
  done;
  if !renamed < 1000 then failwith "too few sums were renamed for a test";
  Printf.printf "substitution under sums: 20000 expressions, %d times a sum took another name\n" !renamed
