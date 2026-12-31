open Formalrv_compile
open Gexpr
open Sys_ast

let zero = { t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 }

let wrap e =
  let result = ref e in
  for _ = 1 to 64 do
    result := Add (!result, Lit 0)
  done;
  !result

let expressions = List.init 96 (fun i -> ("local" ^ string_of_int i, wrap (Var ("local" ^ string_of_int i))))
let op e = Op (mk (Gate1q "H") ~at:e)
let scoped = seq_all (List.map (fun (name, e) -> ForRange (name, Lit 0, Lit 1, Lit 0, op e)) expressions)

let file body =
  { mhdr = []; mblock = []; sblock = []; params = []; witness = []; gadgets = []; ftotals = zero; body }

let rejected f =
  match f () with () -> failwith "collision cache hid scope escape" | exception Sys_scope.Invalid _ -> ()

let () =
  let hashes = List.map (fun (_, e) -> index_node_hash e) expressions |> List.sort_uniq compare in
  if List.length hashes <> 1 then failwith "fixture no longer forces one collision bucket";
  Sys_scope.validate (file scoped);
  List.iter (fun (_, e) -> rejected (fun () -> Sys_scope.validate (file (Seq (scoped, op e))))) expressions;
  let names = List.map fst expressions in
  let all = seq_all (List.map (fun (_, e) -> op e) expressions) in
  Sys_scope.validate { (file all) with params = names };
  rejected (fun () -> Sys_scope.validate { (file (Seq (all, op (wrap (Lit (-1)))))) with params = names });
  let rec doubling depth e = if depth = 0 then e else doubling (depth - 1) (Add (e, e)) in
  Sys_scope.validate { (file (op (doubling 40 (Var "x")))) with params = [ "x" ] };
  print_endline
    "scope collision cache: 96 colliding names, 96 escaped-scope refusals, negative literals and depth-40 \
     shared DAG passed"
