open Formalrv_compile
open Gexpr

let check message ok = if not ok then failwith ("maintenance window: " ^ message)
let count = Var "count"
let excluded = [Var "x"; Var "y"; Var "z"]
let uncovered p = List.fold_left (fun enabled other ->
  fold (Mul (enabled, Sub (Lit 1, Qec_ast.idx_equal p other)))) (Lit 1) excluded
let first, last = Rules2.maintenance_window count (List.length excluded) uncovered
let indices lo hi = List.init (max 0 (hi - lo)) (fun i -> lo + i)

let () =
  let cases = ref 0 in
  for n = 0 to 7 do
    for x = 0 to 8 do for y = 0 to 8 do for z = 0 to 8 do
      let env = function "count" -> n | "x" -> x | "y" -> y | "z" -> z
        | name -> failwith ("unexpected parameter " ^ name) in
      let eval = idx_eval env in
      let active p = eval (uncovered (Lit p)) = 1 in
      let before = List.filter active (indices 0 n) in
      let after = List.filter active (indices (eval first) (eval last)) in
      check "every active block preserved, including aliases and out-of-range exclusions"
        (before = after);
      check "endpoints stay in declared family" (eval first <= n && eval last <= n);
      if before = [] then check "fully excluded family has zero schedule span"
        (eval last <= eval first);
      incr cases
    done done done
  done;
  let env = function "count" -> 2 | "x" -> 0 | "y" -> 1 | "z" -> 1 | _ -> 0 in
  check "two protected parents reserve no idle window"
    (idx_eval env (Sub (last, first)) = 0);
  let context = Rules2.ctx2_of (Code.rotated_surface 3) in
  let maintenance = Rules2.maintain_block context Sys_ast.RData (Lit 0) (Lit 2) in
  let rec records = function
    | Sys_ast.Case (_,arms) -> List.concat_map (fun (_,b) -> records b) arms
    | Sys_ast.Skip | Sys_ast.Call _ -> []
    | Sys_ast.Op op -> op.Sys_ast.reads @ op.Sys_ast.writes
    | Sys_ast.Seq (a,b) -> records a @ records b
    | Sys_ast.ForRange (_,_,_,_,body) | Sys_ast.Guard (_,body) | Sys_ast.GuardNot (_,body) -> records body in
  let bands = records maintenance in
  check "maintenance has actual measurement and decode records" (List.length bands = 9);
  check "producers and decoder share the compiler-owned relocation namespace"
    (List.for_all (fun band -> band.Sys_ast.rreg = Sys_ast.CSeam) bands);
  Printf.printf "maintenance window: %d symbolic-instance controls passed\n" !cases
