open Formalrv_compile
open Gexpr
open Sysc_ir

(* `presence-split`'s work census (Presence_split.census) of a body with many operations of one kind is
   their count, not a chain of one addition per operation: a whole-block readout writes one
   measurement per qubit of the block, and comparing two chains thousands deep held Gidney2025's
   P presence-split for hours. *)
let check label ok = if not ok then failwith ("presence census: " ^ label)

let () =
  let n = 20_000 in
  let body = seq_all (IDef ("o", Lit n, Rec)
                      :: List.init n (fun i -> Op (Meas (Sys_ast.BZ, QD (Lit i), BI ("o", Lit i, Lit 1))))) in
  (match Presence_split.census body with
   | Some [ (_, Lit c) ] -> check "a literal count" (c = n)
   | _ -> check "one kind, counted" false);
  (* in a loop: the body's count summed over the range, the same work as the loop twice over half
     the range *)
  let whole = For ("v", Lit 0, Var "m", body)
  and halves = seq_all [ For ("v", Lit 0, Var "h", body); For ("v", Var "h", Mul (Lit 2, Var "h"), body) ] in
  check "a body's census against itself" (Presence_split.same_census whole whole);
  check "a loop and its two halves (m = 2h) differ where m is not 2h" (not (Presence_split.same_census whole halves))
