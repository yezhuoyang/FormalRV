(* The names that a listing reads (Sys_names): what binds them, and what the printer refuses. *)

open Formalrv_compile
open Gexpr
open Sys_ast

let check what ok = if not ok then failwith ("listing names: " ^ what)

let file ?(params = []) ?(formals = []) ?(gbody = Skip) body : sys_file =
  let none = { t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 } in
  {
    mhdr = [];
    mblock = [];
    sblock = [];
    params;
    witness = [];
    gadgets = [ { gname = "g"; gformals = formals; gspan = Lit 0; gbody; gtotals = none } ];
    body;
    ftotals = none;
  }

let at e = Op (mk ~at:e Route)
let loop v ?(period = Lit 1) body = ForRange (v, Lit 0, Lit 2, period, body)
let free f = List.rev (Sys_names.of_file f).Sys_names.free

let refused f =
  match Sys_render.render f with (_ : string) -> None | exception Invalid_argument why -> Some why

let () =
  let x = Var "x" and v = Var "v" in
  check "names are in the order of their first use, each once"
    (free (file (Seq (at (Add (Var "b", Var "a")), at (Add (Var "a", Var "c"))))) = [ "b"; "a"; "c" ]);
  check "a gadget's formals are bound in the gadget, not in the program"
    (free (file ~formals:[ "x" ] ~gbody:(at x) Skip) = [] && free (file ~formals:[ "x" ] (at x)) = [ "x" ]);
  check "a loop binds its variable in its body and in its period, not in its bounds"
    (free (file (loop "v" ~period:v (at v))) = []
    && free (file (ForRange ("v", Lit 0, v, Lit 1, Skip))) = [ "v" ]);
  check "a sum binds its variable in its body, not in its bound"
    (free (file (at (Sum ("v", Lit 3, v)))) = [] && free (file (at (Sum ("v", v, Lit 1)))) = [ "v" ]);
  let parity count mask =
    Op (mk (ParityRecord ("v", count, mask, [ { rreg = CRec; rbase = v; rlen = v } ], Lit 1)))
  in
  check "a parity binds its step in its mask and its bands, not in its count"
    (free (file (parity (Lit 2) v)) = [] && free (file (parity v (Lit 1))) = [ "v" ]);
  let reads_table = Sys_names.of_file (file ~params:[ "x" ] (at (Arr ("t", x)))) in
  check "a table's name is no parameter" (reads_table.free = [ "x" ] && Hashtbl.mem reads_table.tables "t");
  check "a declared name is printed" (refused (file ~params:[ "x" ] (at x)) = None);
  check "an undeclared name is refused" (refused (file (at x)) = Some "undeclared system parameters: x");
  check "a name read outside the loop that binds it is refused as such"
    (refused (file (Seq (loop "v" (at v), at v))) = Some "escaped system loop binders: v");
  check "the compiler's own names are no parameters" (refused (file (at (Var "rv_datawidth"))) = None);
  print_endline "listing names: all checks passed"
