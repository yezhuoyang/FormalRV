(* `prefetch-magic` (Prefetch_magic, base case): a gadget whose body opens with its magic request
   (only `alloc`s before it) gets the header clause and loses the request; every call of it is
   preceded by the delivery into the callee's band at the call's logical-ancilla base, and the
   result passes the authoritative `Qec_magic_in.validate`.  A gadget whose request is not first,
   or that requests two states, is left as it is. *)
open Formalrv_compile

let header =
  String.concat "\n"
    [
      "params  i, n";
      "witness i=0, n=2";
      "";
      "codes:";
      "  Surface [[1,1,1]]:";
      "    stab    X[0]";
      "    logX[0] X[0]";
      "    logZ[0] Z[0]";
      "";
    ]

let leaf body =
  Printf.sprintf
    "gadget leaf[LogicData: 1, c: 0, ancilla: 0](a, rv_database, rv_ancillabase, rv_logicalancillabase, \
     rv_synbase, rv_recbase, Surface[1] LogicData, Surface[3*n + 3] LogicalAncilla):\n\
     %s\n"
    (String.concat "\n" (List.map (fun l -> "  " ^ l) body))

let program =
  String.concat "\n"
    [
      "program[LogicData: 1, c: 0, ancilla: 0] (Surface[1] LogicData, Surface[3*n + 3] LogicalAncilla):";
      "  for 0 <= j < n:";
      "    leaf(0, 0, 0, j*3, 0, 0, LogicData, LogicalAncilla)";
      "";
    ]

let file body = header ^ "\n" ^ leaf body ^ "\n" ^ program
let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let rec stmts = function
  | Qec_ast.Seq (a, b) -> stmts a @ stmts b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> stmts b
  | Qec_ast.Skip -> []
  | p -> [ p ]

let magics p =
  List.length (List.filter (function Qec_ast.Stmt (Qec_ast.Magic _) -> true | _ -> false) (stmts p))

let () =
  Optional_passes.prefetch_magic.cell := true;
  let leading =
    file
      [
        "alloc LogicalAncilla[0,3)";
        "1 magic |CCZ> -> LogicalAncilla[0,3)";
        "frame Z[LogicData[rv_database][0]]";
      ]
  in
  let f = Qec_text_input.parse leading in
  let f', dropped = Prefetch_magic.apply f in
  let g = List.hd f'.Qec_ast.gadgets in
  check "the leading request becomes a clause"
    (g.Qec_ast.gmagic_in = [ (Qec_ast.MCczState, { Qec_ast.lo = Gexpr.Lit 0; hi = Gexpr.Lit 3 }) ]
    && dropped = []);
  check "the callee no longer requests" (magics g.Qec_ast.gbody = 0);
  check "the caller requests before each call" (magics f'.Qec_ast.body = 1);
  check "the result passes the authoritative check" (Qec_magic_in.validate f' = Ok ());
  let again = Qec_text_input.parse (Qec_print.render f') in
  check "the result round-trips through the printer" (Qec_print.render again = Qec_print.render f');
  (* not first: a frame before the request *)
  let later =
    Qec_text_input.parse
      (file
         [
           "frame Z[LogicData[rv_database][0]]";
           "alloc LogicalAncilla[0,3)";
           "1 magic |CCZ> -> LogicalAncilla[0,3)";
         ])
  in
  let l', _ = Prefetch_magic.apply later in
  check "a request after another statement is left alone" ((List.hd l'.Qec_ast.gadgets).Qec_ast.gmagic_in = []);
  (* two states in one request *)
  let two =
    Qec_text_input.parse (file [ "alloc LogicalAncilla[0,6)"; "2 magic |CCZ> -> LogicalAncilla[0,6)" ])
  in
  let t', _ = Prefetch_magic.apply two in
  check "a request of two states is left alone" ((List.hd t'.Qec_ast.gadgets).Qec_ast.gmagic_in = []);
  (* a gadget the .qec never calls (a rotation item is called by the staged word walk) *)
  let uncalled =
    Qec_text_input.parse
      (header ^ "\n"
      ^ leaf [ "alloc LogicalAncilla[0,3)"; "1 magic |CCZ> -> LogicalAncilla[0,3)" ]
      ^ "\nprogram[LogicData: 1, c: 0, ancilla: 0] (Surface[1] LogicData, Surface[3*n + 3] LogicalAncilla):\n"
      ^ "  frame Z[LogicData[0][0]]\n")
  in
  let u', _ = Prefetch_magic.apply uncalled in
  check "a gadget no .qec statement calls is left alone" ((List.hd u'.Qec_ast.gadgets).Qec_ast.gmagic_in = []);
  if !fails > 0 then exit 1
