open Formalrv_compile
open Qec_ast
open Gexpr

let source code =
  let b = { lo = Lit 0; hi = Lit (Code.check_count code) } in
  let parent =
    { lfam = "Q"; patch = Lit 0; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None }
  in
  let body =
    seq_all
      [
        Stmt
          (Extract
             ( Lit 1,
               Some
                 {
                   eblk = { fam = "Q"; blk = Lit 0; log = Lit 0 };
                   edst = b;
                   eblocks = 1;
                   eanc = Some b;
                   eparents = Some [ parent ];
                   ephase = None;
                   erange = None;
                 } ));
        Stmt (Decode (Lit 1, Some (CSyn, b)));
      ]
  in
  {
    params = [];
    witness = [];
    codes = [ code ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [];
    prog_formals = [ FFam (code.Code.name, Lit 1, "Q") ];
    prog_q = Some (Lit 1);
    prog_c = Some (Lit 0);
    prog_anc = Some b.hi;
    body;
    ftotals = { t_qubits = Lit 1; t_bits = b.hi; t_anc = b.hi };
  }

let replace old next text =
  let n = String.length old in
  let rec go i =
    if i + n > String.length text then failwith ("test replacement absent: " ^ old)
    else if String.sub text i n = old then
      String.sub text 0 i ^ next ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1)
  in
  go 0

let refused text =
  match Qec_text_input.parse text with
  | _ -> failwith "malformed QEC text was accepted"
  | exception Qec_text_operands.Error _ -> ()

let () =
  List.iter
    (fun code ->
      let input = source code in
      let text = Qec_print.render input in
      let parsed = Qec_text_input.parse text in
      assert (parsed.codes = input.codes);
      assert (parsed.body = input.body);
      assert (parsed.ftotals = input.ftotals);
      assert (Qec_print.render parsed = text))
    [ Code.rotated_surface 3; Code.of_name "steane" 3; Code.of_name "fivequbit" 3 ];
  let base = Code.rotated_surface 3 in
  let signed =
    {
      base with
      Code.stabs = List.mapi (fun i r -> if i = 0 then { r with Code.negative = true } else r) base.Code.stabs;
    }
  in
  let signed_parsed = Qec_text_input.parse (Qec_print.render (source signed)) in
  assert (signed_parsed.codes = [ signed ]);
  let input = source base in
  let text = Qec_print.render input in
  List.iter refused
    [
      text ^ "unknown declaration\n";
      text ^ "program[LogicData: 1, c: 0, ancilla: 8] (Surface[1] Q):\n  skip\n";
      replace "decode rounds=1 syndrome[0,8)" "teleport Q[0][0]" text;
      replace "extract Q[0][0]" "extract Missing[0][0]" text;
      replace " using ancilla[0,8)" "" text;
      replace "syndrome[0,8)" "syndrome[0,8) discarded" text;
      replace "ancilla: 8" "ancilla: 8, q: 1" text;
      replace "  decode" "    decode" text;
      "codes:\n";
      replace "program[" "gadget orphan[" text;
      text ^ "resource { extracts: 0 }\n";
    ];
  let g =
    {
      grequires = [];
      gmagic_in = [];
      gname = "round";
      gformals = input.prog_formals;
      gbody = input.body;
      gtotals = input.ftotals;
    }
  in
  let composite =
    {
      input with
      params = [ "n" ];
      witness = [ ("n", 2) ];
      gadgets = [ g ];
      body = ForRange ("i", Lit 0, Var "n", Call ("round", [ Var "Q" ]));
    }
  in
  let parsed = Qec_text_input.parse (Qec_print.render composite) in
  assert (parsed.body = composite.body && parsed.gadgets = composite.gadgets);
  Printf.printf
    "QEC text input: three code round trips, signed checks, nested call structure, and 11 refusal controls \
     passed\n"

let () =
  let input = source (Code.rotated_surface 3) in
  let axis k = { lfam = "Q"; patch = Lit 0; logical = Lit 0; lkind = k; bound_depth = 0; lsel = None } in
  let read rg lo hi = SelBits (rg, { lo; hi }, 0) in
  let groups =
    [
      read CRec (Lit 0) (Lit 2);
      read CRec (Lit 1) (Lit 2);
      read CSyn (Lit 0) (Var "n");
      read CRec (Lit 3) (Lit 3);
    ]
  in
  let body =
    ForRange
      ( "i",
        Lit 0,
        Var "n",
        Guard
          ( groups,
            seq_all
              [
                Stmt (Frame [ axis Qppm_ast.X; axis Qppm_ast.Z ]);
                Guard
                  ( [ read CRec (Var "i") (Add (Var "i", Lit 1)) ],
                    Stmt (CondFrame (groups, [ axis Qppm_ast.Y ])) );
              ] ) )
  in
  let guarded = { input with params = [ "n" ]; witness = [ ("n", 2) ]; body } in
  let text = Qec_print.render guarded in
  let parsed = Qec_text_input.parse text in
  assert (parsed.body = guarded.body);
  assert (Qec_print.render parsed = text);
  List.iter
    (fun groups ->
      List.iter
        (fun body ->
          let input = { input with body } in
          assert ((Qec_text_input.parse (Qec_print.render input)).body = body))
        [ Guard (groups, Skip); Stmt (CondFrame (groups, [ axis Qppm_ast.X ])) ])
    [ []; [ read CRec (Lit 0) (Lit 0) ]; [ read CRec (Lit 0) (Lit 1); read CRec (Lit 0) (Lit 1) ] ];
  let text = Qec_print.render { input with body = Guard ([ read CRec (Lit 0) (Lit 1) ], Skip) } in
  List.iter refused
    [
      replace "when c[0,1):" "when c[0,1)" text;
      replace "when c[0,1):" "when c[0,1),:" text;
      replace "when c[0,1):" "when c[0,1), unknown:" text;
      replace "when c[0,1):" "when c[0,1] :" text;
      replace "when c[0,1):" "when seam:" text;
      replace "    skip" "  skip" text;
      replace "    skip" "    frame on c[0,1)" text;
      replace "    skip" "    frame on c[0,1) X[Q[0][0]] discarded" text;
    ];
  print_endline
    "QEC guard text: nested loops/guards, conditional products, exact parity groups, and 8 refusal controls \
     passed"

(* A factor under a source cell has a space inside (`Z[..]^source c[i]`); a
   product of such factors is read back factor by factor. *)
let () =
  let input = source (Code.rotated_surface 3) in
  let under s k = { lfam = "Q"; patch = Lit 0; logical = Lit 0; lkind = k; bound_depth = 0; lsel = s } in
  let cell i = Some (SelSrc (Qppm_ast.C, i)) in
  let products =
    [
      [ under (cell (Lit 3)) Qppm_ast.Z; under (cell (Lit 3)) Qppm_ast.X ];
      [
        under (cell (Var "i")) Qppm_ast.X;
        under None Qppm_ast.Z;
        under (cell (Add (Var "i", Lit 1))) Qppm_ast.Y;
      ];
      [ under (Some (SelNot (SelSrc (Qppm_ast.M, Lit 0)))) Qppm_ast.Z; under (cell (Lit 1)) Qppm_ast.Z ];
    ]
  in
  List.iter
    (fun product ->
      let body = ForRange ("i", Lit 0, Lit 2, Stmt (Frame product)) in
      let text = Qec_print.render { input with body } in
      let parsed = Qec_text_input.parse text in
      assert (parsed.body = body);
      assert (Qec_print.render parsed = text))
    products;
  let text = Qec_print.render { input with body = Stmt (Frame [ under (cell (Lit 3)) Qppm_ast.Z ]) } in
  List.iter refused
    [
      replace "^source c[3]" "^source" text;
      replace "^source c[3]" "^source c[3] c[3]" text;
      replace "^source c[3]" "^source q[3]" text;
    ];
  print_endline "QEC factor text: products of factors under source cells and 3 refusal controls passed"
