open Formalrv_compile
open Gexpr
open Qec_ast

let check label ok = if not ok then failwith ("QEC family scope: " ^ label)
let family name = FFam (Code.five_qubit.Code.name, Lit 1, name)

let gadget =
  {
    grequires = [];
    gmagic_in = [];
    gname = "touch";
    gformals = [ family "LogicData" ];
    gtotals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit 1 };
    gbody =
      Stmt
        (Frame
           [
             {
               lfam = "LogicData";
               patch = Lit 0;
               logical = Lit 0;
               lkind = Qppm_ast.Z;
               bound_depth = 0;
               lsel = None;
             };
           ]);
  }

let source argument : qec_file =
  {
    params = [];
    witness = [];
    codes = [ Code.five_qubit ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [ gadget ];
    prog_formals = [ family "LogicData" ];
    prog_q = Some (Lit 1);
    prog_c = Some (Lit 0);
    prog_anc = Some (Lit 0);
    ftotals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit 1 };
    body = Call ("touch", [ Var argument ]);
  }

let () =
  let good = source "LogicData" in
  check "the valid call compiles" (Sys_statevector.refusal good = None);
  let cases =
    [
      ("misspelled family", source "LogicDat");
      ( "swapped data/ancilla family",
        { (source "LogicalAncilla") with prog_formals = [ family "LogicData"; family "LogicalAncilla" ] } );
      ("undeclared caller family", { good with prog_formals = [] });
      ( "wrong callee code",
        { good with gadgets = [ { gadget with gformals = [ FFam ("Steane", Lit 1, "LogicData") ] } ] } );
      ("wrong caller code", { good with prog_formals = [ FFam ("Steane", Lit 1, "LogicData") ] });
      ( "hidden zero-trip call",
        { good with body = ForRange ("i", Lit 0, Lit 0, Call ("touch", [ Var "Typo" ])) } );
      ( "guarded unknown call",
        { good with body = Guard ([ SelBits (CRec, { lo = Lit 0; hi = Lit 0 }, 0) ], Call ("absent", [])) } );
      ( "uncalled invalid gadget",
        {
          good with
          gadgets =
            gadget :: [ { gadget with gname = "uncalled"; gbody = Call ("touch", [ Var "LogicalAncilla" ]) } ];
        } );
      ("duplicate gadget declaration", { good with gadgets = [ gadget; gadget ] });
    ]
  in
  List.iter
    (fun (label, input) -> check (label ^ " was silently accepted") (Sys_statevector.refusal input <> None))
    cases;
  check "full signature identity erasure"
    (Qec_call_arguments.project_identity
       [ FIdx "n"; family "LogicData"; FIdx "m"; family "LogicalAncilla" ]
       [ Var "m"; Var "LogicData"; Var "n"; Var "LogicalAncilla" ]
    = Ok [ ("n", Var "m"); ("m", Var "n") ]);
  let large = List.fold_left (fun body _ -> Seq (body, good.body)) Skip (List.init 100000 Fun.id) in
  check "100000 calls inspected without expanding their bodies"
    (Qec_call_arguments.validate_families ~code:Code.five_qubit.Code.name { good with body = large } = Ok ());
  Printf.printf
    "QEC family scope: valid call, %d rejected controls, and 100000 structural call sites passed\n"
    (List.length cases)
