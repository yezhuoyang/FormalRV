open Formalrv_compile
open Qec_ast
open Gexpr

let check label ok = if not ok then failwith ("QEC scalar scope: " ^ label)
let zero = { lo = Lit 0; hi = Lit 1 }

let factor =
  { lfam = "LogicData"; patch = Lit 0; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None }

let family n = FFam (Code.five_qubit.Code.name, n, "LogicData")
let totals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit 3 }

let callee =
  {
    grequires = [];
    gmagic_in = [];
    gname = "touchSized";
    gformals = [ family (Var "n"); FIdx "n" ];
    gbody = Stmt (Frame [ { factor with patch = Sub (Var "n", Lit 1) } ]);
    gtotals = totals;
  }

let source =
  {
    params = [ "k" ];
    witness = [ ("k", 3) ];
    codes = [ Code.five_qubit ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [ callee ];
    prog_formals = [ family (Var "k") ];
    prog_q = Some (Var "k");
    prog_c = Some (Lit 0);
    prog_anc = Some (Lit 0);
    ftotals = { totals with t_qubits = Var "k" };
    body = Call ("touchSized", [ Var "LogicData"; Var "k" ]);
  }

let missing = Sub (Var "missing", Var "missing")
let check_source p = Qec_scalar_scope.validate { source with body = p }

let () =
  check "original name can disappear during folding" (fold missing = Lit 0);
  check "valid complete source" (Qec_scalar_scope.validate source = Ok ());
  let badBand = { zero with hi = missing } and badFactor = { factor with logical = missing } in
  let merged =
    {
      mty = "m";
      mname = "join";
      manc = zero;
      mcheck_anc = badBand;
      mout = zero;
      mcommuting = true;
      mfan = None;
    }
  in
  let extraction =
    {
      eblk = { fam = "LogicData"; blk = Lit 0; log = Lit 0 };
      edst = zero;
      eblocks = 1;
      eanc = Some zero;
      eparents = Some [ badFactor ];
      ephase = None;
      erange = None;
    }
  in
  let payloads =
    [
      Alloc (APhys, badBand);
      PrepPlus badBand;
      PrepState (PSYPlus, PFresh badBand);
      Request (RRect (Lit 0, missing, Lit 1));
      Request (RCells [ (Lit 0, missing) ]);
      MergeOp ([ factor ], Some merged);
      CondMerge ([], [], [ badFactor ]);
      MergeBatch ([ [ badFactor ] ], None);
      Extract (Lit 1, Some extraction);
      Extract (missing, None);
      Split (Some { sblk = "join"; yields = [ badFactor ] });
      Decode (Lit 1, Some (CSyn, badBand));
      Decode (missing, None);
      Magic (MTState, Lit 1, Some badBand);
      Magic (MTState, missing, None);
      Frame [ badFactor ];
      CondFrame ([ SelBits (CRec, badBand, 0) ], [ factor ]);
      MeasLogical (factor, badBand);
      PpmRot
        {
          rneg = false;
          rcommuting = true;
          raxis = [ factor ];
          rexp = Lit 1;
          rmagic = Lit 1;
          ranc = zero;
          rbits = badBand;
          rrounds = Lit 1;
        };
    ]
  in
  List.iteri
    (fun i s -> check ("payload " ^ string_of_int i) (Result.is_error (check_source (Stmt s))))
    payloads;
  let badCall = Call ("touchSized", [ Var "LogicData"; missing ]) in
  let controls =
    [
      badCall;
      ForRange ("i", Lit 0, Lit 0, badCall);
      Guard ([], badCall);
      ForRange ("i", missing, Lit 0, Skip);
      ForRange ("k", Lit 0, Lit 0, Skip);
      Seq (ForRange ("i", Lit 0, Lit 1, Skip), Call ("touchSized", [ Var "LogicData"; Var "i" ]));
    ]
  in
  List.iter (fun p -> check "hidden or escaped scalar" (Result.is_error (check_source p))) controls;
  let unused =
    { callee with gname = "unused"; gformals = []; gbody = Stmt (Frame [ { factor with patch = missing } ]) }
  in
  let badFiles =
    [
      { source with gadgets = [ callee; unused ] };
      { source with gadgets = [ { callee with gformals = [ family missing; FIdx "n" ] } ] };
      { source with ftotals = { totals with t_anc = missing } };
      { source with witness = [ ("absent", 0) ] };
      { source with params = [ "k"; "k" ] };
    ]
  in
  List.iter
    (fun input -> check "compiler accepted malformed original syntax" (Sys_statevector.refusal input <> None))
    badFiles;
  check "lexically bound loop survives"
    (check_source (ForRange ("i", Lit 2, Lit 4, Call ("touchSized", [ Var "LogicData"; Var "i" ]))) = Ok ());
  check "table indices checked"
    (Result.is_error (check_source (Stmt (Frame [ { factor with patch = TableMax ("table", missing) } ]))));
  let large = List.fold_left (fun p _ -> Seq (p, source.body)) Skip (List.init 100000 Fun.id) in
  check "100000 original call sites" (check_source large = Ok ());
  check "the source compiles" (Sys_statevector.refusal ~point:[ ("k", 3) ] source = None);
  Printf.printf
    "QEC scalar scope: %d statement payloads, %d hidden/escaped controls, %d malformed files, tables, 100000 \
     calls and a compiled program passed\n"
    (List.length payloads) (List.length controls) (List.length badFiles)
