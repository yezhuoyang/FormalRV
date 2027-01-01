open Formalrv_compile
open Qec_ast
open Gexpr

let check label ok = if not ok then failwith ("QEC operand families: " ^ label)
let code = Code.five_qubit
let family name = FFam (code.Code.name, Lit 1, name)

let factor name =
  { lfam = name; patch = Lit 0; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None }

let totals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit 1 }

let source name =
  {
    params = [];
    witness = [];
    codes = [ code ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [];
    prog_formals = [ family "LogicData" ];
    prog_q = Some (Lit 1);
    prog_c = Some (Lit 0);
    prog_anc = Some (Lit 0);
    ftotals = totals;
    body = Stmt (Frame [ factor name ]);
  }

let () =
  let bad = source "LogicDat" in
  let refuse label input =
    match Sys_statevector.refusal input with
    | None -> check (label ^ " silently became data") false
    | Some message ->
        check (label ^ " wrong rejection")
          (try
             ignore (Str.search_forward (Str.regexp_string "unknown operand family") message 0);
             true
           with Not_found -> false)
  in
  refuse "unknown operand" bad;
  refuse "hidden loop operand" { bad with body = ForRange ("i", Lit 0, Lit 0, bad.body) };
  refuse "hidden guard operand" { bad with body = Guard ([], bad.body) };
  let unused =
    { grequires = []; gmagic_in = []; gname = "unused"; gformals = []; gtotals = totals; gbody = bad.body }
  in
  refuse "unused gadget operand" { (source "LogicData") with gadgets = [ unused ] };
  let band = { lo = Lit 0; hi = Lit 1 } and f = factor "Typo" in
  let extraction =
    {
      eblk = { fam = "LogicData"; blk = Lit 0; log = Lit 0 };
      eblocks = 1;
      eanc = Some band;
      edst = band;
      eparents = Some [ f ];
      ephase = None;
      erange = None;
    }
  in
  let payloads =
    [
      MergeOp ([ f ], None);
      Frame [ f ];
      CondFrame ([], [ f ]);
      CondMerge ([], [ f ], []);
      CondMerge ([], [], [ f ]);
      MergeBatch ([ [ f ] ], None);
      Extract (Lit 1, Some extraction);
      Split (Some { sblk = "seam"; yields = [ f ] });
      MeasLogical (f, band);
      PpmRot
        {
          rneg = false;
          rcommuting = true;
          raxis = [ f ];
          rexp = Lit 1;
          rmagic = Lit 1;
          ranc = band;
          rbits = band;
          rrounds = Lit 1;
        };
    ]
  in
  List.iter
    (fun stmt ->
      check "all factor payloads inspected"
        (Result.is_error (Qec_operand_families.validate { bad with body = Stmt stmt })))
    payloads;
  let alias = { (source "Payload") with prog_formals = [ family "Payload" ] } in
  check "a declared alias compiles" (Sys_statevector.refusal alias = None);
  refuse "explicit alias replaces implicit name" { alias with body = (source "LogicData").body };
  check "two data declarations refused"
    (Result.is_error
       (Qec_operand_families.validate { alias with prog_formals = [ family "Payload"; family "Other" ] }));
  check "inherited declared alias in gadget"
    (Qec_operand_families.validate { alias with gadgets = [ { unused with gbody = alias.body } ] } = Ok ());
  check "encoded ancilla role retained" (Qec_operand_families.validate (source "LogicalAncilla") = Ok ());
  let large = List.fold_left (fun p _ -> Seq (p, alias.body)) Skip (List.init 100000 Fun.id) in
  check "100000 statement operands" (Qec_operand_families.validate { alias with body = large } = Ok ());
  check "the plain program compiles" (Sys_statevector.refusal (source "LogicData") = None);
  Printf.printf
    "QEC operand families: %d payloads, hidden bodies, aliases, roles, 100000 statements and 2 compiled \
     programs passed\n"
    (List.length payloads)
