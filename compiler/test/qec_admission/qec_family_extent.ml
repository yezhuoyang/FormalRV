open Formalrv_compile
open Gexpr
open Qec_ast

let check label ok = if not ok then failwith ("QEC family extent: " ^ label)
let family count = FFam (Code.five_qubit.Code.name, count, "LogicData")

let gadget =
  {
    grequires = [];
    gmagic_in = [];
    gname = "touchSized";
    gformals = [ family (Var "n"); FIdx "n" ];
    gtotals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = Lit 3 };
    gbody =
      Stmt
        (Frame
           [
             {
               lfam = "LogicData";
               patch = Sub (Var "n", Lit 1);
               logical = Lit 0;
               lkind = Qppm_ast.Z;
               bound_depth = 0;
               lsel = None;
             };
           ]);
  }

let source available argument : qec_file =
  {
    params = [];
    witness = [];
    codes = [ Code.five_qubit ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [ gadget ];
    prog_formals = [ family available ];
    prog_q = Some available;
    prog_c = Some (Lit 0);
    prog_anc = Some (Lit 0);
    ftotals = { t_bits = Lit 0; t_anc = Lit 0; t_qubits = available };
    body = Call ("touchSized", [ Var "LogicData"; argument ]);
  }

let admit input = Qec_call_arguments.validate_families ~code:Code.five_qubit.Code.name input

let () =
  let good = source (Lit 3) (Lit 2) in
  check "callee may use a prefix of caller family" (admit good = Ok ());
  let symbolic = { (source (Var "k") (Var "k")) with params = [ "k" ]; witness = [ ("k", 2) ] } in
  check "simultaneous scalar substitution before extent comparison" (admit symbolic = Ok ());
  let outer =
    {
      gadget with
      gname = "outer";
      gformals = [ FIdx "k"; family (Var "k") ];
      gbody = Call ("touchSized", [ Var "LogicData"; Var "k" ]);
    }
  in
  check "nested caller uses its own scalar scope"
    (admit { good with gadgets = [ gadget; outer ]; body = Call ("outer", [ Lit 3; Var "LogicData" ]) }
    = Ok ());
  let bad = source (Lit 1) (Lit 2) in
  let controls =
    [
      ("oversized family", bad);
      ( "zero-trip does not hide incompatible declaration",
        { bad with body = ForRange ("i", Lit 0, Lit 0, bad.body) } );
      ("guard does not hide incompatible declaration", { bad with body = Guard ([], bad.body) });
      ( "unexecuted gadget checked",
        { good with gadgets = [ gadget; { outer with gformals = [ family (Lit 1) ]; gbody = bad.body } ] } );
      ( "witness is not a universal extent proof",
        { (source (Lit 1) (Var "k")) with params = [ "k" ]; witness = [ ("k", 1) ] } );
    ]
  in
  List.iter
    (fun (label, input) ->
      match Sys_statevector.refusal input with
      | None -> check (label ^ " accepted") false
      | Some message ->
          check label (List.length (Str.split_delim (Str.regexp_string "extent fits") message) = 2))
    controls;
  for required = 0 to 8 do
    for available = 0 to 8 do
      check "constant extents agree with natural inequality"
        (Result.is_ok (admit (source (Lit available) (Lit required))) = (required <= available))
    done
  done;
  let deferred = ref 0 in
  let audit input =
    Qec_call_arguments.validate_families
      ~on_unproved_extent:(fun _ ->
        incr deferred;
        Ok ())
      ~code:Code.five_qubit.Code.name input
  in
  for required = 0 to 8 do
    for available = 0 to 8 do
      check "audit mode never defers a known false extent"
        (Result.is_ok (audit (source (Lit available) (Lit required))) = (required <= available))
    done
  done;
  check "constant obligations were never deferred" (!deferred = 0);
  check "audit mode explicitly defers an unresolved symbolic extent"
    (audit { (source (Lit 1) (Var "k")) with params = [ "k" ]; witness = [ ("k", 1) ] } = Ok ()
    && !deferred = 1);
  check "the good program compiles" (Sys_statevector.refusal good = None);
  Printf.printf
    "QEC family extent: 81 inequalities, symbolic/nested substitution, %d rejected controls and a compiled \
     program passed\n"
    (List.length controls)
