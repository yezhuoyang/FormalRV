open Formalrv_compile
open Gexpr

let check name ok = if not ok then failwith ("guard reservation: " ^ name)
let code = Code.rotated_surface 1
let band : Qec_ast.band = { lo = Lit 0; hi = Lit 1 }

let body =
  Qec_ast.Seq (Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.APhys, band)), Qec_ast.Stmt (Qec_ast.PrepPlus band))

let program name = Qec_ast.Seq (Qec_ast.ForRange (name, Lit 0, Lit 3, body), body)
let value x = idx_eval (fun _ -> 0) x

let file name : Qec_ast.qec_file =
  {
    params = [];
    witness = [];
    codes = [ code ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [];
    prog_formals = [ FFam (code.name, Lit 0, "LogicData"); FFam (code.name, Lit 0, "LogicalAncilla") ];
    prog_q = Some (Lit 0);
    prog_c = Some (Lit 0);
    prog_anc = Some (Lit 4);
    ftotals = { t_qubits = Lit 0; t_bits = Lit 0; t_anc = Lit 4 };
    body = program name;
  }

let () =
  List.iter
    (fun name ->
      List.iter
        (fun source ->
          check "the listing must declare the full physical address range"
            (value (Sys_statevector.compile source).ftotals.t_anc = 4))
        [ file name; Qec_text_input.parse (Qec_print.render (file name)) ])
    [ "i"; "rv_g0"; "rv_e0" ];
  List.iter
    (fun hint ->
      for lo = 0 to 4 do
        for hi = 0 to 8 do
          let plan = Loop_reservation.admit ~guard_candidate:hint ~lo:(Lit lo) ~hi:(Lit hi) in
          check "reserved iterations cover every actual iteration"
            (value (Loop_reservation.reserved plan) >= max 0 (hi - lo));
          check "actual trips remain exact" (value (Loop_reservation.actual plan) = max 0 (hi - lo))
        done
      done)
    [ false; true ];
  List.iter
    (fun upper ->
      let plan = Loop_reservation.admit ~guard_candidate:true ~lo:(Lit 0) ~hi:upper in
      check "real symbolic guard keeps one unconditional slot" (Loop_reservation.singleton plan);
      for n = 0 to 6 do
        check "real guard bound" (idx_eval (fun _ -> n) upper <= value (Loop_reservation.reserved plan))
      done)
    [
      of_gpred (PIsZero (Var "n"));
      of_gpred (PNonzero (Var "n"));
      of_gpred (PTestBit (Var "n", Lit 1));
      Sub (Lit 1, of_gpred (PNonzero (Var "n")));
    ];
  let unknown = Loop_reservation.admit ~guard_candidate:true ~lo:(Lit 0) ~hi:(Var "n") in
  check "unknown parameter is not silently treated as Boolean" (not (Loop_reservation.singleton unknown));
  (match Array.to_list Sys.argv with
  | [ _ ] -> ()
  | [ _; "--export"; directory ] ->
      Artifact_io.write_file (Filename.concat directory "NamedLoop.qec") (Qec_print.render (file "rv_g0"))
  | _ -> invalid_arg "guard_reservation [--export DIRECTORY]");
  print_endline
    "guard reservation: public AST/text inputs, 90 extents, four symbolic guards and an unknown bound passed"
