open Formalrv_compile
open Gexpr

let check name ok = if not ok then failwith ("rotation resources: " ^ name)

let rotation =
  Qppm_ast.PpmRot
    {
      pneg = true;
      paxis = [ { Qppm_ast.qubit = Lit 0; kind = Y; reg = Q; sel = None } ];
      pexp = Var "e";
      pmagic = Lit 5;
      anc_lo = Lit 0;
      anc_hi = Lit 2;
      c_lo = Lit 0;
      c_hi = Lit 4;
    }

let source body : Qppm_ast.qppm_file =
  {
    params = [ "e" ];
    gadgets = [];
    prog_qubits = Some (Lit 1);
    prog_bits = Some (Lit 0);
    prog_body = Some body;
    code_decl = Some ("surface", 3);
    codes_decl = [];
    witness_decl = None;
  }

let compile body = (Rules1.compile (Code.of_name "surface" 3) (source body)).Rules1.file
let value = function Some (Lit n) -> n | _ -> failwith "expected literal bound"

let () =
  let alone = compile rotation in
  check "ancilla header covers exact service band" (value alone.prog_anc = 2);
  check "classical header covers exact service band" (value alone.prog_c = 4);
  check "totals retain reserved endpoints" (alone.ftotals.t_anc = Lit 2 && alone.ftotals.t_bits = Lit 4);
  let shifted = Qec_shift.shift_anc (Lit 10) alone.body |> Qec_shift.shift_rec (Lit 20) 0 in
  (match shifted with
  | Qec_ast.Stmt (Qec_ast.PpmRot r) ->
      check "ancilla rebasing retains both endpoints" (fold r.ranc.lo = Lit 10 && fold r.ranc.hi = Lit 12);
      check "record rebasing retains both endpoints" (fold r.rbits.lo = Lit 20 && fold r.rbits.hi = Lit 24)
  | _ -> failwith "rotation disappeared during rebasing");
  let followed = compile (Qppm_ast.seq_all [ rotation; Qppm_ast.Meas (Lit 0, Lit 0) ]) in
  let rec inspect = function
    | Qec_ast.Seq (a, b) ->
        inspect a;
        inspect b
    | Qec_ast.Stmt (Qec_ast.Alloc (_, band)) ->
        check "following allocation starts beyond service ancillas"
          (match band.lo with Lit n -> n >= 2 | _ -> false)
    | _ -> ()
  in
  inspect followed.body;
  check "following protocol extends ancilla header" (value followed.prog_anc > 2);
  let twice = compile (Qppm_ast.seq_all [ rotation; rotation ]) in
  check "separate invocations reserve separate ancillas" (value twice.prog_anc = 4);
  check "separate invocations reserve separate record scratch" (value twice.prog_c = 8);
  (match twice.body with
  | Qec_ast.Seq (Qec_ast.Stmt (Qec_ast.PpmRot a), Qec_ast.Stmt (Qec_ast.PpmRot b)) ->
      check "second invocation translates both endpoints"
        (a.ranc.lo = Lit 0 && a.ranc.hi = Lit 2 && b.ranc.lo = Lit 2 && b.ranc.hi = Lit 4);
      check "second record band is fresh" (b.rbits.lo = Lit 4 && b.rbits.hi = Lit 8)
  | _ -> failwith "rotation sequence disappeared");
  print_endline "rotation resources: exact band headers and subsequent allocation passed"
