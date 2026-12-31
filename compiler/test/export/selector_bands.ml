open Formalrv_compile
open Gexpr
open Sys_ast

let check name ok = if not ok then failwith ("selector bands: " ^ name)

(* Keep record fields aligned under Lean's layout rule. All scalar data is serialized by
   the shared exporter; this fixture has no comma-containing identifier literals. *)
let source_body = function
  | Qec_ast.Guard (selectors, Stmt (Frame factors)) ->
      let selected = List.map (fun s -> "    " ^ Lean_export.render (Lean_export.csel s)) selectors in
      let framed =
        List.map
          (fun f ->
            "      "
            ^ String.concat ",\n        "
                (String.split_on_char ',' (Lean_export.render (Lean_export.lfactor f)) |> List.map String.trim))
          factors
      in
      "(.guard [\n" ^ String.concat ",\n" selected ^ "\n  ] (.stmt (.frame [\n" ^ String.concat ",\n" framed
      ^ "\n  ])))"
  | _ -> failwith "unexpected selector fixture source structure"

let export directory =
  let code = Code.of_name "surface" 1 in
  let selectors =
    [
      Qec_ast.SelBits (Qec_ast.CRec, { lo = Lit 0; hi = Var "n" }, 0);
      Qec_ast.SelBits (Qec_ast.CRec, { lo = Var "base"; hi = Add (Var "base", Var "count") }, 0);
    ]
  in
  let factor : Qec_ast.lfactor =
    { lfam = "LogicData"; patch = Lit 0; logical = Lit 0; lkind = Qppm_ast.X; bound_depth = 0; lsel = None }
  in
  let source : Qec_ast.qec_file =
    {
      params = [ "n"; "base"; "count" ];
      witness = [ ("n", 0); ("base", 3); ("count", 2) ];
      codes = [ code ];
      fsurgery = [];
      merged_decls = [];
      gadgets = [];
      prog_formals = [ FFam (code.name, Lit 1, "LogicData"); FFam (code.name, Lit 0, "LogicalAncilla") ];
      prog_q = Some (Lit 1);
      prog_c = Some (Add (Var "n", Add (Var "base", Var "count")));
      prog_anc = Some (Lit 0);
      body = Guard (selectors, Stmt (Frame [ factor ]));
      ftotals = { t_bits = Add (Var "n", Add (Var "base", Var "count")); t_anc = Lit 0; t_qubits = Lit 1 };
    }
  in
  let write name text =
    let channel = open_out_bin (Filename.concat directory name) in
    Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)
  in
  write "actual.qec" (Qec_print.render source);
  write "Source.lean"
    ("import FormalRV.QParamQEC.Syntax\n\n" ^ "namespace FormalRV.Examples.SelectorTransport\n\n"
   ^ "-- The body of `actual.qec`, by compiler/test/export/selector_bands.ml.\n"
   ^ "def source : FormalRV.QParamQEC.Syntax.Prog :=\n  " ^ source_body source.body
   ^ "\n\nend FormalRV.Examples.SelectorTransport\n")

let () =
  check "empty zero-based band must not become one public record"
    (band_pretty { rreg = CRec; rbase = Lit 0; rlen = Lit 0 } = "c[1:0]");
  check "singletons keep their spelling"
    (band_pretty { rreg = CSyn; rbase = Lit 3; rlen = Lit 1 } = "syndrome[3]");
  let shapes =
    [
      (Var "base", Var "count");
      (Lit 0, Var "count");
      (Var "base", Sub (Var "high", Var "base"));
      (Var "base", Add (Var "count", Lit 1));
    ]
  in
  let cases = ref 0 in
  List.iter
    (fun (base, count) ->
      let band = { rreg = CRec; rbase = base; rlen = count } in
      let low, high = band_endpoints band in
      for b = 0 to 7 do
        for n = 0 to 7 do
          for h = 0 to 7 do
            let env = function "base" -> b | "count" -> n | "high" -> h | _ -> 0 in
            let original = List.init (idx_eval env count) (fun j -> idx_eval env base + j) in
            let lower = idx_eval env low and upper = idx_eval env high in
            let printed = List.init (max 0 (upper + 1 - lower)) (fun j -> lower + j) in
            check "symbolic printed endpoints preserve every actual key" (printed = original);
            incr cases
          done
        done
      done)
    shapes;
  Printf.printf "selector bands: text boundaries and %d symbolic endpoint cases passed\n" !cases;
  match Array.to_list Sys.argv with
  | [ _; "--export"; directory ] -> export directory
  | [ _ ] -> ()
  | _ -> failwith "selector_bands [--export directory]"
