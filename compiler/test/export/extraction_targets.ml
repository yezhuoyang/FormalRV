open Formalrv_compile
open Gexpr
open Qec_ast

let code : Code.block =
  {
    name = "YY";
    n = 2;
    k = 1;
    d = 1;
    stabs = [ Code.oper_of_word "YY" ];
    log_x = [ Code.oper_of_word "XX" ];
    log_z = [ Code.oper_of_word "XZ" ];
    phases = [];
    tgates = [];
  }

let band = { lo = Lit 0; hi = Lit 1 }

let site =
  {
    eblk = { fam = "LogicalAncilla"; blk = Lit 0; log = Lit 0 };
    eblocks = 1;
    edst = band;
    eanc = Some band;
    eparents = None;
    ephase = None;
    erange = None;
  }

let input =
  {
    params = [];
    witness = [];
    codes = [ code ];
    fsurgery = [];
    merged_decls = [];
    gadgets = [];
    prog_formals =
      [ FFam (code.Code.name, Lit 0, "LogicData"); FFam (code.Code.name, Lit 1, "LogicalAncilla") ];
    prog_q = Some (Lit 0);
    prog_c = Some (Lit 1);
    prog_anc = Some (Lit 1);
    ftotals = { t_bits = Lit 1; t_anc = Lit 1; t_qubits = Lit 0 };
    body =
      seq_all
        [
          Stmt (Alloc (ALogical, band));
          Stmt (Extract (Lit 1, Some site));
          Stmt (Decode (Lit 1, Some (CSyn, band)));
        ];
  }

let check label ok = if not ok then failwith ("extraction targets: " ^ label)

let () =
  let open Qec_extraction_targets in
  let parent =
    { lfam = "LogicData"; patch = Lit 7; logical = Lit 0; lkind = Qppm_ast.X; bound_depth = 0; lsel = None }
  in
  let resolve = resolve ~data_family:"LogicData" ~last_name:(Some "Seam") ~last_parents:(Some [ parent ]) in
  check "direct ancilla ignores unrelated seam" (resolve (Some site) = Ok (Direct (site.eblk, 1)));
  let data = { site with eblk = { site.eblk with fam = "LogicData"; blk = Var "base" }; eblocks = 3 } in
  check "symbolic direct data ignores unrelated seam" (resolve (Some data) = Ok (Direct (data.eblk, 3)));
  let direct = Direct (data.eblk, 3) in
  check "consecutive symbolic addresses retain family"
    (List.map (fun f -> (f.lfam, f.patch)) (targets direct)
    = List.init 3 (fun i -> ("LogicData", Add (Var "base", Lit i))));
  check "slots align with targets" (List.map (fun (f, _, _) -> f) (fst (slots direct)) = targets direct);
  check "zero blocks rejected" (Result.is_error (resolve (Some { site with eblocks = 0 })));
  let named = { site with eblk = { site.eblk with fam = "Seam" } } in
  check "matching seam" (resolve (Some named) = Ok (Parents [ parent ]));
  check "wrong seam rejected"
    (Result.is_error (resolve (Some { named with eblk = { named.eblk with fam = "Other" } })));
  check "explicit parents authoritative"
    (resolve (Some { site with eparents = Some [ parent ] }) = Ok (Parents [ parent ]));
  check "unbound seam rejected"
    (Result.is_error
       (Qec_extraction_targets.resolve ~data_family:"LogicData" ~last_name:None ~last_parents:None
          (Some named)));
  let rec calls = function
    | Sys_ast.Call (name, _, _) -> [ name ]
    | Sys_ast.Seq (a, b) -> calls a @ calls b
    | Sys_ast.ForRange (_, _, _, _, b) | Sys_ast.Guard (_, b) -> calls b
    | _ -> []
  in
  check "an encoded ancilla is extracted by its own helper, no data block is"
    (calls (Sys_statevector.compile input).body = [ "surfaceRoundLogicalAncilla" ]);
  print_endline "extraction targets: resolver controls and the compiled helper passed"
