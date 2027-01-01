open Formalrv_compile
open Gexpr

let require label p = if not p then failwith ("recursive stub: " ^ label)

let () =
  let checks = ref 0 in
  List.iter
    (fun second ->
      for mask = 0 to 7 do
        let ports = mask land 1 <> 0 and c = mask land 2 <> 0 and m = mask land 4 <> 0 in
        let formals, actuals = if second then ("W, d", "W, d-1") else ("d, W", "d-1, W") in
        let text =
          Printf.sprintf
            "params n\n\
             code surface d=1\n\
             gadget walk(%s):\n\
             %s%s%s  if d != 0:\n\
            \    walk(%s)\n\
             program[q: 1, c: 2]:\n\
            \  walk(%s)\n"
            formals
            (if ports then "  prepare |CCZ> -> ancilla[7]\n" else "")
            (if c then "  measure Z data[0] -> c[0]\n" else "")
            (if m then "  measure X data[0] -> m[1]\n" else "")
            actuals
            (if second then "2, n" else "n, 2")
        in
        let source = Qppm_parse.parse_file text in
        let gadget = List.hd source.gadgets in
        let contract = Option.get (Recursive_contract.analyze gadget) in
        let effects = Qppm_effects.lookup (Qppm_effects.infer source.gadgets) "walk" in
        require "source-derived effect flags" (effects = { Qppm_effects.ports; c; m });
        let widths : Recursive_contract.resources =
          {
            syndrome = Mul (Lit 2, Var "d");
            physical = Mul (Lit 3, Var "d");
            logical = Mul (Lit 5, Var "d");
            records = Mul (Lit 7, Var "d");
            source = Lit 0;
          }
        in
        let stub =
          Gadget_table.recursive_stub contract ~data_family:"Data" ~ancilla_family:"Magic" effects widths
        in
        require "source formals followed by all generated formals"
          (Call_summary.formals stub.lsummary
          = gadget.gparams
            @ [
                Qec_shift.data_base_formal;
                Qec_shift.anc_base_formal;
                Qec_shift.lanc_base_formal;
                Qec_shift.syn_base_formal;
                Qec_shift.rec_base_formal;
                "Data";
                "Magic";
              ]);
        require "finite stub does not contain a body proof or solved report"
          (stub.lbody = Qec_ast.Skip && stub.ldrops = Qec_ast.drops_zero && stub.lself_rank = Some "d"
         && stub.lrecursion = None);
        require "four distinct resource widths retained" (Call_summary.widths stub.lsummary = widths);
        require "only written record namespaces are blocked"
          (List.map (fun (e : Lowering_context.cexport) -> e.esrc_reg) stub.lcmap
          = List.filter_map
              (fun (reg, written) -> if written then Some reg else None)
              [ (Qppm_ast.C, c); (Qppm_ast.M, m) ]);
        require "barriers cannot invent a source writer or concrete selector"
          (List.for_all
             (fun (e : Lowering_context.cexport) ->
               e.eopaque && e.emaybe_written && e.eunsupported_escape <> None && e.ebnd = None)
             stub.lcmap);
        require "preparation blocks all source ports, including CCZ's last port"
          (match stub.lamap with
          | [] -> not ports
          | [ Lowering_context.UncertainPort (None, _) ] -> ports
          | _ -> false);
        (* Exercise the actual call arm with the extracted stub, distinguishing
         all four counters and checking rank substitution in either position. *)
        let ctx = Lowering_context.ctx_of_code ~fam:"Data" (Code.of_name "surface" 1) in
        ctx.syn_next <- Lit 11;
        ctx.anc_next <- Lit 13;
        ctx.lanc_next <- Lit 17;
        ctx.c_next <- Lit 19;
        let down = Sub (Var "d", Lit 1) in
        let args = if second then [ Var "W"; down ] else [ down; Var "W" ] in
        let emitted, _, _ =
          Statement_lowering.lower_in ctx [ "walk" ] [ stub ] 0 (Qppm_ast.Call ("walk", args, Qppm_ast.MapId))
        in
        require "recursive call is retained"
          (match emitted with Qec_ast.Call ("walk", xs) -> List.length xs = 9 | _ -> false);
        for depth = 0 to 4 do
          let eval = idx_eval (function "d" -> depth | "W" -> 2 | _ -> 0) in
          List.iter
            (fun (actual, start, factor) ->
              require "call uses the child rank and independent cursor coordinate"
                (eval actual = start + (factor * max 0 (depth - 1))))
            [ (ctx.syn_next, 11, 2); (ctx.anc_next, 13, 3); (ctx.lanc_next, 17, 5); (ctx.c_next, 19, 7) ]
        done;
        let result = Rules1.compile (Code.of_name "surface" 1) source in
        require "actual recursive body compiles without losses"
          (result.refusals = [] && result.unresolved = [] && Qec_ast.drops_lost result.drops = 0);
        let printed = Qec_print.render result.file in
        require "actual emitted recursive file round trip"
          (Qec_print.render (Qec_text_input.parse printed) = printed);
        incr checks
      done)
    [ false; true ];
  Printf.printf "recursive stub: %d parsed effect/rank combinations and 320 cursor checks passed\n" !checks
