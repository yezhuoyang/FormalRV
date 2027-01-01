(* The word of a synthesized rotation written as a loop: the same items in the same order. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  List.iter
    (fun negative ->
      let word = Psspc_synthesis.scoped_word ~negative (Var "depth") in
      let binder, upper, arms =
        match word with
        | ForRange (v, Lit 0, upper, body) -> (v, upper, Measurement_lowering.flatten_items body)
        | _ -> failwith "scoped synthesis must retain one ordered position loop"
      in
      let synth = { qubit = Lit 0; kind = Z; reg = Anc; sel = None } in
      for depth = 0 to Rotation_synthesis.max_depth + 8 do
        let expected = Rotation_synthesis.word depth negative in
        check "scoped word length equals the existing certified/truncated policy"
          (Prog.eval_e [ ("depth", depth) ] upper = Array.length expected);
        Array.iteri
          (fun position code ->
            let env = [ ("depth", depth); (binder, position) ] in
            let selected =
              List.filter_map
                (function
                  | Ite (PIsZero expression, body, Nop) ->
                      if Prog.eval_e env expression = 0 then Some body else None
                  | _ -> failwith "scoped word contains a non-item dispatch")
                arms
            in
            let primitive, _, _ =
              Ppmc.rots_to_ppm_from (Lit 2) (Lit 4) [ Rotation_synthesis.item_rot synth [] code ]
            in
            check "every selected item matches the certified word in exact order" (selected = [ primitive ]);
            if position + 1 < Array.length expected && expected.(position + 1) <> code then
              let wrong, _, _ =
                Ppmc.rots_to_ppm_from (Lit 2) (Lit 4)
                  [ Rotation_synthesis.item_rot synth [] expected.(position + 1) ]
              in
              check "reordered unequal word items fail exact primitive comparison" (selected <> [ wrong ]))
          expected
      done;
      let request =
        PpmRot
          {
            pneg = negative;
            paxis = [ factor Z 0 ];
            pexp = Var "depth";
            pmagic = Lit 17;
            anc_lo = Lit 0;
            anc_hi = Lit 2;
            c_lo = Lit 0;
            c_hi = Lit 4;
          }
      in
      let recipe = Psspc_synthesis.external_synthesis ~scoped_synthesis:true request in
      let text =
        "params depth\nprogram[q: 1, c: 0]:\n" ^ String.concat "\n" (Ppmc.render_body 2 recipe) ^ "\n"
      in
      let parsed = Qppm_parse.parse_file text in
      check "scoped synthesis round-trips using only existing artifact syntax"
        (Option.map Passes.flat parsed.prog_body = Some (Passes.flat recipe));
      let _, report = Rotation_synthesis.apply parsed in
      check "scoped word leaves no opaque request for the data-only synthesis pass" (report.requests = 0);
      check "scoped primitives introduce no data Clifford quarter" (Pbc_frame.data_quarters recipe = 0);
      let chain = Lower_passes.compile (Code.of_name "surface" 3) parsed in
      let r1 = Rules1.compile (Code.of_name "surface" 3) parsed in
      check "symbolic private word loop lowers without an unresolved port"
        (chain.refusals = [] && r1.refusals = []);
      check "scoped word allocation matches between the existing lowering paths"
        (Qec_print.render chain.file = Qec_print.render r1.file))
    [ false; true ]
