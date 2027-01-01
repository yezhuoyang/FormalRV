(* Opt-in preparation through existing source APIs: progc's front end with one added step, the
   source normalization of non-affine placements (Map_inline), before the pass chain.  It never
   changes progc defaults.  As progc does, it spells every emitted index through the verified
   normal form (Canon_emit) and prints each row in the trace norm the pass chain proves.  The
   normalization is mirrored in Lean by FormalRV/Descent/Passes/MapInline, so a unit pinned there
   (Jacinto2026) is the verified chain's compilation of its inlined source. *)
open Formalrv_compile
open Prog

let () =
  try
    let source = ref "" and target = ref "" and jones = ref false and pbc = ref false and ccx = ref None in
    let form f = Arg.Unit (fun () -> ccx := Some f) in
    (* `--ccx`: every Toffoli through one plain |CCZ> (S-CCX), as `prog_passes --ccx`.  `--ccx-open`: the
     same, and also a Toffoli whose window lost its closing quarter to a CX on its target
     (S-CCX-OPEN, `TofPlainOpen`; docs/design/CCZ_SELECTION_PASS.md §8.16), so that every Toffoli
     takes one plain |CCZ>, as a paper that counts one CCZ state per Toffoli does.  `--accx-open`:
     the same windows through one |AutoCCZ> (S-ACCX and S-ACCX-OPEN, `TofAutoOpen`), for a paper
     whose Toffolis use auto-corrected CCZ states, as `progc` compiles GE2021.  `--and-open`: the
     same windows as an AND into a clean target (S-AND and S-AND-OPEN, `TofAndOpen`), for a source
     whose every Toffoli is such an AND and a machine that measures no product with an X letter
     beside a Z letter; the form also keeps such products out of Hadamards and CNOTs (S-HX,
     M-CxPCx, S-CXCX; docs/design/CCZ_SELECTION_PASS.md §8.17). *)
    Arg.parse
      [
        ("--jones", Arg.Set jones, "use the existing four-T Jones helper");
        ( "--pbc",
          Arg.Set pbc,
          "transport generated Clifford frames and externalize exact Jones calls (requires --jones)" );
        ( "--ccx",
          form Pass_select.TofPlain,
          "every Toffoli through one plain |CCZ> (S-CCX), as prog_passes --ccx" );
        ( "--ccx-open",
          form Pass_select.TofPlainOpen,
          "also a Toffoli whose window lost its closing quarter (S-CCX-OPEN)" );
        ( "--accx-open",
          form Pass_select.TofAutoOpen,
          "the same windows through one |AutoCCZ> (S-ACCX and S-ACCX-OPEN)" );
        ( "--and-open",
          form Pass_select.TofAndOpen,
          "the same windows as an AND into a clean target, through one |CCZ> and three |Y+>, Z products only \
           (S-AND and S-AND-OPEN)" );
        ("-o", Arg.Set_string target, "generated QPPM output");
      ]
      (fun path -> if !source <> "" then failwith "exactly one source is required" else source := path)
      "prepare_mapped_qppm SOURCE.prog [--jones [--pbc] | --ccx | --ccx-open | --accx-open | --and-open] -o \
       OUTPUT.qppm";
    let source, target, jones, pbc, ccx = (!source, !target, !jones, !pbc, !ccx) in
    if pbc && not jones then failwith "--pbc requires --jones";
    if jones && ccx <> None then failwith "--jones and a CCZ form are exclusive";
    Option.iter (fun form -> Pass_select.tof_form := form) ccx;
    Canon_emit.enable ();
    Progc.trace_norm_metric := true;
    if not (Filename.check_suffix source ".prog" && Filename.check_suffix target ".qppm") then
      failwith "expected .prog source and .qppm output";
    let source_before = Artifact_io.read_file source in
    let expanded = Progc.load_prog source in
    let target_before = Artifact_io.read_optional target in
    let f = Prog.parse_file expanded in
    let f = { f with fpreamble = Prog.header_preamble (String.split_on_char '\n' source_before) } in
    let check diagnostics =
      match Prog_check.errors diagnostics with
      | [] -> ()
      | ds -> failwith (String.concat "; " (List.map Prog_check.diag_string ds))
    in
    check (Prog_check.check_file ~source:expanded f);
    if List.length f.fprograms <> 1 then failwith "exactly one source program is required";
    let f = Progc.elaborate ~keep_placements:true f in
    Printf.eprintf "Source elaborated; normalizing call placements.\n%!";
    let f, report = Map_inline.apply ~node_limit:1000000 f in
    Printf.eprintf "Normalized %d calls across %d source nodes.\n%!" report.inlined_calls report.visited_nodes;
    check (Prog_check.check_elaborated ~source:expanded f);
    if jones && List.exists (fun g -> g.dname = Jones_toffoli.helper_name) f.fgadgets then
      failwith "generated Jones helper name collides with a source gadget";
    let compile c = Passes.to_ppm (if jones then Jones_toffoli.calls c else c) in
    Printf.eprintf "Source checks passed; compiling logical measurements.\n%!";
    let contents =
      if report.inlined_calls = 0 && not jones then Progc.compile_path source
      else
        let gs =
          List.map
            (fun g -> Progc.{ qname = g.dname; qparams = g.dparams; qbody = compile g.dbody })
            f.fgadgets
        in
        let gs =
          if jones then
            let g, _ = Jones_toffoli.helper () in
            gs @ [ Progc.{ qname = g.gname; qparams = g.gparams; qbody = g.gbody } ]
          else gs
        in
        let p = List.hd f.fprograms in
        Progc.assemble f (String.split_on_char '\n' expanded) gs (compile p.pbody) p.pqubits p.precords
          p.pname
    in
    let contents =
      if not pbc then contents
      else begin
        let result =
          Beverland_psspc.transform ~jones_synthesis:true ~scoped_synthesis:true
            ~preconditions:(Requires.of_qppm_text contents) (Qppm_parse.parse_file contents)
        in
        let gs =
          List.map
            (fun g -> Progc.{ qname = g.Qppm_ast.gname; qparams = g.gparams; qbody = g.gbody })
            result.transformed.gadgets
        in
        let p = List.hd f.fprograms in
        let contents =
          Progc.assemble f (String.split_on_char '\n' expanded) gs
            (Option.value ~default:Qppm_ast.Nop result.transformed.prog_body)
            p.pqubits p.precords p.pname
        in
        Printf.printf
          "PBC: externalized %d exact Jones calls; delegated %d T sites and %d symbolic rotations.\n"
          result.jones_sites result.delegated_sites result.synthesis_sites;
        Printf.printf "PBC: %d Q-only quarter sites remain in %d bodies; %d generated/source gadgets.\n"
          (Beverland_psspc.remaining_quarters result)
          (List.length result.remaining)
          (List.length result.transformed.gadgets);
        List.iter (fun (name, n) -> Printf.printf "  quarters %s: %d\n" name n) result.remaining;
        List.iter
          (fun (name, rows) ->
            List.iter (fun (why, n) -> Printf.printf "  boundary %s / %s: %d\n" name why n) rows)
          result.boundaries_by_body;
        let bodies =
          Option.to_list result.transformed.prog_body
          @ List.map (fun g -> g.Qppm_ast.gbody) result.transformed.gadgets
        in
        let mixed =
          List.fold_left
            (fun count body ->
              count + Pbc_frame.data_quarters ~include_mixed:true body - Pbc_frame.data_quarters body)
            0 bodies
        in
        let retained =
          List.length
            (List.filter
               (fun body ->
                 Qppm_call_scope.Names.mem Jones_toffoli.helper_name (Qppm_call_scope.callees body))
               bodies)
        in
        Printf.printf
          "PBC: %d additional mixed Q/Anc quarter capsules touch data. Inventories cover all emitted bodies, \
           not dynamic counts.\n"
          mixed;
        Printf.printf "PBC: original Jones helper remains referenced by %d emitted bodies.\n" retained;
        Printf.printf "Original source synthesis error expression: %s\n"
          (Prog.pretty (Beverland_psspc.source_synthesis_error result.source));
        Printf.printf
          "Symbolic synthesis uses the existing scoped word policy at depths 1..32; depth 0 and larger \
           depths use its empty word. The source approximation/truncation error budget remains an obligation.\n";
        Printf.printf
          "Zero synthEps on expanded primitive bodies does not discharge the original expression above or \
           its approximation/truncation budget.\n";
        Printf.printf "This is not a complete PBC, packing, or physical schedule certificate.\n";
        contents
      end
    in
    Printf.eprintf "Compiled %d bytes; checking generated syntax and unchanged source.\n%!"
      (String.length contents);
    ignore (Qppm_parse.parse_file contents);
    if Progc.load_prog source <> expanded then failwith "source include closure changed";
    Artifact_io.replace_if_unchanged ~source_path:source ~source_before ~target_path:target ~target_before
      ~contents ();
    if pbc then
      Printf.printf "Generated QPPM: %d bytes; MD5 %s.\n" (String.length contents)
        (Verification_scope.digest contents);
    Printf.printf "Prepared %s: %d mapped calls inlined (%d visited nodes).\n" target report.inlined_calls
      report.visited_nodes;
    if jones then
      Printf.printf "Jones four-T lowering enabled: prepared helper ancilla and private M records.\n";
    (match ccx with
    | Some Pass_select.TofPlainOpen ->
        Printf.printf
          "S-CCX and S-CCX-OPEN lowering enabled: each Toffoli through one plain |CCZ>, open windows too.\n"
    | Some Pass_select.TofAutoOpen ->
        Printf.printf
          "S-ACCX and S-ACCX-OPEN lowering enabled: each Toffoli through one |AutoCCZ>, open windows too.\n"
    | Some Pass_select.TofAndOpen ->
        Printf.printf
          "S-AND and S-AND-OPEN lowering enabled: each Toffoli as an AND into a clean target, through one \
           |CCZ> and three |Y+>; a target that is not |0> is not checked here.\n"
    | Some _ -> Printf.printf "S-CCX lowering enabled: each Toffoli through one plain |CCZ>.\n"
    | None -> ());
    if report.inlined_calls > 0 then
      Printf.printf
        "Map normalization is mirrored in Lean (Descent/Passes/MapInline); a unit is certified where it is \
         pinned.\n"
  with error ->
    Printf.eprintf "%s\n" (Refusal.message error);
    exit 1
