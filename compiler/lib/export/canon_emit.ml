(* canon_emit.ml — the `--canon` switch: canonical spelling in the .qppm, .qec and .sysprog
   printers, computed by the verified Lean normaliser through `Canon_service`.

   docs/design/SYMBOLIC_ARITHMETIC_PLAN.md §3.7 and §2.8 (G2): off by default, so every shipped
   listing keeps its bytes; on, the three printers spell every derived expression through the
   one expression system.  Enabling requires the service executable (`lake build nexpr_canon`);
   there is no fallback computation in this compiler. *)

let enabled = ref false

let enable () =
  if not (Canon_service.available ()) then
    failwith
      ("--canon: the verified normaliser service is unavailable; run `lake build nexpr_canon` at the repository "
       ^ "root, or name the executable in FORMALRV_NEXPR_CANON");
  enabled := true;
  Progc.render_normalizer := Some Canon_service.canon_gexpr;
  Qec_print.render_normalizer := Some Canon_service.canon_idx;
  Qec_ast.width_normalizer := Some Canon_service.canon_idx;
  Sys_ast.render_normalizer := Some Canon_service.canon_idx

let disable () =
  enabled := false;
  Progc.render_normalizer := None;
  Qec_print.render_normalizer := None;
  Qec_ast.width_normalizer := None;
  Sys_ast.render_normalizer := None
