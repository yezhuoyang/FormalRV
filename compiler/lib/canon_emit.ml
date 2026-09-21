(* canon_emit.ml — the `--canon` switch: canonical spelling in the .qec and .sysprog printers.

   docs/design/SYMBOLIC_ARITHMETIC_PLAN.md §3.7 and §2.8 (G2): OFF by default, so every shipped
   listing keeps its bytes; ON, both lower printers spell every index through the shared normal
   form (`Nat_poly.canon_norm`), which the agreement test shows Lean re-normalises to the same
   value and re-prints to the same bytes. *)

let enabled = ref false

let canon_g (e : Gexpr.gexpr) : Gexpr.gexpr =
  match Nat_poly.canon_gexpr e with Some c -> c | None -> e

let enable () =
  enabled := true;
  Progc.render_normalizer := Some canon_g;
  Qec_print.render_normalizer := Some Nat_poly.canon_norm;
  Sys_ast.render_normalizer := Some Nat_poly.canon_norm

let disable () =
  enabled := false;
  Progc.render_normalizer := None;
  Qec_print.render_normalizer := None;
  Sys_ast.render_normalizer := None
