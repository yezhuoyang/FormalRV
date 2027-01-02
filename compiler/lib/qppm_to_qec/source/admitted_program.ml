(* A program that a lowering accepts: the code and the source that admission selects, the name of its data family and
   the interface of every gadget. Both lowerings begin here (`Lower_passes`, `Rules1`). *)

open Lowering_context

type t = {
  code : Code.block;
  analysis : Qppm_admission.analyzed;
  layout : Code_layout.t option;
  fam : string;
  call_signatures : (string * Call_summary.signature) list;
}

let logical_family = "LogicalAncilla"
let source (p : t) : Qppm_ast.qppm_file = Qppm_admission.source p.analysis

(** The code and the source to lower: of the code that the source declares, where it declares one. *)
let select (code : Code.block) (analysis : Qppm_admission.analyzed) : Code.block * Qppm_admission.analyzed =
  match Qppm_admission.select code analysis with
  | selected -> Qppm_admission.(selected_code selected, selected_source selected)
  | exception Qppm_admission.Refused why -> refuse "%s" why

let check_layout (code : Code.block) (source : Qppm_ast.qppm_file) (families : Code_layout.t) =
  (try
     Code_layout.validate families;
     Code_layout.validate_width ~params:source.params families source.prog_qubits
   with Code_layout.Invalid why -> refuse "%s" why);
  List.iter
    (fun (family : Code_layout.family) ->
      if family.code.name = code.name && family.code <> code then
        refuse "layout: code %s conflicts with the selected ancilla code" code.name)
    families

let signatures ~(fam : string) (source : Qppm_ast.qppm_file) =
  let signature parameters = Call_summary.signature ~parameters ~data_family:fam ~logical_family in
  try
    ignore (signature []);
    List.map (fun (g : Qppm_ast.gadget) -> (g.gname, signature g.gparams)) source.gadgets
  with Call_summary.Refused why -> refuse "%s" why

(** The selected [code] and source, checked. The data family is [fam], or the first family of the layout. *)
let check ~(fam : string) ?layout (code : Code.block) (analysis : Qppm_admission.analyzed) : t =
  let source = Qppm_admission.source analysis in
  Option.iter (check_layout code source) layout;
  let fam = match layout with Some (_ :: _ as families) -> Code_layout.data_family families | _ -> fam in
  if String.equal fam logical_family then
    refuse
      "data family `LogicalAncilla` aliases the reserved magic-state family; choose a distinct data family";
  let call_signatures = signatures ~fam source in
  let formed = Code.check_wf code in
  if not formed.wf_ok then
    refuse "declared stabilizer code is not well formed: %s" (String.concat "; " formed.wf_notes);
  { code; analysis; layout; fam; call_signatures }

(** A fresh context for lowering the program: every cursor at zero. *)
let context (p : t) : ctx =
  {
    (ctx_of_code ~fam:p.fam p.code) with
    layout = p.layout;
    effects = Qppm_admission.effects p.analysis;
    call_signatures = p.call_signatures;
  }
