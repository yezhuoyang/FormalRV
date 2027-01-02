(* The `.qec` file of a lowered program: its header, declarations and totals, from the lowered gadgets and the final
   cursors, and the admission it has to pass. Both lowerings end here (`Lower_passes`, `Rules1`). *)

open Gexpr
open Qec_ast
open Lowered_file

(** A lowered gadget. *)
type unit_ = {
  name : string;
  summary : Call_summary.t;
  body : prog;
  drops : Drops.t;
  recursion : Recursive_contract.report option;
}

(** The program: its body, what it dropped and its cursors at the end. *)
type program = { text : prog; lost : Drops.t; finish : Resource_frame.t }

(* The data blocks: the declared logical width rounded up to whole blocks. *)
let data_blocks (p : Admitted_program.t) : idx =
  match (p.layout, (Admitted_program.source p).prog_qubits) with
  | Some families, _ -> Code_layout.block_count families
  | None, Some width ->
      let per = Lowering_context.data_per_block p.code in
      fold (Div (Add (of_gexpr width, Lit (per - 1)), Lit per))
  | None, None -> Lit 1

(* Headers declare capacities, not the number of syntactically distinct addresses: a loop over data[i] has one
   expression and can use every block. So they are the typed capacity of the data family and the cursors. *)
let totals ~(blocks : idx) (used : Resource_frame.t) =
  { t_qubits = blocks; t_bits = Qec_totals.max_idx used.syndrome used.records; t_anc = used.physical }

let gadget (code : Code.block) ~(blocks : idx) ~(ancilla_blocks : idx) (u : unit_) : gadget =
  {
    gname = u.name;
    gformals =
      Call_summary.declaration ~code:code.name ~data_blocks:blocks ~logical_blocks:ancilla_blocks u.summary;
    gbody = u.body;
    grequires = [];
    gmagic_in = [];
    gtotals = totals ~blocks (Call_summary.widths u.summary);
  }

let codes (p : Admitted_program.t) ~(covers : Code.block list) : Code.block list =
  match p.layout with
  | None -> [ p.code ]
  | Some families ->
      let by_name (a : Code.block) (b : Code.block) = compare a.name b.name in
      List.sort_uniq by_name ((p.code :: Code_layout.codes families) @ covers)

(* The declared bits are the larger of the source's number and the computed total. The source's are its answers
   (`c: 3`); the body also writes syndrome into the same register, and the reader refuses a header that declares less
   than the body writes. *)
let file (p : Admitted_program.t) ~(covers : Code.block list) (units : unit_ list) (body : program) : qec_file
    =
  let source = Admitted_program.source p and code = p.code in
  let blocks = data_blocks p and ancilla_blocks = fold body.finish.logical in
  let gadgets = List.map (gadget code ~blocks ~ancilla_blocks) units in
  let used = totals ~blocks body.finish in
  let source_bits = match source.prog_bits with Some e -> of_gexpr e | None -> Lit 0 in
  let data =
    match p.layout with
    | None -> [ FFam (code.name, blocks, p.fam) ]
    | Some families -> Code_layout.formals families
  in
  (* the encoded ancilla is declared with its code, which a reader would otherwise have to guess *)
  let ancilla = FFam (code.name, ancilla_blocks, Admitted_program.logical_family) in
  {
    params = source.params;
    witness = Option.value source.witness_decl ~default:[];
    codes = codes p ~covers;
    merged_decls =
      Merged_declarations.of_bodies ~layout:(p.layout <> None) code
        (body.text :: List.map (fun g -> g.gbody) gadgets);
    gadgets;
    prog_formals = data @ [ ancilla ];
    prog_q = Option.map (fun _ -> blocks) source.prog_qubits;
    prog_c = Some (Qec_totals.max_idx source_bits used.t_bits);
    prog_anc = Some used.t_anc;
    body = body.text;
    ftotals = used;
    fsurgery = [];
  }

(* The file as it is written: refused where its blocks, records or scalars do not fit what it declares, and with the
   layout obligations that are not proved as `requires` conjuncts (`Qec_families.carry_obligations`). *)
let admitted ~(layout : bool) (file : qec_file) : qec_file =
  let stage name f = Compile_profile.stage ("qec assemble: " ^ name) f in
  let check name f = match stage name f with Ok () -> () | Error why -> Lowering_context.refuse "%s" why in
  check "admit families" (fun () ->
      if not layout then Result.map ignore (Qec_data_capacity.admit file)
      else match Qec_families.admit file with _ -> Ok () | exception Qec_families.Invalid why -> Error why);
  let file =
    if layout then stage "carry obligations" (fun () -> (Qec_families.carry_obligations file).file) else file
  in
  check "global capacity" (fun () -> Qec_global_capacity.validate file);
  (* the scalar interface is closed before the `.qec` is given out, by the admission the staged compiler applies,
     dormant branches and service quantities included *)
  check "scalar scope" (fun () -> Qec_scalar_scope.validate file);
  file

(** The result of lowering [p]: [refusals] are the gadgets that could not be lowered, [covers] the codes of
    the covering blocks laid out on the way. *)
let assemble (p : Admitted_program.t) ?(covers = []) ~(refusals : (string * string) list) (units : unit_ list)
    (body : program) : result =
  let drops = List.fold_left (fun sum (u : unit_) -> Drops.add sum u.drops) body.lost units in
  let file = file p ~covers units body in
  let file =
    match p.layout with
    | None -> file
    | Some families -> Block_families.(with_read_bits (bind families ~fam:p.fam file))
  in
  let sorted_keys table = List.sort compare (Hashtbl.fold (fun key () keys -> key :: keys) table []) in
  let recursive = List.filter_map (fun u -> Option.map (fun r -> (r, u.summary)) u.recursion) units in
  {
    file = admitted ~layout:(p.layout <> None) file;
    recursion_contracts = List.map fst recursive;
    recursion_layouts = List.map (fun (r, summary) -> (r, Call_summary.widths summary)) recursive;
    drops = { drops with anc_unprepared = !Operand_lowering.unprepared_total };
    refusals;
    pitched = sorted_keys Gadget_table.pitched;
    bounds = List.sort_uniq compare !Gadget_table.bound_obligations;
    unresolved = sorted_keys Record_exports.unresolved_slots;
  }
