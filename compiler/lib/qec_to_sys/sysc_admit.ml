(* P1 admit: establish the input invariants A1-A5 (design 4.1) on the .qec AST
   before any physical circuit exists.  The program itself is unchanged except
   for one proved desugaring: a Pauli frame conditioned on a negated selector is
   the XOR of positive frames (Qec_ast.expand_negated_frames_file). *)

open Sysc_ir

type admitted =
  { file : Qec_ast.qec_file
  ; code : Code.block
    (* a multi-code file: the code of its LogicalAncilla family (or of its first data family when
       it has none), the code of every encoded-ancilla patch *)
  ; data_family : string
  ; data_blocks : Gexpr.idx
    (* a multi-code file (`Qec_families.is_multi`): its typed families, data families laid out
       one after another (`Qec_families.base`), every block of family F of F's code; None: a
       single-code file *)
  ; families : Qec_families.t option
    (* the layout obligations the family admission left to the program's `requires` *)
  ; layout_obligations : string list }

let ok = function Ok x -> x | Error m -> refuse "%s" m

(* A multi-code file (YOKED_COLD_STORAGE_PROPOSAL.md, P2-sys): one typed family per code region,
   each block of its family's code.  A1 for every declared code is `Qec_families.admit`'s; the
   other invariants are the validators R2 applies to a mapped file. *)
(* `magic_in` header clauses (prefetch-magic, owner decision 2026-10-07): every call of a gadget
   that receives a delivered magic state must deliver it, in one of the shapes the authoritative
   check `Qec_magic_in.validate` (formalrv-54) accepts.  The staged lowering of a clause (the
   callee's clause blocks are the caller's patches, live across the call) is not written yet, so
   P1 refuses a file that declares one: fail closed rather than lower it as fresh blocks. *)
let magic_inputs (f : Qec_ast.qec_file) : (unit, string) result =
  match Qec_magic_in.validate f with
  | Error _ as e -> e
  | Ok () ->
      (match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gmagic_in <> []) f.Qec_ast.gadgets with
       | Some g -> Error (Printf.sprintf
           "gadget `%s` declares `magic_in`: the staged lowering of delivered magic inputs is not written yet" g.Qec_ast.gname)
       | None -> Ok ())

let admit_multi (f : Qec_ast.qec_file) : admitted =
  let v name g = Sysc_ir.timed_hook name (fun () -> ok (g ())) in
  Code_layout.reset_obligations ();
  let fs = Sysc_ir.timed_hook "code families" (fun () ->
    try Qec_families.admit ~allow_default:false f
    with Qec_families.Invalid m -> refuse "%s" m) in
  let layout_obligations = !Code_layout.obligations in
  (* Compiler helpers are named `<helper>__<Code>[__<phase>]` in a multi-code file: a code name
     without `__` keeps every such name unambiguous. *)
  List.iter (fun (c : Code.block) ->
    let rec has_sep i = i + 1 < String.length c.Code.name
                        && ((c.Code.name.[i] = '_' && c.Code.name.[i + 1] = '_') || has_sep (i + 1)) in
    if has_sep 0 then
      refuse "code `%s`: a multi-code file names its compiler helpers `<helper>__<code>`, so a code \
              name may not contain `__`" c.Code.name) f.Qec_ast.codes;
  let code = match List.find_opt (fun (x : Qec_families.family) -> x.Qec_families.name = "LogicalAncilla") fs with
    | Some x -> x.Qec_families.code
    | None -> (List.hd (Qec_families.data fs)).Qec_families.code in
  let code_of name = try Qec_families.code fs name with Qec_families.Invalid m -> refuse "%s" m in
  v "scalar scope" (fun () -> Qec_scalar_scope.validate f);
  v "call arguments" (fun () -> Qec_call_arguments.validate_families
      ~code_for_family:(fun name -> (code_of name).Code.name) ~code:code.Code.name f);
  v "surgery preparation" (fun () -> Qec_surgery_preparation.validate f);
  v "surgery completion" (fun () -> Qec_surgery_completion.validate ~code_of_family:code_of ~code f);
  v "rotation resources" (fun () -> Qec_rotation_resources.validate ~code f);
  v "global capacity" (fun () -> Qec_global_capacity.validate f);
  v "magic inputs" (fun () -> magic_inputs f);
  { file = f; code
  ; data_family = (List.hd (Qec_families.data fs)).Qec_families.name
  ; data_blocks = Qec_families.blocks fs
  ; families = Some fs; layout_obligations }

let admit (f : Qec_ast.qec_file) : admitted =
  let f = Qec_ast.expand_negated_frames_file f in
  if Qec_families.is_multi f then admit_multi f else
  let code = match f.Qec_ast.codes with
    | [ c ] -> c
    | [] -> refuse "the .qec file declares no code"
    | _ -> refuse "the staged core compiles files with exactly one declared code" in
  (* A1: checks commute pairwise; logicals commute with checks and pair symplectically. *)
  let wf = Sysc_ir.timed_hook "code well-formedness" (fun () -> Code.check_wf code) in
  if not wf.Code.wf_ok then
    refuse "declared code `%s` is not well formed: %s" code.Code.name (String.concat "; " wf.Code.wf_notes);
  (* A3: every representative the program names (in a merge, readout, frame,
     preparation or rotation) commutes with every declared check, so measuring it
     keeps the code space.  The program names representatives only through
     `Code.logical_row`, i.e. the declared rows log_x / log_z, and A1 part (3)
     (`Code.check_wf`) has already checked every declared row against every check. *)
  (* A2, A4, A5 and scope: the .qec validators shared with the rest of the pipeline. *)
  let v name g = Sysc_ir.timed_hook name (fun () -> ok (g ())) in
  v "scalar scope" (fun () -> Qec_scalar_scope.validate f);
  v "call arguments" (fun () -> Qec_call_arguments.validate_families ~code:code.Code.name f);
  v "operand families" (fun () -> Qec_operand_families.validate f);
  v "surgery preparation" (fun () -> Qec_surgery_preparation.validate f);
  v "surgery completion" (fun () -> Qec_surgery_completion.validate ~code f);
  v "rotation resources" (fun () -> Qec_rotation_resources.validate ~code f);
  v "global capacity" (fun () -> Qec_global_capacity.validate f);
  v "magic inputs" (fun () -> magic_inputs f);
  let cap = v "data capacity" (fun () -> Qec_data_capacity.admit f) in
  { file = f; code
  ; data_family = Qec_data_capacity.family cap
  ; data_blocks = (match Qec_data_capacity.blocks cap with Some b -> b | None -> Gexpr.Lit 0)
  ; families = None; layout_obligations = [] }
