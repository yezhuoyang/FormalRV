(* P1 admit: establish the input invariants A1-A5 (design 4.1) on the .qec AST
   before any physical circuit exists.  The program itself is unchanged except
   for one proved desugaring: a Pauli frame conditioned on a negated selector is
   the XOR of positive frames (Qec_ast.expand_negated_frames_file). *)

open Sysc_ir

type admitted =
  { file : Qec_ast.qec_file
  ; code : Code.block
  ; data_family : string
  ; data_blocks : Gexpr.idx }

let ok = function Ok x -> x | Error m -> refuse "%s" m

let admit (f : Qec_ast.qec_file) : admitted =
  let f = Qec_ast.expand_negated_frames_file f in
  if Qec_families.is_multi f then
    refuse "a multi-code layout is outside the staged core (one declared code per file)";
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
  let cap = v "data capacity" (fun () -> Qec_data_capacity.admit f) in
  { file = f; code
  ; data_family = Qec_data_capacity.family cap
  ; data_blocks = (match Qec_data_capacity.blocks cap with Some b -> b | None -> Gexpr.Lit 0) }
