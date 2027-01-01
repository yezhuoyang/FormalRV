(* The optional-pass registry (Optional_passes): names and aliases are distinct, selection sets
   exactly the cell R1 or the pass module reads, unknown and unselectable names are refused. *)
open Formalrv_compile

let check what b =
  if not b then (
    prerr_endline ("optional_passes: " ^ what);
    exit 1)

let distinct xs = List.length (List.sort_uniq compare xs) = List.length xs

let () =
  let all = Optional_passes.all in
  check "names distinct" (distinct (List.map (fun (o : Optional_passes.t) -> o.name) all));
  check "aliases distinct" (distinct (List.map (fun (o : Optional_passes.t) -> o.alias) all));
  (* The cells R1 reads are the registry's cells, not copies. *)
  List.iter
    (fun (cell, (o : Optional_passes.t)) -> check ("R1 reads " ^ o.name) (cell == o.cell))
    [
      (Measurement_lowering.dead_port_read, Optional_passes.dead_port_read);
      (Measurement_lowering.reset_read_enabled, Optional_passes.reset_read);
      (Fused_two_qubit.fuse_cx_enabled, Optional_passes.fuse_cx);
      (Fused_two_qubit.fuse_cz_enabled, Optional_passes.fuse_cz);
      (Fused_two_qubit.fuse_cx_pair_enabled, Optional_passes.fuse_cx_pair);
      (Fused_two_qubit.fuse_hcxh_enabled, Optional_passes.fuse_hcxh);
      (Fused_fanout.fuse_fanout_enabled, Optional_passes.fuse_fanout);
      (Fused_ccz.fuse_ccz_enabled, Optional_passes.fuse_ccz);
      (Fused_ccz.parallel_toffoli, Optional_passes.parallel_toffoli);
      (Fused_ccz.fuse_h_enabled, Optional_passes.fuse_h);
      (Ccz_lowering.autoccz_enabled, Optional_passes.autoccz);
      (Fused_toffoli.fuse_toffoli_enabled, Optional_passes.fuse_toffoli);
    ];
  (* Off by default unless the deprecated alias is set. *)
  List.iter
    (fun (o : Optional_passes.t) ->
      check ("default of " ^ o.name) (!(o.cell) = (Sys.getenv_opt o.alias = Some "1")))
    all;
  check "unknown name refused" (Result.is_error (Optional_passes.select "fuse-everything"));
  check "autoccz selectable" (Optional_passes.select "autoccz" = Ok ());
  check "autoccz on once selected" !(Optional_passes.autoccz.cell);
  (* Selecting one pass sets its cell and no other. *)
  List.iter
    (fun (o : Optional_passes.t) ->
      if not (List.mem_assoc o.name Optional_passes.unselectable) then begin
        let before = List.map (fun (p : Optional_passes.t) -> (p.name, !(p.cell))) all in
        check ("select " ^ o.name) (Optional_passes.select o.name = Ok ());
        List.iter
          (fun (p : Optional_passes.t) ->
            check ("select " ^ o.name ^ " leaves " ^ p.name) (p == o || !(p.cell) = List.assoc p.name before))
          all;
        check ("selected " ^ o.name) !(o.cell);
        check ("reported " ^ o.name) (List.memq o (Optional_passes.selected ()));
        o.cell := List.assoc o.name before
      end)
    all;
  check "rotation synthesis reads its cell"
    (Optional_passes.synth_rotations.cell := true;
     Rotation_synthesis.enabled ());
  check "carry pipelining reads its cell"
    (Optional_passes.pipeline_carry.cell := true;
     Spacelike_pass.enabled ());
  print_endline (Printf.sprintf "optional_passes: %d passes checked" (List.length all))
