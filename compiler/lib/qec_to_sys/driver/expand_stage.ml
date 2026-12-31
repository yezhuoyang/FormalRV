(* P2 and C2: the expanded units, and their templates against the declared code. *)

open Sysc_ir
open Stage_trace
open Compile_job

let units ({ code; machine; families; adm; f; _ } : t) : unit_ list =
  let ex =
    timed "P2 expand" (fun () ->
        Sysc_expand.expand_file ?families ~code ~machine ~data_family:adm.Sysc_admit.data_family
          ~data_blocks:adm.Sysc_admit.data_blocks f)
  in
  (* the word walks of synthesized rotations, after every item is expanded *)
  Expand_premise.lower_premise_calls ~code ~units:(Sysc_expand.walk_units f @ ex.Sysc_expand.units)

(* C2: the emitted templates against the declared code. *)
let check ({ code; _ } : t) (units : unit_ list) : Merge_checks.report =
  let c2 =
    try timed "C2 templates" (fun () -> Sysc_templates.check ~code units)
    with Fragment_simulation.Mismatch m -> refuse "C2 (templates) refused: %s" m
  in
  (* C2's verdict as soon as it is known: a long compile may end before the report *)
  Printf.eprintf
    "[sysc] C2: %d helper checks, %d merges, %d representative alternatives, %d dispatched merges (%d \
     parametric), %d unverified, %d side conditions\n\
     %!"
    c2.Merge_checks.helper_checks c2.Merge_checks.merges c2.Merge_checks.dispatch_alternatives
    c2.Merge_checks.dispatched_merges c2.Merge_checks.parametric_merges
    (List.length c2.Merge_checks.unverified)
    (List.length c2.Merge_checks.side_conditions);
  Printf.eprintf "[sysc] C2 families: %d instances of emitted family merges\n%!" c2.Merge_checks.family_cases;
  if !Expand_checks.seam_rounds then
    Printf.eprintf "[sysc] seam-rounds: %d merges read their seam within their rounds\n%!"
      !Expand_prog.seam_fused;
  List.iter
    (fun k ->
      Printf.eprintf
        "[sysc] premise %s: %d constructions lowered to `spec premise.%s` (a figure conditional on it)\n%!" k
        (Option.value ~default:0 (Hashtbl.find_opt Expand_premise.premise_counts k))
        k)
    (List.concat_map
       (fun k -> if k = "expected_fixup" then [ k; "expected_fixup2" ] else [ k ])
       (List.sort_uniq compare !Expand_premise.premises));
  c2
