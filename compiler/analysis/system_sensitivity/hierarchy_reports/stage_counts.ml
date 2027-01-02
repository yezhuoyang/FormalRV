(* The counts of one artifact at a point of its inputs, as one line of JSON. *)

open Walk_costs
open Report_files

let print path ~program counts =
  print_endline
    (Yojson.Safe.to_string
       (`Assoc [ ("artifact", text path); ("md5", text (md5 program)); ("counts", counts) ]))

let number n = `String (Z.to_string n)

(** `--state-counts`: the states an artifact asks for: a .qppm's printed counts N_L and N_T (and their
    CCZ-type part), or the states a .qec requests and the |T> states a listing compiled from it walks. *)
let print_states path ~inputs =
  let point, arrays, unknown_tables = Stage_inputs.inputs inputs in
  let program = Artifact_io.read_file path in
  let counts =
    if Filename.check_suffix path ".qppm" then
      fst (Shot_count.printed_counts ~point ~arrays ~unknown_tables (Qppm_parse.parse_file program))
    else if Filename.check_suffix path ".qec" then
      let file = Qec_text_input.parse program in
      match fst (Shot_count.qec_counts ~point ~arrays ~unknown_tables file) with
      | `Assoc requested ->
          let walked = Shot_count.listing_t_states ~point ~arrays ~unknown_tables file in
          `Assoc
            (requested
            @ [
                ("T_listing", number walked);
                ("declared_tsynth_is_words", `Bool (Shot_count.tsynth_is_words ~arrays));
              ])
      | other -> other
    else refuse "state counts read a .qppm or a .qec"
  in
  print path ~program counts

(** `--context-counts`: the volumes of a .qec's noise contexts: merges, merged and gadget block-rounds,
    logical measurements, magic states (Shot_count.qec_context_counts), for `sys_stim fit --term`. *)
let print_contexts path ~inputs =
  let point, arrays, unknown_tables = Stage_inputs.inputs inputs in
  let program = Artifact_io.read_file path in
  if not (Filename.check_suffix path ".qec") then refuse "context counts read a .qec";
  let counts = Shot_count.qec_context_counts ~point ~arrays ~unknown_tables (Qec_text_input.parse program) in
  print path ~program (`Assoc (List.map (fun (name, n) -> (name, number n)) counts))
