(* Writes the code catalogs of arXiv:2610.37839v1 in the conjugate frame of `Alicebob_code`, each
   block checked by `Code.check_wf`: the repetition blocks of distances 13, 15 and 17 of the
   repetition-cat architecture (Table `tab:rep_cat_recap`) and, when a second file is named, the
   block of the LDPC-cat architecture's headline, of height 7 and 717 columns with open lateral
   boundary, [5045, 1434, 16] (Sec. `sec:ldpc-factories`).

   usage: export_alicebob_codes REPETITION.codes [LDPC.codes] *)

open Formalrv_compile

let write path (blocks : Code.block list) =
  List.iter
    (fun (b : Code.block) ->
      let wf = Code.check_wf b in
      if not wf.Code.wf_ok then failwith (b.Code.name ^ ": " ^ String.concat " | " wf.Code.wf_notes))
    blocks;
  Artifact_io.write_file path
    ("codes:\n" ^ String.concat "\n" (List.concat_map Qec_print.code_lines blocks) ^ "\n");
  Printf.printf "Wrote %s to %s\n"
    (String.concat ", "
       (List.map
          (fun (b : Code.block) -> Printf.sprintf "%s [[%d,%d,%d]]" b.Code.name b.Code.n b.Code.k b.Code.d)
          blocks))
    path

let () =
  match Array.to_list Sys.argv with
  | _ :: repetition :: rest when List.length rest <= 1 ->
      write repetition (List.map Alicebob_code.repetition [ 13; 15; 17 ]);
      List.iter (fun ldpc -> write ldpc [ Alicebob_code.open_block Alicebob_code.h7 717 ]) rest
  | _ ->
      prerr_endline "usage: export_alicebob_codes REPETITION.codes [LDPC.codes]";
      exit 2
