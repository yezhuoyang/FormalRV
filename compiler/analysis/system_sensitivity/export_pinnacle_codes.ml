open Formalrv_compile

let () =
  if Array.length Sys.argv<>3 then begin
    prerr_endline "usage: export_pinnacle_codes CATALOG.codes REPORT.json"; exit 2
  end;
  let blocks=Pinnacle_code.all () in
  let text=Pinnacle_code.checked_catalog blocks in
  Artifact_io.write_file Sys.argv.(1) text;
  let rows=List.map2 (fun (seed : Pinnacle.code) (block : Code.block) ->
    `Assoc ["name",`String block.name;"n",`Int block.n;"k",`Int block.k;
      "stated_distance",`Int block.d;"lift",`Int seed.lift;
      "A",`List (List.map (fun x -> `Int x) seed.a);
      "B",`List (List.map (fun x -> `Int x) seed.b);
      "check_rows",`Int (List.length block.stabs);
      "symplectic_rank",`Int (Code.symplectic_rank block.n block.stabs);
      "logical_X_rows",`Int (List.length block.log_x);
      "logical_Z_rows",`Int (List.length block.log_z);
      "existing_code_check_wf",`Bool (Code.check_wf block).wf_ok]) Pinnacle.codes blocks in
  Yojson.Safe.to_file Sys.argv.(2) (`Assoc [
    "source",`String "https://arxiv.org/html/2602.11457v2";
    "source_locators",`String "Table I; Eqs. (gb-sx, gb-sz), Section V.1";
    "artifact",`String "existing QEC codes declaration syntax; declarations-only catalog, not a program stage";
    "sector_indices",`String "L_j=j; R_j=lift+j; stabilizers ordered all X_j then all Z_j";
    "basis",`String "deterministic quotient basis and paired dual from existing Surgery_algebra; not the paper's sparse cyclic logical basis";
    "validation",`String "existing Code.check_wf on all declarations; exact roundtrip through the existing shared QEC/QPPM codes parser";
    "distance_proved",`Bool false;
    "physical_schedule_or_full_paper_audit",`Bool false;
    "limitations",`List (List.map (fun s -> `String s) [
      "Distance is a stated paper parameter; rank and commutation do not establish distance.";
      "Sparse logical operators, gadgets, bridges, noisy extraction and decoder performance are not certified.";
      "These are finite code declarations, not a VM resource verdict or a full RSA program."]);
    "codes",`List rows]);
  Printf.printf "Wrote and parser-checked all five Pinnacle finite code declarations\n"
