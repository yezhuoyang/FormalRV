(* The transform on the authored program of Beverland et al. *)

open Formalrv_compile

let check label condition = if not condition then failwith label

let () =
  (* the generic lowering of the authored source, the transform's input; the installed stage is
     the transform's output *)
  let rec authored_source directory =
    let path = Filename.concat directory "FormalRV/Audit/Beverland2022/Beverland2022.prog" in
    if Sys.file_exists path then path
    else
      let parent = Filename.dirname directory in
      if parent = directory then failwith "cannot locate the authored Beverland source"
      else authored_source parent
  in
  let authored = authored_source (Sys.getcwd ()) in
  let actual_text = Progc.compile_unit authored in
  let actual =
    Beverland_psspc.transform ~preconditions:(Requires.of_qppm_text actual_text)
      (Qppm_parse.parse_file actual_text)
  in
  check "actual source contains the symbolic feedback rotation under test" (actual.synthesis_sites = 1);
  check "actual source retains a strict frontier no larger than the prior 84-quarter result"
    (Beverland_psspc.remaining_quarters actual <= 84
    && match Beverland_psspc.require_eliminated actual with Error _ -> true | Ok () -> false);
  check "actual-source private rotation retains the explicit synthesis refusal"
    (match Rotation_synthesis.apply actual.transformed with
    | exception Rotation_synthesis.Unsupported message ->
        message = "a synthesized rotation about an ancilla factor has no private block"
    | _ -> false);
  let scoped =
    Beverland_psspc.transform ~preconditions:(Requires.of_qppm_text actual_text) ~scoped_synthesis:true
      (Qppm_parse.parse_file actual_text)
  in
  let _, report = Rotation_synthesis.apply scoped.transformed in
  check "actual-source scoped synthesis has no remaining opaque rotation"
    (scoped.synthesis_sites = 1 && report.requests = 0);
  check "scoped synthesis retains the actual data-quarter incompleteness"
    (Beverland_psspc.remaining_quarters scoped = Beverland_psspc.remaining_quarters actual
    && Beverland_psspc.remaining_quarters scoped > 0);
  check "expanded primitives do not erase the original source error obligation"
    (match Beverland_psspc.report_json scoped with
    | `Assoc fields -> (
        match List.assoc "source_synthesis_error_expression" fields with
        | `String expression -> expression <> "0"
        | _ -> false)
    | _ -> false);
  let ccz =
    Beverland_psspc.transform ~preconditions:(Requires.of_qppm_text actual_text) ~scoped_synthesis:true
      ~ccz_synthesis:true (Qppm_parse.parse_file actual_text)
  in
  check "actual source contains recognized external CCZ cores"
    (ccz.ccz_sites > 0 && ccz.ccz_synthesis
    && ccz.delegated_sites = actual.delegated_sites - (7 * ccz.ccz_sites));
  check "actual four-T CCZ route retains an explicit strict PSSPC boundary"
    (Beverland_psspc.remaining_quarters ccz > 0
    && Beverland_psspc.remaining_quarters ccz < 84
    && match Beverland_psspc.require_eliminated ccz with Error _ -> true | Ok () -> false);
  check "actual QROM corrected-X reset removes its redundant CX"
    (List.assoc "unaryQROMSegCoh" ccz.remaining <= 18 && Beverland_psspc.remaining_quarters ccz < 76);
  let _, report = Rotation_synthesis.apply ccz.transformed in
  check "actual CCZ and scoped synthesis leave no opaque rotation requests" (report.requests = 0);
  Printf.printf "Actual external CCZ: %d cores, %d remaining T sites, %d data quarters.\n" ccz.ccz_sites
    ccz.delegated_sites
    (Beverland_psspc.remaining_quarters ccz)
