(* `lp_surgery extractor`: the canonical extractor of a block for the products of each letter, its figures and
   its certificate, as JSON. *)

(* the extractor of one letter: whether its certificate holds, and its line of the report *)
let extractor (request : Surgery_request.t) letter =
  let x =
    Lp_extractor.build ~lift:request.seed.Lp_canonical.l ~labels:(Surgery_request.labels request) request.code
      letter
  in
  let f = Lp_extractor.figures x in
  let certified, certificate =
    match Lp_extractor.certify x with Ok () -> (true, "certified") | Error m -> (false, "refused: " ^ m)
  in
  ( certified,
    Printf.sprintf
      "    {\"letter\": \"%s\", \"certificate\": \"%s\", \"lines\": %d, \"vertex_checks\": %d, \
       \"edge_qubits\": %d, \"flux_checks\": %d, \"flux_orbits\": %d, \"guards\": %d, \"labels_of_a_guard\": \
       %d, \"graph_degree\": %d, \"vertex_check_weight\": %d, \"check_weight\": %d, \
       \"edges_a_check_may_take\": %d, \"edges_of_the_lighter_matching\": %d, \"flux_weight\": %d}"
      (Qppm_ast.pkind_pretty letter) (String.escaped certificate) (Array.length x.Lp_extractor.lines)
      f.Lp_extractor.fvertices f.Lp_extractor.fedges f.Lp_extractor.fflux f.Lp_extractor.forbits
      f.Lp_extractor.fguards f.Lp_extractor.fguard_labels f.Lp_extractor.fdegree f.Lp_extractor.fvertex_weight
      f.Lp_extractor.fcheck_weight f.Lp_extractor.fcheck_added f.Lp_extractor.fcheck_paper
      f.Lp_extractor.fflux_weight )

let run (request : Surgery_request.t) =
  let letters =
    match Surgery_request.option request "--letter" with
    | Some "X" -> [ Qppm_ast.X ]
    | Some "Z" -> [ Qppm_ast.Z ]
    | Some letter -> failwith ("--letter " ^ letter)
    | None -> [ Qppm_ast.X; Qppm_ast.Z ]
  in
  let extractors = List.map (extractor request) letters in
  let code = request.code in
  Printf.printf
    "{\n\
    \  \"code\": \"%s\", \"n\": %d, \"k\": %d, \"lift\": %d, \"canonical_labels\": %d,\n\
    \  \"extractors\": [\n"
    code.name code.n code.k request.seed.Lp_canonical.l (Surgery_request.labels request);
  Printf.printf "%s\n  ]\n}\n" (String.concat ",\n" (List.map snd extractors));
  List.for_all fst extractors
