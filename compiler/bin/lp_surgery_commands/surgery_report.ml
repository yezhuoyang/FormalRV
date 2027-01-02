(* The report on one window, as JSON: the certificate's verdict, the window's figures and its obligations. *)

let quoted = String.escaped

let obligation (o : Lp_surgery.obligation) =
  Printf.sprintf "    {\"holds\": %b, \"obligation\": \"%s\", \"detail\": \"%s\"}" o.Lp_surgery.holds
    (quoted o.Lp_surgery.oname) (quoted o.Lp_surgery.detail)

(** Prints the report. [figures]: the command's own figures, JSON fields on one line. *)
let print ~name ~(code : Code.block) ~admission ?figures (r : Lp_surgery.report) =
  Printf.printf "{\n  \"part\": \"%s\", \"code\": \"%s\", \"n\": %d, \"k\": %d,\n" name code.Code.name
    code.Code.n code.Code.k;
  Printf.printf "  \"admission_certificate\": \"%s\",\n" (quoted admission);
  Printf.printf
    "  \"layers\": %d, \"copies\": %d, \"vertex_checks\": %d, \"ancilla_qubits\": %d, \"flux_checks\": %d,\n"
    r.Lp_surgery.r_layers r.Lp_surgery.r_copies r.Lp_surgery.vertex_checks r.Lp_surgery.ancilla_qubits
    r.Lp_surgery.flux_checks;
  Printf.printf
    "  \"merged_check_weight\": %d, \"merged_qubit_degree\": %d, \"code_check_weight\": %d, \
     \"code_qubit_degree\": %d,\n"
    r.Lp_surgery.check_weight r.Lp_surgery.qubit_degree r.Lp_surgery.base_check_weight
    r.Lp_surgery.base_qubit_degree;
  Printf.printf "  \"merged_logical_qubits\": %d,\n" r.Lp_surgery.merged_logicals;
  Option.iter (Printf.printf "  %s,\n") figures;
  Printf.printf "  \"obligations\": [\n%s\n  ]\n}\n"
    (String.concat ",\n" (List.map obligation r.Lp_surgery.obligations))

(** Whether the window is admitted and every obligation holds. *)
let accepts ~admission r = admission = Surgery_request.admitted && Lp_surgery.all_hold r
