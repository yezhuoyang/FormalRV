(* The walk of a run's stage by its layer's rules, and the check that the stage schedules every Toffoli of its
   source program. *)

open Walk_costs
open Runtime_run

let toffoli = "uncovered_source_toffolis"
let rotation = "relaxed_source_rotations"

(* The source Toffoli census: a Toffoli, a controlled CNOT or a doubly
   controlled X counts once; a rotation is relaxed (synthesized below the
   program layer). A controlled H has no Toffoli count, so it is refused. *)
let census_leaf ~controls (p : Prog.circ) : Walk_costs.charge list =
  let one tag = { Walk_costs.tag; count = Gexpr.Lit 1 } in
  match p with
  | Prog.CCCX _ -> [ one toffoli ]
  | Prog.CCXg _ when controls > 0 -> [ one toffoli ]
  | Prog.CX_ _ when controls > 1 -> [ one toffoli ]
  | Prog.CH _ when controls > 0 -> refuse "a controlled H has no Toffoli count"
  | Prog.CRz _ -> [ one rotation ]
  | _ -> []

(* An independent census of the source's Toffolis by the source interpreter. *)
let source_toffolis run =
  let source =
    match run.spec.source with
    | Some path -> path
    | None -> refuse "a prog or qec stage names its source program (`source <path>`) for the Toffoli census"
  in
  let profile : Walk_costs.profile =
    {
      name = "Toffoli census";
      prices = List.map (fun tag -> (tag, Q.zero)) [ toffoli; rotation ];
      ppm_leaf = (fun _ -> []);
      qec_leaf = (fun _ _ _ -> []);
    }
  in
  let walked =
    Layer_program.run ~trip_limit:200000000 ~point:run.point ~arrays:run.arrays
      ~unknown_tables:run.unknown_tables ~profile
      ~macro:(fun ~controls:_ _ _ -> None)
      ~node:(fun _ -> None)
      ~leaf:census_leaf
      (Stage_inputs.as_compiled (Prog.parse_file (Progc.load_prog (Filename.concat run.root source))))
  in
  Option.value ~default:Z.zero (List.assoc_opt toffoli walked.totals.work)

let number n = `String (Z.to_string n)
let numbers = List.map (fun (name, n) -> (name, number n))

(* ---- one walk for each layer: the result, and the coverage its report states ---- *)

let prog ?cache run =
  let macros =
    List.map
      (fun (macro, service) ->
        match service with
        | Some service -> (macro, service)
        | None ->
            refuse ("the prog stage prices the Toffolis of each timed macro: `timed " ^ macro ^ " <service>`"))
      run.spec.timed
  in
  let result =
    Layer_runtime.prog ?cache ?wide_parity:(wide_parity run) ~decompose:run.spec.decompose
      ~split:run.spec.split ~lp:run.walk ~services:run.services ~macros ~point:run.point ~arrays:run.arrays
      ~unknown_tables:run.unknown_tables
      (Stage_inputs.as_compiled (Prog.parse_file run.program_text))
  in
  let priced = List.map snd macros in
  let by_service = List.filter (fun (service, _) -> List.mem service priced) result.counts in
  let scheduled = List.fold_left (fun total (_, n) -> Z.add total n) Z.zero by_service in
  let census = source_toffolis run in
  if not (Z.equal scheduled census) then
    refuse
      (Printf.sprintf "Toffoli coverage: scheduled %s, source census %s" (Z.to_string scheduled)
         (Z.to_string census));
  ( result,
    [
      ("toffolis_scheduled", number scheduled);
      ("toffolis_in_source_census", number census);
      ("toffolis_by_service", `Assoc (numbers by_service));
    ] )

let qppm ?cache run =
  let result =
    Layer_runtime.qppm ?cache ?wide_parity:(wide_parity run)
      ~free_table_indices:(walks run "free-table-indices") ?one_record:(Runtime_spec.one_record run.spec)
      ~decompose:run.spec.decompose ~split:run.spec.split ~lp:run.walk ~services:run.services
      ~timed:(List.map fst run.spec.timed) ~point:run.point ~arrays:run.arrays
      ~unknown_tables:run.unknown_tables
      (Qppm_parse.parse_file run.program_text)
  in
  (result, numbers result.counts)

(* How a QEC stage covers its source's Toffolis, before the walk: one CCZ-type request for each, or, for a stage
   whose Toffolis take four |T> states each (Jones), no CCZ-type request and four |T> requests per source
   Toffoli besides a synthesized rotation's. *)
type qec_toffolis = One_ccz | Four_t of { magic : Z.t; rotations : Z.t }

let qec_toffolis run ~census file =
  let free_table_indices = walks run "free-table-indices" in
  let point = run.point and arrays = run.arrays and unknown_tables = run.unknown_tables in
  let _, (_, ccz, _) = Shot_count.qec_counts ~free_table_indices ~point ~arrays ~unknown_tables file in
  if Z.equal ccz census then One_ccz
  else
    let magic, rotations = Shot_count.qec_t_split ~free_table_indices ~point ~arrays ~unknown_tables file in
    if Z.sign ccz = 0 && Z.equal magic (Z.mul (Z.of_int 4) census) then Four_t { magic; rotations }
    else
      refuse
        (Printf.sprintf
           "Toffoli coverage: %s CCZ-type requests and %s |T> requests besides rotations', source Toffoli \
            census %s"
           (Z.to_string ccz) (Z.to_string magic) (Z.to_string census))

let qec ?cache run =
  if run.spec.split <> [] then invalid_arg "export_hierarchy: split applies to the prog and qppm layers";
  let file = Qec_text_input.parse run.program_text in
  let census = source_toffolis run in
  let toffolis = qec_toffolis run ~census file in
  let result =
    Layer_runtime.qec ?cache ?wide_parity:(wide_parity run) ~wide_inputs:(walks run "wide-inputs")
      ~decompose:run.spec.decompose ~loop_runs:(walks run "loop-runs")
      ~shared_calls:(walks run "shared-calls") ~lp:run.walk ~services:run.services
      ~timed:(List.map fst run.spec.timed) ~point:run.point ~arrays:run.arrays
      ~unknown_tables:run.unknown_tables file
  in
  let requests = Option.value ~default:Z.zero (List.assoc_opt "magic_requests_ccz" result.counts) in
  let expected = match toffolis with One_ccz -> census | Four_t _ -> Z.zero in
  if not (Z.equal requests expected) then
    refuse
      (Printf.sprintf "CCZ request coverage: scheduled %s, expected %s (source Toffoli census %s)"
         (Z.to_string requests) (Z.to_string expected) (Z.to_string census));
  let four_t =
    match toffolis with
    | One_ccz -> []
    | Four_t { magic; rotations } ->
        [
          ( "four_t_toffolis",
            `Assoc [ ("magic_t_requests", number magic); ("rotation_t_requests", number rotations) ] );
        ]
  in
  (result, (("toffolis_in_source_census", number census) :: four_t) @ numbers result.counts)

(** Walks the stage; refused when the stage does not cover its source. *)
let of_run run =
  let cache = plan_cache run in
  let result, coverage =
    match run.spec.layer with
    | Runtime_spec.Prog -> prog ?cache run
    | Qppm -> qppm ?cache run
    | Qec -> qec ?cache run
  in
  (result, `Assoc coverage)
