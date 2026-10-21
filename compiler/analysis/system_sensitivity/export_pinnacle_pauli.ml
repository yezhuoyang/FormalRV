open Formalrv_compile
let source_readout path =
  let text=Artifact_io.read_file path in
  let file=Qppm_parse.parse_file text in
  let gadget=match Qppm_ast.find_gadget file "gQftStage" with Some g->g
    | None->invalid_arg "Pinnacle stage has no gQftStage" in
  let rec find = function
    | Qppm_ast.MeasP(fs,_) as p when List.for_all(fun(f:Qppm_ast.pfactor)->f.reg=Qppm_ast.Q)fs->Some p
    | Qppm_ast.App(a,b)->(match find a with Some _ as p->p|None->find b)
    | _->None in
  let source=match find gadget.gbody with Some p->p|None->invalid_arg "Pinnacle gQftStage has no direct data readout" in
  let bindings=["base",7;"k",0;"mb",29] in
  let grounded=List.fold_left(fun p(v,n)->Grid_layers.subst_ast v (Gexpr.Lit n) p)source bindings in
  let t,unit_,rows=Pinnacle_pauli.lower_measp ~name:"PinnacleReadoutMeasurement"
    ~rounds:26 ~logical_base:7 ~physical_base:0 ~blocks:1 (Pinnacle.code 24) grounded in
  `Assoc["program",`String path;"program_joined_md5",`String(Digest.to_hex(Digest.string text));
    "gadget",`String gadget.gname;"grounding",`Assoc(List.map(fun(v,n)->v,`Int n)bindings);
    "scope",`String "Actual data-readout MeasP node only; surrounding Clifford preparation, record guards and complete program are not lowered by this receipt";
    "logical_operator",`String(Code.oper_pretty t.logical);"checked_physical_rows",`Int rows;
    "physical_unit",`String(Sysc_ir.unit_pretty unit_)]

let () =
  if Array.length Sys.argv<>2 && Array.length Sys.argv<>3 then invalid_arg "export_pinnacle_pauli OUTPUT.json [PINNACLE.qppm]";
  let cases=List.map(fun distance->
    let c=Pinnacle.code distance in
    let logical={Code.negative=true;sites=[0,Code.PY;c.k/2,Code.PY]} in
    let t=Pinnacle_pauli.make c logical in
    let unit_,rows=Pinnacle_pauli.measurement ~name:("PinnacleGB"^string_of_int c.n^"MixedPauli") ~rounds:2 t in
    `Assoc["distance",`Int distance;"logical_operator",`String(Code.oper_pretty logical);
      "seed_gadgets",`Int(List.length t.components);"physical_qubits_with_parent_checks",`Int t.gadget.physical_qubits;
      "physical_check_rows_verified_by_C2",`Int rows;
      "merged_vertices",`Int(Array.length t.gadget.vertices);"edge_data_qubits",`Int(List.length t.gadget.edges);
      "logical_parity_and_parent_codespace_and_spectators",`Bool true;
      "distance_thresholded_cut_bound",`String "Every cut has boundary >= min(side size, complement size, parent distance), by checked cyclic graph transport, finite chain-size dynamic programming and contraction";
      "distance_preservation_of_composed_graph",`String "not certified";
      "physical_unit",`String(Sysc_ir.unit_pretty unit_)]) [10;16;24] in
  let json=`Assoc["schema",`String "pinnacle-arbitrary-pauli-v1";
    "source",`String "arXiv:2511.15989v1 II.2.2 and arXiv:2602.11457v2 processing blocks";
    "scope",`String "Existing physical IR, ideal codespace input, cycle-compatible decoded readouts; no circuit-noise, real-time decoder, complete engine, full-program or VM theorem";
    "bridge_topology",`String "Explicit chain implementation of the paper's bridging/merging recipe: one perfect matching between adjacent seed gadgets; overlaps contracted after bridging; parallel edges and loops retained";
    "actual_source_readout",(if Array.length Sys.argv=3 then source_readout Sys.argv.(2) else `Null);
    "cases",`List cases] in
  let out=open_out_bin Sys.argv.(1) in Yojson.Safe.pretty_to_channel out json;output_char out '\n';close_out out
