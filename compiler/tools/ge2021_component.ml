open Formalrv_compile
open Gexpr
open Qec_ast

(* A local harness for the complete paper gadget. Only the enclosing family
   extents are specialized; its instructions, scalar formals and totals are
   copied from the parsed paper input. No circuit is reconstructed here. *)
let () =
  if Array.length Sys.argv <> 5 then
    failwith "ge2021_component <readout|cPrepConst|cPrepMasked> <paper.qec> <machine> <output-directory>";
  let name = Sys.argv.(1) in
  let params, values = match name with
    | "readout" -> ["bits"; "gSep"; "pieceLen"; "pBase"; "wBase"; "numMults"; "cb";
        "dataBlocks"], [1; 1; 1; 0; 0; 0; 0; 3]
    | "cPrepConst" -> ["addBase"; "cst"; "n"; "dataBlocks"], [0; 5; 3; 3]
    | "cPrepMasked" -> ["ctrlIdx"; "addBase"; "cst"; "n"; "dataBlocks"],
        [0; 1; 1; 1; 2]
    | _ -> failwith "unsupported component" in
  let paper = Qec_text_input.parse (Artifact_io.read_file Sys.argv.(2)) in
  let original = List.find (fun g -> g.gname = name) paper.gadgets in
  let code = match paper.codes with [code] -> code | _ -> failwith "one code required" in
  if code <> Code.of_name "surface" 27 then failwith "expected the paper's distance-27 code";
  let gadget = { original with gformals = List.map (function
    | FFam (name, _, "LogicData") -> FFam (name, Var "dataBlocks", "LogicData")
    | FFam (code, _, "LogicalAncilla") ->
        FFam (code, (if name = "cPrepMasked" then Mul (Var "n", Lit 3) else Lit 0),
          "LogicalAncilla")
    | formal -> formal) original.gformals } in
  let scalar name = if String.starts_with ~prefix:"rv_" name then Lit 0 else Var name in
  let actuals = List.map (function FIdx name -> scalar name
    | FFam (_, _, name) -> Var name) gadget.gformals in
  let body = Call (gadget.gname, actuals) in
  let totals = totals_env [gadget] body in
  let input = { paper with params;
    witness = List.combine params values;
    fsurgery = []; merged_decls = List.filter (fun (kind, _, _) -> kind = "merged1" ||
      (name = "cPrepMasked" && (kind = "merged2" || kind = "merged3"))) paper.merged_decls;
    gadgets = [gadget];
    prog_formals = [FFam (code.name, Var "dataBlocks", "LogicData");
      FFam (code.name, (if name = "cPrepMasked" then Mul (Var "n", Lit 3) else Lit 0),
        "LogicalAncilla")];
    prog_q = Some (Var "dataBlocks"); prog_c = Some totals.t_bits;
    prog_anc = Some totals.t_anc; body;
    ftotals = {totals with t_qubits = Var "dataBlocks"} } in
  let rendered = Qec_print.render input in
  let reparsed = Qec_text_input.parse rendered in
  let copied = List.hd reparsed.gadgets in
  if copied.gbody <> original.gbody || copied.gtotals <> original.gtotals ||
     List.filter (function FIdx _ -> true | _ -> false) copied.gformals <>
       List.filter (function FIdx _ -> true | _ -> false) original.gformals then
    failwith "paper gadget changed during standalone harness construction";
  (match Qec_scalar_scope.validate reparsed with Ok () -> ()
    | Error message -> failwith message);
  let machine = Artifact_io.read_file Sys.argv.(3) in
  let fields = Machine_decl.required_of_text machine in
  let m = Rules2.machine_of_kvs fields in
  let field key = List.assoc key fields in
  let checks = Code.check_count code in
  (* A conservative sequential one-round budget derived from check counts and
     weights, independent of the selected scheduler's output. The local service
     reservation permits the optimizer to use the actual machine capacities. *)
  let round = checks * (m.reset_ns + m.route_latency_ns + m.measure_ns) +
    (checks / 2) * m.gate1q_ns + 4 * 27 * 26 * m.gate2q_ns in
  let profile name qubits runtime = Printf.sprintf
    ("spec %s:\n  resource { qubits: %s total, runtime: %s ns, " ^^
     "gates: %d total, factories: 0 total, decoders: %d total, " ^^
     "classical_data_bandwidth: %d bits/us, qubit_routing_bandwidth: %d qubits/us, " ^^
     "ancilla_bandwidth: %d qubits/us }\n") name qubits runtime
    (if name = "cPrepConst" then 0 else field "max_parallel_gates")
    (if name = "cPrepConst" then 0 else field "decoders")
    (if name = "cPrepConst" then 0 else field "classical_data_bandwidth")
    (if name = "cPrepConst" then 0 else field "qubit_routing_bandwidth")
    (if name = "cPrepConst" then 0 else field "ancilla_bandwidth") in
  let trips = "((bits + gSep - 1) / gSep * (pieceLen * 2 + 1))" in
  let peak = match name with
    | "readout" -> "dataBlocks * 729 + 729"
    | "cPrepMasked" -> "(dataBlocks + n * 3) * 729 + 2000"
    | _ -> "dataBlocks * 729" in
  (* In addition to 27 parent-check rounds, each readout performs 27 seam pairs,
     their decodes and a split. This deliberately loose initial bound is audited
     against the emitted source, never treated as an established certificate. *)
  (* Each resident block can occupy a complete maintenance window, including
     sparse loop slots reserved for excluded blocks. Nine three-round decode
     batches per block are required at the fixed GE2021 classical bandwidth.
     The active extraction/seam budget is additional to these reservations. *)
  let runtime = if name = "readout" then
    let decode_batch = match Decode_batch.rounds_per_job
      ~bits_per_us:(field "classical_data_bandwidth")
      ~latency_ns:m.decoder_latency_ns ~checks with
    | Ok n -> n | Error message -> failwith message in
    let maintenance = 27 * round + Decode_batch.count 27 decode_batch * m.decoder_latency_ns in
    Printf.sprintf "%s * (dataBlocks * %d + %d)"
      trips maintenance (27 * round + 10000000)
    else if name = "cPrepMasked" then
      (* A deliberately loose admission candidate, not a proved contract. It
         includes resident-data maintenance and all six surgery measurements.
         The independent VM must validate it before any proof can rely on it. *)
      "n * (dataBlocks + n * 3 + 1) * 1000000000"
    else Printf.sprintf "n * %d" (field "pauli_frame_update") in
  let helper name borrowed =
    profile name "1457" (string_of_int round) ^
    (* These two exact interfaces are shared with the saved distance-27 leaf
       contracts. Names count SSA identities, not simultaneous physical slots. *)
    (if Sys.argv.(1) = "cPrepMasked" then Printf.sprintf
      ("  resource_interface { borrows: %s[dbase:dbase + 728]; " ^^
       "private: ancilla[abase:abase + 727]; returns: none; " ^^
       "private_qubits: 629 total; reads: none; controls: none; " ^^
       "writes: syndrome[cbase:cbase + 727]; pending: syndrome[cbase:cbase + 727]; " ^^
       "decodes: none; routing: local }\n") borrowed else "") in
  let helpers = if name <> "cPrepConst" then
    helper "surfaceRound" "data" ^ helper "surfaceRoundLogicalAncilla" "ancilla"
    else "" in
  let specs = helpers ^
    profile name (if name = "cPrepConst" then "n * 27" else peak) runtime ^ Printf.sprintf
      ("spec program:\n  resource { qubits_min: dataBlocks * 729 total, " ^^
       "qubits: %s total, runtime_min: %s ns, runtime: %s ns }\n")
      peak (if name = "readout" then string_of_int (m.measure_ns + m.decoder_latency_ns)
        else if name = "cPrepMasked" then "0"
        else Printf.sprintf "(1 - (1 - n)) * (cst %% 2) * %d" (field "pauli_frame_update"))
      runtime in
  let base = Filename.concat Sys.argv.(4) name in
  List.iter (fun (suffix, text) -> Artifact_io.write_file (base ^ suffix) text)
    [".qec", rendered; ".machine", machine; ".sysspec", specs];
  Printf.printf "GE2021 %s: unchanged body/scalar formals/totals; d=27; loops retained\n" name
