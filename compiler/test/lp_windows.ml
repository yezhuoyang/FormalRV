(* Tests of the window pass under `lp-windows` (Surgery_windows_pass with Lp_surgery): a loop of CCZ-style
   teleports is lowered to windows over a data block and its port blocks, admitted (operand families, scalar
   scope, the surgery certificate with its statement checks) and compiled by the staged compiler. On a code with
   residual pairs a window is refused while a wire of the file may sit on a residual label; laid out on the
   canonical labels (`--wires-per-block`, Rules1.wires_per_block) it is built, and names the residual rows it also
   measures among its products. *)
open Formalrv_compile

let failures = ref 0
let check name ok = if not ok then (incr failures; Printf.printf "FAIL %s\n%!" name) else Printf.printf "ok   %s\n%!" name
let has s sub = let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in go 0

(* a gadget of [trips] teleports: `Z q[k] Z anc[3k]` and `X q[trips + k] Z anc[3k + 1]`, the ports read out in X,
   a frame on each outcome *)
let program trips = String.concat "\n" [
    "gadget toyAdd():"; Printf.sprintf "  for 0 <= k < %d:" trips;
    "    prepare |CCZ> -> anc[3·k]";
    "    measure Z q[k] Z anc[3·k] -> m[6·k]"; Printf.sprintf "    measure X q[%d+k] Z anc[3·k+1] -> m[6·k+1]" trips;
    "    measure X anc[3·k] -> m[6·k+2]"; "    measure X anc[3·k+1] -> m[6·k+3]";
    "    when m[6·k+2]:"; "      frame Z q[k]"; Printf.sprintf "    when m[6·k]:\n      frame Z q[%d+k]" trips; "";
    Printf.sprintf "program[q: %d, c: 1]:" (2 * trips); "  toyAdd()"; "" ]

(* a gadget of [trips] single-body measurements `Z q[k]`, a frame on each outcome *)
let readout trips = String.concat "\n" [
    "gadget toyAdd():"; Printf.sprintf "  for 0 <= k < %d:" trips;
    "    measure Z q[k] -> m[k]"; Printf.sprintf "    when m[k]:\n      frame X q[%d+k]" trips; "";
    Printf.sprintf "program[q: %d, c: 1]:" (2 * trips); "  toyAdd()"; "" ]

let machine n = String.concat "" [
    "machine { qubits: 1000000000 total, factories: 8 total, max_parallel_gates: 1000000000 total, decoders: 1000000000 total, ";
    "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, ancilla_bandwidth: 1000000000 qubits/us, ";
    "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, ";
    "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n\n";
    Printf.sprintf "spec factory:\n  resource { output_qubits: %d total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }\n\n" n;
    Printf.sprintf "spec factory_ccz:\n  resource { output_qubits: %d total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }\n" (3 * n) ]
let spec_text = String.concat "" [
    "spec program:\n  resource { qubits_min: 1 total, qubits: 1000000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n";
    "spec toyAdd:\n  resource { qubits: 1000000000 total, runtime: 100000000000 ns, gates: 999990000 total, factories: 8 total, decoders: 999990000 total, ";
    "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, ancilla_bandwidth: 1000000000 qubits/us }\n" ]

let admit text =
  let f = Qec_text_input.parse text in
  match Qec_operand_families.validate f with
  | Error m -> Error ("operand families: " ^ m)
  | Ok () -> (match Qec_scalar_scope.validate f with
      | Error m -> Error ("scalar scope: " ^ m)
      | Ok () -> Qec_surgery_certificate.validate f)

(* the declaration of a canonical code as a catalog: its rows and its shift symmetry *)
let catalog_text (code : Code.block) sym = String.concat "\n" (
    ("codes:" :: Qec_print.code_lines code) @ Qec_print.surgery_decl_lines (Qec_ast.SSym sym)
    @ [ ""; Printf.sprintf "program[LogicData: 1, c: 0, ancilla: 0] (%s[1] LogicData):" code.Code.name; "  skip"; "" ])

(* lower [trips] teleports on [code] with the given options on; the rendered stage and the pass's log, or the
   refusal *)
let lower_with ?(source = program) (code : Code.block) sym ~trips options =
  let catalog = Qec_text_input.parse (catalog_text code sym) in
  let source = Qppm_parse.parse_file (source trips) in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let declared = Code.resolve ~declared:source.Qppm_ast.codes_decl code.Code.name code.Code.d in
  let syms = List.filter (function Qec_ast.SSym _ -> true | _ -> false) catalog.Qec_ast.fsurgery in
  let lower ~quiet:_ = Qec_lowering.compile_with (Qec_lowering.R1 "test") declared source in
  let serial = Qec_print.render (lower ~quiet:false).Rules1.file in
  List.iter (fun (o : Optional_passes.t) -> o.Optional_passes.cell := true) options;
  let result =
    Fun.protect ~finally:(fun () -> List.iter (fun (o : Optional_passes.t) -> o.Optional_passes.cell := false) options)
      (fun () -> try let r, log = Surgery_windows_pass.lower_with_windows ~lower ~syms in Ok (Qec_print.render r.Rules1.file, log)
        with Lp_surgery.Refused m -> Error m) in
  (serial, result)

let staged label n text =
  match Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text (machine n)) ~spec_text (Qec_text_input.parse text) with
  | out -> out.Sysc.report
  | exception e -> check (label ^ " compiles: " ^ (match e with Failure m -> m | e -> Printexc.to_string e)) false; []

let () =
  (* two layers and two parallel bridge copies: the windows have flux rows and bridge qubits *)
  Unix.putenv "FORMALRV_LP_LAYERS" "2"; Unix.putenv "FORMALRV_LP_COPIES" "2";
  let canonical ?pivots nm = match Lp_canonical.canonical ?pivots (Lp_canonical.find_named nm) with Ok c -> c | Error m -> failwith m in
  let windows = [ Optional_passes.surgery_windows; Optional_passes.lp_windows ] in
  (* the [[468, 36, 20]] code: no residual pair, so a window's products are a family over the trips *)
  let c36 = canonical ~pivots:[ 0; 1 ] "C36" in
  let b36 = Lp_canonical.block ~name:"LP36" ~d:20 c36 in
  let s36 = Lp_canonical.symmetry ~name:"sigma" ~code:"LP36" c36 in
  let serial, r = lower_with b36 s36 ~trips:4 windows in
  (match r with
   | Error m -> check ("LP36: the windows are built: " ^ m) false
   | Ok (out, log) ->
       check "LP36: two windows, one for each letter" (List.mem "surgery-windows: 2 windows of 2 shapes" log);
       check "LP36: a window's products are a family over the trips, each with its port"
         (has out " = surgery ALL k from 0 to 4 . Z[LogicData[0][k]] Z[LogicalAncilla[k*3 + "
          && has out " = surgery ALL k from 0 to 4 . X[LogicData[0][k + 4]] Z[LogicalAncilla[k*3 + ");
       check "LP36: a thickened window's system declares flux rows on its bridge qubits" (has out "  flux[" && has out " bridge[");
       (match admit out with Ok () -> check "LP36: the windowed stage is admitted" true | Error m -> check ("LP36: the windowed stage is admitted: " ^ m) false);
       ignore (staged "LP36: the serial stage" 468 serial);
       check "LP36: the staged compiler lowers the windows into round units"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "LP36: the windowed stage" 468 out)));
  (* the toy code [[100, 26, 4]]: 20 canonical and 6 residual pairs *)
  let toy = canonical ~pivots:[ 2; 3 ] "toy" in
  let bt = Lp_canonical.block ~name:"Toy" ~d:4 toy in
  let st = Lp_canonical.symmetry ~name:"sigma" ~code:"Toy" toy in
  let wide, refused = lower_with bt st ~trips:3 windows in
  check "toy: on a layout of 26 wires a block a window that also measures residual rows is refused"
    (match refused with Error m -> has m "names the label (rv_database + k)%26 of a LogicData block" && has m "--wires-per-block 20" | Ok _ -> false);
  let idle text kc = Surgery_windows_pass.residual_idle (Qec_text_input.parse text) ~families:[ "LogicData"; "LogicalAncilla" ] ~kc in
  check "toy: the residual labels are not idle in that stage" (match idle wide 20 with Error _ -> true | Ok () -> false);
  Rules1.wires_per_block := Some 27;
  check "toy: a layout of more wires than the block's labels is refused"
    (match lower_with bt st ~trips:3 [] with exception Failure m -> has m "--wires-per-block 27" | _ -> false);
  Rules1.wires_per_block := Some 20;
  let serial, r = lower_with bt st ~trips:3 windows in
  check "toy: laid out on the 20 canonical labels, a wire's label is a remainder by 20" (has serial "Z[LogicData[(rv_database + k)/20][(rv_database + k)%20]]");
  check "toy: the residual labels are idle in that stage, and not when 19 labels are canonical"
    (idle serial 20 = Ok () && (match idle serial 19 with Error _ -> true | Ok () -> false));
  (match r with
   | Error m -> check ("toy: on that layout the windows are built: " ^ m) false
   | Ok (out, log) ->
       check "toy: two windows" (List.mem "surgery-windows: 2 windows of 2 shapes" log);
       check "toy: a window lists its trips' products one by one"
         (has out " = surgery Z[LogicData[0][0]] Z[LogicalAncilla[" && has out "][0]] & Z[LogicData[0][1]] Z[LogicalAncilla["
          && not (has out " = surgery ALL "));
       check "toy: then the residual rows of the data block's two columns, and of its two rows in the X window, each a product of its own"
         (has out "][0]] & Z[LogicData[0][20]] & Z[LogicData[0][21]] & Z[LogicalAncilla[" && has out "][0]] & X[LogicData[0][22]] & X[LogicData[0][23]] & Z[LogicalAncilla[");
       check "toy: then the residual row of each port block's column"
         (has out "][20]] & Z[LogicalAncilla[" && has out "][20]] on LogicData[0], LogicalAncilla[");
       (match admit out with Ok () -> check "toy: the windowed stage is admitted" true | Error m -> check ("toy: the windowed stage is admitted: " ^ m) false);
       ignore (staged "toy: the serial stage" 100 serial);
       check "toy: the staged compiler lowers the windows into round units"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "toy: the windowed stage" 100 out)));
  (* single-body measurements: one window on the data block alone, its two residual rows after the trips *)
  let serial, r = lower_with ~source:readout bt st ~trips:3 windows in
  (match r with
   | Error m -> check ("toy, single-body: the window is built: " ^ m) false
   | Ok (out, log) ->
       check "toy, single-body: one window" (List.mem "surgery-windows: 1 windows of 1 shapes" log);
       check "toy, single-body: the window lists its three products and the residual rows of their two columns, on the data block alone"
         (has out " = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] & Z[LogicData[0][2]] & Z[LogicData[0][20]] & Z[LogicData[0][21]] on LogicData[0] with ");
       (match admit out with Ok () -> check "toy, single-body: the windowed stage is admitted" true | Error m -> check ("toy, single-body: the windowed stage is admitted: " ^ m) false);
       ignore (staged "toy, single-body: the serial stage" 100 serial);
       check "toy, single-body: the staged compiler lowers the window into a round unit"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "toy, single-body: the windowed stage" 100 out)));
  (* 13 teleports are 26 wires: on the layout of 20 a block they fill two blocks, and the X products fall in both *)
  let _, r = lower_with bt st ~trips:13 windows in
  (match r with
   | Error m -> check ("toy, two blocks: the windows are built: " ^ m) false
   | Ok (out, log) ->
       check "toy, two blocks: a window for the Z products and one in each block for the X products"
         (List.mem "surgery-windows: 3 windows of 3 shapes" log);
       check "toy, two blocks: the second block's window is on labels 0 to 5 of block 1" (has out "X[LogicData[1][0]] Z[LogicalAncilla[" && has out "X[LogicData[1][5]] Z[LogicalAncilla[");
       (match admit out with Ok () -> check "toy, two blocks: the windowed stage is admitted" true | Error m -> check ("toy, two blocks: the windowed stage is admitted: " ^ m) false));
  Rules1.wires_per_block := None;
  if !failures > 0 then (Printf.printf "%d failure(s)\n" !failures; exit 1) else print_endline "lp_windows: all checks passed"
