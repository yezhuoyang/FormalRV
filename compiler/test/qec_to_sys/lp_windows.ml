(* Tests of the window pass under `lp-windows` (Surgery_windows_pass with Lp_surgery): a loop of CCZ-style
   teleports is lowered to windows over a data block and its port blocks, admitted (operand families, scalar
   scope, the surgery certificate with its statement checks) and compiled by the staged compiler. On a code with
   residual pairs a window is refused while a wire of the file may sit on a residual label; laid out on the
   canonical labels (`--wires-per-block`, Lowering_context.wires_per_block) it is built, and names the residual rows it also
   measures among its products. With `window-runs` the windows of a run of blocks that repeat are one loop over the
   run, and a loop that reads their outcomes is not cut. Every windowed stage is compared with its serial stage
   (Qec_window_trace): the same logical operations on every qubit and outcome; a window on other labels, on
   another block or over another block's trips, and a reader of another bit, are refused.  With `commuting-groups`
   a loop whose trips share a word (a table write: a fan-out from each address's line onto the set bits of its
   word) is cut into the loops of its groups, the first measurements are a window, and the stage comparison takes
   the products and frames of one letter on the word in any order; a cut between groups that do not commute is
   not made, and a stage with two operations of different letters exchanged is refused.  With `data-first` the
   groups of a trip are put in the order data, off the data, frame updates: the second product of a wire comes
   before the frame update of the first where the two have one Pauli letter, and stays after it where they have
   two.  With `source-stores` a loop whose trips share a wire and store an outcome each in a source cell of
   their own is cut by `commuting-groups` as well; one whose trips read a cell another trip stores is not. *)
open Formalrv_compile

let failures = ref 0

let check name ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)
  else Printf.printf "ok   %s\n%!" name

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* a gadget of [trips] teleports: `Z q[k] Z anc[3k]` and `X q[trips + k] Z anc[3k + 1]`, the ports read out in X,
   a frame on each outcome *)
let program trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k] Z anc[3·k] -> m[6·k]";
      Printf.sprintf "    measure X q[%d+k] Z anc[3·k+1] -> m[6·k+1]" trips;
      "    measure X anc[3·k] -> m[6·k+2]";
      "    measure X anc[3·k+1] -> m[6·k+3]";
      "    when m[6·k+2]:";
      "      frame Z q[k]";
      Printf.sprintf "    when m[6·k]:\n      frame Z q[%d+k]" trips;
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (2 * trips);
      "  toyAdd()";
      "";
    ]

(* [trips] teleports on every third wire: `Z q[3k] Z anc[3k]`, the port read out in X, a frame on each outcome *)
let strided trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[3·k] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[3·k]";
      "    when m[6·k]:";
      "      frame Z q[3·k+1]";
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (3 * trips);
      "  toyAdd()";
      "";
    ]

(* [trips] teleports in a loop from 1: R1 writes the trip's bands `(k - 1)*P + c` *)
let from_one trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 1 <= k < %d:" (trips + 1);
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k+1] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[k+1]";
      "    when m[6·k]:";
      Printf.sprintf "      frame Z q[%d+k]" (trips + 2);
      "";
      Printf.sprintf "program[q: %d, c: 1]:" ((2 * trips) + 4);
      "  toyAdd()";
      "";
    ]

(* [trips] teleports, each beside a parity of four source cells that guards a frame *)
let with_parity trips =
  String.concat "\n"
    [
      "arrays  T";
      "";
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    parity m[6·k+4] <- ⊕ i < 4 . (c[i] ∧ (T[i] >> k) % 2 = 1)";
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[k]";
      Printf.sprintf "    when m[6·k+4]:\n      frame Z q[%d+k]" trips;
      "";
      Printf.sprintf "program[q: %d, c: 4]:" (2 * trips);
      "  toyAdd()";
      "";
    ]

(* a table write of [trips] words of [w] bits: for each address l, a controlled-NOT from its line q[l] onto every
   bit q[trips + j] of the word that T[l] sets (the three measurements of a controlled-NOT with a |Y+> ancilla,
   which `fuse-fanout` makes one product over the set bits) *)
let write w trips =
  let bit = Printf.sprintf "q[%d+j]" trips
  and a k = Printf.sprintf "anc[3·(%d·l)+3·j+%d]" w k
  and m k = Printf.sprintf "m[6·(%d·l)+6·j+%d]" w k in
  String.concat "\n"
    [
      "arrays  T";
      "";
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= l < %d:" trips;
      Printf.sprintf "    for 0 <= j < %d:" w;
      "      if (T[l] >> j) % 2 = 1:";
      "        prepare |Y+> -> " ^ a 0;
      Printf.sprintf "        measure Z q[l] X %s Z %s -> %s" bit (a 0) (m 0);
      Printf.sprintf "        measure X %s -> %s" (a 0) (m 1);
      Printf.sprintf "        when %s:\n          frame Z q[l] X %s" (m 0) bit;
      Printf.sprintf "        when %s:\n          frame Z q[l] X %s" (m 1) bit;
      "        prepare |Y+> -> " ^ a 1;
      Printf.sprintf "        measure Z q[l] Z %s -> %s" (a 1) (m 2);
      Printf.sprintf "        measure X %s -> %s" (a 1) (m 3);
      Printf.sprintf "        when %s:\n          frame Z q[l]" (m 2);
      Printf.sprintf "        when %s:\n          frame Z q[l]" (m 3);
      "        frame Z q[l]";
      "        prepare |Y+> -> " ^ a 2;
      Printf.sprintf "        measure X %s Z %s -> %s" bit (a 2) (m 4);
      Printf.sprintf "        measure X %s -> %s" (a 2) (m 5);
      Printf.sprintf "        when %s:\n          frame X %s" (m 4) bit;
      Printf.sprintf "        when %s:\n          frame X %s" (m 5) bit;
      "        frame X " ^ bit;
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (trips + w);
      "  toyAdd()";
      "";
    ]

(* [trips] trips of two teleports on one wire, the second with [letter] on the wire: `Z q[k] Z anc[3k]`, its port
   read out in X and a Z frame of the wire on that outcome, then `letter q[k] Z anc[3k + 1]` and the same *)
let twice letter trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[k]";
      Printf.sprintf "    measure %s q[k] Z anc[3·k+1] -> m[6·k+1]" letter;
      "    measure X anc[3·k+1] -> m[6·k+3]";
      "    when m[6·k+3]:";
      "      frame Z q[k]";
      "";
      Printf.sprintf "program[q: %d, c: 1]:" trips;
      "  toyAdd()";
      "";
    ]

(* [trips] trips that share the wire q[0]: a teleport on the trip's own wire q[k + 1], that wire measured into the
   trip's cell c[k], and a frame of the shared wire under that cell ([cell]: the cell the guard reads).  A second
   gadget reads the cells, which makes c a source register: the measurement stores its outcome there. *)
let stored ?(cell = "k") trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k+1] Z anc[3·k] -> m[6·k]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    when m[6·k+2]:";
      "      frame Z q[k+1]";
      "    measure Z q[k+1] -> c[k]";
      Printf.sprintf "    when c[%s]:" cell;
      "      frame Z q[0]";
      "";
      "gadget toyRead():";
      Printf.sprintf "  for 0 <= j < %d:" trips;
      "    when c[j]:";
      "      frame Z q[0]";
      "";
      Printf.sprintf "program[q: %d, c: %d]:" (trips + 1) (trips + 1);
      "  toyAdd() @ id()";
      "  toyRead() @ id()";
      "";
    ]

(* a gadget of [trips] single-body measurements `Z q[k]`, a frame on each outcome *)
let readout trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    measure Z q[k] -> m[k]";
      Printf.sprintf "    when m[k]:\n      frame X q[%d+k]" trips;
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (2 * trips);
      "  toyAdd()";
      "";
    ]

(* two loops of teleports on wires of one block: the first measures Z on q[k] and X on q[20+k], the second X on
   q[30+j] and Z on q[second+j]; with [formal] the gadget takes [second] as its argument b *)
let two_loops ?(formal = false) second =
  let w = if formal then "b" else string_of_int second in
  String.concat "\n"
    [
      Printf.sprintf "gadget toyAdd(%s):" (if formal then "b" else "");
      "  for 0 <= k < 3:";
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[k] Z anc[3·k] -> m[6·k]";
      "    measure X q[20+k] Z anc[3·k+1] -> m[6·k+1]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    measure X anc[3·k+1] -> m[6·k+3]";
      "    when m[6·k+2]:";
      "      frame Z q[k]";
      "    when m[6·k]:";
      "      frame Z q[20+k]";
      "  for 0 <= j < 4:";
      "    prepare |CCZ> -> anc[9+3·j]";
      "    measure X q[30+j] Z anc[9+3·j] -> m[18+6·j]";
      Printf.sprintf "    measure Z q[%s+j] Z anc[9+3·j+1] -> m[18+6·j+1]" w;
      "    measure X anc[9+3·j] -> m[18+6·j+2]";
      "    measure X anc[9+3·j+1] -> m[18+6·j+3]";
      "    when m[18+6·j+2]:";
      "      frame X q[30+j]";
      Printf.sprintf "    when m[18+6·j]:\n      frame Z q[%s+j]" w;
      "";
      "program[q: 36, c: 1]:";
      Printf.sprintf "  toyAdd(%s)" (if formal then string_of_int second else "");
      "";
    ]

(* a CX from [c] onto [t] as R1 fuses it: three quarter rotations through |Y+> states (`fuse-cx`), rotation i with
   the ancilla [anc i] and the records [m i 0], [m i 1], its lines behind [pad] *)
let fused_cx pad anc m c t =
  List.concat
    (List.mapi
       (fun i (axis, last) ->
         List.map
           (fun l -> pad ^ l)
           ([
              Printf.sprintf "prepare |Y+> -> %s" (anc i);
              Printf.sprintf "measure %s Z %s -> %s" axis (anc i) (m i 0);
              Printf.sprintf "measure X %s -> %s" (anc i) (m i 1);
              Printf.sprintf "when %s:" (m i 0);
              "  frame " ^ axis;
              Printf.sprintf "when %s:" (m i 1);
              "  frame " ^ axis;
            ]
           @ if last then [ "frame " ^ axis ] else []))
       [ (c ^ " " ^ t, false); (c, true); (t, true) ])

(* [trips] teleports `Z q[k] Z anc[6k]`, each followed, when its outcome is 1, by a CX from q[trips + k] onto
   q[2 trips + k] *)
let fixed_up trips =
  String.concat "\n"
    ([
       "gadget toyAdd():";
       Printf.sprintf "  for 0 <= k < %d:" trips;
       "    prepare |CCZ> -> anc[6·k]";
       "    measure Z q[k] Z anc[6·k] -> m[12·k]";
       "    measure X anc[6·k] -> m[12·k+1]";
       "    when m[12·k+1]:";
       "      frame Z q[k]";
       "    when m[12·k]:";
     ]
    @ fused_cx "      "
        (fun i -> Printf.sprintf "anc[6·k+%d]" (3 + i))
        (fun i j -> Printf.sprintf "m[12·k+%d]" (2 + (2 * i) + j))
        (Printf.sprintf "Z q[%d+k]" trips)
        (Printf.sprintf "X q[%d+k]" (2 * trips))
    @ [ ""; Printf.sprintf "program[q: %d, c: 1]:" (3 * trips); "  toyAdd()"; "" ])

(* [trips] trips that measure q[k] into the cell c[k] and, when the cell is 1, do a CX from q[trips + k] onto
   q[2 trips + k].  A second gadget reads the cells, which makes c a source register. *)
let released trips =
  String.concat "\n"
    ([
       "gadget toyAdd():";
       Printf.sprintf "  for 0 <= k < %d:" trips;
       "    measure Z q[k] -> c[k]";
       "    when c[k]:";
     ]
    @ fused_cx "      "
        (fun i -> Printf.sprintf "anc[3·k+%d]" i)
        (fun i j -> Printf.sprintf "m[6·k+%d]" ((2 * i) + j))
        (Printf.sprintf "Z q[%d+k]" trips)
        (Printf.sprintf "X q[%d+k]" (2 * trips))
    @ [
        "";
        "gadget toyRead():";
        Printf.sprintf "  for 0 <= j < %d:" trips;
        "    when c[j]:";
        "      frame Z q[0]";
        "";
        Printf.sprintf "program[q: %d, c: %d]:" (3 * trips) trips;
        "  toyAdd() @ id()";
        "  toyRead() @ id()";
        "";
      ])

(* [trips] teleports that all measure Z on q[0], each beside an X product on a wire of its own *)
let one_wire trips =
  String.concat "\n"
    [
      "gadget toyAdd():";
      Printf.sprintf "  for 0 <= k < %d:" trips;
      "    prepare |CCZ> -> anc[3·k]";
      "    measure Z q[0] Z anc[3·k] -> m[6·k]";
      "    measure X q[4+k] Z anc[3·k+1] -> m[6·k+1]";
      "    measure X anc[3·k] -> m[6·k+2]";
      "    measure X anc[3·k+1] -> m[6·k+3]";
      "    when m[6·k+2]:";
      "      frame Z q[0]";
      "    when m[6·k+3]:";
      "      frame X q[4+k]";
      "";
      Printf.sprintf "program[q: %d, c: 1]:" (4 + trips);
      "  toyAdd()";
      "";
    ]

let machine n =
  String.concat ""
    [
      "machine { qubits: 1000000000 total, factories: 8 total, max_parallel_gates: 1000000000 total, \
       decoders: 1000000000 total, ";
      "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
       ancilla_bandwidth: 1000000000 qubits/us, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns, \
       decoder_latency_ns: 10000 ns, ";
      "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n\n";
      Printf.sprintf
        "spec factory:\n\
        \  resource { output_qubits: %d total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 \
         total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us \
         }\n\n"
        n;
      Printf.sprintf
        "spec factory_ccz:\n\
        \  resource { output_qubits: %d total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 \
         total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us \
         }\n"
        (3 * n);
    ]

let spec_text =
  String.concat ""
    [
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 1000000000 total, runtime_min: 1 ns, runtime: \
       100000000000000 ns }\n";
      "spec toyAdd:\n\
      \  resource { qubits: 1000000000 total, runtime: 100000000000 ns, gates: 999990000 total, factories: 8 \
       total, decoders: 999990000 total, ";
      "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
       ancilla_bandwidth: 1000000000 qubits/us }\n";
    ]

let admit text =
  let f = Qec_text_input.parse text in
  match Qec_operand_families.validate f with
  | Error m -> Error ("operand families: " ^ m)
  | Ok () -> (
      match Qec_scalar_scope.validate f with
      | Error m -> Error ("scalar scope: " ^ m)
      | Ok () -> Qec_surgery_certificate.validate f)

(* the windowed stage against its serial stage: every gadget with a window does the same logical operations *)
let trace serial windowed =
  match
    Qec_window_trace.compare_files ~serial:(Qec_text_input.parse serial)
      ~windowed:(Qec_text_input.parse windowed)
  with
  | Error m -> Error m
  | Ok [] -> Error "no gadget with a window"
  | Ok vs -> (
      match List.find_opt (fun (v : Qec_window_trace.verdict) -> v.Qec_window_trace.result <> Ok ()) vs with
      | Some v ->
          Error
            (v.Qec_window_trace.unit_name ^ ": "
            ^ match v.Qec_window_trace.result with Error m -> m | Ok () -> "")
      | None -> Ok ())

let same_trace label serial windowed =
  match trace serial windowed with
  | Ok () -> check (label ^ ": the windowed stage does the serial stage's logical operations") true
  | Error m -> check (label ^ ": the windowed stage does the serial stage's logical operations: " ^ m) false

(* the first [a] of a text replaced by [b] *)
let replace a b text =
  let n = String.length a in
  let rec go i =
    if i + n > String.length text then text
    else if String.sub text i n = a then
      String.sub text 0 i ^ b ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1)
  in
  go 0

let refused_trace label serial windowed changed =
  check (label ^ " is refused")
    (changed <> windowed && match trace serial changed with Error _ -> true | Ok () -> false)

(* the declaration of a canonical code as a catalog: its rows and its shift symmetry *)
let catalog_text (code : Code.block) sym =
  String.concat "\n"
    (("codes:" :: Qec_print.code_lines code)
    @ Qec_print.surgery_decl_lines (Qec_ast.SSym sym)
    @ [
        "";
        Printf.sprintf "program[LogicData: 1, c: 0, ancilla: 0] (%s[1] LogicData):" code.Code.name;
        "  skip";
        "";
      ])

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
    Fun.protect
      ~finally:(fun () -> List.iter (fun (o : Optional_passes.t) -> o.Optional_passes.cell := false) options)
      (fun () ->
        try
          let r, log = Surgery_windows_pass.lower_with_windows ~lower ~syms in
          Ok (Qec_print.render r.Rules1.file, log)
        with Lp_surgery.Refused m -> Error m)
  in
  (serial, result)

(* [also]: a second gadget of the file, with toyAdd's contract *)
let staged ?also ?(opts = []) label n text =
  let spec_text =
    match also with
    | None -> spec_text
    | Some g ->
        let at =
          let rec go i = if String.sub spec_text i 12 = "spec toyAdd:" then i else go (i + 1) in
          go 0
        in
        let mine = String.sub spec_text at (String.length spec_text - at) in
        spec_text ^ "spec " ^ g ^ String.sub mine 11 (String.length mine - 11)
  in
  match
    Sysc.compile ~maintain:false ~keep_ir:false ~opts
      ~machine:(Sysc_machine.of_text (machine n))
      ~spec_text (Qec_text_input.parse text)
  with
  | out -> out.Compile_output.report
  | exception e ->
      check (label ^ " compiles: " ^ match e with Failure m -> m | e -> Printexc.to_string e) false;
      []

let () =
  (* two layers and two parallel bridge copies: the windows have flux rows and bridge qubits *)
  Unix.putenv "FORMALRV_LP_LAYERS" "2";
  Unix.putenv "FORMALRV_LP_COPIES" "2";
  let canonical ?pivots nm =
    match Lp_canonical.canonical ?pivots (Lp_canonical.find_named nm) with Ok c -> c | Error m -> failwith m
  in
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
      check "LP36: a thickened window's system declares flux rows on its bridge qubits"
        (has out "  flux[" && has out " bridge[");
      (match admit out with
      | Ok () -> check "LP36: the windowed stage is admitted" true
      | Error m -> check ("LP36: the windowed stage is admitted: " ^ m) false);
      same_trace "LP36" serial out;
      refused_trace "LP36: a window on other labels" serial out
        (replace ". Z[LogicData[0][k]] Z[LogicalAncilla[" ". Z[LogicData[0][3 - k]] Z[LogicalAncilla[" out);
      refused_trace "LP36: a window on another block" serial out
        (replace ". Z[LogicData[0][k]] Z[LogicalAncilla[" ". Z[LogicData[1][k]] Z[LogicalAncilla[" out);
      refused_trace "LP36: a frame on another bit than its product's" serial out
        (replace "frame on c[k + " "frame on c[k + 1 + " out);
      ignore (staged "LP36: the serial stage" 468 serial);
      check "LP36: the staged compiler lowers the windows into round units"
        (List.exists (fun l -> has l "C2 surgery windows:") (staged "LP36: the windowed stage" 468 out)));
  (* `data-first`: two products of one wire in a trip, a frame update of the wire between them *)
  (let nth text sub n =
     let m = String.length sub in
     let rec go i left =
       if i + m > String.length text then max_int
       else if String.sub text i m = sub then if left = 0 then i else go (i + 1) (left - 1)
       else go (i + 1) left
     in
     go 0 n
   in
   let lower letter options =
     lower_with ~source:(twice letter) b36 s36 ~trips:4 (windows @ [ Optional_passes.trip_bodies ] @ options)
   in
   let serial, off = lower "Z" [] and _, on = lower "Z" [ Optional_passes.data_first ] in
   (match (off, on) with
   | Ok (off, _), Ok (on, _) ->
       check "data-first, off: the first product's frame update is before the second product's window"
         (nth off "frame on c[" 0 < nth off " = surgery " 1);
       check
         "data-first: the window of the second Z product of a wire is before the Z frame update of the first"
         (nth on " = surgery " 1 < nth on "frame on c[" 0);
       check "data-first: the two readouts of a trip's ports are one loop after the windows"
         (nth on " = merge X[LogicalAncilla[" 0 > nth on " = surgery " 1
         &&
         let a = nth on " = merge X[LogicalAncilla[" 0 and b = nth on " = merge X[LogicalAncilla[" 1 in
         b < max_int && not (has (String.sub on a (b - a)) "\n  for "));
       (match admit on with
       | Ok () -> check "data-first: the stage is admitted" true
       | Error m -> check ("data-first: the stage is admitted: " ^ m) false);
       same_trace "data-first" serial on;
       check "data-first: the staged compiler lowers the stage"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "data-first" 468 on))
   | _ -> check "data-first: the windows are built" false);
   let serial, off = lower "X" [] and _, on = lower "X" [ Optional_passes.data_first ] in
   match (off, on) with
   | Ok (off, _), Ok (on, _) -> (
       check "data-first: an X product of the wire stays after the Z frame update of the first product"
         (nth on "frame on c[" 0 < nth on " = surgery " 1);
       same_trace "data-first, two letters" serial on;
       (* the X window moved before the Z frame update by hand: the first frame loop after the second window group *)
       let lines = String.split_on_char '\n' off in
       let starts l sub = String.length l >= String.length sub && String.sub l 0 (String.length sub) = sub in
       let rec split_at f acc = function
         | [] -> (List.rev acc, [])
         | l :: rest when f l -> (List.rev acc, l :: rest)
         | l :: rest -> split_at f (l :: acc) rest
       in
       let head, rest = split_at (fun l -> has l "frame on c[") [] lines in
       (* the frame loop: its `for` line (the last of head), its guard and the frame; then up to the second window's split *)
       let floop = [ List.nth head (List.length head - 1) ]
       and head = List.filteri (fun i _ -> i < List.length head - 1) head in
       let fbody, rest = split_at (fun l -> not (starts l "    ")) [] rest in
       let wgroup, rest = split_at (fun l -> has l " = split ") [] rest in
       match rest with
       | split :: rest when List.exists (fun l -> has l " = surgery ") wgroup ->
           refused_trace "data-first, two letters: the X window before the Z frame update" serial off
             (String.concat "\n" (head @ wgroup @ [ split ] @ floop @ fbody @ rest))
       | _ -> check "data-first, two letters: the frame loop and the second window are found" false)
   | _ -> check "data-first, two letters: the windows are built" false);
  (* `magic-chunks`: a loop of four trips that each request a state, cut at two requests; and `literal-base` *)
  (let lower options =
     lower_with ~source:(twice "Z") b36 s36 ~trips:4
       (windows @ [ Optional_passes.trip_bodies; Optional_passes.data_first ] @ options)
   in
   Unix.putenv "FORMALRV_MAGIC_CHUNK_SIZE" "2";
   let serial, whole = lower [] and _, cut = lower [ Optional_passes.magic_chunks ] in
   (match (whole, cut) with
   | Ok (whole, _), Ok (cut, _) ->
       let count text sub =
         let m = String.length sub in
         let rec go i n =
           if i + m > String.length text then n
           else go (i + 1) (if String.sub text i m = sub then n + 1 else n)
         in
         go 0 0
       in
       check "magic-chunks, off: one loop of requests, two windows"
         (count whole " magic |CCZ>" = 1 && count whole " = surgery " = 2);
       check "magic-chunks: two loops of two requests, each with its own binder and its own two windows"
         (count cut " magic |CCZ>" = 2
         && has cut "for 0 <= k_m0 < 2:" && has cut "for 2 <= k_m1 < 4:"
         && count cut " = surgery " = 4);
       check "magic-chunks: the second loop's windows are on its own trips"
         (has cut "surgery ALL k_m1 from 2 to 4 ");
       (match admit cut with
       | Ok () -> check "magic-chunks: the stage is admitted" true
       | Error m -> check ("magic-chunks: the stage is admitted: " ^ m) false);
       same_trace "magic-chunks" serial cut;
       check "magic-chunks: the staged compiler lowers the stage"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "magic-chunks" 468 cut));
       (* a size the loop fits: no cut *)
       Unix.putenv "FORMALRV_MAGIC_CHUNK_SIZE" "4";
       (match lower [ Optional_passes.magic_chunks ] with
       | _, Ok (same, _) ->
           check "magic-chunks: a loop of as many requests as the size is left whole" (same = whole)
       | _ -> check "magic-chunks: a loop of as many requests as the size is left whole" false);
       (* `literal-base`: the program passes the base 0, and the gadget's frames name their wire without it *)
       let file = Qec_text_input.parse whole in
       Optional_passes.literal_base.Optional_passes.cell := true;
       let based, log =
         Fun.protect
           ~finally:(fun () -> Optional_passes.literal_base.Optional_passes.cell := false)
           (fun () -> Surgery_windows_pass.literal_base file)
       in
       let text = Qec_print.render based in
       check "literal-base, before: a frame names its wire from rv_database"
         (has whole "Z[LogicData[(rv_database + k)/36][(rv_database + k)%36]]");
       check "literal-base: every statement is written without it, and it says so"
         (has text "Z[LogicData[k/36][k%36]]"
         && (not (has text "rv_database +"))
         && List.exists (fun l -> has l "1 gadgets written without rv_database") log);
       same_trace "literal-base"
         (Qec_print.render
            (fst
               (Fun.protect
                  ~finally:(fun () -> Optional_passes.literal_base.Optional_passes.cell := false)
                  (fun () ->
                    Optional_passes.literal_base.Optional_passes.cell := true;
                    Surgery_windows_pass.literal_base (Qec_text_input.parse serial)))))
         text;
       (* a program that passes another base: nothing changes *)
       let moved =
         {
           file with
           Qec_ast.body =
             (let rec go (p : Qec_ast.prog) =
                match p with
                | Qec_ast.Call (n, args) ->
                    Qec_ast.Call (n, List.map (fun a -> if a = Gexpr.Lit 0 then Gexpr.Lit 36 else a) args)
                | Qec_ast.Seq (a, b) -> Qec_ast.Seq (go a, go b)
                | p -> p
              in
              go file.Qec_ast.body);
         }
       in
       Optional_passes.literal_base.Optional_passes.cell := true;
       let kept, _ =
         Fun.protect
           ~finally:(fun () -> Optional_passes.literal_base.Optional_passes.cell := false)
           (fun () -> Surgery_windows_pass.literal_base moved)
       in
       check "literal-base: a program that passes another base is left as it is" (kept = moved)
   | _ -> check "magic-chunks: the windows are built" false);
   Unix.putenv "FORMALRV_MAGIC_CHUNK_SIZE" "");
  (* `source-stores`: trips that share a wire and store an outcome each in a source cell of their own *)
  (let cut = windows @ [ Optional_passes.commuting_groups ] in
   let serial, off = lower_with ~source:(stored ?cell:None) b36 s36 ~trips:4 cut in
   let _, on =
     lower_with ~source:(stored ?cell:None) b36 s36 ~trips:4 (cut @ [ Optional_passes.source_stores ])
   in
   check "source-stores, off: a loop that stores into a source register has no window"
     (match off with Ok (out, _) -> not (has out " = surgery ") | Error _ -> true);
   (match on with
   | Error m -> check ("source-stores: the windows are built: " ^ m) false
   | Ok (out, _) ->
       check "source-stores: the product of each trip's own wire is a window, and so is its measurement"
         (has out " = surgery ALL k from 0 to 4 . Z[LogicData[0][k + 1]] Z[LogicalAncilla["
         && has out " = surgery ALL k from 0 to 4 . Z[LogicData[0][k + 1]] on LogicData[0]");
       check
         "source-stores: a trip's cell is stored from its bit of the measurement's window, and guards the \
          frame of the shared wire"
         (has out "    source c[k] <- c[k + " && has out "    frame on source c[k] Z[LogicData[");
       (match admit out with
       | Ok () -> check "source-stores: the stage is admitted" true
       | Error m -> check ("source-stores: the stage is admitted: " ^ m) false);
       same_trace "source-stores" serial out;
       refused_trace "source-stores: a frame under another trip's cell" serial out
         (replace "    frame on source c[k] Z[" "    frame on source c[k + 1] Z[" out);
       check "source-stores: the staged compiler lowers the stage"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged ~also:"toyRead" "source-stores" 468 out)));
   (* the guard reads the cell the next trip stores: the loop is left serial *)
   let _, other =
     lower_with ~source:(stored ~cell:"k+1") b36 s36 ~trips:4 (cut @ [ Optional_passes.source_stores ])
   in
   check "source-stores: a loop whose trips read the cell another trip stores has no window"
     (match other with Ok (out, _) -> not (has out " = surgery ") | Error _ -> true));
  (* the toy code [[100, 26, 4]]: 20 canonical and 6 residual pairs *)
  let toy = canonical ~pivots:[ 2; 3 ] "toy" in
  let bt = Lp_canonical.block ~name:"Toy" ~d:4 toy in
  let st = Lp_canonical.symmetry ~name:"sigma" ~code:"Toy" toy in
  let wide, refused = lower_with bt st ~trips:3 windows in
  check "toy: on a layout of 26 wires a block a window that also measures residual rows is refused"
    (match refused with
    | Error m ->
        has m "names the label (rv_database + k)%26 of a LogicData block" && has m "--wires-per-block 20"
    | Ok _ -> false);
  let idle text kc =
    Window_shapes.residual_idle (Qec_text_input.parse text) ~families:[ "LogicData"; "LogicalAncilla" ] ~kc
  in
  check "toy: the residual labels are not idle in that stage"
    (match idle wide 20 with Error _ -> true | Ok () -> false);
  Lowering_context.wires_per_block := Some 27;
  check "toy: a layout of more wires than the block's labels is refused"
    (match lower_with bt st ~trips:3 [] with
    | exception Failure m -> has m "--wires-per-block 27"
    | _ -> false);
  Lowering_context.wires_per_block := Some 20;
  let serial, r = lower_with bt st ~trips:3 windows in
  check "toy: laid out on the 20 canonical labels, a wire's label is a remainder by 20"
    (has serial "Z[LogicData[(rv_database + k)/20][(rv_database + k)%20]]");
  check "toy: the residual labels are idle in that stage, and not when 19 labels are canonical"
    (idle serial 20 = Ok () && match idle serial 19 with Error _ -> true | Ok () -> false);
  (match r with
  | Error m -> check ("toy: on that layout the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "toy: two windows" (List.mem "surgery-windows: 2 windows of 2 shapes" log);
      check "toy: a window lists its trips' products one by one"
        (has out " = surgery Z[LogicData[0][0]] Z[LogicalAncilla["
        && has out "][0]] & Z[LogicData[0][1]] Z[LogicalAncilla["
        && not (has out " = surgery ALL "));
      check
        "toy: then the residual rows of the data block's two columns, and of its two rows in the X window, \
         each a product of its own"
        (has out "][0]] & Z[LogicData[0][20]] & Z[LogicData[0][21]] & Z[LogicalAncilla["
        && has out "][0]] & X[LogicData[0][22]] & X[LogicData[0][23]] & Z[LogicalAncilla[");
      check "toy: then the residual row of each port block's column"
        (has out "][20]] & Z[LogicalAncilla[" && has out "][20]] on LogicData[0], LogicalAncilla[");
      (match admit out with
      | Ok () -> check "toy: the windowed stage is admitted" true
      | Error m -> check ("toy: the windowed stage is admitted: " ^ m) false);
      same_trace "toy (the residual rows left out)" serial out;
      refused_trace "toy: a residual row measured on a wire's label" serial out
        (replace "& Z[LogicData[0][20]] &" "& Z[LogicData[0][19]] &" out);
      ignore (staged "toy: the serial stage" 100 serial);
      check "toy: the staged compiler lowers the windows into round units"
        (List.exists (fun l -> has l "C2 surgery windows:") (staged "toy: the windowed stage" 100 out)));
  (* single-body measurements: one window on the data block alone, its two residual rows after the trips *)
  let serial, r = lower_with ~source:readout bt st ~trips:3 windows in
  (match r with
  | Error m -> check ("toy, single-body: the window is built: " ^ m) false
  | Ok (out, log) ->
      check "toy, single-body: one window" (List.mem "surgery-windows: 1 windows of 1 shapes" log);
      check
        "toy, single-body: the window lists its three products and the residual rows of their two columns, \
         on the data block alone"
        (has out
           " = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] & Z[LogicData[0][2]] & Z[LogicData[0][20]] & \
            Z[LogicData[0][21]] on LogicData[0] with ");
      (match admit out with
      | Ok () -> check "toy, single-body: the windowed stage is admitted" true
      | Error m -> check ("toy, single-body: the windowed stage is admitted: " ^ m) false);
      same_trace "toy, single-body" serial out;
      ignore (staged "toy, single-body: the serial stage" 100 serial);
      check "toy, single-body: the staged compiler lowers the window into a round unit"
        (List.exists
           (fun l -> has l "C2 surgery windows:")
           (staged "toy, single-body: the windowed stage" 100 out)));
  (* 13 teleports are 26 wires: on the layout of 20 a block they fill two blocks, and the X products fall in both *)
  let serial, r = lower_with bt st ~trips:13 windows in
  (match r with
  | Error m -> check ("toy, two blocks: the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "toy, two blocks: a window for the Z products and one in each block for the X products"
        (List.mem "surgery-windows: 3 windows of 3 shapes" log);
      check "toy, two blocks: the second block's window is on labels 0 to 5 of block 1"
        (has out "X[LogicData[1][0]] Z[LogicalAncilla[" && has out "X[LogicData[1][5]] Z[LogicalAncilla[");
      (match admit out with
      | Ok () -> check "toy, two blocks: the windowed stage is admitted" true
      | Error m -> check ("toy, two blocks: the windowed stage is admitted: " ^ m) false);
      same_trace "toy, two blocks" serial out);
  Lowering_context.wires_per_block := None;
  (* a block of fewer wires than canonical labels: a trip is in the block of its wire, never in an earlier one *)
  check "four wires a block of 36 labels: the trips of a block are those of its four wires"
    (Surgery_windows.block_runs { Surgery_windows.k = 4; ell = 6; nfree = 6 } ~c:0 ~a:1 ~lo:0 ~hi:12
     = [ (0, 0, 3); (1, 4, 7); (2, 8, 11) ]
    && Surgery_windows.block_runs { Surgery_windows.k = 4; ell = 6; nfree = 6 } ~c:2 ~a:3 ~lo:1 ~hi:5
       = [ (1, 1, 1); (2, 2, 3); (3, 4, 4) ]);
  (* runs of blocks: 12 teleports on LP36 laid out four wires a block are three blocks for each letter *)
  Unix.putenv "FORMALRV_LP_LAYERS" "1";
  Unix.putenv "FORMALRV_LP_COPIES" "1";
  Lowering_context.wires_per_block := Some 4;
  let count sub text =
    let n = String.length sub in
    let rec go i acc =
      if i + n > String.length text then acc
      else go (i + 1) (if String.sub text i n = sub then acc + 1 else acc)
    in
    go 0 0
  in
  let serial, block_by_block = lower_with b36 s36 ~trips:12 windows in
  (match block_by_block with
  | Error m -> check ("runs: block by block, the windows are built: " ^ m) false
  | Ok (out, log) ->
      same_trace "runs: block by block" serial out;
      (* a block's window over the trips of the block before it: every product listed is measured (the
          certificate's question), on wires of other trips *)
      refused_trace "runs: block by block, a window over another block's trips" serial out
        (replace " = surgery ALL k from 4 to 8 . Z[LogicData[1][k - 4]] Z[LogicalAncilla[k*3 + "
           " = surgery ALL k from 0 to 4 . Z[LogicData[1][k]] Z[LogicalAncilla[k*3 + " out);
      check "runs: block by block, six windows of two shapes, and each loop that reads them cut in three"
        (List.mem "surgery-windows: 6 windows of 2 shapes" log
        && count " = surgery " out = 6
        && has out " = surgery ALL k from 4 to 8 . Z[LogicData[1][k - 4]] Z[LogicalAncilla[k*3 + "
        && has out "  for 4 <= k < 8:"));
  let _, r = lower_with b36 s36 ~trips:12 (Optional_passes.window_runs :: windows) in
  (match r with
  | Error m -> check ("runs: the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "runs: the six windows are two statements, each in a loop over its three blocks"
        (List.mem "surgery-windows: 6 windows of 2 shapes, written as 2 statements" log
        && count " = surgery " out = 2
        && count "  for 0 <= rv_run_k < 3:" out >= 2);
      check
        "runs: a window binds the block of its trip of the run, the labels are the same literals in every \
         trip, the ports and bands move with the trip"
        (has out
           " = surgery ALL k from 0 to 4 . Z[LogicData[rv_run_k][k]] Z[LogicalAncilla[k*3 + rv_run_k*12 + "
        && has out
             " = surgery ALL k from 0 to 4 . X[LogicData[rv_run_k + 3][k]] Z[LogicalAncilla[k*3 + \
              rv_run_k*12 + "
        && has out " on LogicData[rv_run_k + 3], ALL k from 0 to 4 . LogicalAncilla[k*3 + rv_run_k*12 + "
        && has out ") -> c[rv_run_k*4 + ");
      check "runs: no loop that reads the outcomes is cut"
        ((not (has out "  for 4 <= k < 8:")) && not (has out "  for 0 <= k < 4:"));
      (match admit out with
      | Ok () -> check "runs: the windowed stage is admitted" true
      | Error m -> check ("runs: the windowed stage is admitted: " ^ m) false);
      same_trace "runs" serial out;
      refused_trace "runs: a run on the blocks one further" serial out
        (replace ". Z[LogicData[rv_run_k][k]] Z[LogicalAncilla["
           ". Z[LogicData[rv_run_k + 1][k]] Z[LogicalAncilla[" out);
      (* two slots of a statement in a loop must be a literal apart: blocks that print differently are not enough *)
      let apart =
        replace ", ALL k from 0 to 4 . LogicalAncilla[k*3 + rv_run_k*12 + "
          ", ALL k from 0 to 4 . LogicalAncilla[k*rv_run_k + " out
      in
      check "runs: port blocks that are not a literal apart are refused"
        (apart <> out && match admit apart with Error m -> has m "are not a literal apart" | Ok () -> false);
      check "runs: the staged compiler lowers the looped windows into round units"
        (List.exists (fun l -> has l "C2 surgery windows:") (staged "runs: the windowed stage" 468 out)));
  (* a stride that does not divide the wires of a block: the labels come back every four trips, three blocks on *)
  let serial, r = lower_with ~source:strided b36 s36 ~trips:12 (Optional_passes.window_runs :: windows) in
  (match r with
  | Error m -> check ("runs, stride 3: the windows are built: " ^ m) false
  | Ok (out, log) ->
      check "runs, stride 3: nine windows, the three of a period in one loop over the three periods"
        (List.mem "surgery-windows: 9 windows of 3 shapes, written as 3 statements" log
        && count "  for 0 <= rv_run_k < 3:" out = 1);
      check
        "runs, stride 3: the blocks of a period are three apart from one trip of the run to the next, the \
         labels literal"
        (has out
           " = surgery ALL k from 0 to 2 . Z[LogicData[3*rv_run_k][3*k]] Z[LogicalAncilla[k*3 + rv_run_k*12 \
            + "
        && has out " = surgery ALL k from 0 to 1 . Z[LogicData[rv_run_k*3 + 1][k*3 + 2]] Z[LogicalAncilla["
        && has out " = surgery ALL k from 0 to 1 . Z[LogicData[rv_run_k*3 + 2][k*3 + 1]] Z[LogicalAncilla[");
      (match admit out with
      | Ok () -> check "runs, stride 3: the windowed stage is admitted" true
      | Error m -> check ("runs, stride 3: the windowed stage is admitted: " ^ m) false);
      same_trace "runs, stride 3" serial out);
  (* a loop from 1: the frames on the windows' outcomes read the windows' bits, not the merges' old bands (R1 writes
     those `(k - 1)*P + c`, which is not `P k + (c - P)` at k = 0) *)
  List.iter
    (fun (label, options) ->
      let serial, r = lower_with ~source:from_one b36 s36 ~trips:12 options in
      match r with
      | Error m -> check (label ^ ": the windows are built: " ^ m) false
      | Ok (out, _) ->
          let moved = "frame on c[(k - 1)*80 + 38,(k - 1)*80 + 40) Z[LogicData[(rv_database + k + 14)/4]" in
          check
            (label ^ ": the serial stage's frame reads the merge's outcome in the trip's band")
            (has serial moved);
          check
            (label ^ ": the windowed stage's frame reads the window's bit of its trip")
            ((not (has out moved)) && has out "frame on c[k - 1 + ");
          (* the frame left on the merge's old band, which nothing writes once the merge is in a window *)
          refused_trace
            (label ^ ": a frame left on the moved merge's band")
            serial out
            (replace "frame on c[k - 1 + "
               "frame on c[(k - 1)*80 + 38,(k - 1)*80 + 40) Z[LogicData[(rv_database + k + \
                14)/4][(rv_database + k + 14)%4]]\n\
               \    frame on c[k - 1 + "
               out);
          same_trace label serial out)
    [ ("a loop from 1", windows); ("a loop from 1, runs", Optional_passes.window_runs :: windows) ];
  Lowering_context.wires_per_block := None;
  (* a record parity beside the windows: the stage comparison reads it as an operation of its own *)
  Lowering_context.wires_per_block := Some 4;
  (match lower_with ~source:with_parity b36 s36 ~trips:8 windows with
  | serial, Ok (out, _) ->
      check "a parity beside windows: the stage has both" (has out "surgery" && has out "parity c[");
      same_trace "a parity beside windows" serial out;
      refused_trace "a parity beside windows: another mask" serial out (replace "T[i]" "T[i + 1]" out)
  | _, Error m -> check ("a parity beside windows: the windows are built: " ^ m) false);
  Lowering_context.wires_per_block := None;
  (* `unroll-levels`: the levels of a copy tree, for k < 2: for i < 2^k: a frame on wire 2^(k + 1) - 1 + i.  Written
     out, level 0 is one statement on wire 1 and level 1 a loop over i on wires 3 + i *)
  (let open Gexpr in
   let open Qec_ast in
   let factor patch =
     { lfam = "LogicData"; patch; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None }
   in
   let level =
     ForRange
       ( "i",
         Lit 0,
         Pow (Lit 2, Var "k"),
         Stmt (Frame [ factor (Add (Sub (Pow (Lit 2, Add (Var "k", Lit 1)), Lit 1), Var "i")) ]) )
   in
   let rec loops = function
     | ForRange (v, _, _, b) -> v :: loops b
     | Seq (a, b) -> loops a @ loops b
     | _ -> []
   in
   let rec wires = function
     | Stmt (Frame [ f ]) -> [ Gexpr.pp f.patch ]
     | ForRange (_, _, _, b) -> wires b
     | Seq (a, b) -> wires a @ wires b
     | _ -> []
   in
   let out = Window_loops.unroll_levels (ForRange ("k", Lit 0, Lit 2, level)) in
   check "unroll-levels: a level loop indexed in an exponent is written out, its inner loops kept"
     (loops out = [ "i" ] && wires out = [ "1"; "3 + i" ]);
   let plain = ForRange ("k", Lit 0, Lit 2, Stmt (Frame [ factor (Add (Var "k", Lit 3)) ])) in
   check "unroll-levels: a loop whose index is in no exponent stays" (Window_loops.unroll_levels plain = plain);
   let long = ForRange ("k", Lit 0, Lit 65, level) in
   check "unroll-levels: a loop of more than 64 trips stays"
     (loops (Window_loops.unroll_levels long) = [ "k"; "i" ]);
   let symbolic = ForRange ("k", Lit 0, Var "d", level) in
   check "unroll-levels: a loop of a symbolic count stays" (Window_loops.unroll_levels symbolic = symbolic);
   (* the rows of a grid layer: a body taken on rows 0 and 1, another on rows 2 and 3 *)
   let low = Sub (Lit 1, Sub (Var "r", Lit 1)) and high = Sub (Lit 1, Sub (Lit 1, Sub (Var "r", Lit 1))) in
   let taken bound wire = ForRange ("g", Lit 0, bound, Stmt (Frame [ factor (Add (Var "r", Lit wire)) ])) in
   let ranges p =
     let rec go = function
       | ForRange (v, lo, hi, _) -> [ Printf.sprintf "%s in [%s, %s)" v (Gexpr.pp lo) (Gexpr.pp hi) ]
       | Seq (a, b) -> go a @ go b
       | _ -> []
     in
     go p
   in
   let rows = Window_loops.unroll_levels (ForRange ("r", Lit 0, Lit 4, Seq (taken low 10, taken high 20))) in
   check
     "unroll-levels: bodies taken on one interval of the trips after another are the loops over those \
      intervals"
     (ranges rows = [ "r in [0, 2)"; "r in [2, 4)" ] && wires rows = [ "r + 10"; "r + 20" ]);
   let swapped = ForRange ("r", Lit 0, Lit 4, Seq (taken high 20, taken low 10)) in
   check
     "unroll-levels: intervals in the other order would reorder the trips: written out trip by trip instead"
     (ranges (Window_loops.unroll_levels swapped) = []
     && wires (Window_loops.unroll_levels swapped) = [ "10"; "11"; "22"; "23" ]));
  (* `commuting-groups`: a table write of 8 words of 6 bits.  Its trips share the word, so the loop is no window; cut
     into the loops of its groups, the eight `Z Z` of an address's line with its ancilla are one window *)
  Unix.putenv "FORMALRV_LP_LAYERS" "1";
  Unix.putenv "FORMALRV_LP_COPIES" "1";
  Optional_passes.fuse_fanout.Optional_passes.cell := true;
  let serial, uncut = lower_with ~source:(write 6) b36 s36 ~trips:8 windows in
  check
    "a table write: one product over the set bits of a word for each address, and no window while its trips \
     share the word"
    (has serial " * PROD j from 0 to 6 if T[l]/2^j%2 . X[LogicData["
    && match uncut with Ok (out, _) -> not (has out " = surgery ") | Error _ -> false);
  (match
     snd (lower_with ~source:(write 6) b36 s36 ~trips:8 (Optional_passes.commuting_groups :: windows))
   with
  | Error m -> check ("a table write, cut: the window is built: " ^ m) false
  | Ok (out, _) ->
      check "a table write, cut: the first measurements of the eight addresses are one window"
        (count " = surgery " out = 1
        && has out " = surgery ALL l from 0 to 8 . Z[LogicData[0][l]] Z[LogicalAncilla[l + ");
      check "a table write, cut: the products are a loop of their own, each on its address's ancilla"
        (has out " = merge X[LogicalAncilla[l + "
        && count " * PROD j from 0 to 6 if T[l]/2^j%2 . X[LogicData[" out = 1);
      check
        "a table write, cut: a frame on the word reads the window's bit of its address, inside the loop over \
         the bits"
        (has out "        frame on c[l + ");
      (match admit out with
      | Ok () -> check "a table write, cut: the stage is admitted" true
      | Error m -> check ("a table write, cut: the stage is admitted: " ^ m) false);
      same_trace "a table write, cut" serial out;
      refused_trace "a table write, cut: a frame on another address's bit" serial out
        (replace "        frame on c[l + " "        frame on c[l + 1 + " out);
      (* the top-level statements of the gadget, each with the lines under it *)
      let lines = String.split_on_char '\n' out in
      let rec items acc cur = function
        | [] -> List.rev (match cur with [] -> acc | c -> List.rev c :: acc)
        | l :: rest when String.length l > 2 && String.sub l 0 2 = "  " && l.[2] <> ' ' ->
            items (match cur with [] -> acc | c -> List.rev c :: acc) [ l ] rest
        | l :: rest -> items acc (if cur = [] then [] else l :: cur) rest
      in
      let rec split_at = function
        | l :: rest when String.length l >= 14 && String.sub l 0 14 = "gadget toyAdd[" -> ([ l ], rest)
        | l :: rest ->
            let a, b = split_at rest in
            (l :: a, b)
        | [] -> ([], [])
      in
      let head, rest = split_at lines in
      (* the gadget's body ends at the first line that is not indented *)
      let rec upto = function
        | l :: more when String.length l > 2 && String.sub l 0 2 = "  " ->
            let a, b = upto more in
            (l :: a, b)
        | more -> ([], more)
      in
      let body, tail = upto rest in
      let its = items [] [] body in
      let find sub =
        let rec go i = function
          | [] -> -1
          | it :: rest -> if List.exists (fun l -> has l sub) it then i else go (i + 1) rest
        in
        go 0 its
      in
      let products = find " * PROD j "
      and thirds = find " = merge Z[LogicalAncilla["
      and zframes = find "    frame on c[l*"
      and xframes = find "        frame on c[l + " in
      let exchanged a b =
        String.concat "\n"
          (head
          @ List.concat
              (List.mapi
                 (fun i it -> if i = a then List.nth its b else if i = b then List.nth its a else it)
                 its)
          @ tail)
      in
      check
        "a table write, cut: the loops of the products, the third measurements and the two kinds of frames \
         are found"
        (products >= 0 && thirds > products && zframes > thirds && xframes > zframes);
      (* Z of an address's ancilla before the X product on it: two letters on one qubit *)
      refused_trace "a table write, cut: the third measurements before the products" serial out
        (exchanged products thirds);
      (* the frames on the lines and the frames on the word act on different qubits *)
      same_trace "a table write, cut: the two loops of frames in the other order" serial
        (exchanged zframes xframes);
      check "a table write, cut: the staged compiler lowers the stage"
        (List.exists (fun l -> has l "C2 surgery windows:") (staged "a table write, cut" 468 out)));
  Optional_passes.fuse_fanout.Optional_passes.cell := false;
  (* the cuts of a loop, on statements written here: a frame on the trip's wire, a product and frames on wires 10..15 *)
  (let open Gexpr in
   let open Qec_ast in
   let open Qec_shift in
   let factor lkind patch =
     { lfam = "LogicData"; patch; logical = Lit 0; lkind; bound_depth = 0; lsel = None }
   in
   let wire (f : lfactor) = Some f.patch in
   let own letter = Stmt (Frame [ factor letter (Var "v") ]) in
   let word letter = ForRange ("j", Lit 0, Lit 6, Stmt (Frame [ factor letter (Add (Var "j", Lit 10)) ])) in
   let segments ?(hi = 8) body =
     match Window_groups.commuting_segments ~wire "v" 0 hi (Window_groups.groups body) with
     | Ok l -> List.map (fun (g : Window_groups.group) -> List.length g.Window_groups.items) l
     | Error _ -> []
   in
   check
     "commuting-groups: a frame on the trip's own wire and X frames on a word of other wires are two loops, \
      and so are two X frames on the word"
     (segments [ own Qppm_ast.Z; word Qppm_ast.X; word Qppm_ast.X ] = [ 1; 1; 1 ]);
   check "commuting-groups: an X frame and a Z frame on the word stay in one loop"
     (segments [ own Qppm_ast.Z; word Qppm_ast.X; word Qppm_ast.Z ] = [ 1; 2 ]);
   check "commuting-groups: a loop of 12 trips reaches the word's wires with another letter: no cut"
     (segments ~hi:12 [ own Qppm_ast.Z; word Qppm_ast.X ] = []);
   check "commuting-groups: with the word's letter on the trip's wire the cut is made, whatever the wires"
     (segments ~hi:12 [ own Qppm_ast.X; word Qppm_ast.X ] = [ 1; 1 ]);
   let prepare = Stmt (PrepState (PSZero, PLogical (factor Qppm_ast.X (Add (Var "j", Lit 10))))) in
   check "commuting-groups: a preparation is no Pauli letter: it stays with the frames of its wires"
     (segments [ own Qppm_ast.Z; word Qppm_ast.X; ForRange ("j", Lit 0, Lit 6, prepare) ] = [ 1; 2 ]);
   let store = Stmt (StoreSrc (Qppm_ast.C, Var "v", SelSrc (Qppm_ast.C, Var "v"))) in
   check "commuting-groups: a loop that stores into a source register is not cut"
     (segments [ own Qppm_ast.Z; word Qppm_ast.X; store ] = []);
   (* `source-stores`: the store of a trip's own cell *)
   let with_stores f =
     Optional_passes.source_stores.Optional_passes.cell := true;
     Fun.protect ~finally:(fun () -> Optional_passes.source_stores.Optional_passes.cell := false) f
   in
   let under cell p = Guard ([ SelSrc (Qppm_ast.C, cell) ], p) in
   let store_at cell =
     Stmt
       (StoreSrc
          ( Qppm_ast.C,
            cell,
            SelBits (CRec, { lo = Mul (Lit 4, Var "v"); hi = Add (Mul (Lit 4, Var "v"), Lit 1) }, 0) ))
   in
   check "source-stores: a store of the trip's cell and a frame under that cell are cut from the other groups"
     (with_stores (fun () ->
          segments [ own Qppm_ast.Z; word Qppm_ast.X; store_at (Var "v"); under (Var "v") (word Qppm_ast.X) ]
          = [ 1; 1; 1; 1 ]));
   check "source-stores: a frame under the cell the next trip stores: no cut"
     (with_stores (fun () ->
          segments [ own Qppm_ast.Z; store_at (Var "v"); under (Add (Var "v", Lit 1)) (word Qppm_ast.X) ] = []));
   check "source-stores: a cell that does not move with the trip, and two cells a trip: no cut"
     (with_stores (fun () ->
          segments [ own Qppm_ast.Z; word Qppm_ast.X; store_at (Lit 3) ] = []
          && segments [ own Qppm_ast.Z; word Qppm_ast.X; store_at (Var "v"); store_at (Add (Var "v", Lit 8)) ]
             = []));
   check "source-stores: a frame under a cell of another register is no read of the stored one"
     (with_stores (fun () ->
          segments
            [ own Qppm_ast.Z; store_at (Var "v"); Guard ([ SelSrc (Qppm_ast.M, Lit 0) ], word Qppm_ast.X) ]
          = [ 1; 1; 1 ]));
   (* `port-lanes`: blocks 10 and 11 of each of 8 trips, `2 v + [10, 12)`, into a tail from block 100 *)
   let at f e = Option.map Gexpr.pp (f "v" ~pitch:2 ~l:10 ~h:12 ~lo:0 ~hi:8 ~t0:100 e) in
   let blk j = Add (Mul (Lit 2, Var "v"), Lit j) in
   check
     "port-lanes: side by side a trip's two blocks are neighbours; in lanes the first blocks of all trips \
      come before the second"
     (at Window_rewrite.relocate (blk 10) = Some "2*v + 100"
     && at Window_rewrite.relocate (blk 11) = Some "2*v + 101"
     && at Window_rewrite.relocate_lanes (blk 10) = Some "v + 100"
     && at Window_rewrite.relocate_lanes (blk 11) = Some "v + 108"
     && at Window_rewrite.relocate_lanes (blk 12) = None);
   let band j w = { lo = blk j; hi = blk (j + w) } in
   let named p = Window_rewrite.blockwise "v" 0 8 ~pitch:2 ~l:10 ~h:12 p in
   check
     "port-lanes: blocks prepared one at a time may go in lanes; a magic state on both, or a band the trip \
      does not index, may not"
     (named
        (Seq (Stmt (PrepState (PSPlus, PFresh (band 10 1))), Stmt (PrepState (PSZero, PFresh (band 11 1)))))
     && (not (named (Stmt (Magic (MCczState, Lit 1, Some (band 10 2))))))
     && named
          (Stmt
             (PrepState
                ( PSPlus,
                  PFresh { lo = Add (Mul (Lit 3, Var "v"), Lit 50); hi = Add (Mul (Lit 3, Var "v"), Lit 53) }
                )))
     && not (named (Stmt (PrepState (PSPlus, PFresh { lo = Var "w"; hi = Add (Var "w", Lit 1) })))));
   let port letter = { (factor letter (Var "v")) with lfam = "LogicalAncilla" } in
   check
     "trip-bodies: a frame on a port block names no data wire; a frame on a data wire does, also under a \
      guard"
     (Window_groups.off_data (Stmt (Frame [ port Qppm_ast.X ]))
     && (not (Window_groups.off_data (own Qppm_ast.Z)))
     && not
          (Window_groups.off_data
             (Guard ([ SelSrc (Qppm_ast.C, Var "v") ], Seq (Stmt (Frame [ port Qppm_ast.X ]), own Qppm_ast.Z))))
     );
   (* `data-first` on statements written here.  A trip v: a fresh block A = 2 v + 10 and a product of the wire v
      with it, A read out and a frame update of the wire on that outcome; then the same with B = 2 v + 11. *)
   let blk j = Add (Mul (Lit 2, Var "v"), Lit j) in
   let cell p o w =
     { lo = Add (Mul (Lit p, Var "v"), Lit o); hi = Add (Mul (Lit p, Var "v"), Lit (o + w)) }
   in
   let anc letter j = { (factor letter (blk j)) with lfam = "LogicalAncilla" } in
   let prep j = Stmt (PrepState (PSPlus, PFresh { lo = blk j; hi = blk (j + 1) })) in
   let product ?(w = Var "v") letter j o =
     Stmt
       (MergeOp
          ( [ factor letter w; anc Qppm_ast.Z j ],
            Some
              {
                mty = "merged2";
                mname = Printf.sprintf "M%d" o;
                manc = cell 100 o 1;
                mcheck_anc = cell 100 (o + 1) 4;
                mout = cell 20 o 2;
                mcommuting = true;
                mfan = None;
              } ))
   in
   let readout j o = Stmt (MeasLogical (anc Qppm_ast.X j, cell 20 o 1)) in
   let update letter o = Stmt (CondFrame ([ SelBits (CRec, cell 20 o 1, 0) ], [ factor letter (Var "v") ])) in
   let order body =
     let gs = Window_groups.groups body in
     let at (g : Window_groups.group) =
       let rec go i = function [] -> -1 | x :: rest -> if x == g then i else go (i + 1) rest in
       go 0 gs
     in
     List.map at (Window_groups.data_first ~wire "v" 0 8 gs)
   in
   let first = [ prep 10; product Qppm_ast.Z 10 0; readout 10 4; update Qppm_ast.Z 4 ] in
   check
     "data-first: each block prepared before its product, the two products, the two readouts, the two frame \
      updates"
     (order (first @ [ prep 11; product Qppm_ast.Z 11 10; readout 11 14; update Qppm_ast.Z 14 ])
     = [ 0; 1; 4; 5; 2; 6; 3; 7 ]);
   check
     "data-first: a product with another letter on the wire stays after the frame update, and the readout \
      the update reads before it"
     (order (first @ [ prep 11; product Qppm_ast.X 11 10; readout 11 14; update Qppm_ast.Z 14 ])
     = [ 0; 1; 2; 3; 4; 5; 6; 7 ]);
   check "data-first: a product on another wire passes the frame update whatever its letter"
     (order
        (first
        @ [
            prep 11; product ~w:(Add (Var "v", Lit 20)) Qppm_ast.X 11 10; readout 11 14; update Qppm_ast.Z 14;
          ])
     = [ 0; 1; 4; 5; 2; 6; 3; 7 ]);
   check "data-first: a product guarded by the first readout's outcome keeps that readout before it"
     (order
        (first
        @ [
            prep 11;
            Guard ([ SelBits (CRec, cell 20 4 1, 0) ], product Qppm_ast.Z 11 10);
            readout 11 14;
            update Qppm_ast.Z 14;
          ])
     = [ 0; 1; 2; 4; 5; 6; 3; 7 ]);
   check
     "data-first: a product that writes a band the first readout writes and its frame update reads stays \
      after both"
     (order (first @ [ prep 11; product Qppm_ast.Z 11 3; readout 11 14; update Qppm_ast.Z 14 ])
     = [ 0; 1; 2; 3; 4; 5; 6; 7 ]);
   check "data-first: a statement the pass does not read keeps every group on its side of it"
     (order (first @ [ store; prep 11; product Qppm_ast.Z 11 10; readout 11 14; update Qppm_ast.Z 14 ])
     = [ 0; 1; 2; 3; 4; 5; 6; 7; 8 ]);
   check
     "data-first: a frame update on the fresh block is no group on the data, and one on the wire under a \
      guard is a frame update"
     (Window_groups.group_class { Window_groups.items = [ Stmt (Frame [ anc Qppm_ast.X 10 ]) ]; merge = None }
      = 3
     && Window_groups.group_class
          {
            Window_groups.items = [ Guard ([ SelSrc (Qppm_ast.C, Var "v") ], update Qppm_ast.Z 4) ];
            merge = None;
          }
        = 3
     && Window_groups.group_class { Window_groups.items = [ readout 10 4 ]; merge = None } = 2
     && Window_groups.group_class { Window_groups.items = [ product Qppm_ast.Z 10 0 ]; merge = None } = 1);
   (* the stage comparison on frames written here: on a qubit, operations of one letter in any order *)
   let frame l = Stmt (Frame (List.map (fun (letter, q) -> factor letter (Lit q)) l)) in
   let same a b =
     (Qec_window_trace.compare_bodies ~residual:[] ~name:"frames" (Window_operands.seq a)
        (Window_operands.seq b))
       .Qec_window_trace.result = Ok ()
   in
   let xx = frame [ (Qppm_ast.X, 0); (Qppm_ast.X, 1) ]
   and x0 = frame [ (Qppm_ast.X, 0) ]
   and xz = frame [ (Qppm_ast.X, 0); (Qppm_ast.Z, 1) ] in
   check "the stage comparison: two X frames on one qubit in either order" (same [ xx; x0 ] [ x0; xx ]);
   check
     "the stage comparison: frames with X and with Z on one qubit are not exchanged, though they share \
      another qubit with one letter"
     (not (same [ xx; xz ] [ xz; xx ]));
   check "the stage comparison: an operation between two of one letter keeps its place"
     ((not (same [ xx; frame [ (Qppm_ast.Z, 0) ]; x0 ] [ xx; x0; frame [ (Qppm_ast.Z, 0) ] ]))
     && not (same [ x0; x0; frame [ (Qppm_ast.Z, 0) ] ] [ x0; frame [ (Qppm_ast.Z, 0) ]; x0 ]));
   (* fresh blocks on a control every trip measures: block i is created, meets the control (data qubit 0) by Z,
      and its partner block 10 + i, which meets a target of its own (data qubit 1 + i) *)
   let fresh i = Stmt (PrepState (PSPlus, PFresh { lo = Lit i; hi = Lit (i + 1) })) in
   let anc letter i = { (factor letter (Lit i)) with lfam = "LogicalAncilla" } in
   let control i = Stmt (Frame [ factor Qppm_ast.Z (Lit 0); anc Qppm_ast.Z i ]) in
   let partner i j = Stmt (Frame [ anc Qppm_ast.Z i; anc Qppm_ast.Z (10 + j) ]) in
   let target i = Stmt (Frame [ anc Qppm_ast.X (10 + i); factor Qppm_ast.X (Lit (1 + i)) ]) in
   let made = [ fresh 0; fresh 1; fresh 10; fresh 11 ] in
   check
     "the stage comparison: two fresh blocks that meet one control are told apart by their partners' \
      targets, whatever the order on the control"
     (same
        (made @ [ control 0; control 1; partner 0 0; partner 1 1; target 0; target 1 ])
        (made @ [ control 1; control 0; partner 0 0; partner 1 1; target 0; target 1 ]));
   (* exchanging the partners of two blocks made the same way is a renaming of them; of a block in |+> and one in
      |0> it is another program *)
   let zero i = Stmt (PrepState (PSZero, PFresh { lo = Lit i; hi = Lit (i + 1) })) in
   let straight = [ control 0; control 1; partner 0 0; partner 1 1; target 0; target 1 ]
   and crossed = [ control 0; control 1; partner 0 1; partner 1 0; target 0; target 1 ] in
   check
     "the stage comparison: the partners of two blocks made alike exchanged is a renaming; of a block in |+> \
      and one in |0>, another program"
     (same (made @ straight) (made @ crossed)
     && not
          (same
             ([ fresh 0; zero 1; fresh 10; fresh 11 ] @ straight)
             ([ fresh 0; zero 1; fresh 10; fresh 11 ] @ crossed)));
   check "the stage comparison: fresh blocks nothing tells apart are numbered as they are created"
     (same [ fresh 0; fresh 1; control 0; control 1 ] [ fresh 0; fresh 1; control 0; control 1 ]
     && not (same [ fresh 0; fresh 1; control 0; control 1 ] [ fresh 0; fresh 1; control 0; control 0 ]));
   (* a call's frame bases are where its callee's bands start, which a callee with windows moves *)
   let call first bases =
     Call
       ( "g",
         [ Lit first; Var data_base_formal ]
         @ List.map (fun b -> Lit b) bases
         @ [ Var "LogicData"; Var "LogicalAncilla" ] )
   in
   let called ?frame_bases a b =
     (Qec_window_trace.compare_bodies ?frame_bases ~residual:[] ~name:"calls" a b).Qec_window_trace.result
     = Ok ()
   in
   let frame_bases _ = fun name -> if name = "g" then Some [ 2; 3; 4; 5 ] else None in
   check
     "the stage comparison: two calls of one gadget at other frame bases are the same call; another argument \
      is another call"
     (called ~frame_bases (call 7 [ 100; 5; 200; 300 ]) (call 7 [ 111; 6; 222; 333 ])
     && not (called ~frame_bases (call 7 [ 100; 5; 200; 300 ]) (call 8 [ 100; 5; 200; 300 ])));
   check "the stage comparison: without the callee's formals the arguments before the last four are compared"
     (not (called (call 7 [ 100; 5; 200; 300 ]) (call 7 [ 111; 6; 200; 300 ]))));
  (* `joint-windows`: two loops of one unit on wires of one block *)
  (let lower second options = lower_with ~source:two_loops b36 s36 ~trips:second (windows @ options) in
   let serial, off = lower 5 [] and _, on = lower 5 [ Optional_passes.joint_windows ] in
   let line_with text subs =
     List.exists (fun l -> List.for_all (has l) subs) (String.split_on_char '\n' text)
   in
   (match (off, on) with
   | Ok (off, off_log), Ok (on, log) ->
       check "joint-windows, off: a window for each product group of each loop, each a family over its trips"
         (List.mem "surgery-windows: 4 windows of 4 shapes" off_log && not (has off " & "));
       check "joint-windows: the windows of the two loops on the block are two windows"
         (List.mem "surgery-windows: 2 windows of 2 shapes" log);
       check
         "joint-windows: a window lists the Z products of the first loop and the X products of the second, \
          each with its port"
         (line_with on
            [
              " = surgery Z[LogicData[0][0]] Z[LogicalAncilla[";
              "& Z[LogicData[0][2]] Z[LogicalAncilla[";
              "& X[LogicData[0][30]] Z[LogicalAncilla[";
              "& X[LogicData[0][33]] Z[LogicalAncilla[";
            ]);
       check
         "joint-windows: the other lists the X products of the first loop and the Z products of the second"
         (line_with on
            [ " = surgery X[LogicData[0][20]] Z[LogicalAncilla["; "& Z[LogicData[0][8]] Z[LogicalAncilla[" ]);
       (match admit on with
       | Ok () -> check "joint-windows: the stage is admitted" true
       | Error m -> check ("joint-windows: the stage is admitted: " ^ m) false);
       same_trace "joint-windows" serial on;
       refused_trace "joint-windows: a joint window on another label of the second loop" serial on
         (replace "& X[LogicData[0][33]] Z[LogicalAncilla[" "& X[LogicData[0][34]] Z[LogicalAncilla[" on);
       refused_trace "joint-windows: a joint window with another letter on a wire of the first loop" serial on
         (replace "& Z[LogicData[0][2]] Z[LogicalAncilla[" "& X[LogicData[0][2]] Z[LogicalAncilla[" on);
       check "joint-windows: the staged compiler lowers the joint windows into round units"
         (List.exists (fun l -> has l "C2 surgery windows:") (staged "joint-windows: the stage" 468 on))
   | Error m, _ | _, Error m -> check ("joint-windows: the windows are built: " ^ m) false);
   (* the second loop's Z products on q[2 .. 6): wire 2 is the first loop's too *)
   match lower 2 [ Optional_passes.joint_windows ] with
   | _, Ok (out, _) ->
       check "joint-windows: two loops that share a wire are not written side by side" (not (has out " & "))
   | _, Error m -> check ("joint-windows, a shared wire: " ^ m) false);
  (* a copy of a gadget that keeps a formal: the second loop's Z products are on q[b + j], which the comparison
     with the serial stage cannot read; the first loop, on literal wires, gets no window either *)
  (match lower_with ~source:(two_loops ~formal:true) b36 s36 ~trips:10 windows with
  | _, Ok (out, _) ->
      check "a unit with an operand that names a formal has no window"
        (has out " Z[LogicData[(rv_database + b + j)/36]"
        && has out " Z[LogicData[(rv_database + k)/36]"
        && not (has out " = surgery "))
  | _, Error m -> check ("a unit with an operand that names a formal: " ^ m) false);
  (* `masked-fixups`: a fix-up under the outcome that selects it *)
  (* (`fuse-cx` for the serial stage too: [lower_with] lowers it before it sets its options) *)
  (let lower more =
     Optional_passes.fuse_cx.Optional_passes.cell := true;
     Fun.protect
       ~finally:(fun () -> Optional_passes.fuse_cx.Optional_passes.cell := false)
       (fun () ->
         lower_with ~source:fixed_up b36 s36 ~trips:4 (windows @ [ Optional_passes.trip_bodies ] @ more))
   in
   let serial, off = lower [] and _, on = lower [ Optional_passes.masked_fixups ] in
   let count text sub =
     let n = String.length sub in
     let rec go i acc =
       if i + n > String.length text then acc
       else go (i + 1) (if String.sub text i n = sub then acc + 1 else acc)
     in
     go 0 0
   in
   (* the first selector `^c[..)` of the text, and the text without it, or without any of them *)
   let selector text =
     let rec go i =
       if i + 3 > String.length text then None
       else if String.sub text i 3 = "^c[" then
         Some (String.sub text i (String.index_from text i ')' - i + 1))
       else go (i + 1)
     in
     go 0
   in
   let rec without sub text =
     let t = replace sub "" text in
     if t = text then text else without sub t
   in
   match (off, on) with
   | Ok (off, off_log), Ok (on, log) ->
       check "masked-fixups, off: the teleport's products are a window, the fix-up stays under its guard"
         (List.mem "surgery-windows: 1 windows of 1 shapes" off_log
         && count off "^c[" = 0
         && has off "    when c[");
       check "masked-fixups: the fix-up's two products with the data are windows too"
         (List.mem "surgery-windows: 3 windows of 3 shapes" log);
       check "masked-fixups: each factor of the two products is under the teleport's outcome as a selector"
         (has on " . Z[LogicData[0][k + 4]]^c["
         && has on " X[LogicData[0][k + 8]]^c["
         && count on " = surgery " = 3
         && match selector on with Some sel -> count on sel = 8 | None -> false);
       (match admit on with
       | Ok () -> check "masked-fixups: the stage is admitted" true
       | Error m -> check ("masked-fixups: the stage is admitted: " ^ m) false);
       same_trace "masked-fixups" serial on;
       (match selector on with
       | Some sel ->
           check
             "masked-fixups: a product with one factor under the selector and one under none is refused by \
              the certificate"
             (match admit (replace sel "" on) with Error _ -> true | Ok () -> false);
           refused_trace "masked-fixups: the two products measured whatever the outcome" serial on
             (without sel on)
       | None -> check "masked-fixups: a selector in the stage" false);
       let report =
         staged
           ~opts:[ "route-rounds"; "layered-rounds"; "layered-windows" ]
           "masked-fixups: the stage" 468 on
       in
       check
         "masked-fixups: the staged compiler lowers the windows into round units, the preparations of the \
          selected rows under their records"
         (List.exists (fun l -> has l "C2 surgery windows:") report)
   | Error m, _ | _, Error m -> check ("masked-fixups: the windows are built: " ^ m) false);
  (* `shared-ports` and `trip-outcomes`: 14 trips, the CX's target wire q[28 + k] passes into the second block at
     trip 8 *)
  (let lower more =
     Optional_passes.fuse_cx.Optional_passes.cell := true;
     Fun.protect
       ~finally:(fun () -> Optional_passes.fuse_cx.Optional_passes.cell := false)
       (fun () ->
         lower_with ~source:fixed_up b36 s36 ~trips:14
           (windows @ [ Optional_passes.trip_bodies; Optional_passes.masked_fixups ] @ more))
   in
   let serial, own = lower []
   and _, shared = lower [ Optional_passes.shared_ports ]
   and _, both = lower [ Optional_passes.shared_ports; Optional_passes.trip_outcomes ] in
   match (own, shared, both) with
   | Ok (own, own_log), Ok (shared, log), Ok (both, _) ->
       check
         "shared-ports, off: the ancilla of each trip's fix-up is a block of its own, 14 port blocks a window"
         (List.mem "surgery-windows: 4 windows of 4 shapes" own_log
         && has own ", ALL k from 0 to 14 . LogicalAncilla[");
       check
         "shared-ports: the ancillas of the trips 0 .. 7 are labels of one block and those of 8 .. 13 of a \
          second: six windows"
         (List.mem "surgery-windows: 6 windows of 6 shapes" log);
       check "shared-ports: the control's window has the two blocks as ports, a product on each label"
         (List.exists
            (fun l ->
              has l " = surgery Z[LogicData[0][14]]^c["
              && has l "Z[LogicalAncilla[" && has l "][7]]^c[" && has l "][5]]^c["
              && has l " on LogicData[0], LogicalAncilla[")
            (String.split_on_char '\n' shared));
       check
         "shared-ports: the target's products are a window of each of its two blocks, each with one port \
          block"
         (has shared " = surgery X[LogicData[0][28]]^c[" && has shared " = surgery X[LogicData[1][0]]^c[");
       check "shared-ports: the readouts of a block's labels are one window on it"
         (has shared " = surgery ALL k_l from 0 to 8 . Z[LogicalAncilla["
         && has shared " = surgery ALL k_l from 0 to 6 . Z[LogicalAncilla[");
       check
         "shared-ports: the two blocks are prepared in a loop, no ancilla block is prepared in the loop over \
          the trips"
         (has shared "_s" && not (has shared "for 0 <= k < 14:\n    prepare |+> -> LogicalAncilla"));
       (match admit shared with
       | Ok () -> check "shared-ports: the stage is admitted" true
       | Error m -> check ("shared-ports: the stage is admitted: " ^ m) false);
       same_trace "shared-ports" serial shared;
       refused_trace "shared-ports: a product on another label of the shared block" serial shared
         (replace "][7]]^c[" "][9]]^c[" shared);
       check "trip-outcomes, off: a loop that reads the outcomes of the target's two windows is cut at trip 8"
         (has shared "for 8 <= k < 14:");
       check "trip-outcomes: no loop of the unit is cut"
         ((not (has both "for 8 <= k < 14:")) && has both "for 0 <= k < 14:");
       (match admit both with
       | Ok () -> check "trip-outcomes: the stage is admitted" true
       | Error m -> check ("trip-outcomes: the stage is admitted: " ^ m) false);
       same_trace "trip-outcomes" serial both;
       check "shared-ports: the staged compiler lowers the windows on shared port blocks into round units"
         (List.exists
            (fun l -> has l "C2 surgery windows:")
            (staged
               ~opts:[ "route-rounds"; "layered-rounds"; "layered-windows" ]
               "shared-ports: the stage" 468 both))
   | Error m, _, _ | _, Error m, _ | _, _, Error m ->
       check ("shared-ports: the windows are built: " ^ m) false);
  (* `masked-fixups`: a product on a wire that every trip measures is a window a trip *)
  (let lower more =
     lower_with ~source:one_wire b36 s36 ~trips:3
       (windows @ [ Optional_passes.commuting_groups; Optional_passes.trip_bodies ] @ more)
   in
   let serial, off = lower [] and _, on = lower [ Optional_passes.masked_fixups ] in
   let in_loop text sub =
     List.exists
       (fun l -> String.length l > 4 && String.sub l 0 4 = "    " && has l sub)
       (String.split_on_char '\n' text)
   in
   match (off, on) with
   | Ok (off, _), Ok (on, log) ->
       check "a window a trip, off: the products on the shared wire are merges, one trip after another"
         (in_loop off " = merge Z[LogicData["
         && (not (in_loop off " = surgery "))
         && not (has off " = surgery Z[LogicData[0][0]]"));
       check
         "a window a trip: the product on the shared wire is one window in a loop over the trips, its port \
          the trip's"
         (in_loop on " = surgery Z[LogicData[0][0]] Z[LogicalAncilla["
         && has on " on LogicData[0], LogicalAncilla["
         && List.exists (fun l -> has l "a window a trip, trips 0 .. 2") log);
       check "a window a trip: the products on the trips' own wires are one window still"
         (has on " = surgery ALL k from 0 to 3 . X[LogicData[0][k + 4]] Z[LogicalAncilla[");
       (match admit on with
       | Ok () -> check "a window a trip: the stage is admitted" true
       | Error m -> check ("a window a trip: the stage is admitted: " ^ m) false);
       same_trace "a window a trip" serial on;
       refused_trace "a window a trip on another label" serial on
         (replace " = surgery Z[LogicData[0][0]] Z[LogicalAncilla["
            " = surgery Z[LogicData[0][1]] Z[LogicalAncilla[" on);
       check "a window a trip: the staged compiler lowers the loop of windows"
         (List.exists
            (fun l -> has l "C2 surgery windows:")
            (staged
               ~opts:[ "route-rounds"; "layered-rounds"; "layered-windows" ]
               "a window a trip: the stage" 468 on))
   | Error m, _ | _, Error m -> check ("a window a trip: the windows are built: " ^ m) false);
  (* `masked-fixups`: a fix-up under a source cell *)
  (let lower more =
     Optional_passes.fuse_cx.Optional_passes.cell := true;
     Fun.protect
       ~finally:(fun () -> Optional_passes.fuse_cx.Optional_passes.cell := false)
       (fun () ->
         lower_with ~source:released b36 s36 ~trips:4
           (windows
           @ [ Optional_passes.commuting_groups; Optional_passes.trip_bodies; Optional_passes.source_stores ]
           @ more))
   in
   let serial, off = lower [] and _, on = lower [ Optional_passes.masked_fixups ] in
   let count text sub =
     let n = String.length sub in
     let rec go i acc =
       if i + n > String.length text then acc
       else go (i + 1) (if String.sub text i n = sub then acc + 1 else acc)
     in
     go 0 0
   in
   let rec without sub text =
     let t = replace sub "" text in
     if t = text then text else without sub t
   in
   match (off, on) with
   | Ok (off, _), Ok (on, _) ->
       check "a fix-up under a source cell, off: it stays under its guard"
         (has off "    when source c[k]:" && count off "^source c[" = 0);
       check
         "a fix-up under a source cell: its two products with the data are windows, each factor under the \
          cell"
         (has on " . Z[LogicData[0][k + 4]]^source c[k] "
         && has on " X[LogicData[0][k + 8]]^source c[k]"
         && count on "^source c[k]" = 8);
       (match admit on with
       | Ok () -> check "a fix-up under a source cell: the stage is admitted" true
       | Error m -> check ("a fix-up under a source cell: the stage is admitted: " ^ m) false);
       same_trace "a fix-up under a source cell" serial on;
       check
         "a fix-up under a source cell: a product with one factor under the cell and one under none is \
          refused by the certificate"
         (match admit (replace "^source c[k]" "" on) with Error _ -> true | Ok () -> false);
       refused_trace "a fix-up under a source cell: the two products measured whatever the cell" serial on
         (without "^source c[k]" on);
       (* under the cell the next trip stores *)
       let rec next text =
         let t = replace "^source c[k]" "^source c[k + 1]" text in
         if t = text then text else next t
       in
       refused_trace "a fix-up under a source cell: the two products under another trip's cell" serial on
         (next on);
       check
         "a fix-up under a source cell: the staged compiler lowers the windows, the preparations of the \
          selected rows under the cells"
         (List.exists
            (fun l -> has l "C2 surgery windows:")
            (staged ~also:"toyRead"
               ~opts:[ "route-rounds"; "layered-rounds"; "layered-windows" ]
               "a fix-up under a source cell: the stage" 468 on))
   | Error m, _ | _, Error m -> check ("a fix-up under a source cell: the windows are built: " ^ m) false);
  if !failures > 0 then (
    Printf.printf "%d failure(s)\n" !failures;
    exit 1)
  else print_endline "lp_windows: all checks passed"
