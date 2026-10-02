(* Streamed decodes derive their input (docs/design/STREAMED_DECODE.md).

   The resource VM refuses a streamed decode without an input window (DECODE_INPUT): a decode that
   reacts `decoder_latency_ns` after its last round, whatever it decodes, is the uniform reaction time
   the audit exists to test.  So under FORMALRV_STREAM_DECODE=1 the compiler must never print
   `streamed` without the window and the volume:
   - the printer writes `decode_syndrome  rounds=R  bits=N  streamed  window_ns=W ns` for a decode
     with a derived input, the batch form `decode_syndrome  rounds=R` for one without, and never the
     input fields without the flag or on another instruction;
   - `Rules2.stream_input_of` derives nothing from a zero window or a zero volume, or without the flag;
   - an authored decode takes its input from the producers of the bands it reads
     (`Rules2.stream_input_for_reads`): rounds give their window and volume, several rounds the
     largest literal window and the summed volume, and a readout band, a band nobody produced or a
     volume that was not derived make it a batch decode;
   - end to end (R1, the `.qec` text, R2): every decode line is either streamed with both fields,
     positive when literal, or a batch decode with neither, and the merges' decodes are streamed. *)

open Formalrv_compile
open Gexpr

let failures = ref 0
let check name ok = if not ok then (incr failures; Printf.printf "FAIL %s\n%!" name)

let contains text part =
  let n = String.length part in
  let rec go i = i + n <= String.length text && (String.sub text i n = part || go (i + 1)) in
  go 0

let with_flag value f =
  Unix.putenv "FORMALRV_STREAM_DECODE" value;
  Fun.protect ~finally:(fun () -> Unix.putenv "FORMALRV_STREAM_DECODE" "0") f

let decode ?stream () =
  Sys_ast.mk (Sys_ast.DecodeSyndrome (Lit 27)) ~at:(Lit 79100) ?stream
    ~reads:[ { Sys_ast.rreg = Sys_ast.CRec; rbase = Lit 0; rlen = Lit 54 } ]

let () =
  let input = { Sys_ast.swindow = Lit 45900; sbits = Lit 39366 } in
  with_flag "1" (fun () ->
      let line = Sys_ast.op_line (decode ~stream:input ()) in
      check ("streamed decode prints its input: " ^ line)
        (contains line "decode_syndrome  rounds=27  bits=39366  streamed  window_ns=45900 ns");
      let line = Sys_ast.op_line (decode ()) in
      check ("a decode without an input is a batch decode: " ^ line)
        (contains line "decode_syndrome  rounds=27" && not (contains line "streamed")
         && not (contains line "bits=") && not (contains line "window_ns="));
      check "streamed_op needs the input" (Sys_ast.streamed_op (decode ~stream:input ()));
      check "no input, not streamed" (not (Sys_ast.streamed_op (decode ())));
      let other = Sys_ast.mk (Sys_ast.DecodeSyndromeInput (Lit 27, Lit 500)) ~stream:input
          ~reads:[ { Sys_ast.rreg = Sys_ast.CRec; rbase = Lit 0; rlen = Lit 54 } ] in
      check "an input-transfer decode never prints a stream"
        (not (contains (Sys_ast.op_line other) "streamed"));
      check "zero window derives nothing" (Rules2.stream_input_of ~window:(Lit 0) ~bits:(Lit 5) = None);
      check "zero volume derives nothing" (Rules2.stream_input_of ~window:(Lit 5) ~bits:(Lit 0) = None);
      check "window and volume are folded"
        (Rules2.stream_input_of ~window:(Mul (Lit 27, Lit 1700)) ~bits:(Lit 39366)
         = Some { Sys_ast.swindow = Lit 45900; sbits = Lit 39366 }));
  with_flag "0" (fun () ->
      check "without the flag nothing is streamed"
        (not (contains (Sys_ast.op_line (decode ~stream:input ())) "streamed"));
      check "without the flag nothing is derived"
        (Rules2.stream_input_of ~window:(Lit 5) ~bits:(Lit 5) = None));
  with_flag "1" (fun () ->
      let band base len = { Sys_ast.rreg = Sys_ast.CRec; rbase = Lit base; rlen = Lit len } in
      let input reads = fst (Rules2.stream_input_for_reads reads) in
      let why reads = snd (Rules2.stream_input_for_reads reads) in
      Rules2.stream_producers := [];
      Rules2.note_stream_producer (band 0 54) (Rules2.Rounds (Lit 45900, Some (Lit 39366)));
      Rules2.note_stream_producer (band 54 27) (Rules2.Rounds (Lit 47250, Some (Lit 19710)));
      Rules2.note_stream_producer (band 81 1) Rules2.Readout;
      Rules2.note_stream_producer (band 90 6) (Rules2.Rounds (Lit 1000, None));
      check "rounds give their window and volume"
        (input [ band 0 54 ] = Some { Sys_ast.swindow = Lit 45900; sbits = Lit 39366 });
      check "a literal band inside a producer's band takes that producer"
        (input [ band 10 5 ] = Some { Sys_ast.swindow = Lit 45900; sbits = Lit 39366 });
      check "two producers: the largest window and the summed volume"
        (input [ band 0 54; band 54 27 ] = Some { Sys_ast.swindow = Lit 47250; sbits = Lit 59076 });
      check "a readout band makes a batch decode" (input [ band 0 54; band 81 1 ] = None && why [ band 81 1 ] = "readout");
      check "a band nobody produced makes a batch decode" (input [ band 200 3 ] = None && why [ band 200 3 ] = "unknown producer");
      check "a volume not derived makes a batch decode" (input [ band 90 6 ] = None && why [ band 90 6 ] = "volume not derived");
      Rules2.stream_producers := []);
  print_endline "stream decode input: printer and derivation"

(* A merge (a two-qubit product measurement, decoded after its rounds) and a one-shot readout. *)
let qppm = {|code surface d=3

params  n

gadget mergeThenRead(pa, pb):
  prepare |Y+> -> anc[0]
  measure Z q[pa] Z q[pb] Z anc[0] -> m[0]
  measure X anc[0] -> m[1]
  when m[0]:
    frame Z q[pa] Z q[pb]
  when m[1]:
    frame Z q[pa] Z q[pb]
  measure Z q[pa] -> m[2]

program[q: 2, c: 3]:
  mergeThenRead(0, 1) @ id()

spec mergeThenRead:
  resource   { meas: 3, frame: 2, magicT: 0, synthEps: 0 }

spec program:
  requires  2 ≤ dim
  outcomes  none
  resource   { meas: 3, frame: 2, magicT: 0, synthEps: 0, bound: upper }
|}

let machine_text =
  "machine { qubits: 100000000 total, factories: 28 total, max_parallel_gates: 100000000 total, decoders: 100000 total, \
   classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
   ancilla_bandwidth: 1000000000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, \
   route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 40 ns }\n\n\
   spec factory:\n  resource { output_qubits: 9 total, workspace_qubits: 2000 total, latency: 135000 ns, gates: 1000 total, \
   decoders: 4 total, classical_data_bandwidth: 1000 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n"

(* Loose contracts, as the GE2021 recipe writes them: every gadget, the two generated rounds, the program. *)
let contracts =
  let loose = "  resource { qubits: 1000000000 total, runtime: 4000000000000000000 ns, gates: 1000000000 total,                factories: 28 total, decoders: 1000000000 total, classical_data_bandwidth: 1000000000000 bits/us,                qubit_routing_bandwidth: 1000000000000 qubits/us, ancilla_bandwidth: 1000000000000 qubits/us }
" in
  System_contracts.of_text
    (String.concat "" (List.map (fun n -> "spec " ^ n ^ ":
" ^ loose)
                         [ "mergeThenRead"; "surfaceRound"; "surfaceRoundLogicalAncilla" ])
     ^ "spec program:
  resource { qubits_min: 0 total, qubits: 1000000000 total, runtime_min: 0 ns,         runtime: 4000000000000000000 ns }
")

let field line key =
  match String.split_on_char ' ' line |> List.filter (fun w -> String.length w > String.length key
                                                               && String.sub w 0 (String.length key) = key) with
  | w :: _ -> int_of_string_opt (String.sub w (String.length key) (String.length w - String.length key))
  | [] -> None

let () =
  with_flag "1" (fun () ->
      let input = Qppm_parse.parse_file qppm in
      let code = Code.resolve ~declared:input.Qppm_ast.codes_decl "surface" 3 in
      let lowered = Rules1.compile code input in
      check "R1 lowers every gadget" (lowered.Rules1.refusals = []);
      let qec = Qec_text_input.parse (Qec_print.render lowered.Rules1.file) in
      let code = List.hd qec.Qec_ast.codes in
      let mkvs = Machine_decl.required_of_text machine_text in
      let m = Rules2.machine_of_kvs mkvs in
      let factory = Factory_decl.of_text machine_text in
      match Rules2.compile ~m ?factory ~mkvs ~contracts code qec with
      | exception Rules2.Refuse2 why -> check ("R2 refused: " ^ why) false
      | output ->
          let lines = String.split_on_char '\n' (Sys_ast.render output) in
          let decodes = List.filter (fun l -> contains l "decode_syndrome") lines in
          let streamed = List.filter (fun l -> contains l "streamed") decodes in
          let batch = List.filter (fun l -> not (contains l "streamed")) decodes in
          List.iter (fun l ->
              check ("a streamed decode declares its volume and window: " ^ l)
                (contains l "  bits=" && contains l "  streamed  window_ns=" && contains l " ns"
                 (* a literal volume or window is positive; a symbolic one is the VM's to evaluate *)
                 && Option.fold ~none:true ~some:(fun n -> n > 0) (field l "bits=")
                 && Option.fold ~none:true ~some:(fun w -> w > 0) (field l "window_ns="))) streamed;
          List.iter (fun l ->
              check ("a batch decode declares no stream input: " ^ l)
                (not (contains l "bits=") && not (contains l "window_ns="))) batch;
          check "the merges' decodes are streamed" (streamed <> []));
  print_endline "stream decode input: end to end";
  if !failures > 0 then (Printf.printf "stream decode input: %d failures\n" !failures; exit 1)
  else print_endline "stream decode input: all checks passed"
