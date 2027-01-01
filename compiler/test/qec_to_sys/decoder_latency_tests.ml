(* The decoder's latency as a function of a decode's input bits (`decoder_latency_model`) and the
   streamed decode (`stream-decodes`).  The numbers are the resource VM's
   (ftq_vm/ocaml/test/cases/decoder_latency_model.cases holds the same cases for the VM), so the compiler schedules what
   the VM charges.  A staged compile of one extraction and its decode carries the model into the listing's
   machine block and, with `stream-decodes`, prints the streamed decode. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let latency f n = Decoder_latency.eval (Decoder_latency.parse f) n
let refused f = match Decoder_latency.parse f with _ -> false | exception Decoder_latency.Bad _ -> true

(* the VM test's machine (ftq_vm/small_cases.py HEADER), with a model and a window *)
let vm_machine ?model ?(extra = "") () =
  Printf.sprintf
    "machine { qubits: 8 total, factories: 2 total, max_parallel_gates: 2 total, decoders: 2 total, \
     classical_data_bandwidth: 32 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 10 \
     qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 300 ns, reset_ns: 1000 ns, \
     route_latency_ns: 1000 ns, decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, \
     pauli_frame_update_ns: 50 ns%s%s }\n"
    extra
    (match model with Some f -> ", decoder_latency_model: " ^ f ^ " ns" | None -> "")

let () =
  (* the model at a width, as the VM test *)
  check "2000 + 100*n at 10 and 20 bits" (latency "2000 + 100*n" 10 = 3000 && latency "2000 + 100*n" 20 = 4000);
  check "n^2/4 binds as (n^2)/4" (latency "2000 + n^2/4" 20 = 2100);
  check "log2 is the ceiling, in both spellings"
    (latency "1000*log2(n)" 10 = 4000 && latency "1000*log2[n]" 10 = 4000 && latency "10*n*log2(n)" 20 = 1000);
  check "log2 of 0 and 1 is 0"
    (latency "7 + log2(n)" 0 = 7 && latency "7 + log2(n)" 1 = 7 && latency "7 + log2(n)" 2 = 8);
  check "a nested log2 closes at its own parenthesis" (latency "log2(log2(n) + 1) + (n + 1)" 16 = 20);
  List.iter
    (fun f -> check (Printf.sprintf "`%s` is refused" f) (refused f))
    [ "2000 - n"; "2000 + n % 7"; "2000 + 100/n"; "2^n"; "2000 + m"; "log2(n"; "" ];
  (* the machine field *)
  check "the model's text is read from the machine block"
    (Machine_decl.latency_model_of_text (vm_machine ~model:"2000 + 100*n" ()) = Some "2000 + 100*n");
  check "no model, no text" (Machine_decl.latency_model_of_text (vm_machine ()) = None);
  check "the integer fields leave the model out"
    (Machine_decl.of_text (vm_machine ~model:"2000 + 100*n" ()) = Machine_decl.of_text (vm_machine ()));
  (* the streamed decode: rounds 10, 100 bits over 30000 ns, windows of 2 rounds *)
  let m model extra = Sysc_machine.of_text (vm_machine ?model ~extra ()) in
  let w2 = ", decoder_window_rounds: 2 total" in
  check "streamed, no model: the constant"
    (Sysc_machine.streamed_decode (m None w2) ~rounds:10 ~bits:100 ~window:30000 = (2000, 1));
  check "streamed: F of the last job (20 bits)"
    (Sysc_machine.streamed_decode (m (Some "1000 + 100*n") w2) ~rounds:10 ~bits:100 ~window:30000 = (3000, 1));
  check "streamed without a window: the whole stream is one job"
    (Sysc_machine.streamed_decode (m (Some "1000 + 100*n") "") ~rounds:10 ~bits:100 ~window:30000 = (11000, 1));
  check "streamed: four decoders keep pace with 21000 ns jobs arriving every 6000 ns"
    (Sysc_machine.streamed_decode (m (Some "1000 + 1000*n") w2) ~rounds:10 ~bits:100 ~window:30000
    = (21000, 4));
  check "batch latency through the machine"
    (Sysc_machine.decode_latency (m (Some "2000 + 100*n") "") 20 = 4000);
  check "batch latency without a model" (Sysc_machine.decode_latency (m None "") 20 = 2000);
  (* a staged compile: one extraction of two rounds, then its decode *)
  let code_text =
    String.concat "\n"
      [
        "codes:";
        "  Steane [[7,1,3]]:";
        "    stab    X[3]X[4]X[5]X[6]";
        "    stab    X[1]X[2]X[5]X[6]";
        "    stab    X[0]X[2]X[4]X[6]";
        "    stab    Z[3]Z[4]Z[5]Z[6]";
        "    stab    Z[1]Z[2]Z[5]Z[6]";
        "    stab    Z[0]Z[2]Z[4]Z[6]";
        "    logX[0] X[0]X[1]X[2]";
        "    logZ[0] Z[0]Z[1]Z[2]";
      ]
  in
  let qec =
    String.concat "\n"
      [
        code_text;
        "";
        "program[LogicData: 1, c: 0, ancilla: 12] (Steane[1] LogicData):";
        "  alloc ancilla[0,12)";
        "  extract LogicData[0][0] rounds=2 using ancilla[0,12) -> syndrome[0,12)";
        "  decode rounds=2 syndrome[0,12)";
        "";
      ]
  in
  let machine model =
    String.concat ""
      [
        "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 64 total, ";
        "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
        "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
         250 ns, ";
        "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
        "pauli_frame_update_ns: 25 ns";
        (match model with Some f -> ", decoder_latency_model: " ^ f ^ " ns" | None -> "");
        " }\n";
      ]
  in
  let spec_text =
    "spec program:\n\
    \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"
  in
  let compile ?model opts =
    match
      Sysc.compile ~maintain:false ~keep_ir:false ~opts
        ~machine:(Sysc_machine.of_text (machine model))
        ~spec_text (Qec_text_input.parse qec)
    with
    | out -> Ok (Sys_render.render out.Compile_output.file)
    | exception e -> Error (match e with Failure m -> m | e -> Printexc.to_string e)
  in
  (match compile [] with
  | Ok l -> check "no model: the listing's machine block has none" (not (has l "decoder_latency_model"))
  | Error e -> check ("no model: compiled (" ^ e ^ ")") false);
  (match compile ~model:"5000 + 10*n*log2(n)" [] with
  | Ok l ->
      check "the model reaches the listing's machine block"
        (has l "decoder_latency_model: 5000 + 10*n*log2[n] ns");
      check "a batch decode without stream-decodes" (has l "decode_syndrome" && not (has l "streamed"))
  | Error e -> check ("model: compiled (" ^ e ^ ")") false);
  (match compile ~model:"5000 + 10*n*log2(n)" [ "stream-decodes" ] with
  | Ok l -> check "stream-decodes prints the streamed decode with its window" (has l "streamed  window_ns=")
  | Error e -> check ("stream-decodes: compiled (" ^ e ^ ")") false);
  (* F82: a streamed decode's window opens before its statement, over what was placed before it
     (Packed_items.window_holds): GE2021's `cPrepMasked` places a batch decode that ends 1,080 ns
     before a loop of cell decodes whose windows open 29,025 ns before it *)
  let module S = Packed_items in
  let open Gexpr in
  let h f t d = { S.h_from = f; S.h_to = t; S.h_dec = d } in
  let at = Lit 100_000 and x = Var "x" in
  check "F82: a hold that ends inside the window overlaps it"
    (S.window_holds ~env:[] at 29025 [ h (Lit 10_000) (Lit 98_920) 1 ] = [ (-29025, -1080, 1) ]);
  check "F82: a hold that ends by the window's start is passed over"
    (S.window_holds ~env:[] at 29025 [ h (Lit 10_000) (Lit 70_975) 1 ] = []);
  check "F82: symbolic ends, provably before the window"
    (S.window_holds ~env:[] (Add (x, Lit 100_000)) 29025 [ h x (Add (x, Lit 70_000)) 5 ] = []);
  check "F82: symbolic ends inside the window, at their literal offset"
    (S.window_holds ~env:[] (Add (x, Lit 100_000)) 29025 [ h x (Add (x, Lit 98_920)) 1 ]
    = [ (-29025, -1080, 1) ]);
  check "F82: an end at no literal offset is taken over the whole window"
    (S.window_holds ~env:[] (Add (x, Lit 100_000)) 29025 [ h (Var "y") (Var "y") 2 ] = [ (-29025, 0, 2) ]);
  check "F82: the largest sum at one instant, an end before a start"
    (S.peak_of [ (-10, 0, 1); (-5, 0, 2); (0, 5, 4) ] = 4
    && S.peak_of [ (-10, -2, 1); (-5, 0, 2) ] = 3
    && S.peak_of [ (0, 5, 1); (5, 9, 1) ] = 1);
  check "F82: holds at no literal offset overlap every other"
    (S.holds_peak (Lit 0) [ h (Lit 0) (Lit 5) 1; h (Lit 5) (Lit 9) 1; h (Var "y") (Lit 3) 2 ] = 3);
  if !fails > 0 then exit 1
