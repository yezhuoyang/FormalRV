(* What the tests of the loop pipeliner's options share (`wide-loops`, `guard-windows`, `late-prep`): a machine
   with services to spare, a loose program contract, a `.qppm` source lowered to `.qec` on d = 3
   surface patches, the staged compile, and the period of the program's loop over `t`. *)
open Formalrv_compile
open Sys_ast
open Sys_render

let fail (test : string) (label : string) =
  Printf.printf "FAIL %s: %s\n" test label;
  exit 1

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 4 total, max_parallel_gates: 100000 total, ";
      "decoders: 100000 total, classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 10000 \
       qubits/us, ";
      "ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n\n";
      "spec factory:\n";
      "  resource { output_qubits: 9 total, workspace_qubits: 40 total, latency: 135000 ns, gates: 8 total, \
       decoders: 1 total, ";
      "classical_data_bandwidth: 16 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

(* the `.qec` of a `.qppm` source whose data qubits are the wires [0, wires) *)
let qec ~(test : string) ~(wires : int) (source : string) : string =
  let src = Qppm_parse.parse_file source in
  let layout = Code_layout.parse ~declared:[] (Printf.sprintf "Hot surface d=3 wires=[0, %d)\n" wires) in
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  if not (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0) then
    fail test "the program lowers without drops";
  Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file

(* The `.qec` text with each fresh |Y+> preparation, a factory request, written `prepare |0>`: a
   fresh block requested and then its rounds (a `.qppm` writes a fresh logical ancilla only as a
   resource state). *)
let fresh_zero ~(test : string) (text : string) : string =
  let y = "prepare |Y+>" in
  let n = String.length y in
  let found = ref 0 in
  let line l =
    match String.index_opt l 'p' with
    | Some i when String.length l >= i + n && String.sub l i n = y && String.trim (String.sub l 0 i) = "" ->
        incr found;
        String.sub l 0 i ^ "prepare |0>" ^ String.sub l (i + n) (String.length l - i - n)
    | _ -> l
  in
  let out = String.concat "\n" (List.map line (String.split_on_char '\n' text)) in
  if !found = 0 then fail test "the .qec prepares no fresh |Y+> ancilla";
  out

let compile (opts : string list) (text : string) : Compile_output.output =
  let text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
    (Qec_text_input.parse text)

(* the program's runtime, from its printed contract *)
let runtime (o : Compile_output.output) : int =
  let rec find = function
    | l :: c :: _ when String.length l >= 13 && String.sub l 0 13 = "spec program:" ->
        let key = "runtime: " in
        let n = String.length key in
        let rec at i =
          if i + n > String.length c then failwith "the program contract has no runtime"
          else if String.sub c i n = key && (i = 0 || c.[i - 1] = ' ') then
            let j = String.index_from c (i + n) ' ' in
            int_of_string (String.sub c (i + n) (j - i - n))
          else at (i + 1)
        in
        at 0
    | _ :: r -> find r
    | [] -> failwith "no program contract"
  in
  find (String.split_on_char '\n' (render o.Compile_output.file))

(* with FORMALRV_TEST_LISTINGS=<dir>: the listing, for a run of the VM by hand *)
let dump (name : string) (o : Compile_output.output) =
  match Sys.getenv_opt "FORMALRV_TEST_LISTINGS" with
  | None -> ()
  | Some dir ->
      let oc =
        open_out_bin
          (Filename.concat dir (String.map (fun c -> if c = ' ' then '_' else c) name ^ ".sysprog"))
      in
      output_string oc (render o.Compile_output.file);
      close_out oc

(* the period of the program's loop over `t`, and the listing with that period replaced by 0 *)
let trips ~(test : string) (f : sys_file) : int * string =
  let period = ref None in
  let lit (e : Gexpr.idx) : int =
    match Gexpr.fold e with Gexpr.Lit n -> n | e -> fail test ("not a number: " ^ Gexpr.pp e)
  in
  let rec strip : prog -> prog = function
    | ForRange ("t", lo, hi, per, b) ->
        period := Some (lit per);
        ForRange ("t", lo, hi, Gexpr.Lit 0, b)
    | Seq (a, b) ->
        let a = strip a in
        Seq (a, strip b)
    | p -> p
  in
  let body = strip f.body in
  match !period with
  | Some p -> (p, render { f with body })
  | None -> fail test "the program has no loop over t at its top"
