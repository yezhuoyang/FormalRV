(* `qec_sys` input preflight: a system specification that lacks the resource contract of a round
   helper the lowering will generate is refused before lowering starts, and the refusal leaves the
   output file as it was.

     qec_sys_preflight PREPARE_QEC QEC_SYS LOOP_BORROWED_MAINTENANCE.qppm

   The two commands are run as a user runs them: a single-code program (helpers `surfaceRound`,
   `surfaceRoundLogicalAncilla`) and a two-code layout (helpers named by their code). *)
open Formalrv_compile

let check label condition = if not condition then (Printf.printf "FAIL qec_sys preflight: %s\n" label; exit 1)

let machine =
  "machine { qubits: 1000 total, factories: 0 total, max_parallel_gates: 8 total, decoders: 4 total, \
   classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, \
   ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 500 ns, \
   reset_ns: 500 ns, route_latency_ns: 500 ns, decoder_latency_ns: 1000 ns, magic_state_latency_ns: 100000 ns, \
   pauli_frame_update_ns: 100 ns }\n"
let program = "spec program:\n  resource { qubits_min: 0 total, qubits: 1000 total, runtime_min: 0 ns, runtime: 1000000000 ns }\n"
let contract name =
  "spec " ^ name ^ ":\n  resource { qubits: 1000 total, runtime: 1000000000 ns, gates: 8 total, factories: 0 total, \
   decoders: 4 total, classical_data_bandwidth: 10000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, \
   ancilla_bandwidth: 10000 qubits/us }\n"

let with_directory run =
  let directory = Filename.temp_file "formalrv-preflight-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () ->
    Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory);
    Unix.rmdir directory) (fun () -> run directory)

let contains text part =
  let rec go i = i + String.length part <= String.length text &&
    (String.sub text i (String.length part) = part || go (i + 1)) in
  go 0

(* exit status and everything the command printed; FORMALRV_PROFILE=1 makes the lowering announce
   itself (`START R2`), which a preflight refusal must come before *)
let invoke directory executable arguments =
  let log = Filename.concat directory "command.log" in
  let out = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
  let env = Array.append (Unix.environment ()) [| "FORMALRV_PROFILE=1" |] in
  let child = Fun.protect ~finally:(fun () -> Unix.close out) (fun () ->
    Unix.create_process_env executable (Array.of_list (executable :: arguments)) env Unix.stdin out out) in
  let _, status = Unix.waitpid [] child in
  (status, Artifact_io.read_file log)

let () =
  let prepare, system, fixture = match Sys.argv with
    | [| _; p; s; f |] -> (p, s, f)
    | _ -> prerr_endline "usage: qec_sys_preflight PREPARE_QEC QEC_SYS FIXTURE.qppm"; exit 2 in
  let prepared (status, text) = if status <> Unix.WEXITED 0 then (Printf.printf "FAIL qec_sys preflight: prepare_qec failed:\n%s\n" text; exit 1) in
  (* [supplied]: the helper contracts in the specification; [missing]: the helper the refusal names, or none *)
  let judge directory qec label supplied missing =
    let file name = Filename.concat directory name in
    Artifact_io.write_file (file "input.machine") machine;
    Artifact_io.write_file (file "input.sysspec") (program ^ String.concat "" (List.map contract supplied));
    Artifact_io.write_file (file "kept.sysprog") "preserve previous output";
    let status, text = invoke directory system
        [ qec; "--machine"; file "input.machine"; "--system-spec"; file "input.sysspec"; "-o"; file "kept.sysprog" ] in
    match missing with
    | Some helper ->
        check (label ^ ": refused") (status <> Unix.WEXITED 0);
        check (label ^ ": the refusal names the missing contract")
          (contains text ("missing system resource contract for " ^ helper));
        check (label ^ ": refused before lowering starts") (not (contains text "START R2 "));
        check (label ^ ": the output file is as it was") (Artifact_io.read_file (file "kept.sysprog") = "preserve previous output")
    | None ->
        if status <> Unix.WEXITED 0 then (Printf.printf "FAIL qec_sys preflight: %s: the complete input is refused:\n%s\n" label text; exit 1);
        check (label ^ ": the listing has the helper named by its code")
          (contains (Artifact_io.read_file (file "kept.sysprog")) "gadget surfaceRound__Steane") in
  (* one code: the two extraction helpers, each missing in turn *)
  with_directory (fun directory ->
    let qec = Filename.concat directory "input.qec" in
    prepared (invoke directory prepare [ fixture; "--code"; "surface"; "--distance"; "3"; "-o"; qec ]);
    judge directory qec "no helper contract" [] (Some "surfaceRound");
    judge directory qec "only the data round's contract" [ "surfaceRound" ] (Some "surfaceRoundLogicalAncilla"));
  (* two codes: the helpers are named by their code *)
  with_directory (fun directory ->
    let file name = Filename.concat directory name in
    Artifact_io.write_file (file "input.qppm") "code steane d=3\nprogram[q: 3, c: 1]:\n  measure X data[0] Z data[2] -> c[0]\n";
    Artifact_io.write_file (file "input.layout") "Memory steane d=3 wires=[0,2)\nProcessor surface d=5 wires=[2,3)\n";
    prepared (invoke directory prepare
      [ file "input.qppm"; "--code"; "steane"; "--distance"; "3"; "--layout"; file "input.layout"; "-o"; file "input.qec" ]);
    let helpers = [ "surfaceRound__Steane"; "surfaceRound__Surface"; "surfaceRoundLogicalAncilla__Steane" ] in
    List.iter (fun missing ->
        judge directory (file "input.qec") ("without the contract of " ^ missing)
          (List.filter (fun h -> h <> missing) helpers) (Some missing)) helpers;
    judge directory (file "input.qec") "every helper contract" helpers None);
  print_endline
    "qec_sys preflight: a missing round-helper contract is refused before lowering with the output file kept, \
     for one code and for a two-code layout; the complete input compiles"
