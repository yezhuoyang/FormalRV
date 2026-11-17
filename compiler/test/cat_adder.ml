(* A measured adder on a repetition code with Z checks, in the operations of a cat qubit.

     cat_adder PREPARE_QEC QEC_SYS_STAGED

   The commands are run as a user runs them, on the measured adder of FormalRV/Examples/MeasAdder
   with the code `RepCat5 [[5,1,5]]` (checks Z_i Z_{i+1}, a logical Z of weight one).  Lowered with
   the Toffoli form `TofAndOpen`, every merge of the encoded stage is a product of one letter;
   with `cat-gates` the staged compiler lists it, and the listing names CNOT gates, X and Z
   readouts and Hadamards on ancilla qubits only (`Gate_alphabet`).  Two controls: without
   `cat-gates` the listing holds CZ gates, and lowered through |AutoCCZ>, whose target couples
   through a product of an X and a Z letter, `cat-gates` refuses the adder. *)
open Formalrv_compile

let check label condition = if not condition then (Printf.printf "FAIL cat adder: %s\n" label; exit 1)

let contains text part =
  let rec go i = i + String.length part <= String.length text &&
    (String.sub text i (String.length part) = part || go (i + 1)) in
  go 0

let repo_path rel =
  let rec up d n =
    if n = 0 then failwith ("cat adder: no " ^ rel) else
    let p = Filename.concat d rel in
    if Sys.file_exists p then p else up (Filename.concat d "..") (n - 1) in
  up "." 8

let catalog = String.concat "\n"
    ([ "codes:"; "  RepCat5 [[5,1,5]]:" ]
     @ List.init 4 (fun i -> Printf.sprintf "    stab    Z[%d]Z[%d]" i (i + 1))
     @ [ "    logX[0] X[0]X[1]X[2]X[3]X[4]"; "    logZ[0] Z[0]"; "" ])

let machine = String.concat "\n"
    [ "machine { qubits: 50000 total, decoders: 1000 total, factories: 4 total, classical_data_bandwidth: 1000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, max_parallel_gates: 25000 total, decoder_bandwidth: 100000 bits/us, gate1q_ns: 25 ns, gate2q_ns: 100 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, decoder_latency_ns: 9450 ns, magic_state_latency_ns: 21000 ns, pauli_frame_update_ns: 40 ns, decoder_window_rounds: 10 total }"
    ; "spec factory:"
    ; "  resource { output_qubits: 5 total, workspace_qubits: 153 total, latency: 7000 ns, gates: 100 total, decoders: 1 total, classical_data_bandwidth: 100 bits/us, qubit_routing_bandwidth: 5 qubits/us }"
    ; "spec factory_ccz:"
    ; "  resource { output_qubits: 15 total, workspace_qubits: 1566 total, latency: 21000 ns, gates: 1000 total, decoders: 1 total, classical_data_bandwidth: 1000 bits/us, qubit_routing_bandwidth: 15 qubits/us }"
    ; "spec factory_autoccz:"
    ; "  resource { output_qubits: 45 total, workspace_qubits: 1566 total, latency: 21000 ns, gates: 1000 total, decoders: 1 total, classical_data_bandwidth: 1000 bits/us, qubit_routing_bandwidth: 45 qubits/us }"
    ; "spec factory_y:"
    ; "  resource { output_qubits: 5 total, workspace_qubits: 153 total, latency: 7000 ns, gates: 100 total, decoders: 1 total, classical_data_bandwidth: 100 bits/us, qubit_routing_bandwidth: 5 qubits/us }"
    ; "" ]

let with_directory run =
  let directory = Filename.temp_file "formalrv-cat-adder-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () ->
    Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory);
    Unix.rmdir directory) (fun () -> run directory)

let () =
  let prepare, staged = match Sys.argv with
    | [| _; p; s |] -> p, s
    | _ -> prerr_endline "usage: cat_adder PREPARE_QEC QEC_SYS_STAGED"; exit 2 in
  with_directory (fun directory ->
    let file name = Filename.concat directory name in
    let invoke command arguments =
      let log = file "command.log" in
      let out = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
      let child = Fun.protect ~finally:(fun () -> Unix.close out) (fun () ->
        Unix.create_process command (Array.of_list (command :: arguments)) Unix.stdin out out) in
      let _, status = Unix.waitpid [] child in
      (status = Unix.WEXITED 0, Artifact_io.read_file log) in
    (* the source: the example's text with the repetition code as its code *)
    let text = Artifact_io.read_file (repo_path "FormalRV/Examples/MeasAdder/MeasAdder.prog") in
    let surface = "code surface d=3" in
    check "the example names the surface code on its first line"
      (String.length text > String.length surface && String.sub text 0 (String.length surface) = surface);
    Artifact_io.write_file (file "adder.prog")
      ("code RepCat5 d=5" ^ String.sub text (String.length surface) (String.length text - String.length surface));
    Artifact_io.write_file (file "repcat5.codes") catalog;
    Artifact_io.write_file (file "cat.machine") machine;
    Artifact_io.write_file (file "point.inputs") "n=3\n";
    let lower form stem =
      Pass_select.tof_form := form;
      Fun.protect ~finally:(fun () -> Pass_select.tof_form := Pass_select.TofOff) (fun () ->
        Artifact_io.write_file (file (stem ^ ".qppm")) (Progc.compile_path (file "adder.prog")));
      let ok, log = invoke prepare
          [ file (stem ^ ".qppm"); "--code"; "RepCat5"; "--distance"; "5"; "--codes-from"; file "repcat5.codes"
          ; "--requires"; "--opt"; "synth-rotations"; "--opt"; "grid-layers"; "--opt"; "reset-read"
          ; "--opt"; "fuse-toffoli"; "--opt"; "fuse-ccz"; "--opt"; "fuse-cx-pair"; "--opt"; "fuse-cx"
          ; "--opt"; "transversal-gates"; "--opt"; "fuse-fanout"; "--opt"; "dead-port-read"
          ; "-o"; file (stem ^ ".qec") ] in
      if not ok then (Printf.printf "FAIL cat adder: prepare_qec on %s:\n%s\n" stem log; exit 1);
      Artifact_io.read_file (file (stem ^ ".qec")) in
    let compile stem options =
      invoke staged
        [ file (stem ^ ".qec"); "--machine"; file "cat.machine"; "--maintenance"; "background"
        ; "--point"; file "point.inputs"; "--opt"; options; "-o"; file (stem ^ ".sysprog") ] in
    let options = "pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,layered-rounds,derive-contracts" in
    (* the AND form *)
    let qec = lower Pass_select.TofAndOpen "and" in
    let merges = List.filter (fun l -> contains l " = merge ") (String.split_on_char '\n' qec) in
    check "the encoded stage measures products" (List.length merges > 10);
    check "no merge has an X letter beside a Z letter"
      (List.for_all (fun l -> not (contains l "Z[" && contains l "X[")) merges);
    check "the Toffolis take plain |CCZ> states and the Hadamards |Y+> states"
      (contains qec "magic |CCZ>" && contains qec "prepare |Y+>" && not (contains qec "|AutoCCZ>"));
    check "the conditional CNOTs and the source's are transversal" (contains qec "transversal CX");
    let ok, log = compile "and" (options ^ ",cat-gates") in
    if not ok then (Printf.printf "FAIL cat adder: the staged compiler with cat-gates:\n%s\n" log; exit 1);
    let census = Gate_alphabet.census (Artifact_io.read_file (file "and.sysprog")) in
    check "the listing is in a cat qubit's operations"
      (Gate_alphabet.outside ~alphabet:Gate_alphabet.cat census = []);
    check "it holds CNOT gates and reads in both bases"
      (List.mem_assoc "CNOT" census.Gate_alphabet.gates && census.Gate_alphabet.readouts_x > 0
       && census.Gate_alphabet.readouts_z > 0);
    (* control: without the pass the same stage lists CZ gates *)
    let ok, log = compile "and" options in
    if not ok then (Printf.printf "FAIL cat adder: the staged compiler without cat-gates:\n%s\n" log; exit 1);
    check "without cat-gates the listing holds CZ gates"
      (List.mem_assoc "CZ" (Gate_alphabet.census (Artifact_io.read_file (file "and.sysprog"))).Gate_alphabet.gates);
    (* control: through |AutoCCZ> the target couples by X_t Z_z, which the pass refuses *)
    let qec = lower Pass_select.TofAutoOpen "auto" in
    check "through |AutoCCZ> a merge has an X letter beside a Z letter"
      (List.exists (fun l -> contains l " = merge " && contains l "Z[" && contains l "X[") (String.split_on_char '\n' qec));
    let ok, log = compile "auto" (options ^ ",cat-gates") in
    check "cat-gates refuses that stage, naming the product" (not ok && contains log "cat-gates refused" && contains log "X letter"));
  print_endline
    "cat adder: the measured adder with the AND form lowers to one-letter merges and lists in a cat qubit's \
     operations; without cat-gates the listing holds CZ gates; through |AutoCCZ> cat-gates refuses it"
