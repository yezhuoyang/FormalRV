(* `qec_sys_staged --report FILE` on a refused compile writes the record a refused machine point keeps
   (docs/design/PROGRAM_STAGE_FOLDERS.md, "Machine points"): `status` REFUSED, the refusal as
   `message`, and the md5 of the machine and point inputs; no listing is written.  A compile that is
   not refused writes its usual report, without a `status`.

     staged_refusal_report QEC_SYS_STAGED TWO_FAMILY_LITERAL.qec

   The machine below is the canonical one of a fixture with room for the program; with one decoder the
   background maintenance of its data blocks alone needs more, and the compile is refused before
   scheduling, as a sensitivity point below a floor is. *)

let check label condition = if not condition then (Printf.printf "FAIL staged refusal report: %s\n" label; exit 1)

let machine decoders =
  Printf.sprintf
    "machine { qubits: 1000000 total, decoders: %d total, factories: 1 total, classical_data_bandwidth: 65536 bits/us, \
     qubit_routing_bandwidth: 4096 qubits/us, ancilla_bandwidth: 4096 qubits/us, max_parallel_gates: 4096 total, \
     gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns, \
     decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns, \
     decoder_window_rounds: 10 total }\n" decoders

let with_directory run =
  let directory = Filename.temp_file "formalrv-refusal-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () ->
    Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory);
    Unix.rmdir directory) (fun () -> run directory)

let contains text part =
  let rec go i = i + String.length part <= String.length text &&
    (String.sub text i (String.length part) = part || go (i + 1)) in
  go 0

let read path = In_channel.with_open_bin path In_channel.input_all
let write path text = Out_channel.with_open_bin path (fun oc -> output_string oc text)
let md5 path = Digest.to_hex (Digest.string (read path))

(* exit status and the command's standard error *)
let invoke directory executable arguments =
  let err = Filename.concat directory "stderr.log" and out = Filename.concat directory "stdout.log" in
  let fe = Unix.openfile err [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
  let fo = Unix.openfile out [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
  let child = Fun.protect ~finally:(fun () -> Unix.close fe; Unix.close fo) (fun () ->
    Unix.create_process executable (Array.of_list (executable :: arguments)) Unix.stdin fo fe) in
  let _, status = Unix.waitpid [] child in
  (status, read err)

let () =
  let staged, qec = match Sys.argv with
    | [| _; s; q |] -> (s, q)
    | _ -> prerr_endline "usage: staged_refusal_report QEC_SYS_STAGED PROGRAM.qec"; exit 2 in
  with_directory (fun directory ->
    let file name = Filename.concat directory name in
    write (file "point.inputs") "";
    let compile decoders =
      write (file "input.machine") (machine decoders);
      List.iter (fun f -> if Sys.file_exists (file f) then Sys.remove (file f)) [ "out.sysprog"; "report.json" ];
      invoke directory staged
        [ qec; "--machine"; file "input.machine"; "-o"; file "out.sysprog"; "--maintenance"; "background";
          "--point"; file "point.inputs"; "--report"; file "report.json"; "--opt"; "derive-contracts,reserve-maintenance" ] in
    (* below the floor: refused, a REFUSED record, no listing *)
    let status, err = compile 1 in
    check "one decoder: refused" (status <> Unix.WEXITED 0);
    check "one decoder: the refusal is the maintenance floor" (contains err "background maintenance of the data blocks needs");
    check "one decoder: a report is written" (Sys.file_exists (file "report.json"));
    check "one decoder: no listing" (not (Sys.file_exists (file "out.sysprog")));
    let report = read (file "report.json") in
    let prefix = "staged compilation refused: " in
    let message = List.fold_left (fun found line ->
        let line = String.trim line in   (* a line printed on Windows ends in a carriage return *)
        if String.length line >= String.length prefix && String.sub line 0 (String.length prefix) = prefix
        then String.sub line (String.length prefix) (String.length line - String.length prefix) else found)
        "" (String.split_on_char (Char.chr 10) err) in
    check "one decoder: the refusal line is printed" (message <> "");
    check "the record's status is REFUSED" (contains report "\"status\": \"REFUSED\"");
    check "the record's message is the refusal" (contains report ("\"message\": \"" ^ message ^ "\""));
    check "the record names the machine by its md5" (contains report ("\"machine_md5\": \"" ^ md5 (file "input.machine") ^ "\""));
    check "the record names the point by its md5" (contains report ("\"point_md5\": \"" ^ md5 (file "point.inputs") ^ "\""));
    (* a point whose tSynth is not the certified words' (F83): refused; the words' own: compiled *)
    let words = String.concat "," (List.init 34 (fun e ->
        string_of_int (Formalrv_compile.Rotation_synthesis.t_items e false))) in
    write (file "point.inputs") "tSynth=[0,0,0,1,94]\n";
    let status, err = compile 64 in
    check "flat tSynth: refused" (status <> Unix.WEXITED 0);
    check "flat tSynth: the refusal names the depth and the word's count"
      (contains err "the point declares tSynth[4] = 94, but a rotation of depth 4 walks its certified word, which requests 92");
    check "flat tSynth: a REFUSED record" (contains (read (file "report.json")) "\"status\": \"REFUSED\"");
    write (file "point.inputs") ("tSynth=[" ^ words ^ "]\n");
    (* with room: compiled, the usual report, no status *)
    let status, _ = compile 64 in
    check "64 decoders: compiled" (status = Unix.WEXITED 0);
    check "64 decoders: a listing" (Sys.file_exists (file "out.sysprog"));
    let report = read (file "report.json") in
    check "64 decoders: the report of a compile has no status" (not (contains report "\"status\""));
    check "64 decoders: the report names the listing" (contains report ("\"listing_md5\": \"" ^ md5 (file "out.sysprog") ^ "\"")));
  print_endline "staged refusal report: 16 checks"
