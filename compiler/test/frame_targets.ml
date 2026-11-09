(* `software-frames` keeps a table update's targets live (Sysc_schedule.target_space).

   On Pinnacle's `mxDescending__base_ed6a8f9`, under the composed recipe, the patch `ancilla[50022*j + rv_anc,
   ... + 253]` was released at 594,400 ns of its trip while the table updates of its qubits ran at 614,600 ns: a
   table update holds no qubit, so the release had moved ahead of them, and the resource VM refused the listing
   (USE_AFTER_RELEASE).  A request or release now writes its block's liveness, which a table update reads.  The
   check: in the compiled gadget, the patch's release comes no earlier than any table update of its qubits. *)
open Formalrv_compile
open Stage_reduce

let check label ok = if not ok then (Printf.printf "FAIL frame targets: %s\n" label; exit 1)

let recipe = "pack-calls,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,\
              peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,\
              dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts,distance-loops,\
              call-ranges,reuse-instances,program-room,frame-layers,prompt-releases,patch-loads,software-frames"

(* the time of a listing line `@T ns ...` *)
let time_of l = match String.index_opt l '@' with
  | Some i -> (try Scanf.sscanf (String.sub l i (String.length l - i)) "@%d ns" Fun.id with _ -> -1)
  | None -> -1

let () =
  let exe = Filename.concat (Sys.getcwd ()) "../bin/qec_sys_staged.exe" in
  match find_root (Sys.getcwd ()) with
  | None -> print_endline "frame targets: the Pinnacle stage is not in reach, nothing checked"
  | Some root ->
      let inputs = "FormalRV/Audit/Pinnacle/Resource/Inputs/Assumed" in
      let dir = Filename.temp_file "frame_targets" "" in
      Sys.remove dir; Sys.mkdir dir 0o755;
      let qec = Filename.concat dir "p.qec" and out = Filename.concat dir "p.sysprog" and log = Filename.concat dir "log" in
      Sys.chdir root;
      let g = "mxDescending__base_ed6a8f9" in
      let text = reduced (Artifact_io.read_file "FormalRV/Audit/Pinnacle/Pinnacle.qec") g
          (g ^ "(ell, pnB, 0, 0, 0, 0, 0, 0, Memory, LogicalAncilla, Processing)") in
      Out_channel.with_open_bin qec (fun oc -> output_string oc text);
      let cmd = Printf.sprintf "OCAMLRUNPARAM=o=40 SYSC_LISTING_REPORT_ONLY=1 SYSC_LISTING_CHECKS=off SYSC_C5=off %s %s --machine %s/assumed_us_e4.machine \
                                --maintenance background --point %s/Assumed.inputs --opt %s -o %s > %s 2>&1"
          (Filename.quote exe) qec inputs inputs recipe out log in
      check ("compiled: " ^ In_channel.with_open_bin log In_channel.input_all) (Sys.command cmd = 0);
      let lines = String.split_on_char '\n' (Artifact_io.read_file out) in
      let base = "ancilla[50022*qecSpecial153 + rv_anc + " in
      (* a target `ancilla[50022*qecSpecial153 + rv_anc + K]` with K < 254 *)
      let in_patch l =
        let n = String.length l and b = String.length base in
        let rec scan i =
          i + b <= n
          && ((String.sub l i b = base
               && (match Scanf.sscanf (String.sub l (i + b) (n - i - b)) "%d]" Fun.id with
                   | k -> k < 254 | exception _ -> false))
              || scan (i + 1)) in
        scan 0 in
      let updates = List.filter (fun l -> contains "pauli_frame_update  table" l && in_patch l) lines in
      let release = List.find_opt (fun l -> contains "release_ancilla  count=254  patch  ancilla[50022*qecSpecial153 + rv_anc:" l) lines in
      check "the listing has table updates of the patch" (updates <> []);
      (match release with
       | None -> check "the patch is released" false
       | Some r ->
           let last = List.fold_left (fun m l -> max m (time_of l)) 0 updates in
           check (Printf.sprintf "the patch is released at %d ns, after its last table update at %d ns" (time_of r) last)
             (time_of r >= last));
      print_endline "frame targets: a patch is released after the table updates of its qubits"
