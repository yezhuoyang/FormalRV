(* The program harness (Program_harness, docs/design/STIM_LER_EXPORT.md section 6) on the ZZ merge of
   FormalRV/Examples/QParamPPM/ZZmerge.sysprog: two d = 3 surface blocks, Z[a] Z[b] measured three
   times by an ancilla laddering CZ onto both logical rows, then X[b] in the frame on the last outcome.

   Checked:
   - Z basis: the declared detectors span the detector space; block a reads its own hidden bit, block
     b reads block a's (the frame X[b] on the outcome u_a + u_b turns u_b into u_a), and the first
     outcome c[0] + c[1] reads u_a + u_b;
   - X basis, the product of both logicals as one observable: complete, reading u_a + u_b; one block's
     X logical alone depends on the random outcome and is refused;
   - the repeated product measurements pair across trips of the loop (one site) into detectors. *)
open Formalrv_compile

let check name ok = if not ok then failwith ("sys_stim_program: " ^ name)

let rec find_root dir =
  if Sys.file_exists (Filename.concat dir "FormalRV.lean") then dir
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "sys_stim_program: repository root not found" else find_root parent

let repo path = Filename.concat (find_root (Sys.getcwd ())) path

let () =
  let parsed = Sys_text_input.read (repo "FormalRV/Examples/QParamPPM/ZZmerge.sysprog") in
  let bound = Noise_profile.bind (Noise_profile.read (repo "compiler/test/fixtures/sys_stim/si1000.noise"))
      ~machine:parsed.machine in
  let code = Code.of_name "surface" 3 in
  let run ?(logicals = []) ?(outcomes = []) basis =
    let blocks = [ { Program_harness.base = 0; code; basis }; { Program_harness.base = 9; code; basis } ] in
    let built = Program_harness.build parsed.file ~machine:parsed.machine ~tables:parsed.tables ~bindings:[]
        { Program_harness.call = None; blocks; logicals; outcomes; maintain = false } in
    Noisy_circuit.build bound built.expanded ~observables:built.observables ~role_of:built.role_of in
  let text, s = run ~outcomes:[ [ ("c", 0); ("c", 1) ] ] Memory_harness.Z in
  check "Z basis: complete" (s.detectors = s.detector_space && s.detectors > 0);
  check "block a reads u_a, block b reads u_a through the frame, the outcome u_a + u_b"
    (s.observable_reads = [ [ 0 ]; [ 0 ]; [ 0; 1 ] ]);
  check "three observables" (List.length (List.filter (fun l -> String.length l > 18 && String.sub l 0 18 = "OBSERVABLE_INCLUDE")
                                            (String.split_on_char '\n' text)) = 3);
  let _, sx = run ~logicals:[ [ 0; 1 ] ] Memory_harness.X in
  check "X basis, joint logical: complete" (sx.detectors = sx.detector_space && sx.detectors > 0);
  check "the joint X logical reads u_a + u_b" (sx.observable_reads = [ [ 0; 1 ] ]);
  check "one block's X logical depends on the random product outcome"
    (match run Memory_harness.X with _ -> false | exception Record_tracker.Not_deterministic _ -> true);
  print_endline "sys_stim_program: ok"
