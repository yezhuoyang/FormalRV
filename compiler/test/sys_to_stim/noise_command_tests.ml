(* The command `sys_stim` (`formalrv noise`): a circuit with its summary, and what a refusal says. *)

open Formalrv_compile
open Test_support

let listing = repo "FormalRV/Examples/QParamPPM/ZZmerge.sysprog"
let profile = repo "compiler/test/fixtures/sys_stim/si1000.noise"

let memory =
  [ "memory"; listing; "--gadget"; "surfaceRound"; "--code"; "surface"; "--distance"; "3"; "--basis"; "Z" ]

let () =
  with_directory (fun directory ->
      let file name = Filename.concat directory name in
      Noise_command.run
        (memory @ [ "--rounds"; "3"; "--noise"; profile; "-o"; file "a.stim"; "--summary"; file "a.json" ]);
      assert (contains (read_log (file "a.stim")) "OBSERVABLE_INCLUDE(0)");
      let summary = read_log (file "a.json") in
      List.iter
        (fun field -> if not (contains summary field) then failwith ("the summary lacks " ^ field))
        [
          "\"profile\": \"si1000\"";
          "\"experiment\": \"memory\"";
          "\"rounds\": 3";
          "\"detectors\": 24";
          "\"detector_space\": 24";
        ])

(* A probability above 1 is found only where the circuit uses it: the refusal names the profile all the same. *)
let () =
  with_directory (fun directory ->
      let large = Filename.concat directory "large.noise" in
      let line text = if text = "  const p = 0.001" then "  const p = 2" else text in
      Noise_experiment.write large
        (String.concat "\n" (List.map line (String.split_on_char '\n' (read_log profile))));
      match Noise_command.run (memory @ [ "--rounds"; "3"; "--noise"; large ]) with
      | () -> failwith "accepted: a flip of probability 4"
      | exception error ->
          let said = Noise_command.message error in
          let message = large ^ ":8: flip evaluates to 4, not a probability" in
          if said <> message then failwith (said ^ ", not " ^ message))

let refusals =
  [
    ([], "the subcommand is missing; `--help` lists them");
    ([ "memry" ], "there is no subcommand `memry`: logical, memory, program, census, distance, fit");
    (memory, "`--noise PROFILE` is missing; `--help` lists the options");
    ( memory @ [ "--noise"; profile; "--rounds"; "0" ],
      "`--rounds` needs a positive number, not `0`; `--help` lists the options" );
    ( memory @ [ "--noise"; profile; "--rounds"; "3"; "--drop"; "idel" ],
      "`--drop` takes " ^ String.concat ", " Noisy_circuit.tag_names ^ ", not `idel`" );
    ([ "program"; listing; "--noise"; profile ], "`program` needs a `--block BASE:CODE:DISTANCE:Z|X`");
    ( [ "program"; listing; "--noise"; profile; "--block"; "0:surface:3" ],
      "`--block` takes BASE:CODE:DISTANCE:Z|X, not `0:surface:3`" );
    ( [ "logical"; listing ],
      Printf.sprintf "the input is a `.qppm` file, not `%s`; `--help` lists the options" listing );
  ]

let () =
  List.iter
    (fun (words, message) ->
      match Noise_command.run words with
      | () -> failwith ("accepted: " ^ String.concat " " words)
      | exception error ->
          let said = Noise_command.message error in
          if said <> message then failwith (said ^ ", not " ^ message))
    refusals;
  Printf.printf "noise command: a memory experiment written, %d wrong calls refused\n" (List.length refusals)
