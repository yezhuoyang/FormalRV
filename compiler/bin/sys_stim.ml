(* sys_stim SUBCOMMAND INPUT [OPTION]... (installed as `formalrv-noise`): noisy Stim circuits of a `.sysprog`, the rates
   fitted to their samples, and the places where a `.qppm` can fail ([Noise_command];
   docs/design/STIM_LER_EXPORT.md, docs/design/LOGICAL_NOISE_LOCATIONS.md). *)
open Formalrv_compile

let () =
  try Noise_command.run (List.tl (Array.to_list Sys.argv))
  with error ->
    Printf.eprintf "sys_stim: %s\n" (Noise_command.message error);
    exit 1
