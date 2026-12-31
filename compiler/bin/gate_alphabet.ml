(* gate_alphabet LISTING.sysprog [--cat]: the physical operations a listing names (Gate_alphabet),
   as a JSON line.  With `--cat` the alphabet is that of a bias-preserving qubit, and the tool
   exits 1 if the listing names a gate outside it or a Hadamard on a data qubit. *)
open Formalrv_compile

let () = Refusal.report_uncaught "gate_alphabet"

let () =
  let path, cat =
    match Array.to_list Sys.argv with
    | [ _; path ] -> (path, false)
    | [ _; path; "--cat" ] | [ _; "--cat"; path ] -> (path, true)
    | _ ->
        prerr_endline "usage: gate_alphabet LISTING.sysprog [--cat]";
        exit 64
  in
  let c = Gate_alphabet.census (Artifact_io.read_file path) in
  let out = if cat then Gate_alphabet.outside ~alphabet:Gate_alphabet.cat c else [] in
  print_endline (Gate_alphabet.json c out);
  if out <> [] then exit 1
