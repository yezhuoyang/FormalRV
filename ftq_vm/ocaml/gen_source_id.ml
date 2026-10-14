(* Build step of the resource VM: prints the module Vm_source_id, the SHA-1 of each VM source file
   given on the command line (the bytes the binary is built from), one `let <name> = "<hex>"` each.
   Run by the dune rule with the OCaml toplevel, from the directory that holds sha1.ml; standard
   library only. *)
#mod_use "sha1.ml";;

let () =
  for i = 1 to Array.length Sys.argv - 1 do
    let path = Sys.argv.(i) in
    let c = open_in_bin path in
    let s = really_input_string c (in_channel_length c) in
    close_in c;
    Printf.printf "let %s = \"%s\"\n" (Filename.remove_extension (Filename.basename path)) (Sha1.hex s)
  done
