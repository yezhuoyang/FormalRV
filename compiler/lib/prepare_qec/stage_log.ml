(* What a compile says while it runs: each message is one line, written at once. *)

(* on the error output *)
let say fmt = Printf.eprintf (fmt ^^ "\n%!")
let say_each (pass : string) (lines : string list) = List.iter (say "%s: %s" pass) lines

(* on the standard output *)
let tell fmt = Printf.printf (fmt ^^ "\n%!")
