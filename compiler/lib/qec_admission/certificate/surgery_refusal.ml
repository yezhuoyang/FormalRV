(* How the certificate of a surgery refuses it. *)

open Qec_ast

exception Invalid of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Invalid m)) fmt
let refuse_part (part : surgery_part) fmt = Printf.ksprintf (refuse "part `%s`: %s" part.pname) fmt
let refuse_system (s : surgery_system) fmt = Printf.ksprintf (refuse "system `%s`: %s" s.sname) fmt
