(* A run: the first statements of a list, lowered together. *)

open Sysc_ir

(* The lowering of one statement or body, given to a run for its parts. *)
type lowering = Expand_env.env -> Qec_ast.prog -> prog

(* What the run becomes, in order, and the statements after it; None when the list does not start with one. *)
type t = lowering -> Expand_env.env -> Qec_ast.prog list -> (prog list * Qec_ast.prog list) option

(* [flag] on while [lower] runs. *)
let marked (flag : bool ref) (lower : unit -> prog) : prog =
  let saved = !flag in
  flag := true;
  Fun.protect ~finally:(fun () -> flag := saved) lower
