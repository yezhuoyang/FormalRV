(* P2 expand, a call: its arguments in the caller's record frames, and the addresses of the states it delivers. *)

open Gexpr
open Sysc_ir
open Expand_env

let expand (e : env) (gadget : string) (args : idx list) : prog =
  let formals =
    match List.assoc_opt gadget e.qec_gadgets with
    | Some f -> f
    | None -> refuse "call to undeclared gadget `%s`" gadget
  in
  let bindings =
    match Qec_call_arguments.project_identity formals args with
    | Ok b -> b
    | Error m -> refuse "call `%s`: %s" gadget m
  in
  let in_frame (f, a) =
    if f = Qec_shift.syn_base_formal then fold (Add (qframe e Syn, a))
    else if f = Qec_shift.rec_base_formal then fold (Add (qframe e Rec, a))
    else a
  in
  Call (gadget, List.map in_frame bindings @ Magic_inputs.arguments e gadget bindings)
