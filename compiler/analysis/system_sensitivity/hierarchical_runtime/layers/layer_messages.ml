(* What the layers say: a refusal, and the trace of the units they extract. *)

let fail why = invalid_arg ("layer runtime: " ^ why)

(* FORMALRV_HRS_TRACE=1: one line for each extracted unit (label, events, cpu). *)
let trace = Sys.getenv_opt "FORMALRV_HRS_TRACE" = Some "1"

let extracted label events =
  if trace then Printf.eprintf "unit %s: %d events at %.1f cpu-s\n%!" label events (Sys.time ())
