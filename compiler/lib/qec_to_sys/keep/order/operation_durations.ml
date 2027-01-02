(* How long an operation of a listing lasts on the machine, as the scheduler charges it (the resource VM's
   model). *)

open Gexpr
module S = Sys_ast

(* The durations that the checks of a listing charge; set for each listing. *)
let charged : (S.op -> idx) option ref = ref None
let reset () = charged := None

(* The bits a decode reads: its read bands' widths. *)
let decode_bits (o : S.op) : idx =
  fold (List.fold_left (fun sum (b : S.rec_band) -> Add (sum, b.S.rlen)) (Lit 0) o.S.reads)

(* A decode lasts the machine's latency at its width (`decoder_latency_model`), symbolic when the width is; a
   model with `log2` of a width with no literal bound is refused (Sysc_machine.decode_latency_idx). A symbolic
   input phase counts 0. *)
let on_machine (m : Sysc_machine.t) (o : S.op) : idx =
  let latency () = Sysc_machine.decode_latency_idx m (decode_bits o) in
  match o.S.kind with
  | S.Gate1q _ -> Lit m.Sysc_machine.gate1q_ns
  | S.Gate2q _ -> Lit m.Sysc_machine.gate2q_ns
  | S.Measure _ -> Lit m.Sysc_machine.measure_ns
  | S.Route -> Lit m.Sysc_machine.route_ns
  | S.RequestAncilla _ -> Lit m.Sysc_machine.reset_ns
  | S.ReleaseAncilla _ -> Lit 0
  | S.PauliFrameUpdate | S.PauliFrameTable | S.ParityRecord _ -> Lit m.Sysc_machine.frame_ns
  | S.RequestMagic k -> Lit (Sysc_machine.magic_hold m k)
  | S.DecodeSyndrome _ -> latency ()
  | S.DecodeSyndromeInput (_, i) -> fold (Add (latency (), Lit (match fold i with Lit n -> n | _ -> 0)))
  | S.DecodeSyndromeStreamed (r, b, w) -> (
      match (fold r, fold b, fold w) with
      | Lit rounds, Lit bits, Lit window -> Lit (fst (Sysc_machine.streamed_decode m ~rounds ~bits ~window))
      | _ -> latency ())
  | _ -> Lit 0
